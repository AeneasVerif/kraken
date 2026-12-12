/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2cHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# Mode 1 WP Proofs: `lia_branch_bn` & `lia_unsat_bn` (`GrindCheckers.Cutsat.ProofsBnBranch`)

Complete FrameCalc WP soundness proofs (`<= std3`, axiom-free, `set_option framecalc.check true`)
for Mode 1 (`LcnfC0BigNum`) branch-and-bound split and refutation/pop rules:
- `lia_branch_bn_wp` (`OP_BRANCH`, `liaBranchBnSpec`)
- `lia_unsat_bn_wp_of_bstack_lt` (`OP_UNSAT`, ready to wrap `liaUnsatBnSpec` once `Spec.lean:734`
  strengthens `savedN < maxFacts` to `savedN < nFacts`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Pure Helpers, `Expr` Shorthands & Shared Signed-Slot Copy Combinator -/

private abbrev op2 (c : OpCode [i64, i64] [i64]) (a b : Arg Val i64)
    (k : BitVec 64 × PUnit → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := c, args := (a, b, ()) } k
private abbrev cmp2 (o : CmpOp) (a b : Arg Val i64)
    (k : Bool × PUnit → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp o i64 Ty.bool rfl, args := (a, b, ()) } k
private abbrev idxPtr (arr idx : Arg Val i64)
    (k : BitVec 64 × PUnit → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  op2 (OpCode.mul i64) idx (Arg.imm 8) fun a => op2 (OpCode.add i64) arr (Arg.var a.fst) k
private abbrev ldIdx (arr idx : Arg Val i64) (k : BitVec 64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] := idxPtr arr idx fun p => Expr.load i64 (Arg.var p.fst) k
private abbrev stIdx (arr idx val : Arg Val i64) (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  idxPtr arr idx fun p => Expr.store (t := i64) val (Arg.var p.fst) k
private abbrev failIf (o : CmpOp) (a b : Arg Val i64) (k : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  cmp2 o a b fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm (t := i64) 0, ())) k
private abbrev slotPtr (arr base off1 idx ss : Arg Val i64)
    (k : BitVec 64 × PUnit → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  idxPtr arr base fun p1 => idxPtr (Arg.var p1.fst) off1 fun p2 =>
  op2 (OpCode.add i64) (Arg.imm 2) idx fun p3 =>
  op2 (OpCode.mul i64) (Arg.var p3.fst) ss fun p4 =>
  idxPtr (Arg.var p2.fst) (Arg.var p4.fst) k

private theorem mul_2add_ss_toNat (v ssBv : BitVec 64) (ss : Nat)
    (hv : v.toNat ≤ 4096) (hss : ss ≤ 66) (hssBv : ssBv.toNat = ss) :
    (((2 : BitVec 64) + v) * ssBv).toNat = (2 + v.toNat) * ss := by
  have h2v : ((2 : BitVec 64) + v).toNat = 2 + v.toNat := by
    rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_mul, hssBv, h2v, Nat.mod_eq_of_lt]
  have := Nat.mul_le_mul (show 2 + v.toNat ≤ 4098 by omega) hss; omega
private theorem bn_idx_bounds (nVars maxFacts maxDepth maxLimbs ss fstr : Nat)
    (hnv : nVars ≤ 4096) (hmf : maxFacts ≤ 4096) (hmd : maxDepth ≤ 256)
    (hml64 : maxLimbs ≤ 64) (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss) :
    ss ≤ 66 ∧ fstr ≤ 270469 ∧ maxFacts * fstr < 2 ^ 32 ∧
      maxDepth * (fstr + 1) < 2 ^ 30 ∧ 2 * ss ≤ (nVars + 2) * ss := by
  have h1 : ss ≤ 66 := by omega
  have h2 : fstr ≤ 270469 := by
    have := Nat.mul_le_mul (show nVars + 2 ≤ 4098 by omega) h1; omega
  have h3 : maxFacts * fstr < 2 ^ 32 := by have := Nat.mul_le_mul hmf h2; omega
  have h4 : maxDepth * (fstr + 1) < 2 ^ 30 := by
    have := Nat.mul_le_mul hmd (show fstr + 1 ≤ 270470 by omega); omega
  exact ⟨h1, h2, h3, h4, Nat.mul_le_mul_right ss (by omega)⟩
private theorem slot_mul_le (v nVars ss : Nat) (hv : v < nVars) :
    (2 + v) * ss + ss ≤ (nVars + 2) * ss := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right ss (by omega)
private theorem idx_mul_add_le (i n s : Nat) (hi : i < n) : i * s + s ≤ n * s := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right s (by omega)
private theorem ult_true_lt {a b : BitVec 64}
    (h : liftCmp (fun {_} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 a b = true) :
    a.toNat < b.toNat := by simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using h
private theorem ult_false_ge {a b : BitVec 64}
    (h : liftCmp (fun {_} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 a b = false) :
    b.toNat ≤ a.toNat := by
  have h1 : decide (a.toNat < b.toNat) = false := by
    simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using h
  have := of_decide_eq_false h1; omega
private theorem take_drop_len {xs : List (BitVec 64)} {off len : Nat} (hb : off + len ≤ xs.length) :
    ((xs.drop off).take len).length = len := by
  simp [List.length_take_of_le (show len ≤ (xs.drop off).length by simp; omega)]
private theorem take_drop2_slice {xs sl : List (BitVec 64)} {off ss n : Nat}
    (hsl : sl = (xs.drop off).take ss) (hn : n + 2 ≤ ss) (hb : off + ss ≤ xs.length) :
    (sl.drop 2).take n = (xs.drop (off + 2)).take n := by
  have hlen : sl.length = ss := by rw [hsl]; exact take_drop_len hb
  apply List.ext_getElem
  · simp [hlen]; omega
  · intro k hk1 _; simp only [hsl, List.getElem_take, List.getElem_drop]; congr 1; omega
private theorem bn_cert_idx8 (ms : List (BitVec 64)) (hlen : ms.length = 16)
    (hlt : (ms.getD 10 0#64).toNat < 2 ^ 58) :
    (ms[80 / 8]'(by omega)).toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = (ms.getD 10 0#64).toNat ∧
      (ms[80 / 8]'(by omega) * 8#64).toNat / 8 = (ms.getD 10 0#64).toNat := by
  have h10 : ms[80 / 8]'(by omega) = ms.getD 10 0#64 := (getD0_eq_getElem ms 10 (by omega)).symm
  rw [h10]
  have ⟨h1, h2, _, _⟩ := bv_mul8_div8 (x := ms.getD 10 0#64) rfl hlt
  exact ⟨h2, h1⟩
private theorem getD_set_self_lt {xs : List (BitVec 64)} {i : Nat} {v : BitVec 64}
    (hi : i < xs.length) : (xs.set i v).getD i 0#64 = v := getD0_set_self xs i v hi
private theorem getD_set_ne_lt {xs : List (BitVec 64)} {i j : Nat} {v : BitVec 64}
    (_hj : j < xs.length) (hne : i ≠ j) : (xs.set i v).getD j 0#64 = xs.getD j 0#64 :=
  getD0_set_ne xs i j v hne.symm
private theorem sep_slice_out {a : BitVec 64} {xs : List (BitVec 64)} {off len : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hb : off + len ≤ xs.length) (hm : (array64 a xs ⋆ R) m) :
    (array64 (a + BitVec.ofNat 64 (8 * off)) ((xs.drop off).take len) ⋆
      (array64 a (xs.take off) ⋆
        array64 (a + BitVec.ofNat 64 (8 * (off + len))) (xs.drop (off + len)) ⋆ R)) m := by
  rw [array64_slice_out a xs off len hb] at hm; exact sep_cast_ac hm (by ac_rfl)
private theorem sep_slice_in {a : BitVec 64} {xs ys : List (BitVec 64)} {off len : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hb : off + len ≤ xs.length) (hy : ys.length = len)
    (hm : (array64 (a + BitVec.ofNat 64 (8 * off)) ys ⋆ (array64 a (xs.take off) ⋆
      array64 (a + BitVec.ofNat 64 (8 * (off + len))) (xs.drop (off + len)) ⋆ R)) m) :
    (array64 a (xs.take off ++ ys ++ xs.drop (off + len)) ⋆ R) m := by
  rw [← array64_slice_in a xs ys off len hb hy]; exact sep_cast_ac hm (by ac_rfl)
private def sliceRest (a : BitVec 64) (xs : List (BitVec 64)) (off len : Nat) :
    Mem 64 → Prop :=
  array64 a (xs.take off) ⋆ array64 (a + BitVec.ofNat 64 (8 * (off + len))) (xs.drop (off + len))
private theorem sep_slice_back {a : BitVec 64} {xs : List (BitVec 64)} {off len : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hb : off + len ≤ xs.length)
    (hm : (array64 (a + BitVec.ofNat 64 (8 * off)) ((xs.drop off).take len) ⋆ (array64 a
      (xs.take off) ⋆ array64 (a + BitVec.ofNat 64 (8 * (off + len))) (xs.drop (off + len)) ⋆
      R)) m) : (array64 a xs ⋆ R) m := by
  rw [array64_slice_out a xs off len hb]; exact sep_cast_ac hm (by ac_rfl)
private theorem sep_slice_out_at {a p : BitVec 64} {xs sl : List (BitVec 64)} {off len : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hb : off + len ≤ xs.length)
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (hm : (array64 a xs ⋆ R) m)
    (hsl : sl = (xs.drop off).take len := by rfl) :
    (array64 p sl ⋆ (sliceRest a xs off len ⋆ R)) m := by
  unfold sliceRest; rw [hp, hsl]; exact sep_cast_ac (sep_slice_out hb hm) (by ac_rfl)
private theorem sep_slice_in_at {a p : BitVec 64} {xs ys : List (BitVec 64)} {off len : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hb : off + len ≤ xs.length) (hy : ys.length = len)
    (hp : p = a + BitVec.ofNat 64 (8 * off))
    (hm : (array64 p ys ⋆ (sliceRest a xs off len ⋆ R)) m) :
    (array64 a (xs.take off ++ ys ++ xs.drop (off + len)) ⋆ R) m := by
  unfold sliceRest at hm; rw [hp] at hm; exact sep_slice_in hb hy (sep_cast_ac hm (by ac_rfl))
private theorem sep_slice_back_at {a p : BitVec 64} {xs sl : List (BitVec 64)} {off len : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hb : off + len ≤ xs.length)
    (hp : p = a + BitVec.ofNat 64 (8 * off))
    (hm : (array64 p sl ⋆ (sliceRest a xs off len ⋆ R)) m)
    (hsl : sl = (xs.drop off).take len := by rfl) :
    (array64 a xs ⋆ R) m := by
  unfold sliceRest at hm; rw [hp, hsl] at hm
  exact sep_slice_back hb (sep_cast_ac hm (by ac_rfl))
private theorem bn_tmp_split6_sep {tmp : BitVec 64} {ts : List (BitVec 64)} {tstr : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : ts.length = 6 * tstr) (hm : (array64 tmp ts ⋆ R) m) :
    ∃ t0 t1 t2 t3 t4 t5 : List (BitVec 64), t0.length = tstr ∧ t1.length = tstr ∧ t2.length = tstr ∧
      t3.length = tstr ∧ t4.length = tstr ∧ t5.length = tstr ∧
      (array64 tmp t0 ⋆ array64 (tmp + BitVec.ofNat 64 (8 * tstr)) t1 ⋆
        array64 (tmp + BitVec.ofNat 64 (8 * (2 * tstr))) t2 ⋆ array64 (tmp + BitVec.ofNat 64
        (8 * (3 * tstr))) t3 ⋆ array64 (tmp + BitVec.ofNat 64 (8 * (4 * tstr))) t4 ⋆
        array64 (tmp + BitVec.ofNat 64 (8 * (5 * tstr))) t5 ⋆ R) m := by
  rw [bn_tmp_split6 tmp ts tstr hlen] at hm
  exact ⟨ts.take tstr, (ts.drop tstr).take tstr, (ts.drop (2 * tstr)).take tstr,
    (ts.drop (3 * tstr)).take tstr, (ts.drop (4 * tstr)).take tstr, ts.drop (5 * tstr),
    by simp [List.length_take_of_le (show tstr ≤ ts.length by omega)],
    take_drop_len (by omega), take_drop_len (by omega), take_drop_len (by omega),
    take_drop_len (by omega), by simp [hlen]; omega, sep_cast_ac hm (by ac_rfl)⟩
private theorem bn_tmp_rejoin6_sep {tmp : BitVec 64} {t0 t1 t2 t3 t4 t5 : List (BitVec 64)}
    {tstr : Nat} {R : Mem 64 → Prop} {m : Mem 64} (h0 : t0.length = tstr) (h1 : t1.length = tstr)
    (h2 : t2.length = tstr) (h3 : t3.length = tstr) (h4 : t4.length = tstr) (h5 : t5.length = tstr)
    (hm : (array64 tmp t0 ⋆ array64 (tmp + BitVec.ofNat 64 (8 * tstr)) t1 ⋆
      array64 (tmp + BitVec.ofNat 64 (8 * (2 * tstr))) t2 ⋆ array64 (tmp + BitVec.ofNat 64
      (8 * (3 * tstr))) t3 ⋆ array64 (tmp + BitVec.ofNat 64 (8 * (4 * tstr))) t4 ⋆
      array64 (tmp + BitVec.ofNat 64 (8 * (5 * tstr))) t5 ⋆ R) m) :
    (array64 tmp (t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5) ⋆ R) m := by
  rw [← bn_tmp_join6 tmp t0 t1 t2 t3 t4 t5 tstr h0 h1 h2 h3 h4 h5]; exact sep_cast_ac hm (by ac_rfl)

private theorem br_sep_2to1 {A1 A2 B1 B2 R : Mem 64 → Prop} {m : Mem 64}
    (h : ((A1 ⋆ A2) ⋆ (B1 ⋆ B2) ⋆ R) m) : (A2 ⋆ B2 ⋆ (A1 ⋆ B1 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_2to1_sw {S1 S2 D1 D2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (S1 ⋆ S2 ⋆ (D1 ⋆ D2 ⋆ R)) m) : (D2 ⋆ S2 ⋆ (D1 ⋆ S1 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_2from1 {S1 S2 D1 D2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (D2 ⋆ S2 ⋆ (D1 ⋆ S1 ⋆ R)) m) : (((S1 ⋆ S2) ⋆ (D1 ⋆ D2)) ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_term_fail {C M F T0 T1 T3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (M ⋆ (F ⋆ (T0 ⋆ (T1 ⋆ (T3 ⋆ R)))))) m) :
    (C ⋆ M ⋆ F ⋆ T0 ⋆ T1 ⋆ T3 ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_term_read {C M F T0 T1 T3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (M ⋆ (F ⋆ (T0 ⋆ (T1 ⋆ (T3 ⋆ R)))))) m) :
    (C ⋆ M ⋆ T1 ⋆ (F ⋆ T0 ⋆ T3 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_term_fail2 {C M F T0 T1 T3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ T1 ⋆ (F ⋆ T0 ⋆ T3 ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ T0 ⋆ T1 ⋆ T3 ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_term_out_prep {C M F T0 T1 T3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ T1 ⋆ (F ⋆ T0 ⋆ T3 ⋆ R)) m) :
    (F ⋆ (C ⋆ M ⋆ T0 ⋆ T1 ⋆ T3 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_term_out {V S C M T0 T1 T3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (V ⋆ (S ⋆ (C ⋆ M ⋆ T0 ⋆ T1 ⋆ T3 ⋆ R))) m) :
    (V ⋆ T1 ⋆ T3 ⋆ T0 ⋆ (S ⋆ C ⋆ M ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_term_add_fail {V T1 T3 T0 S C M R : Mem 64 → Prop} {m : Mem 64}
    (h : (V ⋆ T1 ⋆ T3 ⋆ T0 ⋆ (S ⋆ C ⋆ M ⋆ R)) m) :
    (V ⋆ (S ⋆ (C ⋆ M ⋆ T0 ⋆ T1 ⋆ T3 ⋆ R))) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_term_fail_fin {F C M T0 T1 T3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ (C ⋆ M ⋆ T0 ⋆ T1 ⋆ T3 ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ T0 ⋆ T1 ⋆ T3 ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_term_hdr {V T1 T3 T0 S C M R : Mem 64 → Prop} {m : Mem 64}
    (h : (V ⋆ T1 ⋆ T3 ⋆ T0 ⋆ (S ⋆ C ⋆ M ⋆ R)) m) :
    (V ⋆ T3 ⋆ (S ⋆ C ⋆ M ⋆ T0 ⋆ T1 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_term_copy_re {V2 T32 V1 T31 FR : Mem 64 → Prop} {m : Mem 64}
    (h : (V2 ⋆ T32 ⋆ (V1 ⋆ T31 ⋆ FR)) m) :
    ((V1 ⋆ V2) ⋆ (T31 ⋆ T32) ⋆ FR) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_term_back {V T3 S C M T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (V ⋆ T3 ⋆ (S ⋆ C ⋆ M ⋆ T0 ⋆ T1 ⋆ R)) m) :
    (V ⋆ (S ⋆ (C ⋆ M ⋆ T0 ⋆ T1 ⋆ T3 ⋆ R))) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_push_c_prep {B F T0 T1 T2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ (B ⋆ (T0 ⋆ (T1 ⋆ (T2 ⋆ R))))) m) :
    (F ⋆ (B ⋆ T0 ⋆ T1 ⋆ T2 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_push_c_out {C S B T0 T1 T2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (S ⋆ (B ⋆ T0 ⋆ T1 ⋆ T2 ⋆ R))) m) :
    (C ⋆ T1 ⋆ (T2 ⋆ T0 ⋆ B ⋆ S ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_push_c_back {C T1 T2 T0 B S R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ T1 ⋆ (T2 ⋆ T0 ⋆ B ⋆ S ⋆ R)) m) :
    (C ⋆ (S ⋆ (T1 ⋆ T2 ⋆ T0 ⋆ B ⋆ R))) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_push_rc_prep {T2 F T1 T0 B R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ (T1 ⋆ (T2 ⋆ (T0 ⋆ (B ⋆ R))))) m) :
    (B ⋆ (T1 ⋆ T2 ⋆ T0 ⋆ F ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_push_rc_out {RC S T1 T2 T0 F R : Mem 64 → Prop} {m : Mem 64}
    (h : (RC ⋆ (S ⋆ (T1 ⋆ T2 ⋆ T0 ⋆ F ⋆ R))) m) :
    (T1 ⋆ T2 ⋆ RC ⋆ T0 ⋆ (S ⋆ F ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_push_rc_in {T1 T2 RC T0 S F R : Mem 64 → Prop} {m : Mem 64}
    (h : (T1 ⋆ T2 ⋆ RC ⋆ T0 ⋆ (S ⋆ F ⋆ R)) m) :
    (RC ⋆ (S ⋆ (F ⋆ T0 ⋆ T1 ⋆ T2 ⋆ R))) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_push_done {B F T0 T1 T2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (F ⋆ T0 ⋆ T1 ⋆ T2 ⋆ R)) m) :
    (F ⋆ B ⋆ T0 ⋆ T1 ⋆ T2 ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_neg_prep {L SF B R : Mem 64 → Prop} {m : Mem 64}
    (h : (L ⋆ (SF ⋆ (B ⋆ R))) m) : (B ⋆ (L ⋆ SF ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_neg_sl {RV SB L SF R : Mem 64 → Prop} {m : Mem 64}
    (h : (RV ⋆ (SB ⋆ (L ⋆ SF ⋆ R))) m) : (L ⋆ RV ⋆ (SF ⋆ SB ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_neg_back1 {L RV SF SB R : Mem 64 → Prop} {m : Mem 64}
    (h : (L ⋆ RV ⋆ (SF ⋆ SB ⋆ R)) m) : (L ⋆ (SF ⋆ (RV ⋆ SB ⋆ R))) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_neg_back2 {F RV SB R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ (RV ⋆ SB ⋆ R)) m) : (RV ⋆ (SB ⋆ (F ⋆ R))) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_neg_done {B F R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (F ⋆ R)) m) : (F ⋆ B ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_after_in {C M F B T0 T1 T2 T3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ B ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ R) m) :
    (F ⋆ B ⋆ T0 ⋆ T1 ⋆ T2 ⋆ (C ⋆ M ⋆ T3 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_wp_tmp_split {T0 T1 T2 T3 T4 T5 C M F B R : Mem 64 → Prop} {m : Mem 64}
    (h : (T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5 ⋆ (C ⋆ M ⋆ F ⋆ B ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ T0 ⋆ T1 ⋆ T3 ⋆ (T2 ⋆ (T4 ⋆ T5) ⋆ B ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_wp_tmp_re {T0 T1 T2 T3 T4 T5 C M F B R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ B ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ (T4 ⋆ T5) ⋆ R) m) :
    (T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5 ⋆ (C ⋆ M ⋆ F ⋆ B ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_wp_done_fin {T C M F B R : Mem 64 → Prop} {m : Mem 64}
    (h : (T ⋆ (C ⋆ M ⋆ F ⋆ B ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ B ⋆ T ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_wp_done_re {T0 T1 T2 T3 T4 T5 C M F B R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ B ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ (T4 ⋆ T5 ⋆ R)) m) :
    (T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5 ⋆ (C ⋆ M ⋆ F ⋆ B ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_after_fail {F B T0 T1 T2 C M T3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ B ⋆ T0 ⋆ T1 ⋆ T2 ⋆ (C ⋆ M ⋆ T3 ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ B ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_after_neg {F B T0 T1 T2 C M T3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ B ⋆ T0 ⋆ T1 ⋆ T2 ⋆ (C ⋆ M ⋆ T3 ⋆ R)) m) :
    (F ⋆ B ⋆ (C ⋆ M ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_after_done {M F B C T0 T1 T2 T3 R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ (B ⋆ (C ⋆ (M ⋆ (T0 ⋆ (T1 ⋆ (T2 ⋆ (T3 ⋆ R)))))))) m) :
    (C ⋆ M ⋆ F ⋆ B ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_wp_c_prep {F C M B T R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (M ⋆ (F ⋆ (B ⋆ (T ⋆ R))))) m) :
    (F ⋆ (C ⋆ M ⋆ B ⋆ T ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_wp_c_out {CS SF C M B T R : Mem 64 → Prop} {m : Mem 64}
    (h : (CS ⋆ (SF ⋆ (C ⋆ M ⋆ B ⋆ T ⋆ R))) m) :
    (C ⋆ M ⋆ CS ⋆ (SF ⋆ B ⋆ T ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_wp_c_in {C M CS SF B T R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ CS ⋆ (SF ⋆ B ⋆ T ⋆ R)) m) :
    (CS ⋆ (SF ⋆ (C ⋆ M ⋆ B ⋆ T ⋆ R))) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_wp_c_done {F C M B T R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ (C ⋆ M ⋆ B ⋆ T ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ B ⋆ T ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_wp_m_fail {C M F B T R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (M ⋆ (F ⋆ (B ⋆ (T ⋆ R))))) m) :
    (C ⋆ M ⋆ F ⋆ B ⋆ T ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_wp_zloop {M C F B T R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (M ⋆ (F ⋆ (B ⋆ (T ⋆ R))))) m) :
    (F ⋆ (C ⋆ M ⋆ B ⋆ T ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_wp_tmp_in {F C M B T R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ (C ⋆ M ⋆ B ⋆ T ⋆ R)) m) :
    (T ⋆ (C ⋆ M ⋆ F ⋆ B ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_wp_tloop_fail {C M F T0 T1 T3 T2 T45 B R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ T0 ⋆ T1 ⋆ T3 ⋆ (T2 ⋆ T45 ⋆ B ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ B ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T45 ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_wp_push_in {C M F T0 T1 T3 T2 T45 B R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ T0 ⋆ T1 ⋆ T3 ⋆ (T2 ⋆ T45 ⋆ B ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ B ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ (T45 ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_wp_push_fail {C M F T0 T1 T3 T2 T45 B R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ B ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ (T45 ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ B ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T45 ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_dc_split {D C FSf T R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ C ⋆ FSf ⋆ T ⋆ R) m) : (D ⋆ C ⋆ (FSf ⋆ T ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_dc_back {D C FSf T R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ C ⋆ (FSf ⋆ T ⋆ R)) m) : ((D ⋆ C ⋆ FSf) ⋆ (T ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_dc_tmp_in {D C FSf T R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ C ⋆ (FSf ⋆ T ⋆ R)) m) : (T ⋆ (D ⋆ C ⋆ FSf ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_dc_div {T0 T1 T2 T3 T4 T5 D1 D2 C1 C2 FSf R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5 ⋆ ((D1 ⋆ D2) ⋆ (C1 ⋆ C2) ⋆ FSf ⋆ R)) m) :
    (C2 ⋆ D2 ⋆ T0 ⋆ T1 ⋆ (C1 ⋆ D1 ⋆ (T2 ⋆ T3 ⋆ T4 ⋆ T5) ⋆ FSf ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_dc_trim {D1 T1 C2 D2 T0 T25 C1 FSf R : Mem 64 → Prop} {m : Mem 64}
    (h : (C2 ⋆ D2 ⋆ T0 ⋆ T1 ⋆ (C1 ⋆ D1 ⋆ T25 ⋆ FSf ⋆ R)) m) :
    (T1 ⋆ (D1 ⋆ C2 ⋆ D2 ⋆ T0 ⋆ C1 ⋆ T25 ⋆ FSf ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_dc_rejoin_in {C2 D2 T0 T1 C1 D1 T2 T3 T4 T5 FSf R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (C2 ⋆ D2 ⋆ T0 ⋆ T1 ⋆ (C1 ⋆ D1 ⋆ (T2 ⋆ T3 ⋆ T4 ⋆ T5) ⋆ FSf ⋆ R)) m) :
    (T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5 ⋆ ((D1 ⋆ D2) ⋆ (C1 ⋆ C2) ⋆ FSf ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_dc_rejoin_out {D C FSf T R : Mem 64 → Prop} {m : Mem 64}
    (h : (T ⋆ (D ⋆ C ⋆ FSf ⋆ R)) m) : ((D ⋆ C ⋆ FSf) ⋆ (T ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_pop_in1 {M F B R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ F ⋆ B ⋆ R) m) : (F ⋆ (M ⋆ B ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_pop_in2 {D SF M B R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ (SF ⋆ (M ⋆ B ⋆ R))) m) : (B ⋆ (D ⋆ SF ⋆ M ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_pop_out {S SB D SF M R : Mem 64 → Prop} {m : Mem 64}
    (h : (S ⋆ (SB ⋆ (D ⋆ SF ⋆ M ⋆ R))) m) : (D ⋆ S ⋆ (SF ⋆ SB ⋆ M ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_pop_re1 {D S SF SB M R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ S ⋆ (SF ⋆ SB ⋆ M ⋆ R)) m) : (D ⋆ (SF ⋆ (S ⋆ SB ⋆ M ⋆ R))) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_pop_re2 {F S SB M R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ (S ⋆ SB ⋆ M ⋆ R)) m) : (S ⋆ (SB ⋆ (M ⋆ F ⋆ R))) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_pop_back {B M F R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (M ⋆ F ⋆ R)) m) : (M ⋆ F ⋆ B ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_pop_done {M F B R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ (F ⋆ (B ⋆ R))) m) : (M ⋆ F ⋆ B ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_unsat_fail1 {C M F B T R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (M ⋆ (F ⋆ (B ⋆ (T ⋆ R))))) m) :
    (C ⋆ M ⋆ F ⋆ B ⋆ T ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_unsat_zloop {M C F B T R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (M ⋆ (F ⋆ (B ⋆ (T ⋆ R))))) m) :
    (F ⋆ (C ⋆ M ⋆ B ⋆ T ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_unsat_contra {C M F B T R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (M ⋆ (F ⋆ (B ⋆ (T ⋆ R))))) m) :
    (F ⋆ T ⋆ (C ⋆ M ⋆ B ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_unsat_done {F T C M B R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ T ⋆ (C ⋆ M ⋆ B ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ B ⋆ T ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_unsat_pop_in {C M F B T R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ B ⋆ T ⋆ R) m) :
    (M ⋆ F ⋆ B ⋆ (C ⋆ T ⋆ R)) m :=
  sep_cast h (by ac_rfl)

private theorem br_sep_unsat_pop_done {M F B C T R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ F ⋆ B ⋆ (C ⋆ T ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ B ⋆ T ⋆ R) m :=
  sep_cast h (by ac_rfl)

private theorem sbnSlotWf_hdr_copy (h0 : BitVec 64) (src dst : List (BitVec 64)) (maxLimbs : Nat)
    (hwf : sbnSlotWf src 0 maxLimbs) (hdst : 2 + maxLimbs ≤ dst.length)
    (h01 : h0.toNat = 0 ∨ h0.toNat = 1) (h0z : (src.getD 1 0#64).toNat = 0 → h0.toNat = 0) :
    let s1 := src.getD 1 0#64
    let out := h0 :: s1 :: ((src.drop 2).take s1.toNat ++ (dst.drop 2).drop s1.toNat)
    out.length = dst.length ∧ sbnSlotWf out 0 maxLimbs ∧
      decodeSbnAt out 0 = if h0.toNat = 0 then Int.ofNat (limbsVal ((src.drop 2).take s1.toNat))
        else -Int.ofNat (limbsVal ((src.drop 2).take s1.toNat)) := by
  rcases hwf with ⟨hsrcLen, _, hlenLe, _, hnz⟩
  simp only [Nat.zero_add] at hsrcLen hlenLe hnz; dsimp only; let s1 := src.getD 1 0#64
  have hs1Le : s1.toNat ≤ maxLimbs := hlenLe
  have hltS : s1.toNat ≤ (src.drop 2).length := by simp only [List.length_drop]; omega
  have hltD : s1.toNat ≤ (dst.drop 2).length := by simp only [List.length_drop]; omega
  let body' := (src.drop 2).take s1.toNat ++ (dst.drop 2).drop s1.toNat
  have hbodyLen : ((src.drop 2).take (src.getD 1 0#64).toNat ++
      (dst.drop 2).drop (src.getD 1 0#64).toNat).length = dst.length - 2 := by
    have hltS' : (src.getD 1 0#64).toNat ≤ (src.drop 2).length := hltS
    have hltD' : (src.getD 1 0#64).toNat ≤ (dst.drop 2).length := hltD
    simp only [List.length_append, List.length_take_of_le hltS', List.length_drop]; omega
  have htake : body'.take s1.toNat = (src.drop 2).take s1.toNat := by
    rw [List.take_append_of_le_length (by rw [List.length_take_of_le hltS]; exact Nat.le_refl _),
      List.take_take, Nat.min_self]
  refine ⟨by simp only [List.length_cons, hbodyLen]; omega,
    ⟨by simp only [Nat.zero_add, List.length_cons, hbodyLen]; omega, h01, hlenLe, h0z, fun hpos =>
      ?_⟩,
    by rw [decodeSbnAt_cons2, htake]⟩
  simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some] at hpos ⊢
  have hs1Pos : 0 < s1.toNat := hpos
  have hidx : 2 + s1.toNat - 1 = (s1.toNat - 1) + 2 := by omega
  change ((h0 :: s1 :: body')[2 + s1.toNat - 1]?.getD 0#64) ≠ 0#64
  rw [hidx]; simp only [List.getElem?_cons_succ]
  have hbodyLen' : body'.length = dst.length - 2 := hbodyLen
  rw [List.getElem?_eq_getElem (show s1.toNat - 1 < body'.length by omega),
    Option.getD_some,
    List.getElem_append_left (by rw [List.length_take_of_le hltS]; omega),
    List.getElem_take, List.getElem_drop]
  have hnz' := hnz hpos
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hnz'
  have heq : src[2 + (s1.toNat - 1)]'(by omega) =
      src[2 + (src.getD 1 0#64).toNat - 1]'(by omega) := by
    have hpos' : 0 < (src.getD 1 0#64).toNat := hs1Pos
    congr 1; change 2 + ((src.getD 1 0#64).toNat - 1) = _; omega
  rw [heq]; exact hnz'

private theorem sbnSlotWf_pos_copy (src dst : List (BitVec 64)) (maxLimbs : Nat)
    (hwf : sbnSlotWf src 0 maxLimbs) (hdst : 2 + maxLimbs ≤ dst.length) :
    let s1 := src.getD 1 0#64
    let out := src.getD 0 0#64 :: s1 :: ((src.drop 2).take s1.toNat ++ (dst.drop 2).drop s1.toNat)
    out.length = dst.length ∧ sbnSlotWf out 0 maxLimbs :=
  let h := sbnSlotWf_hdr_copy (src.getD 0 0#64) src dst maxLimbs hwf hdst hwf.2.1 hwf.2.2.2.1
  ⟨h.1, h.2.1⟩

private theorem sbnSlotWf_neg_copy (src dst : List (BitVec 64)) (maxLimbs : Nat)
    (hwf : sbnSlotWf src 0 maxLimbs) (hdst : 2 + maxLimbs ≤ dst.length) :
    let s1 := src.getD 1 0#64
    let neg' := if s1 = 0#64 then 0#64 else src.getD 0 0#64 ^^^ 1#64
    let out := neg' :: s1 :: ((src.drop 2).take s1.toNat ++ (dst.drop 2).drop s1.toNat)
    out.length = dst.length ∧ sbnSlotWf out 0 maxLimbs ∧
      decodeSbnAt out 0 = -decodeSbnAt src 0 := by
  let s0 := src.getD 0 0#64; let s1 := src.getD 1 0#64
  let neg' := if s1 = 0#64 then 0#64 else s0 ^^^ 1#64
  have hs0Bv : s0 = 0#64 ∨ s0 = 1#64 :=
    hwf.2.1.imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq
  have h01 : neg'.toNat = 0 ∨ neg'.toNat = 1 := by
    dsimp only [neg']; split
    · left; rfl
    · rcases hs0Bv with h0 | h1
      · right; rw [h0]; rfl
      · left; rw [h1]; rfl
  have ⟨hL, hW, hD⟩ := sbnSlotWf_hdr_copy neg' src dst maxLimbs hwf hdst h01
    (fun hz => by have h1 : s1 = 0#64 := BitVec.eq_of_toNat_eq hz; simp [neg', h1])
  refine ⟨hL, hW, ?_⟩
  rw [hD]; unfold decodeSbnAt; dsimp only [neg', s0, s1]; simp only [Nat.zero_add]
  by_cases hs1 : src.getD 1 0#64 = 0#64
  · simp only [hs1, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero, limbsVal]
    split <;> rfl
  · simp only [hs1, ↓reduceIte]
    rcases hs0Bv with h0 | h1
    · change src.getD 0 0#64 = 0#64 at h0; rw [h0]; rfl
    · change src.getD 0 0#64 = 1#64 at h1; rw [h1]; simp [Int.neg_neg]

private theorem bnFact_splice_pre (fs ys : List (BitVec 64))
    (nVars maxLimbs ss fstr nFacts off len i : Nat)
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hb : off + len ≤ fs.length) (hy : ys.length = len)
    (hi : i < nFacts) (hoff : nFacts * fstr ≤ off)
    (hwf : bnFactSlotsWf fs nVars maxLimbs ss fstr i) :
    let fs' := fs.take off ++ ys ++ fs.drop (off + len)
    bnFactSlotsWf fs' nVars maxLimbs ss fstr i ∧
      decodeBnFact fs' nVars ss fstr i = decodeBnFact fs nVars ss fstr i := by
  have hlen : (fs.take off ++ ys ++ fs.drop (off + len)).length = fs.length :=
    list_splice_length fs ys off len hb hy
  have hle0 : (i + 1) * fstr ≤ nFacts * fstr := Nat.mul_le_mul_right fstr (by omega)
  have hle : i * fstr + fstr ≤ nFacts * fstr := by rwa [Nat.succ_mul] at hle0
  have hbnd : (i + 1) * fstr ≤ (fs.take off ++ ys ++ fs.drop (off + len)).length := by
    rw [hlen]; omega
  have heq : ∀ k < fstr, (fs.take off ++ ys ++ fs.drop (off + len)).getD (i * fstr + k) 0#64 =
      fs.getD (i * fstr + k) 0#64 := fun k hk =>
    list_splice_getD_lt fs ys off len (i * fstr + k) hb (by omega)
  exact ⟨bnFactSlotsWf_of_eq_region fs _ nVars maxLimbs ss fstr i hss hfstr hbnd heq hwf,
    decodeBnFact_of_eq_region fs _ nVars maxLimbs ss fstr i hss hfstr hbnd heq hwf⟩

private theorem bnFrame_splice_pre (bs ys : List (BitVec 64))
    (nVars maxLimbs ss fstr sp off len j : Nat)
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hb : off + len ≤ bs.length) (hy : ys.length = len)
    (hj : j < sp) (hoff : sp * (fstr + 1) ≤ off)
    (hwf : bnFrameSlotsWf bs nVars maxLimbs ss fstr j) :
    let bs' := bs.take off ++ ys ++ bs.drop (off + len)
    bnFrameSlotsWf bs' nVars maxLimbs ss fstr j ∧
      decodeBnFrame bs' nVars ss fstr j = decodeBnFrame bs nVars ss fstr j := by
  have hlen : (bs.take off ++ ys ++ bs.drop (off + len)).length = bs.length :=
    list_splice_length bs ys off len hb hy
  have hle0 : (j + 1) * (fstr + 1) ≤ sp * (fstr + 1) := Nat.mul_le_mul_right _ (by omega)
  have hle : j * (fstr + 1) + (fstr + 1) ≤ sp * (fstr + 1) := by rwa [Nat.succ_mul] at hle0
  have hbnd : (j + 1) * (fstr + 1) ≤ (bs.take off ++ ys ++ bs.drop (off + len)).length := by
    rw [hlen]; omega
  have heq : ∀ k < fstr + 1,
      (bs.take off ++ ys ++ bs.drop (off + len)).getD (j * (fstr + 1) + k) 0#64 =
        bs.getD (j * (fstr + 1) + k) 0#64 := fun k hk =>
    list_splice_getD_lt bs ys off len (j * (fstr + 1) + k) hb (by omega)
  exact ⟨bnFrameSlotsWf_of_eq_region bs _ nVars maxLimbs ss fstr j hss hfstr hbnd heq hwf,
    decodeBnFrame_of_eq_region bs _ nVars maxLimbs ss fstr j hss hfstr hbnd heq hwf⟩

private theorem bnFact_splice_keep (fs0 fs ys : List (BitVec 64))
    (nVars maxLimbs ss fstr nFacts off len : Nat)
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hb : off + len ≤ fs.length) (hy : ys.length = len) (hoff : nFacts * fstr ≤ off)
    (hpreWf : ∀ i, i < nFacts → bnFactSlotsWf fs nVars maxLimbs ss fstr i)
    (hpreDec : ∀ i, i < nFacts →
      decodeBnFact fs nVars ss fstr i = decodeBnFact fs0 nVars ss fstr i) :
    let fs' := fs.take off ++ ys ++ fs.drop (off + len)
    (∀ i, i < nFacts → bnFactSlotsWf fs' nVars maxLimbs ss fstr i) ∧
      (∀ i, i < nFacts → decodeBnFact fs' nVars ss fstr i = decodeBnFact fs0 nVars ss fstr i) :=
  ⟨fun i hi => (bnFact_splice_pre fs ys nVars maxLimbs ss fstr nFacts off len i hss hfstr hb hy hi
      hoff (hpreWf i hi)).1,
   fun i hi => (bnFact_splice_pre fs ys nVars maxLimbs ss fstr nFacts off len i hss hfstr hb hy hi
      hoff (hpreWf i hi)).2.trans (hpreDec i hi)⟩

private theorem bnFrame_splice_keep (bs0 bs ys : List (BitVec 64))
    (nVars maxLimbs ss fstr sp off len : Nat)
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hb : off + len ≤ bs.length) (hy : ys.length = len) (hoff : sp * (fstr + 1) ≤ off)
    (hpreWf : ∀ j, j < sp → bnFrameSlotsWf bs nVars maxLimbs ss fstr j)
    (hpreDec : ∀ j, j < sp →
      decodeBnFrame bs nVars ss fstr j = decodeBnFrame bs0 nVars ss fstr j) :
    let bs' := bs.take off ++ ys ++ bs.drop (off + len)
    (∀ j, j < sp → bnFrameSlotsWf bs' nVars maxLimbs ss fstr j) ∧
      (∀ j, j < sp → decodeBnFrame bs' nVars ss fstr j = decodeBnFrame bs0 nVars ss fstr j) :=
  ⟨fun j hj => (bnFrame_splice_pre bs ys nVars maxLimbs ss fstr sp off len j hss hfstr hb hy hj
      hoff (hpreWf j hj)).1,
   fun j hj => (bnFrame_splice_pre bs ys nVars maxLimbs ss fstr sp off len j hss hfstr hb hy hj
      hoff (hpreWf j hj)).2.trans (hpreDec j hj)⟩

private theorem sbnSlot_of_shifted_eq (ws1 ws2 : List (BitVec 64)) (o1 o2 maxLimbs : Nat)
    (h1 : o1 + 2 + maxLimbs ≤ ws1.length)
    (heq : ∀ k, k < maxLimbs + 2 → ws1.getD (o1 + k) 0#64 = ws2.getD (o2 + k) 0#64)
    (hwf : sbnSlotWf ws2 o2 maxLimbs) :
    sbnSlotWf ws1 o1 maxLimbs ∧ decodeSbnAt ws1 o1 = decodeSbnAt ws2 o2 := by
  rcases hwf with ⟨h2, hneg, hle, hz, hnz⟩
  have g0 : ws1.getD o1 0#64 = ws2.getD o2 0#64 := by simpa using heq 0 (by omega)
  have g1 : ws1.getD (o1 + 1) 0#64 = ws2.getD (o2 + 1) 0#64 := heq 1 (by omega)
  refine ⟨⟨h1, by rw [g0]; exact hneg, by rw [g1]; exact hle,
    fun h0 => by rw [g0]; exact hz (by rwa [g1] at h0), fun hp => ?_⟩, ?_⟩
  · rw [g1] at hp ⊢; let n := (ws2.getD (o2 + 1) 0#64).toNat
    have := heq (2 + n - 1) (by omega)
    rw [show o1 + 2 + n - 1 = o1 + (2 + n - 1) by omega, this,
      show o2 + (2 + n - 1) = o2 + 2 + n - 1 by omega]; exact hnz hp
  · unfold decodeSbnAt; dsimp only; rw [g0, g1]; let n := (ws2.getD (o2 + 1) 0#64).toNat
    have hle' : n ≤ maxLimbs := hle
    have htk : (ws1.drop (o1 + 2)).take n = (ws2.drop (o2 + 2)).take n := by
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop]; omega
      · intro k hk1 _; have hk : k < n := by simp at hk1; omega
        have := heq (2 + k) (by omega)
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show o1 + (2 + k) < ws1.length by omega),
          List.getElem?_eq_getElem (show o2 + (2 + k) < ws2.length by omega),
          Option.getD_some] at this
        simpa [List.getElem_take, List.getElem_drop, Nat.add_assoc] using this
    rw [htk]

private theorem bnFact_of_frame_copy (fs' bs : List (BitVec 64))
    (nVars maxLimbs ss fstr dstIdx srcIdx : Nat) (hss : ss = maxLimbs + 2)
    (hfstr : fstr = 1 + (nVars + 2) * ss) (hdstBnd : dstIdx * fstr + fstr ≤ fs'.length)
    (hfrWf : bnFrameSlotsWf bs nVars maxLimbs ss fstr srcIdx) (hget : ∀ k, k < fstr →
      fs'.getD (dstIdx * fstr + k) 0#64 = bs.getD (srcIdx * (fstr + 1) + 1 + k) 0#64) :
    bnFactSlotsWf fs' nVars maxLimbs ss fstr dstIdx ∧
      decodeBnFact fs' nVars ss fstr dstIdx = (decodeBnFrame bs nVars ss fstr srcIdx).rhs := by
  have hall : ∀ s, s < nVars + 2 → sbnSlotWf fs' (dstIdx * fstr + 1 + s * ss) maxLimbs ∧
      decodeSbnAt fs' (dstIdx * fstr + 1 + s * ss) =
        decodeSbnAt bs (srcIdx * (fstr + 1) + 2 + s * ss) := fun s hs => by
    have hmul : (s + 1) * ss ≤ (nVars + 2) * ss := Nat.mul_le_mul_right ss (by omega)
    rw [Nat.succ_mul] at hmul
    refine sbnSlot_of_shifted_eq fs' bs _ _ maxLimbs (by omega) (fun k hk => ?_) (hfrWf s hs)
    simpa [show dstIdx * fstr + (1 + s * ss + k) = dstIdx * fstr + 1 + s * ss + k by omega,
      show srcIdx * (fstr + 1) + 1 + (1 + s * ss + k) = srcIdx * (fstr + 1) + 2 + s * ss + k by
        omega] using hget (1 + s * ss + k) (by omega)
  refine ⟨fun s hs => (hall s hs).1, ?_⟩
  unfold decodeBnFact decodeBnFrame; dsimp only
  have hk0 := hget 0 (by omega); simp only [Nat.add_zero] at hk0
  have hd := (hall 0 (by omega)).2; have hc := (hall 1 (by omega)).2
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hd hc
  rw [hk0, hd, hc]; congr 1; apply List.map_congr_left; intro u hu
  exact (hall (2 + u) (by have := List.mem_range.mp hu; omega)).2

private theorem limbsVal_pos_of_sbnSlotWf (ws : List (BitVec 64)) (off maxLimbs : Nat)
    (hwf : sbnSlotWf ws off maxLimbs) (hne : ws.getD (off + 1) 0#64 ≠ 0#64) :
    0 < limbsVal ((ws.drop (off + 2)).take (ws.getD (off + 1) 0#64).toNat) := by
  rcases hwf with ⟨hlen, _, hle, _, hnz⟩; let n := (ws.getD (off + 1) 0#64).toNat
  have hnPos := bv64_toNat_pos_of_ne hne; let xs := (ws.drop (off + 2)).take n
  have hxsLen : xs.length = n := take_drop_len (by omega)
  have hneNil : xs ≠ [] := by intro h; rw [h] at hxsLen; simp at hxsLen; omega
  have hlast : xs.getLast hneNil ≠ 0#64 := by
    rw [List.getLast_eq_getElem hneNil]
    simp only [xs, hxsLen, List.getElem_take, List.getElem_drop]
    have hnz' := hnz hnPos
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hnz'
    have heq : ws[off + 2 + (n - 1)]'(by omega) =
        ws[off + 2 + (ws.getD (off + 1) 0#64).toNat - 1]'(by omega) := by
      congr 1; dsimp only [n]; omega
    rw [heq]; exact hnz'
  have h2 := limbsVal_ge_pow_of_nonzero_last hneNil hlast
  have h3 : 0 < 2 ^ (64 * (xs.length - 1)) := Nat.pow_pos (by decide)
  exact Nat.lt_of_lt_of_le h3 h2

private theorem decodeSbnAt_pos_of_wf (ws : List (BitVec 64)) (off maxLimbs : Nat)
    (hwf : sbnSlotWf ws off maxLimbs)
    (hneg0 : ws.getD off 0#64 = 0#64) (hne : ws.getD (off + 1) 0#64 ≠ 0#64) :
    0 < decodeSbnAt ws off := by
  rw [decodeSbnAt_eq_signedInt]
  simp only [hneg0, BitVec.toNat_ofNat, Nat.zero_mod, ne_eq, not_true_eq_false, decide_false]
  exact signedInt_pos (limbsVal_pos_of_sbnSlotWf ws off maxLimbs hwf hne)

private theorem decodeSbnAt_ne_zero_of_wf (ws : List (BitVec 64)) (off maxLimbs : Nat)
    (hwf : sbnSlotWf ws off maxLimbs) (hne : ws.getD (off + 1) 0#64 ≠ 0#64) :
    decodeSbnAt ws off ≠ 0 := by
  rw [decodeSbnAt_eq_signedInt]
  exact signedInt_ne_zero _ (limbsVal_pos_of_sbnSlotWf ws off maxLimbs hwf hne)

private theorem decodeSbnAt_not_dvd_of_mod_ne (ws : List (BitVec 64)) (offD offC : Nat)
    (hnegD : ws.getD offD 0#64 = 0#64)
    (hmod : limbsVal ((ws.drop (offC + 2)).take (ws.getD (offC + 1) 0#64).toNat) %
      limbsVal ((ws.drop (offD + 2)).take (ws.getD (offD + 1) 0#64).toNat) ≠ 0) :
    ¬ (decodeSbnAt ws offD ∣ decodeSbnAt ws offC) := by
  rw [decodeSbnAt_eq_signedInt ws offD, decodeSbnAt_eq_signedInt ws offC]
  simp only [hnegD, BitVec.toNat_ofNat, Nat.zero_mod, ne_eq, not_true_eq_false, decide_false,
    signedInt, Bool.false_eq_true, ↓reduceIte]
  exact signedInt_not_dvd_of_mod_ne _ hmod

private theorem sbnSlot_msb_nonzero_drop2 (sl : List (BitVec 64)) (maxLimbs : Nat)
    (hwf : sbnSlotWf sl 0 maxLimbs) (hne : sl.getD 1 0#64 ≠ 0#64) :
    (sl.drop 2)[(sl.getD 1 0#64).toNat - 1]! ≠ 0#64 :=
  (sbnSlot_msb_nz sl maxLimbs hwf (bv64_toNat_pos_of_ne hne)).1

private theorem ptr_off_add3 (p a b c : BitVec 64) (na nb nc : Nat)
    (ha : a.toNat = na) (hb : b.toNat = nb) (hc : c.toNat = nc)
    (hsum : 8 * (na + nb + nc) < 2 ^ 64) :
    p + a * (8 : BitVec 64) + b * (8 : BitVec 64) + c * (8 : BitVec 64) =
      p + BitVec.ofNat 64 (8 * (na + nb + nc)) := by
  rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  have h8 : ((8 : BitVec 64)).toNat = 8 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, ha, hb, hc, h8]
  repeat rw [Nat.mod_eq_of_lt (by omega)]
  omega
private theorem ptr_off_add2 (p a b : BitVec 64) (na nb : Nat)
    (ha : a.toNat = na) (hb : b.toNat = nb) (hsum : 8 * (na + nb) < 2 ^ 64) :
    p + a * (8 : BitVec 64) + b * (8 : BitVec 64) = p + BitVec.ofNat 64 (8 * (na + nb)) := by
  simpa using ptr_off_add3 p a b 0#64 na nb 0 ha hb rfl (by omega)
private theorem ptr_off_add1 (p a : BitVec 64) (na : Nat) (ha : a.toNat = na)
    (hsum : 8 * na < 2 ^ 64) :
    p + a * (8 : BitVec 64) = p + BitVec.ofNat 64 (8 * na) := by
  simpa using ptr_off_add2 p a 0#64 na 0 ha rfl (by omega)

private abbrev sbnNegCopyGroupExpr (srcPtr dstPtr d0 : BitVec 64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun png =>
    Expr.store (t := i64) (Arg.var png.fst) (Arg.var d0)
    (idxPtr (Arg.var dstPtr) (Arg.imm 1) fun d1 => ldIdx (Arg.var srcPtr) (Arg.imm 1) fun ld1b =>
    Expr.store (t := i64) (Arg.var ld1b) (Arg.var d1.fst)
    (idxPtr (Arg.var dstPtr) (Arg.imm 2) fun d2 => idxPtr (Arg.var srcPtr) (Arg.imm 2) fun s2 =>
    ldIdx (Arg.var srcPtr) (Arg.imm 1) fun ld1c => Expr.call (as := [i64, i64, i64]) (bs := [])
      "bn_copy" (Arg.var d2.fst, Arg.var s2.fst, Arg.var ld1c, ()) fun _ => k))) Blocks.nil)
    fun Jt => ldIdx (Arg.var srcPtr) (Arg.imm 1) fun ld1 =>
      cmp2 CmpOp.eq (Arg.var ld1) (Arg.imm 0) fun lz =>
      Expr.jnz (Arg.var lz.fst) (Expr.jump Jt.fst (Arg.imm 0, ()))
      (ldIdx (Arg.var srcPtr) (Arg.imm 0) fun ld0 => op2 (OpCode.xor i64) (Arg.var ld0)
        (Arg.imm 1) fun xr => Expr.jump Jt.fst (Arg.var xr.fst, ()))

private abbrev sbnNegCopyExpr (srcPtr dstPtr : BitVec 64)
    (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  idxPtr (Arg.var dstPtr) (Arg.imm 0) fun d0 => sbnNegCopyGroupExpr srcPtr dstPtr d0.fst k

private theorem sbn_neg_copy_group_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {srcPtr dstPtr : BitVec 64} {srcXs dstXs : List (BitVec 64)} {maxLimbs : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont [i64]}
    (hsrcWf : sbnSlotWf srcXs 0 maxLimbs) (hdstLen : 2 + maxLimbs ≤ dstXs.length)
    (hm : (array64 srcPtr srcXs ⋆ array64 dstPtr dstXs ⋆ R) m)
    (hCont : ∀ dstNew m', dstNew.length = dstXs.length →
      (array64 srcPtr srcXs ⋆ array64 dstPtr dstNew ⋆ R) m' →
      sbnSlotWf dstNew 0 maxLimbs → decodeSbnAt dstNew 0 = -decodeSbnAt srcXs 0 →
      wp Γ Q X k m') :
    wp Γ Q X (sbnNegCopyGroupExpr srcPtr dstPtr
      (dstPtr + (0 : BitVec 64) * (8 : BitVec 64)) k) m := by
  have hsrcLen := hsrcWf.1; have hlenLe := hsrcWf.2.2.1
  simp only [Nat.zero_add] at hsrcLen hlenLe
  have hs0 : ∀ h, srcXs[0]'h = srcXs.getD 0 0#64 := fun _ => by
    simp [List.getD_eq_getElem?_getD, show 0 < srcXs.length by omega]
  have hs1 : ∀ h, srcXs[8 / 8]'h = srcXs.getD 1 0#64 := fun _ => by
    simp [List.getD_eq_getElem?_getD, show 1 < srcXs.length by omega]
  refine wp_join_tup _ _ (fun ⟨ng, ()⟩ mT => mT = m ∧
    ng = if srcXs.getD 1 0#64 = 0#64 then 0#64 else srcXs.getD 0 0#64 ^^^ 1#64) ?_ ?_
  · rintro ⟨ng, ⟨⟩⟩ mT ⟨hmT, hng⟩; subst hmT
    sym =>
      fsteps
      · tactic =>
          rename_i m1 d1 d1Eq hd1 hm1 m2 d2 d2Eq hd2 hm2
          have hd2Eq : d2 = ng :: srcXs.getD 1 0#64 :: dstXs.drop 2 := by
            rw [d2Eq, d1Eq, hs1]; exact list_set01_eq dstXs ng _ (by omega)
          have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
          have hm2Sp : (array64 (dstPtr + (2 : BitVec 64) * (8 : BitVec 64)) (dstXs.drop 2) ⋆
              array64 (srcPtr + (2 : BitVec 64) * (8 : BitVec 64)) (srcXs.drop 2) ⋆
              (array64 dstPtr [ng, srcXs.getD 1 0#64] ⋆ array64 srcPtr (srcXs.take 2) ⋆ R)) m2 := by
            rw [hd2Eq] at hm2
            have h1 := hm2
            rw [← sbnSlot_join2 dstPtr _ _ (dstXs.drop 2), sbnSlot_split2 srcPtr srcXs (by omega)]
              at h1; rw [h16]; exact br_sep_2to1_sw h1
          clear hm2 hm1 hm; apply wp_call_of_spec; apply hCopy
          dsimp only [bnCopySpec, vals, Tup.map]; simp only [arg_val_var]
          refine ⟨dstXs.drop 2, srcXs.drop 2, array64 dstPtr [ng, srcXs.getD 1 0#64] ⋆
              array64 srcPtr (srcXs.take 2) ⋆ R, by simp only [hs1, List.length_drop]; omega,
            by simp only [hs1, List.length_drop]; omega, hm2Sp, fun m3 hm3 => ?_⟩
          let body' := (srcXs.drop 2).take (srcXs.getD 1 0#64).toNat ++
            (dstXs.drop 2).drop (srcXs.getD 1 0#64).toNat
          let dstNew := ng :: srcXs.getD 1 0#64 :: body'
          have ⟨hLen, hWf, hDec⟩ := sbnSlotWf_neg_copy srcXs dstXs maxLimbs hsrcWf hdstLen
          have hEq : dstNew = (if srcXs.getD 1 0#64 = 0#64 then 0#64
              else srcXs.getD 0 0#64 ^^^ 1#64) :: srcXs.getD 1 0#64 :: body' := by
            simp [dstNew, hng]
          have hm3Re : (array64 srcPtr srcXs ⋆ array64 dstPtr dstNew ⋆ R) m3 := by
            rw [h16, hs1] at hm3
            have h1 := br_sep_2from1 hm3
            rw [← sbnSlot_split2 srcPtr srcXs (by omega), sbnSlot_join2 dstPtr _ _ body'] at h1
            exact h1
          exact hCont dstNew m3 (by rw [hEq]; exact hLen) hm3Re (by rw [hEq]; exact hWf)
            (by rw [hEq]; exact hDec)
  · intro Jt hJt
    sym =>
      fsteps
      · tactic =>
          have hz : srcXs.getD 1 0#64 = 0#64 := by rw [← hs1 (by omega)]; assumption
          exact hJt (0#64, ()) m ⟨rfl, by simp only [hz, ↓reduceIte]⟩
      · tactic =>
          have hne : srcXs.getD 1 0#64 ≠ 0#64 := by rw [← hs1 (by omega)]; assumption
          refine hJt (srcXs[0]'(by omega) ^^^ 1#64, ()) m ⟨rfl, ?_⟩
          simp only [hne, ↓reduceIte, hs0]

private theorem lia_branch_bn_zero_slot {Γ : Env} {Q : Post [i64]} {X : XPost}
    {vsP v : BitVec 64} {sl : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {Jv : Cont [i64]} (hsl : 2 ≤ sl.length) (hm : (array64 vsP sl ⋆ R) m)
    (hK : ∀ m', (array64 vsP ((sl.set 0 0#64).set 1 0#64) ⋆ R) m' → Jv (v + 1#64, ()) m') :
    wp Γ Q X (stIdx (Arg.var vsP) (Arg.imm 0) (Arg.imm 0)
      (stIdx (Arg.var vsP) (Arg.imm 1) (Arg.imm 0)
      (op2 (OpCode.add i64) (Arg.var v) (Arg.imm 1) fun pvN =>
        Expr.jump Jv (Arg.var pvN.fst, ())))) m := by
  sym =>
    fsteps
    · tactic =>
        rename_i m1 sl1 sl1Eq hsl1 hm1 m2 sl2 sl2Eq hsl2 hm2
        simp only [show (0 : Nat) / 8 = 0 from rfl, show (8 : Nat) / 8 = 1 from rfl] at sl1Eq sl2Eq
        rw [sl2Eq, sl1Eq] at hm2; exact hm2

private theorem lia_branch_bn_copy_hdr {Γ : Env} {Q : Post [i64]} {X : XPost}
    {vsP tmp3Ptr v0 : BitVec 64} {vsSl t3' : List (BitVec 64)} {R : Mem 64 → Prop} {m3 : Mem 64}
    {k : Tup Val [i64] → Tup Val [i64] → BitVec 64 → Expr Val Cont [i64]}
    (hvs : 2 ≤ vsSl.length) (ht3 : 2 ≤ t3'.length) (hv0 : v0 = t3'.getD 0 0#64)
    (hm3 : (array64 vsP vsSl ⋆ array64 tmp3Ptr t3' ⋆ R) m3)
    (hK : ∀ m5, (array64 vsP (t3'.getD 0 0#64 :: t3'.getD 1 0#64 :: vsSl.drop 2) ⋆ array64 tmp3Ptr
        t3' ⋆ R) m5 → wp Γ Q X (k (vsP + (2 : BitVec 64) * (8 : BitVec 64), ())
        (tmp3Ptr + (2 : BitVec 64) * (8 : BitVec 64), ()) (t3'.getD 1 0#64)) m5) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v0) (Arg.var (vsP + (0 : BitVec 64) *
        (8 : BitVec 64), ()).fst) (idxPtr (Arg.var vsP) (Arg.imm 1) fun vs1 =>
      ldIdx (Arg.var tmp3Ptr) (Arg.imm 1) fun ld31 => Expr.store (t := i64) (Arg.var ld31)
        (Arg.var vs1.fst) (idxPtr (Arg.var vsP) (Arg.imm 2) fun vs2 => idxPtr (Arg.var tmp3Ptr)
        (Arg.imm 2) fun t32 => ldIdx (Arg.var tmp3Ptr) (Arg.imm 1) fun ld31b =>
      k vs2 t32 ld31b))) m3 := by
  have hvs0 : (vsP + (0 : BitVec 64) * (8 : BitVec 64), ()).fst = vsP := by simp
  rw [hvs0, hv0]
  have ht31 : t3'[8 / 8]'(by omega) = t3'.getD 1 0#64 := by
    simp [List.getD_eq_getElem?_getD, show 1 < t3'.length by omega]
  sym =>
    fsteps
    · tactic =>
        rename_i m4 vs1 vs1Eq hvs1 hm4 m5 vs2 vs2Eq hvs2 hm5
        simp only [show (0 : Nat) / 8 = 0 from rfl, show (8 : Nat) / 8 = 1 from rfl,
          ht31] at vs1Eq vs2Eq ⊢
        have hvs2Eq : vs2 = t3'.getD 0 0#64 :: t3'.getD 1 0#64 :: vsSl.drop 2 := by
          rw [vs2Eq, vs1Eq]; exact list_set01_eq vsSl _ _ hvs
        rw [hvs2Eq] at hm5; exact hK m5 (sep_assoc_l3 hm5)

/-! ## 2. `lia_branch_bn` Loop & Push Helpers + WP Proof -/

private theorem lia_branch_bn_zero_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {facts : BitVec 64} {fs0 fs4 : List (BitVec 64)} {R : Mem 64 → Prop} {m4 : Mem 64}
    {nVars nFacts maxFacts maxLimbs ss fstr : Nat} {nVarsBv dstBv ssBv : BitVec 64}
    {exitExpr : Expr Val Cont [i64]} (hnvEq : nVarsBv.toNat = nVars) (hnvLe : nVars ≤ 4096)
    (hml1 : 1 ≤ maxLimbs) (hml64 : maxLimbs ≤ 64) (hssEq : ss = maxLimbs + 2)
    (hssBv : ssBv.toNat = ss) (hfstrEq : fstr = 1 + (nVars + 2) * ss) (hnfLt : nFacts < maxFacts)
    (hmfLe : maxFacts ≤ 4096) (hdstEq : dstBv.toNat = nFacts * fstr)
    (hfs0Len : fs0.length = maxFacts * fstr) (hfs4Len : fs4.length = fs0.length)
    (hfs4PreWf : ∀ i, i < nFacts → bnFactSlotsWf fs4 nVars maxLimbs ss fstr i)
    (hfs4PreDec : ∀ i, i < nFacts → decodeBnFact fs4 nVars ss fstr i = decodeBnFact fs0 nVars ss
      fstr i) (hk0 : fs4.getD (nFacts * fstr) 0#64 = 0#64)
    (hdWf : sbnSlotWf fs4 (nFacts * fstr + 1) maxLimbs)
    (hcWf : sbnSlotWf fs4 (nFacts * fstr + 1 + ss) maxLimbs) (hm4 : (array64 facts fs4 ⋆ R) m4)
    (hExit : ∀ fsV mV, fsV.length = fs0.length → (array64 facts fsV ⋆ R) mV →
      (∀ i, i < nFacts → bnFactSlotsWf fsV nVars maxLimbs ss fstr i) →
      (∀ i, i < nFacts → decodeBnFact fsV nVars ss fstr i = decodeBnFact fs0 nVars ss fstr i) →
      fsV.getD (nFacts * fstr) 0#64 = 0#64 → bnFactSlotsWf fsV nVars maxLimbs ss fstr nFacts →
      wp Γ Q X exitExpr mV) :
    wp Γ Q X (Expr.group (sig := [[i64]]) (fun Jv => Blocks.cons (fun pv =>
      cmp2 CmpOp.ult (Arg.var pv.fst) (Arg.var nVarsBv) fun pc => Expr.jnz (Arg.var pc.fst)
        (slotPtr (Arg.var facts) (Arg.var dstBv) (Arg.imm 1) (Arg.var pv.fst) (Arg.var ssBv)
          fun vs => stIdx (Arg.var vs.fst) (Arg.imm 0) (Arg.imm 0)
        (stIdx (Arg.var vs.fst) (Arg.imm 1) (Arg.imm 0) (op2 (OpCode.add i64) (Arg.var pv.fst)
          (Arg.imm 1) fun pvN => Expr.jump Jv.fst (Arg.var pvN.fst, ())))) exitExpr) Blocks.nil)
      fun Jv => Expr.jump Jv.fst (Arg.imm 0, ())) m4 := by
  have ⟨hssHi, _, hmaxBnd, _, _⟩ := bn_idx_bounds nVars maxFacts 1 maxLimbs ss fstr hnvLe hmfLe
    (by omega) hml64 hssEq hfstrEq
  have hdstBnd : nFacts * fstr + fstr ≤ fs0.length := by
    rw [hfs0Len]; exact idx_mul_add_le nFacts maxFacts fstr hnfLt
  let I_v : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨v, ()⟩ mV =>
    ∃ fsV : List (BitVec 64), fsV.length = fs0.length ∧ (array64 facts fsV ⋆ R) mV ∧
      v.toNat ≤ nVars ∧ (∀ i, i < nFacts → bnFactSlotsWf fsV nVars maxLimbs ss fstr i) ∧
      (∀ i, i < nFacts → decodeBnFact fsV nVars ss fstr i = decodeBnFact fs0 nVars ss fstr i) ∧
      fsV.getD (nFacts * fstr) 0#64 = 0#64 ∧ sbnSlotWf fsV (nFacts * fstr + 1) maxLimbs ∧
      sbnSlotWf fsV (nFacts * fstr + 1 + ss) maxLimbs ∧
      ∀ u, u < v.toNat → sbnSlotWf fsV (nFacts * fstr + 1 + (2 + u) * ss) maxLimbs
  refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_v (fun Jv hJv => hJv (0#64, ()) m4
    ⟨fs4, hfs4Len, hm4, Nat.zero_le _, hfs4PreWf, hfs4PreDec, hk0, hdWf, hcWf,
      fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  rintro Jv ⟨v, ⟨⟩⟩ mV ⟨fsV, hfsVLen, hmV, hvLe, hVWf, hVDec, hVk, hVd, hVc, hVC⟩ hVRec
  dsimp only [Blocks.get, id_eq]
  change (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 v nVarsBv = true → _) ∧
    (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 v nVarsBv = false → _)
  constructor
  · intro hvCond
    have hvLt : v.toNat < nVars := by have := ult_true_lt hvCond; omega
    let slotOff := nFacts * fstr + 1 + (2 + v.toNat) * ss
    have hmulV := slot_mul_le v.toNat nVars ss hvLt
    have hslotBnd : slotOff + ss ≤ fsV.length := by omega
    have h2vSs := mul_2add_ss_toNat v ssBv ss (by omega) hssHi hssBv
    have hvsAddr := ptr_off_add3 facts dstBv (1 : BitVec 64) (((2 : BitVec 64) + v) * ssBv)
      (nFacts * fstr) 1 ((2 + v.toNat) * ss) hdstEq rfl h2vSs (by omega)
    let sl := (fsV.drop slotOff).take ss; have hslLen : sl.length = ss := take_drop_len hslotBnd
    have hmSl : (array64 (facts + dstBv * (8 : BitVec 64) + (1 : BitVec 64) * (8 : BitVec 64) +
        ((2 : BitVec 64) + v) * ssBv * (8 : BitVec 64)) sl ⋆ (array64 facts (fsV.take slotOff) ⋆
        array64 (facts + BitVec.ofNat 64 (8 * (slotOff + ss))) (fsV.drop (slotOff + ss)) ⋆ R))
        mV := by rw [hvsAddr]; exact sep_slice_out hslotBnd hmV
    clear hmV
    sym =>
      fsteps_nogrp
      · tactic =>
          refine lia_branch_bn_zero_slot (by omega) hmSl fun m2 hm2 => ?_
          let sl2 := (sl.set 0 0#64).set 1 0#64
          have hsl2 : sl2.length = ss := by simp [sl2, hslLen]
          let fs' := fsV.take slotOff ++ sl2 ++ fsV.drop (slotOff + ss)
          have hfs'Len : fs'.length = fs0.length := by
            rw [list_splice_length fsV sl2 slotOff ss hslotBnd hsl2]; exact hfsVLen
          have hm2Re : (array64 facts fs' ⋆ R) m2 := by
            rw [hvsAddr] at hm2; exact sep_slice_in hslotBnd hsl2 hm2
          have hwfSl2 : sbnSlotWf sl2 0 maxLimbs := (sbnSlotWf_zero_write sl maxLimbs (by omega)).1
          have h2ssV : 2 * ss ≤ (2 + v.toNat) * ss := Nat.mul_le_mul_right ss (by omega)
          have hKeep := bnFact_splice_keep fs0 fsV sl2 nVars maxLimbs ss fstr nFacts slotOff ss
            hssEq hfstrEq hslotBnd (by omega) (by omega) hVWf hVDec
          have hv1 : (v + 1#64).toNat = v.toNat + 1 := bv64_add1_toNat v (by omega)
          refine hVRec (v + 1#64, ()) m2 (Nat.sub_lt_sub_left hvLt (hv1 ▸ Nat.lt_succ_self _))
            ⟨fs', hfs'Len, hm2Re, hv1 ▸ hvLt,
            hKeep.1, hKeep.2,
            by rw [list_splice_getD_lt fsV sl2 slotOff ss (nFacts * fstr) hslotBnd (by omega)]
               exact hVk,
            sbnSlotWf_splice_disjoint fsV sl2 slotOff ss (nFacts * fstr + 1) maxLimbs
              hslotBnd (by omega) (Or.inl (by omega)) hVd,
            sbnSlotWf_splice_disjoint fsV sl2 slotOff ss (nFacts * fstr + 1 + ss) maxLimbs
              hslotBnd (by omega) (Or.inl (by omega)) hVc, fun u hu => ?_⟩
          have hu' : u < v.toNat + 1 := hv1 ▸ hu
          by_cases heq : u = v.toNat
          · subst heq
            exact sbnSlotWf_splice_self fsV sl2 slotOff maxLimbs ss hssEq hslotBnd (by omega) hwfSl2
          · exact sbnSlotWf_splice_disjoint fsV sl2 slotOff ss _ maxLimbs hslotBnd (by omega)
              (slot_disj (nFacts * fstr + 1) (2 + u) (2 + v.toNat) maxLimbs ss hssEq (by omega))
              (hVC u (by omega))
  · intro hvNotCond
    have hvEq : v.toNat = nVars := by have := ult_false_ge hvNotCond; omega
    refine hExit fsV mV hfsVLen hmV hVWf hVDec hVk (fun k hk => ?_)
    match k with
    | 0 => simpa using hVd
    | 1 => simpa [Nat.one_mul] using hVc
    | u + 2 => rw [show u + 2 = 2 + u by omega]; exact hVC u (by omega)

private theorem lia_branch_bn_term_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (hRead : Γ.Has "sbn_read" sbnReadSpec)
    (hAddS : Γ.Has "sbn_add_signed" sbnAddSignedSpec)
    {cert cwords mPtr facts tmp0Ptr tmp1Ptr tmp3Ptr : BitVec 64}
    {cs ms0 ms2 fs0 fsV t0 t1 t3 : List (BitVec 64)} {R : Mem 64 → Prop} {mV : Mem 64}
    {nVars nFacts maxFacts maxLimbs ss fstr tstr : Nat}
    {nVarsBv maxLimbsBv dstBv ssBv kVal : BitVec 64} {exitExpr : Expr Val Cont [i64]}
    (hcw : cwords.toNat = cs.length) (hcsLt : cs.length < 2 ^ 58) (hms2Len : ms2.length = 16)
    (hms2Same : ∀ k, k < 16 → k ≠ 10 → ms2.getD k 0#64 = ms0.getD k 0#64)
    (hoff0Le : (ms0.getD 10 0#64).toNat ≤ (ms2.getD 10 0#64).toNat)
    (hoff2Le : (ms2.getD 10 0#64).toNat ≤ cs.length)
    (hnvEq : nVarsBv.toNat = nVars) (hnvLe : nVars ≤ 4096) (hml1 : 1 ≤ maxLimbs)
    (hml64 : maxLimbs ≤ 64) (hmlBv : maxLimbsBv.toNat = maxLimbs) (hssEq : ss = maxLimbs + 2)
    (hssBv : ssBv.toNat = ss) (hfstrEq : fstr = 1 + (nVars + 2) * ss) (hnfLt : nFacts < maxFacts)
    (hmfLe : maxFacts ≤ 4096) (hdstEq : dstBv.toNat = nFacts * fstr)
    (hfs0Len : fs0.length = maxFacts * fstr) (hfsVLen : fsV.length = fs0.length)
    (htstrLo : ss ≤ tstr) (htstrHi : tstr ≤ 132) (ht0Len : t0.length = tstr)
    (ht1Len : t1.length = tstr) (ht3Len : t3.length = tstr)
    (hVPreWf : ∀ i, i < nFacts → bnFactSlotsWf fsV nVars maxLimbs ss fstr i) (hVPreDec : ∀ i,
      i < nFacts → decodeBnFact fsV nVars ss fstr i = decodeBnFact fs0 nVars ss fstr i)
    (hVk : fsV.getD (nFacts * fstr) 0#64 = 0#64)
    (hVNewWf : bnFactSlotsWf fsV nVars maxLimbs ss fstr nFacts) (hmV : (array64 cert cs ⋆
      array64 mPtr ms2 ⋆ array64 facts fsV ⋆ array64 tmp0Ptr t0 ⋆ array64 tmp1Ptr t1 ⋆
      array64 tmp3Ptr t3 ⋆ R) mV)
    (hFail : ∀ ms' fs' t0' t1' t3' m', ms'.length = 16 → fs'.length = fs0.length →
      t0'.length = tstr → t1'.length = tstr → t3'.length = tstr →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 tmp0Ptr t0' ⋆
        array64 tmp1Ptr t1' ⋆ array64 tmp3Ptr t3' ⋆ R) m' → Q (0#64, ()) m')
    (hExit : ∀ msJ fsJ t0J t1J t3J mJ, msJ.length = 16 → fsJ.length = fs0.length →
      t0J.length = tstr → t1J.length = tstr → t3J.length = tstr →
      (array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 facts fsJ ⋆ array64 tmp0Ptr t0J ⋆
        array64 tmp1Ptr t1J ⋆ array64 tmp3Ptr t3J ⋆ R) mJ →
      (∀ k, k < 16 → k ≠ 10 → msJ.getD k 0#64 = ms0.getD k 0#64) →
      (ms0.getD 10 0#64).toNat ≤ (msJ.getD 10 0#64).toNat →
      (msJ.getD 10 0#64).toNat ≤ cs.length →
      (∀ i, i < nFacts → bnFactSlotsWf fsJ nVars maxLimbs ss fstr i) →
      (∀ i, i < nFacts → decodeBnFact fsJ nVars ss fstr i = decodeBnFact fs0 nVars ss fstr i) →
      fsJ.getD (nFacts * fstr) 0#64 = 0#64 →
      bnFactSlotsWf fsJ nVars maxLimbs ss fstr nFacts → wp Γ Q X exitExpr mJ) :
    wp Γ Q X (Expr.group (sig := [[i64]]) (fun Jj => Blocks.cons (fun pj =>
      cmp2 CmpOp.ult (Arg.var pj.fst) (Arg.var kVal) fun pc => Expr.jnz (Arg.var pc.fst)
        (ldIdx (Arg.var mPtr) (Arg.imm 10) fun curOff =>
        failIf CmpOp.uge (Arg.var curOff) (Arg.var cwords) (ldIdx (Arg.var cert) (Arg.var curOff)
          fun vr => idxPtr (Arg.var mPtr) (Arg.imm 10) fun m10p =>
        op2 (OpCode.add i64) (Arg.var curOff) (Arg.imm 1) fun offN => Expr.store (t := i64)
          (Arg.var offN.fst) (Arg.var m10p.fst) (failIf CmpOp.uge (Arg.var vr) (Arg.var nVarsBv)
        (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_read"
          (Arg.var cert, Arg.var cwords, Arg.var mPtr, Arg.var tmp1Ptr, Arg.var maxLimbsBv, ())
          fun r1 => failIf CmpOp.eq (Arg.var r1.fst) (Arg.imm 0)
        (slotPtr (Arg.var facts) (Arg.var dstBv) (Arg.imm 1) (Arg.var vr) (Arg.var ssBv) fun vs =>
        Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_add_signed"
          (Arg.var vs.fst, Arg.var tmp1Ptr, Arg.var tmp3Ptr, Arg.var tmp0Ptr,
            Arg.var maxLimbsBv, ()) fun r2 => failIf CmpOp.eq (Arg.var r2.fst) (Arg.imm 0)
        (idxPtr (Arg.var vs.fst) (Arg.imm 0) fun vs0 => ldIdx (Arg.var tmp3Ptr) (Arg.imm 0)
          fun ld30 => Expr.store (t := i64) (Arg.var ld30) (Arg.var vs0.fst)
        (idxPtr (Arg.var vs.fst) (Arg.imm 1) fun vs1 => ldIdx (Arg.var tmp3Ptr) (Arg.imm 1)
          fun ld31 => Expr.store (t := i64) (Arg.var ld31) (Arg.var vs1.fst)
        (idxPtr (Arg.var vs.fst) (Arg.imm 2) fun vs2 => idxPtr (Arg.var tmp3Ptr) (Arg.imm 2)
          fun t32 => ldIdx (Arg.var tmp3Ptr) (Arg.imm 1) fun ld31b =>
        Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
          (Arg.var vs2.fst, Arg.var t32.fst, Arg.var ld31b, ()) fun _ =>
        op2 (OpCode.add i64) (Arg.var pj.fst) (Arg.imm 1) fun jN =>
        Expr.jump Jj.fst (Arg.var jN.fst, ()))))))))) exitExpr) Blocks.nil)
      fun Jj => Expr.jump Jj.fst (Arg.imm 0, ())) mV := by
  have ⟨hssHi, _, hmaxBnd, _, _⟩ := bn_idx_bounds nVars maxFacts 1 maxLimbs ss fstr hnvLe hmfLe
    (by omega) hml64 hssEq hfstrEq
  have hdstBnd : nFacts * fstr + fstr ≤ fs0.length := by
    rw [hfs0Len]; exact idx_mul_add_le nFacts maxFacts fstr hnfLt
  let I_j : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨j, ()⟩ mJ =>
    ∃ (msJ fsJ t0J t1J t3J : List (BitVec 64)), msJ.length = 16 ∧ fsJ.length = fs0.length ∧
      t0J.length = tstr ∧ t1J.length = tstr ∧ t3J.length = tstr ∧
      (array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 facts fsJ ⋆ array64 tmp0Ptr t0J ⋆
        array64 tmp1Ptr t1J ⋆ array64 tmp3Ptr t3J ⋆ R) mJ ∧ j.toNat ≤ kVal.toNat ∧
      (∀ k, k < 16 → k ≠ 10 → msJ.getD k 0#64 = ms0.getD k 0#64) ∧
      (ms0.getD 10 0#64).toNat ≤ (msJ.getD 10 0#64).toNat ∧
      (msJ.getD 10 0#64).toNat ≤ cs.length ∧
      (∀ i, i < nFacts → bnFactSlotsWf fsJ nVars maxLimbs ss fstr i) ∧
      (∀ i, i < nFacts → decodeBnFact fsJ nVars ss fstr i = decodeBnFact fs0 nVars ss fstr i) ∧
      fsJ.getD (nFacts * fstr) 0#64 = 0#64 ∧ bnFactSlotsWf fsJ nVars maxLimbs ss fstr nFacts
  refine wp_while_record_mem id (fun p => kVal.toNat - p.1.toNat) I_j (fun Jj hJj => hJj
    (0#64, ()) mV ⟨ms2, fsV, t0, t1, t3, hms2Len, hfsVLen, ht0Len, ht1Len, ht3Len, hmV,
      Nat.zero_le _, hms2Same, hoff0Le, hoff2Le, hVPreWf, hVPreDec, hVk, hVNewWf⟩) ?_
  rintro Jj ⟨j, ⟨⟩⟩ mJ ⟨msJ, fsJ, t0J, t1J, t3J, hmsJLen, hfsJLen, ht0JLen, ht1JLen, ht3JLen, hmJ,
    hjLe, hmsJSame, hoff0J, hoffJLe, hJPreWf, hJPreDec, hJk, hJNewWf⟩ hJRec
  dsimp only [Blocks.get, id_eq]
  change (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 j kVal = true → _) ∧
    (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 j kVal = false → _)
  constructor
  · intro hjCond
    have hjLt : j.toNat < kVal.toNat := ult_true_lt hjCond
    have hmsJ10 : msJ[80 / 8]'(by omega) = msJ.getD 10 0#64 := by
      simp [List.getD_eq_getElem?_getD, hmsJLen]
    sym =>
      fsteps_nogrp
      · tactic => exact hFail msJ fsJ t0J t1J t3J mJ hmsJLen hfsJLen ht0JLen ht1JLen ht3JLen hmJ
      · tactic =>
          rename_i m1 ms1 ms1Eq hms1 hm1
          exact hFail ms1 fsJ t0J t1J t3J m1 (by omega) hfsJLen ht0JLen ht1JLen ht3JLen
            (br_sep_term_fail hm1)
      · tactic =>
          rename_i hcOff m1 ms1 ms1Eq hms1 hm1
          have hoffLt : (msJ.getD 10 0#64).toNat < cs.length := by rw [hmsJ10, hcw] at hcOff; omega
          have hoffLt58 : (msJ.getD 10 0#64).toNat < 2 ^ 58 := Nat.lt_trans hoffLt hcsLt
          have hms1Eq : ms1 = msJ.set 10 (msJ.getD 10 0#64 + 1#64) := by rw [ms1Eq, hmsJ10]
          have hms1Same : ∀ k, k < 16 → k ≠ 10 → ms1.getD k 0#64 = ms0.getD k 0#64 :=
            fun k hk hne => by
              rw [hms1Eq, getD_set_ne_lt (by omega) (Ne.symm hne)]; exact hmsJSame k hk hne
          have hms1Off : (ms1.getD 10 0#64).toNat = (msJ.getD 10 0#64).toNat + 1 := by
            rw [hms1Eq, getD_set_self_lt (by omega)]; exact bv64_add1_toNat _ (by omega)
          have ⟨hvrIdx, hvrIdx2⟩ := bn_cert_idx8 msJ hmsJLen hoffLt58
          let vr := cs[(msJ.getD 10 0#64).toNat]'hoffLt
          have hvrLt : vr.toNat < nVars := by
            have hcVr : ¬ nVarsBv.toNat ≤ (cs[(msJ[80 / 8]'(by omega)).toNat * (8 % 2 ^ 64) %
                2 ^ 64 / 8]'(by rw [hvrIdx]; exact hoffLt)).toNat := by assumption
            simp only [hvrIdx, hnvEq] at hcVr; dsimp only [vr]; omega
          simp only [show cs[(msJ[80 / 8]'(by omega) * 8#64).toNat / 8]'(by
                rw [hvrIdx2]; exact hoffLt) = vr from by simp only [hvrIdx2]; rfl]
          clear hvrIdx hvrIdx2
          apply wp_call_of_spec; apply hRead
          dsimp only [sbnReadSpec, vals, Tup.map]; simp only [arg_val_var]
          refine ⟨cs, ms1, t1J, array64 facts fsJ ⋆ array64 tmp0Ptr t0J ⋆ array64 tmp3Ptr t3J ⋆ R,
            hcw, hcsLt, by omega, by omega, by rw [hmlBv]; exact hml1, by rw [hmlBv]; exact hml64,
            by rw [hmlBv, ht1JLen]; omega, by omega, br_sep_term_read hm1, ?_⟩
          intro r1 ms2' t1' m2 hr1 hms2'Len ht1'Len hm2 hok1
          sym =>
            fsteps_nogrp
            · tactic =>
                exact hFail ms2' fsJ t0J t1' t3J m2 hms2'Len hfsJLen ht0JLen
                  (by omega) ht3JLen (br_sep_term_fail2 hm2)
            · tactic =>
                have ⟨hms2'Same, hms2'OffGt, hms2'OffLe, ht1'Wf⟩ :=
                  hok1 (hr1.resolve_left (by assumption))
                rw [hmlBv] at ht1'Wf
                let slotOff := nFacts * fstr + 1 + (2 + vr.toNat) * ss
                have hmulVr := slot_mul_le vr.toNat nVars ss hvrLt
                have hslotBnd : slotOff + ss ≤ fsJ.length := by omega
                have h2vrSs := mul_2add_ss_toNat vr ssBv ss (by omega) hssHi hssBv
                let vsPtr := facts + dstBv * (8 : BitVec 64) + (1 : BitVec 64) * (8 : BitVec 64) +
                  ((2 : BitVec 64) + vr) * ssBv * (8 : BitVec 64)
                have hvsAddr : vsPtr = facts + BitVec.ofNat 64 (8 * slotOff) :=
                  ptr_off_add3 facts dstBv (1 : BitVec 64) (((2 : BitVec 64) + vr) * ssBv)
                    (nFacts * fstr) 1 ((2 + vr.toNat) * ss) hdstEq rfl h2vrSs (by omega)
                let vsSl := (fsJ.drop slotOff).take ss
                have hvsSlLen : vsSl.length = ss := take_drop_len hslotBnd
                have hvsWf : sbnSlotWf vsSl 0 maxLimbs := sbnSlotWf_slice_of fsJ slotOff maxLimbs ss
                  hssEq hslotBnd (hJNewWf (2 + vr.toNat) (by omega))
                have hm2Sl : (array64 vsPtr vsSl ⋆ array64 tmp1Ptr t1' ⋆ array64 tmp3Ptr t3J ⋆
                    array64 tmp0Ptr t0J ⋆ (sliceRest facts fsJ slotOff ss ⋆ array64 cert cs ⋆
                    array64 mPtr ms2' ⋆ R)) m2 := by
                  have h1 := sep_slice_out_at (m := m2) (sl := vsSl) hslotBnd hvsAddr
                    (R := array64 cert cs ⋆ array64 mPtr ms2' ⋆ array64 tmp0Ptr t0J ⋆
                      array64 tmp1Ptr t1' ⋆ array64 tmp3Ptr t3J ⋆ R) (br_sep_term_out_prep hm2)
                  exact br_sep_term_out h1
                clear hm2; apply wp_call_of_spec; apply hAddS
                dsimp only [sbnAddSignedSpec, vals, Tup.map]; simp only [arg_val_var]
                refine ⟨vsSl, t1', t3J, t0J, sliceRest facts fsJ slotOff ss ⋆ array64 cert cs ⋆
                  array64 mPtr ms2' ⋆ R, by rw [hmlBv]; exact hml1, by rw [hmlBv]; exact hml64,
                  by rw [hmlBv]; exact hvsWf, by rw [hmlBv]; exact ht1'Wf,
                  by rw [hmlBv, ht3JLen]; omega, by rw [hmlBv, ht0JLen]; omega,
                  by omega, by omega, by omega, by omega, hm2Sl, ?_⟩
                intro r2 t3' t0' m3 hr2 ht3'Len ht0'Len hm3 hok2
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have h1 := sep_slice_back_at (m := m3) (sl := vsSl) (R := array64 cert cs ⋆
                        array64 mPtr ms2' ⋆ array64 tmp0Ptr t0' ⋆ array64 tmp1Ptr t1' ⋆
                        array64 tmp3Ptr t3' ⋆ R) hslotBnd hvsAddr (br_sep_term_add_fail hm3)
                      clear hm3; exact hFail ms2' fsJ t0' t1' t3' m3 hms2'Len hfsJLen
                        (by omega) (by omega) (by omega) (br_sep_term_fail_fin h1)
                  · tactic =>
                      have hr2Ne : r2 ≠ 0#64 := by assumption
                      have ⟨ht3'Wf, _⟩ := hok2 (hr2.resolve_left hr2Ne); rw [hmlBv] at ht3'Wf
                      let FR := sliceRest facts fsJ slotOff ss ⋆ array64 cert cs ⋆
                        array64 mPtr ms2' ⋆ array64 tmp0Ptr t0' ⋆ array64 tmp1Ptr t1' ⋆ R
                      refine lia_branch_bn_copy_hdr (vsP := vsPtr) (tmp3Ptr := tmp3Ptr)
                        (vsSl := vsSl) (t3' := t3') (m3 := m3) (R := FR) (by omega) (by omega)
                        (by simp [List.getD_eq_getElem?_getD, show 0 < t3'.length by omega])
                        (by dsimp only [FR]; exact br_sep_term_hdr hm3) fun m5 hm5 => ?_
                      have hm5Sp : (array64 (vsPtr + (2 : BitVec 64) * (8 : BitVec 64))
                          (vsSl.drop 2) ⋆ array64 (tmp3Ptr + (2 : BitVec 64) * (8 : BitVec 64))
                          (t3'.drop 2) ⋆ (array64 vsPtr [t3'.getD 0 0#64, t3'.getD 1 0#64] ⋆
                          array64 tmp3Ptr (t3'.take 2) ⋆ FR)) m5 := by
                        have h1 := hm5
                        rw [← sbnSlot_join2 vsPtr _ _ (vsSl.drop 2),
                          sbnSlot_split2 tmp3Ptr t3' (by omega)] at h1
                        rw [show (2 : BitVec 64) * 8 = 16#64 from rfl]
                        exact br_sep_2to1 h1
                      clear hm5 hm3; have ht3'LenLe := ht3'Wf.2.2.1
                      simp only [Nat.zero_add] at ht3'LenLe
                      apply wp_call_of_spec; apply hCopy
                      dsimp only [bnCopySpec, vals, Tup.map]; simp only [arg_val_var]
                      refine ⟨vsSl.drop 2, t3'.drop 2, array64 vsPtr [t3'.getD 0 0#64,
                          t3'.getD 1 0#64] ⋆ array64 tmp3Ptr (t3'.take 2) ⋆ FR,
                        by simp only [List.length_drop, hvsSlLen]; omega,
                        by simp only [List.length_drop]; omega, hm5Sp, ?_⟩
                      intro m6 hm6
                      let body' := (t3'.drop 2).take (t3'.getD 1 0#64).toNat ++
                        (vsSl.drop 2).drop (t3'.getD 1 0#64).toNat
                      let vsNew := t3'.getD 0 0#64 :: t3'.getD 1 0#64 :: body'
                      have ⟨hvsNewLen0, hvsNewWf⟩ := sbnSlotWf_pos_copy t3' vsSl maxLimbs ht3'Wf
                        (by omega)
                      have hvsNewLen : vsNew.length = ss := by
                        dsimp only [vsNew, body']; rw [hvsNewLen0, hvsSlLen]
                      let fs' := fsJ.take slotOff ++ vsNew ++ fsJ.drop (slotOff + ss)
                      have hm6Re : (array64 cert cs ⋆ array64 mPtr ms2' ⋆ array64 facts fs' ⋆
                          array64 tmp0Ptr t0' ⋆ array64 tmp1Ptr t1' ⋆ array64 tmp3Ptr t3' ⋆ R)
                          m6 := by
                        rw [show (2 : BitVec 64) * 8 = 16#64 from rfl] at hm6
                        have h1 := br_sep_term_copy_re hm6
                        rw [sbnSlot_join2 vsPtr _ _ body',
                          ← sbnSlot_split2 tmp3Ptr t3' (by omega)] at h1
                        dsimp only [FR] at h1
                        have h2 := sep_slice_in_at (m := m6) hslotBnd hvsNewLen hvsAddr
                          (R := array64 cert cs ⋆ array64 mPtr ms2' ⋆ array64 tmp0Ptr t0' ⋆
                            array64 tmp1Ptr t1' ⋆ array64 tmp3Ptr t3' ⋆ R)
                          (br_sep_term_back h1)
                        exact br_sep_term_fail_fin h2
                      have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
                      clear hm6
                      sym =>
                        fsteps
                        · tactic => exact Nat.sub_lt_sub_left hjLt (hj1 ▸ Nat.lt_succ_self _)
                        · tactic =>
                            have hfs'Len : fs'.length = fs0.length := by
                              rw [list_splice_length fsJ vsNew slotOff ss hslotBnd hvsNewLen]
                              exact hfsJLen
                            have hKeep := bnFact_splice_keep fs0 fsJ vsNew nVars maxLimbs ss fstr
                              nFacts slotOff ss hssEq hfstrEq hslotBnd hvsNewLen (by omega) hJPreWf
                              hJPreDec
                            refine ⟨ms2', fs', t0', t1', t3', hms2'Len, hfs'Len, by omega, by omega,
                              by omega, hm6Re, hj1 ▸ hjLt,
                              fun k hk hne => by rw [hms2'Same k hk hne, hms1Same k hk hne],
                              by omega, hms2'OffLe, hKeep.1, hKeep.2, ?_, fun s hs => ?_⟩
                            · rw [list_splice_getD_lt fsJ vsNew slotOff ss (nFacts * fstr)
                                hslotBnd (by omega)]
                              exact hJk
                            by_cases heq : s = 2 + vr.toNat
                            · subst heq; exact sbnSlotWf_splice_self fsJ vsNew slotOff maxLimbs ss
                                hssEq hslotBnd hvsNewLen hvsNewWf
                            · exact sbnSlotWf_splice_disjoint fsJ vsNew slotOff ss _ maxLimbs
                                hslotBnd hvsNewLen (slot_disj (nFacts * fstr + 1) s (2 + vr.toNat)
                                  maxLimbs ss hssEq heq) (hJNewWf s hs)
  · intro _
    exact hExit msJ fsJ t0J t1J t3J mJ hmsJLen hfsJLen ht0JLen ht1JLen ht3JLen hmJ hmsJSame
      hoff0J hoffJLe hJPreWf hJPreDec hJk hJNewWf

private theorem lia_branch_bn_push_hdr {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (hAddS : Γ.Has "sbn_add_signed" sbnAddSignedSpec)
    {facts bstack tmp0Ptr tmp1Ptr oneSlotPtr cSlotPtr : BitVec 64}
    {fsJ bs t0 t1 t2 : List (BitVec 64)} {R : Mem 64 → Prop} {mJ : Mem 64}
    {nVars nFacts maxFacts sp maxDepth maxLimbs ss fstr tstr : Nat}
    {nfBv spBv maxLimbsBv ssBv fstrBv : BitVec 64} {exitExpr : Tup Val [i64] → Expr Val Cont [i64]}
    (hnvLe : nVars ≤ 4096) (hml1 : 1 ≤ maxLimbs) (hml64 : maxLimbs ≤ 64)
    (hmlBv : maxLimbsBv.toNat = maxLimbs) (hssEq : ss = maxLimbs + 2) (hssBv : ssBv.toNat = ss)
    (hfstrEq : fstr = 1 + (nVars + 2) * ss) (hfstrBv : fstrBv.toNat = fstr)
    (hnfLt : nFacts < maxFacts) (hmfLe : maxFacts ≤ 4096) (hspLt : sp < maxDepth)
    (hmdLe : maxDepth ≤ 256) (hspBv : spBv.toNat = sp)
    (hcSlotEq : cSlotPtr = facts + BitVec.ofNat 64 (8 * (nFacts * fstr + 1 + ss)))
    (hfsLen : fsJ.length = maxFacts * fstr) (hbsLen : bs.length = maxDepth * (fstr + 1))
    (htstrLo : ss ≤ tstr) (htstrHi : tstr ≤ 132) (ht0Len : t0.length = tstr)
    (ht1Len : t1.length = tstr) (ht2Len : t2.length = tstr)
    (hJNewWf : bnFactSlotsWf fsJ nVars maxLimbs ss fstr nFacts)
    (hBsPreWf : ∀ j, j < sp → bnFrameSlotsWf bs nVars maxLimbs ss fstr j)
    (hmJ : (array64 facts fsJ ⋆ array64 bstack bs ⋆ array64 tmp0Ptr t0 ⋆ array64 tmp1Ptr t1 ⋆
      array64 oneSlotPtr t2 ⋆ R) mJ) (hFail : ∀ bs' t0' t1' t2' m', bs'.length = bs.length →
      t0'.length = tstr → t1'.length = tstr → t2'.length = tstr → (array64 facts fsJ ⋆ array64
      bstack bs' ⋆ array64 tmp0Ptr t0' ⋆ array64 tmp1Ptr t1' ⋆ array64 oneSlotPtr t2' ⋆ R) m' →
      Q (0#64, ()) m')
    (hExit : ∀ (bbaseBv : BitVec 64) (bs5 t0' t1' t2' : List (BitVec 64)) (m8 : Mem 64),
      bbaseBv.toNat = sp * (fstr + 1) → bs5.length = bs.length → t0'.length = tstr →
      t1'.length = tstr → t2'.length = tstr → (array64 facts fsJ ⋆ array64 bstack bs5 ⋆
        array64 tmp0Ptr t0' ⋆ array64 tmp1Ptr t1' ⋆ array64 oneSlotPtr t2' ⋆ R) m8 →
      (∀ j, j < sp → bnFrameSlotsWf bs5 nVars maxLimbs ss fstr j) →
      (∀ j, j < sp → decodeBnFrame bs5 nVars ss fstr j = decodeBnFrame bs nVars ss fstr j) →
      bs5.getD (sp * (fstr + 1)) 0#64 = nfBv → bs5.getD (sp * (fstr + 1) + 1) 0#64 = 0#64 →
      sbnSlotWf bs5 (sp * (fstr + 1) + 2) maxLimbs →
      sbnSlotWf bs5 (sp * (fstr + 1) + 2 + ss) maxLimbs →
      decodeSbnAt bs5 (sp * (fstr + 1) + 2 + ss) = -decodeSbnAt fsJ (nFacts * fstr + 1 + ss) + 1 →
      wp Γ Q X (exitExpr (bbaseBv, ())) m8) :
    wp Γ Q X (op2 (OpCode.add i64) (Arg.var fstrBv) (Arg.imm 1) fun bstr =>
      op2 (OpCode.mul i64) (Arg.var spBv) (Arg.var bstr.fst) fun bbase =>
      stIdx (Arg.var bstack) (Arg.var bbase.fst) (Arg.var nfBv)
      (op2 (OpCode.add i64) (Arg.var bbase.fst) (Arg.imm 1) fun b1a =>
      stIdx (Arg.var bstack) (Arg.var b1a.fst) (Arg.imm 0)
      (op2 (OpCode.add i64) (Arg.var bbase.fst) (Arg.imm 2) fun b2a =>
      stIdx (Arg.var bstack) (Arg.var b2a.fst) (Arg.imm 0)
      (op2 (OpCode.add i64) (Arg.var bbase.fst) (Arg.imm 3) fun b3a =>
      stIdx (Arg.var bstack) (Arg.var b3a.fst) (Arg.imm 0)
      (idxPtr (Arg.var bstack) (Arg.var bbase.fst) fun rc2 => idxPtr (Arg.var rc2.fst) (Arg.imm 2)
        fun rc4 => idxPtr (Arg.var rc4.fst) (Arg.var ssBv) fun rc =>
      sbnNegCopyExpr cSlotPtr tmp1Ptr (stIdx (Arg.var oneSlotPtr) (Arg.imm 0) (Arg.imm 0)
      (stIdx (Arg.var oneSlotPtr) (Arg.imm 1) (Arg.imm 1) (stIdx (Arg.var oneSlotPtr) (Arg.imm 2)
        (Arg.imm 1) (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_add_signed"
          (Arg.var tmp1Ptr, Arg.var oneSlotPtr, Arg.var rc.fst, Arg.var tmp0Ptr,
            Arg.var maxLimbsBv, ()) fun rAdd =>
        failIf CmpOp.eq (Arg.var rAdd.fst) (Arg.imm 0) (exitExpr bbase)))))))))) mJ := by
  have ⟨_, _, hmaxFBnd, hmaxBBnd, h2ssLe⟩ := bn_idx_bounds nVars maxFacts maxDepth maxLimbs ss
    fstr hnvLe hmfLe hmdLe hml64 hssEq hfstrEq
  have hdstBnd : nFacts * fstr + fstr ≤ fsJ.length := by
    rw [hfsLen]; exact idx_mul_add_le nFacts maxFacts fstr hnfLt
  have hbbBnd : sp * (fstr + 1) + (fstr + 1) ≤ bs.length := by
    rw [hbsLen]; exact idx_mul_add_le sp maxDepth (fstr + 1) hspLt
  have hbstrEq : (fstrBv + 1#64).toNat = fstr + 1 :=
    (bv64_add1_toNat fstrBv (by omega)).trans (by rw [hfstrBv])
  have hbbaseEq : (spBv * (fstrBv + 1#64)).toNat = sp * (fstr + 1) := by
    rw [BitVec.toNat_mul, hspBv, hbstrEq, Nat.mod_eq_of_lt]
    have := Nat.mul_le_mul (show sp ≤ maxDepth by omega) (Nat.le_refl (fstr + 1)); omega
  obtain ⟨hbb0, _, hbb1, hbb2⟩ := bv_mul8_div8 hbbaseEq (by
    have := Nat.mul_le_mul (show sp ≤ maxDepth by omega) (Nat.le_refl (fstr + 1)); omega)
  have hbb3 : ((spBv * (fstrBv + 1#64) + 3#64) * 8#64).toNat / 8 = sp * (fstr + 1) + 3 :=
    (bv64_add_k_mul8_div8 _ 3 (by
      have := Nat.mul_le_mul (show sp ≤ maxDepth by omega) (Nat.le_refl (fstr + 1)); omega)).trans
      (by rw [hbbaseEq])
  sym =>
    fsteps_nogrp
    · tactic =>
        rename_i mb1 bs1 bs1Eq hbs1 hmb1 mb2 bs2 bs2Eq hbs2 hmb2
          mb3 bs3 bs3Eq hbs3 hmb3 mb4 bs4 bs4Eq hbs4 hmb4
        have hbs4Eq : bs4 = (((bs.set (sp * (fstr + 1)) nfBv).set (sp * (fstr + 1) + 1) 0#64).set
            (sp * (fstr + 1) + 2) 0#64).set (sp * (fstr + 1) + 3) 0#64 := by
          rw [bs4Eq, bs3Eq, bs2Eq, bs1Eq, hbb0, hbb1, hbb2, hbb3]
        have hbs4Len : bs4.length = bs.length := by omega
        have hbs4Pre : ∀ j, j < sp → bnFrameSlotsWf bs4 nVars maxLimbs ss fstr j ∧
            decodeBnFrame bs4 nVars ss fstr j = decodeBnFrame bs nVars ss fstr j := fun j hj => by
          have hjb0 : (j + 1) * (fstr + 1) ≤ maxDepth * (fstr + 1) :=
            Nat.mul_le_mul_right (fstr + 1) (by omega)
          have heq : ∀ k, k < fstr + 1 → bs4.getD (j * (fstr + 1) + k) 0#64 =
              bs.getD (j * (fstr + 1) + k) 0#64 := fun k hk => by
            have hle := Nat.mul_le_mul_right (fstr + 1) (show j + 1 ≤ sp by omega)
            rw [Nat.succ_mul] at hle; rw [hbs4Eq]
            repeat rw [getD_set_ne_lt (by simp [hbsLen]; omega) (by omega)]
          exact ⟨bnFrameSlotsWf_of_eq_region bs bs4 nVars maxLimbs ss fstr j hssEq hfstrEq
            (by rw [hbs4Len, hbsLen]; exact hjb0) heq (hBsPreWf j hj),
            decodeBnFrame_of_eq_region bs bs4 nVars maxLimbs ss fstr j hssEq hfstrEq
            (by rw [hbs4Len, hbsLen]; exact hjb0) heq (hBsPreWf j hj)⟩
        have hbs4N : bs4.getD (sp * (fstr + 1)) 0#64 = nfBv := by
          rw [hbs4Eq]; repeat rw [getD_set_ne_lt (by simp; omega) (by omega)]
          exact getD_set_self_lt (by omega)
        have hbs4K : bs4.getD (sp * (fstr + 1) + 1) 0#64 = 0#64 := by
          rw [hbs4Eq]; repeat rw [getD_set_ne_lt (by simp; omega) (by omega)]
          exact getD_set_self_lt (by simp; omega)
        have hbs4DivWf : sbnSlotWf bs4 (sp * (fstr + 1) + 2) maxLimbs := by
          apply sbnSlotWf_of_zero_hdr bs4 (sp * (fstr + 1) + 2) maxLimbs (by omega)
          · rw [hbs4Eq, getD_set_ne_lt (by simp; omega) (by omega),
              getD_set_self_lt (by simp; omega)]
          · rw [hbs4Eq, getD_set_self_lt (by simp; omega)]
        let cOff := nFacts * fstr + 1 + ss; have hcBnd : cOff + ss ≤ fsJ.length := by omega
        let cSl := (fsJ.drop cOff).take ss
        have hcSlWf : sbnSlotWf cSl 0 maxLimbs := sbnSlotWf_slice_of fsJ cOff maxLimbs ss hssEq
          hcBnd (by simpa [Nat.one_mul] using hJNewWf 1 (by omega))
        have hcSlDec : decodeSbnAt cSl 0 = decodeSbnAt fsJ cOff := decodeSbnAt_slice fsJ cOff
          maxLimbs ss hssEq hcBnd (by simpa [Nat.one_mul] using (hJNewWf 1 (by omega)).2.2.1)
        have hmb4Sl : (array64 cSlotPtr cSl ⋆ array64 tmp1Ptr t1 ⋆ (array64 oneSlotPtr t2 ⋆
            array64 tmp0Ptr t0 ⋆ array64 bstack bs4 ⋆ sliceRest facts fsJ cOff ss ⋆ R)) mb4 := by
          have h1 := sep_slice_out_at (m := mb4) (sl := cSl) hcBnd hcSlotEq
            (R := array64 bstack bs4 ⋆ array64 tmp0Ptr t0 ⋆ array64 tmp1Ptr t1 ⋆
              array64 oneSlotPtr t2 ⋆ R) (br_sep_push_c_prep hmb4)
          exact br_sep_push_c_out h1
        clear hmb4 hmb3 hmb2 hmb1 hmJ
        refine sbn_neg_copy_group_wp hCopy hcSlWf (by omega) hmb4Sl ?_
        intro t1New m7 ht1NewLen hm7 ht1NewWf ht1NewDec
        have hm7Re := sep_slice_back_at (m := m7) (sl := cSl) (R := array64 tmp1Ptr t1New ⋆
          array64 oneSlotPtr t2 ⋆ array64 tmp0Ptr t0 ⋆ array64 bstack bs4 ⋆ R) hcBnd hcSlotEq
          (br_sep_push_c_back hm7)
        clear hm7
        sym =>
          fsteps
          · tactic =>
              rename_i mo1 o1 o1Eq ho1 hmo1 mo2 o2 o2Eq ho2 hmo2 mo3 o3 o3Eq ho3 hmo3
              have ho3Eq : o3 = ((t2.set 0 0#64).set 1 1#64).set 2 1#64 := by rw [o3Eq, o2Eq, o1Eq]
              have ⟨ho3Wf, ho3Dec⟩ := sbnSlotWf_u64_pos t2 1#64 maxLimbs hml1 (by omega) (by decide)
              let rcOff := sp * (fstr + 1) + 2 + ss
              have hrcBnd : rcOff + ss ≤ bs4.length := by omega
              let rcPtr := bstack + (spBv * (fstrBv + (1 : BitVec 64))) * (8 : BitVec 64) +
                (2 : BitVec 64) * (8 : BitVec 64) + ssBv * (8 : BitVec 64)
              have hrcAddr : rcPtr = bstack + BitVec.ofNat 64 (8 * rcOff) := ptr_off_add3 bstack
                (spBv * (fstrBv + (1 : BitVec 64))) (2 : BitVec 64) ssBv (sp * (fstr + 1)) 2 ss
                hbbaseEq rfl hssBv (by omega)
              let rcSl := (bs4.drop rcOff).take ss; have hrcSlLen : rcSl.length = ss :=
                take_drop_len hrcBnd
              have hmo3Sl : (array64 tmp1Ptr t1New ⋆ array64 oneSlotPtr o3 ⋆ array64 rcPtr rcSl ⋆
                  array64 tmp0Ptr t0 ⋆ (sliceRest bstack bs4 rcOff ss ⋆ array64 facts fsJ ⋆ R))
                  mo3 := by
                have h1 := sep_slice_out_at (m := mo3) (sl := rcSl) hrcBnd hrcAddr
                  (R := array64 tmp1Ptr t1New ⋆ array64 oneSlotPtr o3 ⋆ array64 tmp0Ptr t0 ⋆
                    array64 facts fsJ ⋆ R) (br_sep_push_rc_prep hmo3)
                exact br_sep_push_rc_out h1
              clear hmo3 hmo2 hmo1 hm7Re; apply wp_call_of_spec; apply hAddS
              dsimp only [sbnAddSignedSpec, vals, Tup.map]; simp only [arg_val_var]
              refine ⟨t1New, o3, rcSl, t0,
                sliceRest bstack bs4 rcOff ss ⋆ array64 facts fsJ ⋆ R,
                by rw [hmlBv]; exact hml1, by rw [hmlBv]; exact hml64,
                by rw [hmlBv]; exact ht1NewWf, by rw [hmlBv, ho3Eq]; exact ho3Wf,
                by rw [hmlBv, hrcSlLen]; omega, by rw [hmlBv, ht0Len]; omega,
                by omega, by omega, by omega, by omega, hmo3Sl, ?_⟩
              intro rAdd rc' t0' m8 hrAdd hrc'Len ht0'Len hm8 hokAdd
              let bs5 := bs4.take rcOff ++ rc' ++ bs4.drop (rcOff + ss)
              have hbs5Len : bs5.length = bs.length := by
                rw [list_splice_length bs4 rc' rcOff ss hrcBnd (by omega)]; exact hbs4Len
              have hm8Re : (array64 facts fsJ ⋆ array64 bstack bs5 ⋆ array64 tmp0Ptr t0' ⋆
                  array64 tmp1Ptr t1New ⋆ array64 oneSlotPtr o3 ⋆ R) m8 := by
                have h1 := sep_slice_in_at (m := m8) (ys := rc') hrcBnd (by omega) hrcAddr
                  (R := array64 facts fsJ ⋆ array64 tmp0Ptr t0' ⋆ array64 tmp1Ptr t1New ⋆
                    array64 oneSlotPtr o3 ⋆ R) (br_sep_push_rc_in hm8)
                exact br_sep_push_done h1
              clear hm8
              sym =>
                fsteps
                · tactic =>
                    exact hFail bs5 t0' t1New o3 m8 hbs5Len (by omega) (by omega) (by omega) hm8Re
                · tactic =>
                    have ⟨hrc'Wf, hrc'Dec⟩ := hokAdd (hrAdd.resolve_left (by assumption))
                    rw [hmlBv] at hrc'Wf
                    have hKeep := bnFrame_splice_keep bs bs4 rc' nVars maxLimbs ss fstr sp rcOff ss
                      hssEq hfstrEq hrcBnd (by omega) (by omega) (fun j hj => (hbs4Pre j hj).1)
                      (fun j hj => (hbs4Pre j hj).2)
                    refine hExit (spBv * (fstrBv + (1 : BitVec 64))) bs5 t0' t1New o3 m8
                      hbbaseEq hbs5Len (by omega) (by omega) (by omega) hm8Re hKeep.1 hKeep.2
                      (by rw [list_splice_getD_lt bs4 rc' rcOff ss (sp * (fstr + 1)) hrcBnd
                        (by omega)]; exact hbs4N) (by rw [list_splice_getD_lt bs4 rc' rcOff ss
                        (sp * (fstr + 1) + 1) hrcBnd (by omega)]; exact hbs4K)
                      (sbnSlotWf_splice_disjoint bs4 rc' rcOff ss (sp * (fstr + 1) + 2) maxLimbs
                        hrcBnd (by omega) (Or.inl (by omega)) hbs4DivWf) (sbnSlotWf_splice_self
                        bs4 rc' rcOff maxLimbs ss hssEq hrcBnd (by omega) hrc'Wf)
                      (by rw [decodeSbnAt_splice_self bs4 rc' rcOff maxLimbs ss hssEq hrcBnd
                        (by omega) hrc'Wf, hrc'Dec, ht1NewDec, hcSlDec, ho3Eq, ho3Dec]; rfl)

private theorem lia_branch_bn_neg_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) {facts bstack : BitVec 64}
    {fsJ bs0 bs5 : List (BitVec 64)} {R : Mem 64 → Prop} {m5 : Mem 64}
    {nVars nFacts maxFacts sp maxDepth maxLimbs ss fstr : Nat}
    {nVarsBv nfBv dstBv ssBv bbaseBv : BitVec 64} {exitExpr : Expr Val Cont [i64]}
    (hnvEq : nVarsBv.toNat = nVars) (hnvLe : nVars ≤ 4096) (hml1 : 1 ≤ maxLimbs)
    (hml64 : maxLimbs ≤ 64) (hssEq : ss = maxLimbs + 2) (hssBv : ssBv.toNat = ss)
    (hfstrEq : fstr = 1 + (nVars + 2) * ss) (hnfLt : nFacts < maxFacts) (hmfLe : maxFacts ≤ 4096)
    (hspLt : sp < maxDepth) (hmdLe : maxDepth ≤ 256) (hdstEq : dstBv.toNat = nFacts * fstr)
    (hbbaseEq : bbaseBv.toNat = sp * (fstr + 1)) (hfsLen : fsJ.length = maxFacts * fstr)
    (hbs0Len : bs0.length = maxDepth * (fstr + 1)) (hbs5Len : bs5.length = bs0.length)
    (hJNewWf : bnFactSlotsWf fsJ nVars maxLimbs ss fstr nFacts)
    (hbs5PreWf : ∀ j, j < sp → bnFrameSlotsWf bs5 nVars maxLimbs ss fstr j) (hbs5PreDec : ∀ j,
      j < sp → decodeBnFrame bs5 nVars ss fstr j = decodeBnFrame bs0 nVars ss fstr j)
    (hbs5N : bs5.getD (sp * (fstr + 1)) 0#64 = nfBv)
    (hbs5K : bs5.getD (sp * (fstr + 1) + 1) 0#64 = 0#64)
    (hbs5DivWf : sbnSlotWf bs5 (sp * (fstr + 1) + 2) maxLimbs)
    (hbs5ConstWf : sbnSlotWf bs5 (sp * (fstr + 1) + 2 + ss) maxLimbs)
    (hbs5ConstDec : decodeSbnAt bs5 (sp * (fstr + 1) + 2 + ss) =
      -decodeSbnAt fsJ (nFacts * fstr + 1 + ss) + 1)
    (hm5 : (array64 facts fsJ ⋆ array64 bstack bs5 ⋆ R) m5)
    (hExit : ∀ bsF mF, bsF.length = bs0.length → (array64 facts fsJ ⋆ array64 bstack bsF ⋆ R) mF →
      (∀ j, j < sp → bnFrameSlotsWf bsF nVars maxLimbs ss fstr j) → (∀ j, j < sp →
        decodeBnFrame bsF nVars ss fstr j = decodeBnFrame bs0 nVars ss fstr j) → bsF.getD (sp *
        (fstr + 1)) 0#64 = nfBv → bsF.getD (sp * (fstr + 1) + 1) 0#64 = 0#64 → bnFrameSlotsWf bsF
        nVars maxLimbs ss fstr sp → decodeSbnAt bsF (sp * (fstr + 1) + 2 + ss) = -decodeSbnAt fsJ
        (nFacts * fstr + 1 + ss) + 1 → (∀ u, u < nVars → decodeSbnAt bsF (sp * (fstr + 1) + 2 +
        (2 + u) * ss) = -decodeSbnAt fsJ (nFacts * fstr + 1 + (2 + u) * ss)) → wp Γ Q X exitExpr
        mF) :
    wp Γ Q X (Expr.group (sig := [[i64]]) (fun J2 => Blocks.cons (fun pv2 =>
      cmp2 CmpOp.ult (Arg.var pv2.fst) (Arg.var nVarsBv) fun pc => Expr.jnz (Arg.var pc.fst)
        (slotPtr (Arg.var facts) (Arg.var dstBv) (Arg.imm 1) (Arg.var pv2.fst) (Arg.var ssBv)
          fun lv => slotPtr (Arg.var bstack) (Arg.var bbaseBv) (Arg.imm 2) (Arg.var pv2.fst)
          (Arg.var ssBv) fun rv => sbnNegCopyExpr lv.fst rv.fst
        (op2 (OpCode.add i64) (Arg.var pv2.fst) (Arg.imm 1) fun pvN =>
        Expr.jump J2.fst (Arg.var pvN.fst, ()))) exitExpr) Blocks.nil)
      fun J2 => Expr.jump J2.fst (Arg.imm 0, ())) m5 := by
  have ⟨hssHi, _, hmaxFBnd, hmaxBBnd, _⟩ := bn_idx_bounds nVars maxFacts maxDepth maxLimbs ss
    fstr hnvLe hmfLe hmdLe hml64 hssEq hfstrEq
  have hdstBnd : nFacts * fstr + fstr ≤ fsJ.length := by
    rw [hfsLen]; exact idx_mul_add_le nFacts maxFacts fstr hnfLt
  have hbbBnd : sp * (fstr + 1) + (fstr + 1) ≤ bs0.length := by
    rw [hbs0Len]; exact idx_mul_add_le sp maxDepth (fstr + 1) hspLt
  let I_v2 : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨v2, ()⟩ m2 =>
    ∃ bs2 : List (BitVec 64), bs2.length = bs0.length ∧ (array64 facts fsJ ⋆ array64 bstack bs2 ⋆
      R) m2 ∧ v2.toNat ≤ nVars ∧ (∀ j, j < sp → bnFrameSlotsWf bs2 nVars maxLimbs ss fstr j) ∧
      (∀ j, j < sp → decodeBnFrame bs2 nVars ss fstr j = decodeBnFrame bs0 nVars ss fstr j) ∧
      bs2.getD (sp * (fstr + 1)) 0#64 = nfBv ∧ bs2.getD (sp * (fstr + 1) + 1) 0#64 = 0#64 ∧
      sbnSlotWf bs2 (sp * (fstr + 1) + 2) maxLimbs ∧ sbnSlotWf bs2 (sp * (fstr + 1) + 2 + ss)
        maxLimbs ∧ decodeSbnAt bs2 (sp * (fstr + 1) + 2 + ss) =
        -decodeSbnAt fsJ (nFacts * fstr + 1 + ss) + 1 ∧ ∀ u, u < v2.toNat →
        sbnSlotWf bs2 (sp * (fstr + 1) + 2 + (2 + u) * ss) maxLimbs ∧ decodeSbnAt bs2 (sp *
          (fstr + 1) + 2 + (2 + u) * ss) = -decodeSbnAt fsJ (nFacts * fstr + 1 + (2 + u) * ss)
  refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_v2 (fun J2 hJ2 => hJ2 (0#64, ())
    m5 ⟨bs5, hbs5Len, hm5, Nat.zero_le _, hbs5PreWf, hbs5PreDec, hbs5N, hbs5K, hbs5DivWf,
      hbs5ConstWf, hbs5ConstDec, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  rintro J2 ⟨v2, ⟨⟩⟩ m2
    ⟨bs2, hbs2Len, hm2, hv2Le, hBPreWf, hBPreDec, hBN, hBK, hBDiv, hBCWf, hBCDec, hBCoeffs⟩ h2Rec
  dsimp only [Blocks.get, id_eq]
  change (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 v2 nVarsBv = true → _) ∧
    (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 v2 nVarsBv = false → _)
  constructor
  · intro hv2Cond
    have hv2Lt : v2.toNat < nVars := by have := ult_true_lt hv2Cond; omega
    let lOff := nFacts * fstr + 1 + (2 + v2.toNat) * ss
    let rOff := sp * (fstr + 1) + 2 + (2 + v2.toNat) * ss
    have hmulV := slot_mul_le v2.toNat nVars ss hv2Lt
    have hlBnd : lOff + ss ≤ fsJ.length := by omega
    have hrBnd : rOff + ss ≤ bs2.length := by omega
    have h2vSs := mul_2add_ss_toNat v2 ssBv ss (by omega) hssHi hssBv
    let lvPtr := facts + dstBv * (8 : BitVec 64) + (1 : BitVec 64) * (8 : BitVec 64) +
      ((2 : BitVec 64) + v2) * ssBv * (8 : BitVec 64)
    let rvPtr := bstack + bbaseBv * (8 : BitVec 64) + (2 : BitVec 64) * (8 : BitVec 64) +
      ((2 : BitVec 64) + v2) * ssBv * (8 : BitVec 64)
    have hlvAddr : lvPtr = facts + BitVec.ofNat 64 (8 * lOff) := ptr_off_add3 facts dstBv
      (1 : BitVec 64) (((2 : BitVec 64) + v2) * ssBv) (nFacts * fstr) 1 ((2 + v2.toNat) * ss)
      hdstEq rfl h2vSs (by omega)
    have hrvAddr : rvPtr = bstack + BitVec.ofNat 64 (8 * rOff) := ptr_off_add3 bstack bbaseBv
      (2 : BitVec 64) (((2 : BitVec 64) + v2) * ssBv) (sp * (fstr + 1)) 2 ((2 + v2.toNat) * ss)
      hbbaseEq rfl h2vSs (by omega)
    let lvSl := (fsJ.drop lOff).take ss; let rvSl := (bs2.drop rOff).take ss
    have hrvLen : rvSl.length = ss := take_drop_len hrBnd
    have hlvWf : sbnSlotWf lvSl 0 maxLimbs :=
      sbnSlotWf_slice_of fsJ lOff maxLimbs ss hssEq hlBnd (hJNewWf (2 + v2.toNat) (by omega))
    have hlvDec : decodeSbnAt lvSl 0 = decodeSbnAt fsJ lOff :=
      decodeSbnAt_slice fsJ lOff maxLimbs ss hssEq hlBnd (hJNewWf (2 + v2.toNat) (by omega)).2.2.1
    have hm2Sl : (array64 lvPtr lvSl ⋆ array64 rvPtr rvSl ⋆
        (sliceRest facts fsJ lOff ss ⋆ sliceRest bstack bs2 rOff ss ⋆ R)) m2 := by
      have h1 := sep_slice_out_at (m := m2) (sl := lvSl) hlBnd hlvAddr
        (R := array64 bstack bs2 ⋆ R) (sep_assoc_r3 hm2)
      have h2 := sep_slice_out_at (m := m2) (sl := rvSl) hrBnd hrvAddr
        (R := array64 lvPtr lvSl ⋆ sliceRest facts fsJ lOff ss ⋆ R) (br_sep_neg_prep h1)
      exact br_sep_neg_sl h2
    clear hm2
    sym =>
      fsteps_nogrp
      · tactic =>
          refine sbn_neg_copy_group_wp hCopy hlvWf (by omega) hm2Sl ?_
          intro rvNew m6 hrvNewLen hm6 hrvNewWf hrvNewDec
          let bs' := bs2.take rOff ++ rvNew ++ bs2.drop (rOff + ss)
          have hm6Re : (array64 facts fsJ ⋆ array64 bstack bs' ⋆ R) m6 := by
            have h1 := sep_slice_back_at (m := m6) (sl := lvSl) (R := array64 rvPtr rvNew ⋆
              sliceRest bstack bs2 rOff ss ⋆ R) hlBnd hlvAddr (br_sep_neg_back1 hm6)
            have h2 := sep_slice_in_at (m := m6) (ys := rvNew) hrBnd (by omega) hrvAddr
              (R := array64 facts fsJ ⋆ R) (br_sep_neg_back2 h1)
            exact br_sep_neg_done h2
          clear hm6
          have hv21 : (v2 + 1#64).toNat = v2.toNat + 1 := bv64_add1_toNat v2 (by omega)
          sym =>
            fsteps
            · tactic => exact Nat.sub_lt_sub_left hv2Lt (hv21 ▸ Nat.lt_succ_self _)
            · tactic =>
                have hbs'Len : bs'.length = bs0.length := by
                  rw [list_splice_length bs2 rvNew rOff ss hrBnd (by omega)]; exact hbs2Len
                have h2ssV : 2 * ss ≤ (2 + v2.toNat) * ss := Nat.mul_le_mul_right ss (by omega)
                have hKeep := bnFrame_splice_keep bs0 bs2 rvNew nVars maxLimbs ss fstr sp rOff ss
                  hssEq hfstrEq hrBnd (by omega) (by omega) hBPreWf hBPreDec
                refine ⟨bs', hbs'Len, hm6Re, hv21 ▸ hv2Lt, hKeep.1, hKeep.2, ?_, ?_,
                  sbnSlotWf_splice_disjoint bs2 rvNew rOff ss (sp * (fstr + 1) + 2) maxLimbs
                    hrBnd (by omega) (Or.inl (by omega)) hBDiv,
                  sbnSlotWf_splice_disjoint bs2 rvNew rOff ss (sp * (fstr + 1) + 2 + ss) maxLimbs
                    hrBnd (by omega) (Or.inl (by omega)) hBCWf, ?_, fun u hu => ?_⟩
                · rw [list_splice_getD_lt bs2 rvNew rOff ss (sp * (fstr + 1)) hrBnd (by omega)]
                  exact hBN
                · rw [list_splice_getD_lt bs2 rvNew rOff ss (sp * (fstr + 1) + 1) hrBnd
                    (by omega)]
                  exact hBK
                · rw [decodeSbnAt_splice_disjoint bs2 rvNew rOff ss (sp * (fstr + 1) + 2 + ss)
                    maxLimbs hrBnd (by omega) (Or.inl (by omega)) hBCWf]
                  exact hBCDec
                have hu' : u < v2.toNat + 1 := hv21 ▸ hu
                by_cases heq : u = v2.toNat
                · subst heq; exact ⟨sbnSlotWf_splice_self bs2 rvNew rOff maxLimbs ss hssEq hrBnd
                    (by omega) hrvNewWf, by rw [decodeSbnAt_splice_self bs2 rvNew rOff maxLimbs ss
                    hssEq hrBnd (by omega) hrvNewWf, hrvNewDec, hlvDec]⟩
                · have hp := hBCoeffs u (by omega); have hd := slot_disj (sp * (fstr + 1) + 2)
                    (2 + u) (2 + v2.toNat) maxLimbs ss hssEq (by omega)
                  exact ⟨sbnSlotWf_splice_disjoint bs2 rvNew rOff ss _ maxLimbs hrBnd (by omega) hd
                    hp.1, by rw [decodeSbnAt_splice_disjoint bs2 rvNew rOff ss _ maxLimbs hrBnd
                    (by omega) hd hp.1]; exact hp.2⟩
  · intro hv2NotCond; have hv2Eq : v2.toNat = nVars := by have := ult_false_ge hv2NotCond; omega
    refine hExit bs2 m2 hbs2Len hm2 hBPreWf hBPreDec hBN hBK (fun k hk => ?_) hBCDec
      (fun u hu => (hBCoeffs u (by omega)).2)
    match k with
    | 0 => simpa using hBDiv
    | 1 => simpa [Nat.one_mul] using hBCWf
    | u + 2 => rw [show u + 2 = 2 + u by omega]; exact (hBCoeffs u (by omega)).1

private theorem lia_branch_bn_push_and_finish {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (hAddS : Γ.Has "sbn_add_signed" sbnAddSignedSpec)
    {cert mPtr facts bstack tmp0Ptr tmp1Ptr oneSlotPtr tmp3Ptr cSlotPtr : BitVec 64}
    {cs msJ fs fsJ bs t0J t1J t2 t3J : List (BitVec 64)} {R : Mem 64 → Prop} {mJ : Mem 64}
    {nVars nFacts maxFacts sp maxDepth maxLimbs ss fstr tstr : Nat}
    {nVarsBv nfBv spBv maxLimbsBv ssBv fstrBv dstBv : BitVec 64}
    (hmsJLen : msJ.length = 16) (hnvEq : nVarsBv.toNat = nVars) (hnvLe : nVars ≤ 4096)
    (hml1 : 1 ≤ maxLimbs) (hml64 : maxLimbs ≤ 64) (hmlBv : maxLimbsBv.toNat = maxLimbs)
    (hssEq : ss = maxLimbs + 2) (hssBv : ssBv.toNat = ss)
    (hfstrEq : fstr = 1 + (nVars + 2) * ss) (hfstrBv : fstrBv.toNat = fstr)
    (hnfLt : nFacts < maxFacts) (hmfLe : maxFacts ≤ 4096) (hspLt : sp < maxDepth)
    (hmdLe : maxDepth ≤ 256) (hnfBv : nfBv.toNat = nFacts) (hspBv : spBv.toNat = sp)
    (hdstEq : dstBv.toNat = nFacts * fstr)
    (hcSlotEq : cSlotPtr = facts + BitVec.ofNat 64 (8 * (nFacts * fstr + 1 + ss)))
    (hfsLen : fs.length = maxFacts * fstr) (hfsJLen : fsJ.length = fs.length)
    (hbsLen : bs.length = maxDepth * (fstr + 1)) (htstrLo : ss ≤ tstr) (htstrHi : tstr ≤ 132)
    (ht0JL : t0J.length = tstr) (ht1JL : t1J.length = tstr) (ht2L : t2.length = tstr)
    (hJNewWf : bnFactSlotsWf fsJ nVars maxLimbs ss fstr nFacts)
    (hBsWf : ∀ j, j < sp → bnFrameSlotsWf bs nVars maxLimbs ss fstr j)
    (hmJ : (array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 facts fsJ ⋆ array64 bstack bs ⋆
      array64 tmp0Ptr t0J ⋆ array64 tmp1Ptr t1J ⋆ array64 oneSlotPtr t2 ⋆ array64 tmp3Ptr t3J ⋆
      R) mJ)
    (hFail : ∀ bs' t0' t1' t2' m', bs'.length = bs.length → t0'.length = tstr → t1'.length = tstr →
      t2'.length = tstr → (array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 facts fsJ ⋆ array64 bstack
      bs' ⋆ array64 tmp0Ptr t0' ⋆ array64 tmp1Ptr t1' ⋆ array64 oneSlotPtr t2' ⋆ array64 tmp3Ptr
      t3J ⋆ R) m' → Q (0#64, ()) m')
    (hDone : ∀ mp2 bsF t0' t1' t2' mm2, mp2.length = 16 → bsF.length = bs.length →
      t0'.length = tstr → t1'.length = tstr → t2'.length = tstr → (array64 cert cs ⋆ array64 mPtr
      mp2 ⋆ array64 facts fsJ ⋆ array64 bstack bsF ⋆ array64 tmp0Ptr t0' ⋆ array64 tmp1Ptr t1' ⋆
      array64 oneSlotPtr t2' ⋆ array64 tmp3Ptr t3J ⋆ R) mm2 → mp2 = (msJ.set 1 (nfBv + 1#64)).set
      3 (spBv + 1#64) → (∀ j, j < sp → bnFrameSlotsWf bsF nVars maxLimbs ss fstr j) → (∀ j, j < sp →
      decodeBnFrame bsF nVars ss fstr j = decodeBnFrame bs nVars ss fstr j) →
      (bsF.getD (sp * (fstr + 1)) 0#64).toNat = nFacts → bsF.getD (sp * (fstr + 1) + 1) 0#64 =
      0#64 → bnFrameSlotsWf bsF nVars maxLimbs ss fstr sp → decodeSbnAt bsF (sp * (fstr + 1) + 2 +
      ss) = 1 - decodeSbnAt fsJ (nFacts * fstr + 1 + ss) → (∀ u, u < nVars → decodeSbnAt bsF
      (sp * (fstr + 1) + 2 + (2 + u) * ss) = -decodeSbnAt fsJ (nFacts * fstr + 1 + (2 + u) * ss)) →
      Q (1#64, ()) mm2) :
    wp Γ Q X (op2 (OpCode.add i64) (Arg.var fstrBv) (Arg.imm 1) fun fstr1 =>
      op2 (OpCode.mul i64) (Arg.var spBv) (Arg.var fstr1.fst) fun bbase =>
      stIdx (Arg.var bstack) (Arg.var bbase.fst) (Arg.var nfBv)
      (op2 (OpCode.add i64) (Arg.var bbase.fst) (Arg.imm 1) fun b1 =>
      stIdx (Arg.var bstack) (Arg.var b1.fst) (Arg.imm 0)
      (op2 (OpCode.add i64) (Arg.var bbase.fst) (Arg.imm 2) fun b2 =>
      stIdx (Arg.var bstack) (Arg.var b2.fst) (Arg.imm 0)
      (op2 (OpCode.add i64) (Arg.var bbase.fst) (Arg.imm 3) fun b3 =>
      stIdx (Arg.var bstack) (Arg.var b3.fst) (Arg.imm 0)
      (idxPtr (Arg.var bstack) (Arg.var bbase.fst) fun p1 => idxPtr (Arg.var p1.fst) (Arg.imm 2)
        fun p2 => idxPtr (Arg.var p2.fst) (Arg.var ssBv) fun rc =>
      sbnNegCopyExpr cSlotPtr tmp1Ptr (stIdx (Arg.var oneSlotPtr) (Arg.imm 0) (Arg.imm 0)
      (stIdx (Arg.var oneSlotPtr) (Arg.imm 1) (Arg.imm 1) (stIdx (Arg.var oneSlotPtr) (Arg.imm 2)
        (Arg.imm 1) (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_add_signed"
          (Arg.var tmp1Ptr, Arg.var oneSlotPtr, Arg.var rc.fst, Arg.var tmp0Ptr,
            Arg.var maxLimbsBv, ()) fun rAdd => failIf CmpOp.eq (Arg.var rAdd.fst) (Arg.imm 0)
        (Expr.group (sig := [[i64]]) (fun Jv2 => Blocks.cons (fun pv2 => cmp2 CmpOp.ult
          (Arg.var pv2.fst) (Arg.var nVarsBv) fun pc => Expr.jnz (Arg.var pc.fst) (slotPtr
            (Arg.var facts) (Arg.var dstBv) (Arg.imm 1) (Arg.var pv2.fst) (Arg.var ssBv) fun lv =>
          slotPtr (Arg.var bstack) (Arg.var bbase.fst) (Arg.imm 2) (Arg.var pv2.fst) (Arg.var ssBv)
            fun rv => sbnNegCopyExpr lv.fst rv.fst (op2 (OpCode.add i64) (Arg.var pv2.fst)
            (Arg.imm 1) fun pv2N => Expr.jump Jv2.fst (Arg.var pv2N.fst, ())))
          (idxPtr (Arg.var mPtr) (Arg.imm 1) fun m1p => op2 (OpCode.add i64) (Arg.var nfBv)
            (Arg.imm 1) fun nf1 => Expr.store (t := i64) (Arg.var nf1.fst) (Arg.var m1p.fst)
          (idxPtr (Arg.var mPtr) (Arg.imm 3) fun m3p => op2 (OpCode.add i64) (Arg.var spBv)
            (Arg.imm 1) fun sp1 => Expr.store (t := i64) (Arg.var sp1.fst) (Arg.var m3p.fst)
          (Expr.ret (Arg.imm (t := i64) 1, ()))))) Blocks.nil)
        fun Jv2 => Expr.jump Jv2.fst (Arg.imm 0, ()))))))))))) mJ := by
  refine lia_branch_bn_push_hdr hCopy hAddS (tmp0Ptr := tmp0Ptr) (tmp1Ptr := tmp1Ptr)
    (oneSlotPtr := oneSlotPtr) (R := array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 tmp3Ptr t3J ⋆ R)
    (fsJ := fsJ) (bs := bs) (t0 := t0J) (t1 := t1J) (t2 := t2) (mJ := mJ) (nfBv := nfBv)
    (spBv := spBv) (maxLimbsBv := maxLimbsBv) (ssBv := ssBv) (fstrBv := fstrBv)
    (cSlotPtr := cSlotPtr) hnvLe hml1 hml64 hmlBv hssEq hssBv hfstrEq hfstrBv hnfLt hmfLe hspLt
    hmdLe hspBv hcSlotEq (by rw [hfsJLen, hfsLen]) hbsLen htstrLo htstrHi ht0JL ht1JL ht2L hJNewWf
    hBsWf (br_sep_after_in hmJ) (fun bs' t0' t1' t2' m' hbl h0 h1 h2 hm' =>
      hFail bs' t0' t1' t2' m' hbl h0 h1 h2 (br_sep_after_fail hm')) ?_
  intro bbaseBv bs5 t0' t1' t2' m8 hbbaseEq hbs5Len ht0'L ht1'L ht2'L hm8
    hbs5PreWf hbs5PreDec hbs5N hbs5K hbs5DivWf hbs5CWf hbs5CDec
  refine lia_branch_bn_neg_loop hCopy (R := array64 cert cs ⋆ array64 mPtr msJ ⋆
      array64 tmp0Ptr t0' ⋆ array64 tmp1Ptr t1' ⋆ array64 oneSlotPtr t2' ⋆ array64 tmp3Ptr t3J ⋆ R)
    (bs0 := bs) (bs5 := bs5) (nVarsBv := nVarsBv) (nfBv := nfBv) (dstBv := dstBv) (ssBv := ssBv)
    (bbaseBv := bbaseBv) hnvEq hnvLe hml1 hml64 hssEq hssBv hfstrEq hnfLt hmfLe hspLt hmdLe hdstEq
    hbbaseEq (by rw [hfsJLen, hfsLen]) hbsLen hbs5Len hJNewWf hbs5PreWf hbs5PreDec hbs5N hbs5K
    hbs5DivWf hbs5CWf hbs5CDec (br_sep_after_neg hm8) ?_
  intro bsF mF hbsFLen hmF hBFPreWf hBFPreDec hBFN hBFK hBFSpWf hBFCDec hBFNeg
  sym =>
    fsteps
    · tactic =>
        rename_i mm1 mp1 mp1Eq hmp1 hmm1 mm2 mp2 mp2Eq hmp2 hmm2
        simp only [show (8 : Nat) / 8 = 1 from rfl,
          show (24 : Nat) / 8 = 3 from rfl] at mp1Eq mp2Eq
        have hmp2Eq : mp2 = (msJ.set 1 (nfBv + 1#64)).set 3 (spBv + 1#64) := by rw [mp2Eq, mp1Eq]
        exact hDone mp2 bsF t0' t1' t2' mm2 (by omega) hbsFLen ht0'L ht1'L ht2'L
          (br_sep_after_done hmm2) hmp2Eq hBFPreWf hBFPreDec
          (by rw [hBFN]; exact hnfBv) hBFK hBFSpWf (by omega) hBFNeg

/-- WP soundness of `lia_branch_bn`. -/
public theorem lia_branch_bn_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (hRead : Γ.Has "sbn_read" sbnReadSpec)
    (hAddS : Γ.Has "sbn_add_signed" sbnAddSignedSpec) :
    ∀ xs m Q X, liaBranchBnSpec xs m Q X → Func.wp Γ lia_branch_bn_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, bstack, tmp, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, bs, ts, R, hcwords, hcsLt, hcfg, hnfLe, hspLe, hoffLe,
      hfsLen, hbsLen, htsLen, hFsWf, hBsWf, hm, hQ⟩
  rcases hcfg with ⟨hmsLen, hml1, hml64, hnvLe, hmfLe, hmdLe, hmf1, hmd1,
    hssEq, hfstrEq, hcapEq, hastrEq⟩
  let nVars := (ms.getD 0 0#64).toNat; let nFacts := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat; let sp := (ms.getD 3 0#64).toNat
  let maxDepth := (ms.getD 4 0#64).toNat; let maxLimbs := (ms.getD 5 0#64).toNat
  let ss := (ms.getD 6 0#64).toNat; let fstr := (ms.getD 7 0#64).toNat
  let cap := (ms.getD 8 0#64).toNat; let tstr := cap + 2
  have ⟨hssHi, _, hmaxFBnd, hmaxBBnd, h2ssLe⟩ := bn_idx_bounds nVars maxFacts maxDepth maxLimbs ss
    fstr hnvLe hmfLe hmdLe hml64 hssEq hfstrEq
  have hmsG (k n : Nat) (heq : k = n) (hn : n < 16) (h : k < ms.length := by omega) :
      ms[k]'h = ms.getD n 0#64 := by subst heq; simp [List.getD_eq_getElem?_getD, hmsLen, hn]
  have hms0 := hmsG 0 0 rfl (by decide); have hms1 := hmsG (8 / 8) 1 rfl (by decide)
  have hms2 := hmsG (16 / 8) 2 rfl (by decide); have hms3 := hmsG (24 / 8) 3 rfl (by decide)
  have hms4 := hmsG (32 / 8) 4 rfl (by decide); have hms5 := hmsG (40 / 8) 5 rfl (by decide)
  have hms6 := hmsG (48 / 8) 6 rfl (by decide); have hms7 := hmsG (56 / 8) 7 rfl (by decide)
  have hms8 := hmsG (64 / 8) 8 rfl (by decide)
  have hFail0 : ∀ (ms' fs' bs' ts' : List (BitVec 64)) (m' : Mem 64), ms'.length = 16 →
      fs'.length = fs.length → bs'.length = bs.length → ts'.length = ts.length → (array64 cert cs ⋆
        array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 bstack bs' ⋆ array64 tmp ts' ⋆ R) m' →
      Q (0#64, ()) m' := fun ms' fs' bs' ts' m' hml hfl hbl htl hm' =>
    hQ 0#64 ms' fs' bs' ts' m' (Or.inl rfl) hml hfl hbl htl hm' (fun h => absurd h (by decide))
  unfold Func.wp lia_branch_bn_body
  sym =>
    fsteps
    · tactic => exact hFail0 ms fs bs ts m hmsLen rfl rfl rfl hm
    · tactic => exact hFail0 ms fs bs ts m hmsLen rfl rfl rfl hm
    · tactic =>
        have hcNf : ¬ (ms[16 / 8]'(by omega)).toNat ≤ (ms[8 / 8]'(by omega)).toNat := by assumption
        have hcSp : ¬ (ms[32 / 8]'(by omega)).toNat ≤ (ms[24 / 8]'(by omega)).toNat := by assumption
        have hnfLt : nFacts < maxFacts := by
          rw [hms1, hms2] at hcNf; dsimp only [nFacts, maxFacts]; omega
        have hspLt : sp < maxDepth := by rw [hms3, hms4] at hcSp; dsimp [sp, maxDepth]; omega
        rw [hms0, hms1, hms3, hms5, hms6, hms7, hms8]
        have hdstLt32 : nFacts * fstr < 2 ^ 32 := Nat.lt_of_le_of_lt
          (Nat.mul_le_mul (show nFacts ≤ maxFacts by omega) (Nat.le_refl fstr)) hmaxFBnd
        have hdstEq : (ms.getD 1 0#64 * ms.getD 7 0#64).toNat = nFacts * fstr := by
          rw [BitVec.toNat_mul, Nat.mod_eq_of_lt]; exact Nat.lt_trans hdstLt32 (by decide)
        have hdstBnd : nFacts * fstr + fstr ≤ fs.length := by
          rw [hfsLen]; exact idx_mul_add_le nFacts maxFacts fstr hnfLt
        generalize hdstV : ms.getD 1 0#64 * ms.getD 7 0#64 = dstBv at hdstEq ⊢
        obtain ⟨hd0, _, hd1, hd2⟩ := bv_mul8_div8 hdstEq (by
          have := Nat.mul_le_mul (show nFacts ≤ maxFacts by omega) (Nat.le_refl fstr); omega)
        sym =>
          fsteps_nogrp
          · tactic =>
              rename_i m1 fs1 fs1Eq hfs1 hm1 m2 fs2 fs2Eq hfs2 hm2 m3 fs3 fs3Eq hfs3 hm3
              have hfs3Len : fs3.length = fs.length := by omega
              have hfs3Eq : fs3 = ((fs.set (nFacts * fstr) 0#64).set (nFacts * fstr + 1) 0#64).set
                  (nFacts * fstr + 2) 0#64 := by rw [fs3Eq, fs2Eq, fs1Eq, hd0, hd1, hd2]
              have hfs3Pre : ∀ i, i < nFacts → bnFactSlotsWf fs3 nVars maxLimbs ss fstr i ∧
                  decodeBnFact fs3 nVars ss fstr i = decodeBnFact fs nVars ss fstr i :=
                fun i hi => by
                  have hleN := Nat.mul_le_mul_right fstr (show i + 1 ≤ nFacts by omega)
                  rw [Nat.succ_mul] at hleN
                  have hleM0 := Nat.mul_le_mul_right fstr (show i + 1 ≤ maxFacts by omega)
                  have heq : ∀ k, k < fstr →
                      fs3.getD (i * fstr + k) 0#64 = fs.getD (i * fstr + k) 0#64 := by
                    intro k hk
                    have hlt : i * fstr + k < nFacts * fstr :=
                      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (i * fstr)) hleN
                    have hltFs : i * fstr + k < fs.length := hfsLen ▸
                      Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_right fstr (Nat.le_of_lt hnfLt))
                    rw [hfs3Eq, getD_set_ne_lt (by simp [hltFs]) (by omega),
                      getD_set_ne_lt (by simp [hltFs]) (by omega),
                      getD_set_ne_lt hltFs (by omega)]
                  exact ⟨bnFactSlotsWf_of_eq_region fs fs3 nVars maxLimbs ss fstr i hssEq hfstrEq
                    (by rw [hfs3Len, hfsLen]; exact hleM0) heq (hFsWf i hi),
                    decodeBnFact_of_eq_region fs fs3 nVars maxLimbs ss fstr i hssEq hfstrEq
                    (by rw [hfs3Len, hfsLen]; exact hleM0) heq (hFsWf i hi)⟩
              have hfstrGe : 1 + 2 * ss ≤ fstr := by dsimp only [nVars, ss, fstr] at h2ssLe ⊢; omega
              have hfs3K : fs3.getD (nFacts * fstr) 0#64 = 0#64 := by
                rw [hfs3Eq, getD_set_ne_lt (by simp; omega) (by omega),
                  getD_set_ne_lt (by simp; omega) (by omega), getD_set_self_lt (by omega)]
              have hfs3DivWf : sbnSlotWf fs3 (nFacts * fstr + 1) maxLimbs := by
                apply sbnSlotWf_of_zero_hdr fs3 (nFacts * fstr + 1) maxLimbs (by omega)
                · rw [hfs3Eq, getD_set_ne_lt (by simp; omega) (by omega),
                    getD_set_self_lt (by simp; omega)]
                · rw [hfs3Eq, getD_set_self_lt (by simp; omega)]
              let cOff := nFacts * fstr + 1 + ss; have hcBnd : cOff + ss ≤ fs3.length := by omega
              let cSlotPtr := facts + dstBv * (8 : BitVec 64) + (1 : BitVec 64) * (8 : BitVec 64) +
                ms.getD 6 0#64 * (8 : BitVec 64)
              have hcSlotEq : cSlotPtr = facts + BitVec.ofNat 64 (8 * cOff) :=
                ptr_off_add3 facts dstBv (1 : BitVec 64) (ms.getD 6 0#64) (nFacts * fstr) 1 ss
                  hdstEq rfl rfl (by omega)
              let cSl := (fs3.drop cOff).take ss; have hcSlLen : cSl.length = ss :=
                take_drop_len hcBnd
              have hm3Sl : (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 cSlotPtr cSl ⋆
                  (sliceRest facts fs3 cOff ss ⋆ array64 bstack bs ⋆ array64 tmp ts ⋆ R)) m3 := by
                have h1 := sep_slice_out_at (m := m3) (sl := cSl) hcBnd hcSlotEq
                  (R := array64 cert cs ⋆ array64 mPtr ms ⋆ array64 bstack bs ⋆ array64 tmp ts ⋆ R)
                  (br_sep_wp_c_prep hm3)
                exact br_sep_wp_c_out h1
              clear hm3 hm2 hm1 hm; apply wp_call_of_spec; apply hRead
              dsimp only [vals, Tup.map]
              rw [arg_val_var, arg_val_var, arg_val_var, arg_val_var, arg_val_var]
              dsimp only [sbnReadSpec]
              refine ⟨cs, ms, cSl, sliceRest facts fs3 cOff ss ⋆ array64 bstack bs ⋆
                array64 tmp ts ⋆ R, hcwords, hcsLt, hmsLen, hoffLe, hml1, hml64,
                by rw [hcSlLen]; omega, by omega, hm3Sl, ?_⟩
              intro r1 ms1 cSl' m4 hr1 hms1Len hcSl'Len hm4 hok1
              let fs4 := fs3.take cOff ++ cSl' ++ fs3.drop (cOff + ss)
              have hfs4Len : fs4.length = fs.length := by
                rw [list_splice_length fs3 cSl' cOff ss hcBnd (by omega)]; exact hfs3Len
              have hm4Re : (array64 cert cs ⋆ array64 mPtr ms1 ⋆ array64 facts fs4 ⋆
                  array64 bstack bs ⋆ array64 tmp ts ⋆ R) m4 := by
                have h1 := sep_slice_in_at (m := m4) (ys := cSl') hcBnd (by omega) hcSlotEq
                  (R := array64 cert cs ⋆ array64 mPtr ms1 ⋆ array64 bstack bs ⋆ array64 tmp ts ⋆
                    R) (br_sep_wp_c_in hm4)
                exact br_sep_wp_c_done h1
              clear hm4; have hms1_10 : ms1[80 / 8]'(by omega) = ms1.getD 10 0#64 := by
                simp [List.getD_eq_getElem?_getD, hms1Len]
              sym =>
                fsteps_nogrp
                · tactic => exact hFail0 ms1 fs4 bs ts m4 hms1Len hfs4Len rfl rfl hm4Re
                · tactic => exact hFail0 ms1 fs4 bs ts m4 hms1Len hfs4Len rfl rfl hm4Re
                · tactic =>
                    rename_i m5 ms2 ms2Eq hms2Len hm5
                    exact hFail0 ms2 fs4 bs ts m5 (by omega) hfs4Len rfl rfl
                      (br_sep_wp_m_fail hm5)
                · tactic =>
                    rename_i hr1Ne hcOff m5 ms2 ms2Eq hms2Len hm5
                    have ⟨hms1Same, hms1OffGt, hms1OffLe, hcSl'Wf⟩ := hok1 (hr1.resolve_left hr1Ne)
                    have hoff1Lt : (ms1.getD 10 0#64).toNat < cs.length := by
                      rw [hms1_10, hcwords] at hcOff; omega
                    have hoff1Lt58 : (ms1.getD 10 0#64).toNat < 2 ^ 58 := Nat.lt_trans hoff1Lt hcsLt
                    have hms2Eq : ms2 = ms1.set 10 (ms1.getD 10 0#64 + 1#64) := by
                      rw [ms2Eq, hms1_10]
                    have hms2Same : ∀ k, k < 16 → k ≠ 10 → ms2.getD k 0#64 = ms.getD k 0#64 :=
                      fun k hk hne => by
                        rw [hms2Eq, getD_set_ne_lt (by omega) (Ne.symm hne)]
                        exact hms1Same k hk hne
                    have hms2Off : (ms2.getD 10 0#64).toNat = (ms1.getD 10 0#64).toNat + 1 := by
                      rw [hms2Eq, getD_set_self_lt (by omega)]; exact bv64_add1_toNat _ (by omega)
                    have hKeep := bnFact_splice_keep fs fs3 cSl' nVars maxLimbs ss fstr nFacts
                      cOff ss hssEq hfstrEq hcBnd (by omega) (by omega)
                      (fun i hi => (hfs3Pre i hi).1) (fun i hi => (hfs3Pre i hi).2)
                    refine lia_branch_bn_zero_loop (R := array64 cert cs ⋆ array64 mPtr ms2 ⋆
                        array64 bstack bs ⋆ array64 tmp ts ⋆ R) (fs0 := fs) (fs4 := fs4)
                      (nVarsBv := ms.getD 0 0#64) (dstBv := dstBv) (ssBv := ms.getD 6 0#64) rfl
                      hnvLe hml1 hml64 hssEq rfl hfstrEq hnfLt hmfLe hdstEq hfsLen hfs4Len hKeep.1
                      hKeep.2 (by rw [list_splice_getD_lt fs3 cSl' cOff ss (nFacts * fstr) hcBnd
                        (by omega)]; exact hfs3K) (sbnSlotWf_splice_disjoint fs3 cSl' cOff ss
                        (nFacts * fstr + 1) maxLimbs hcBnd (by omega) (Or.inl (by omega)) hfs3DivWf)
                      (sbnSlotWf_splice_self fs3 cSl' cOff maxLimbs ss hssEq hcBnd (by omega)
                        hcSl'Wf) (br_sep_wp_zloop hm5) ?_
                    intro fsV mV hfsVLen hmV hVPreWf hVPreDec hVk hVNewWf
                    let tsBv := ms.getD 8 0#64 + (2 : BitVec 64)
                    have htsBv : tsBv.toNat = tstr := bv64_add_k_toNat _ 2 (by omega)
                    have htstrLe : tstr ≤ 132 := by dsimp only [tstr, cap]; omega
                    have hkts : ∀ k ≤ 3, (BitVec.ofNat 64 k * tsBv).toNat = k * tstr :=
                      fun k hk => by
                      have hkm := Nat.mul_le_mul hk htstrLe
                      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, htsBv,
                        Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
                        Nat.mod_eq_of_lt (show k * tstr < 2 ^ 64 by omega)]
                    let tmp1Ptr := tmp + tsBv * (8 : BitVec 64)
                    let oneSlotPtr := tmp + (2 : BitVec 64) * tsBv * (8 : BitVec 64)
                    let tmp3Ptr := tmp + (3 : BitVec 64) * tsBv * (8 : BitVec 64)
                    have htmp1Eq := ptr_off_add1 tmp tsBv tstr htsBv (by omega)
                    have honeEq := ptr_off_add1 tmp ((2 : BitVec 64) * tsBv) (2 * tstr)
                      (hkts 2 (by omega)) (by omega)
                    have htmp3Eq := ptr_off_add1 tmp ((3 : BitVec 64) * tsBv) (3 * tstr)
                      (hkts 3 (by omega)) (by omega)
                    obtain ⟨t0, t1, t2, t3, t4, t5, ht0L, ht1L, ht2L, ht3L, ht4L, ht5L, hmV6⟩ :=
                      bn_tmp_split6_sep (m := mV) htsLen (R := array64 cert cs ⋆ array64 mPtr ms2 ⋆
                        array64 facts fsV ⋆ array64 bstack bs ⋆ R) (br_sep_wp_tmp_in hmV)
                    clear hmV; let T45 := array64 (tmp + BitVec.ofNat 64 (8 * (4 * tstr))) t4 ⋆
                      array64 (tmp + BitVec.ofNat 64 (8 * (5 * tstr))) t5
                    have hmVSp : (array64 cert cs ⋆ array64 mPtr ms2 ⋆ array64 facts fsV ⋆
                        array64 tmp t0 ⋆ array64 tmp1Ptr t1 ⋆ array64 tmp3Ptr t3 ⋆
                        (array64 oneSlotPtr t2 ⋆ T45 ⋆ array64 bstack bs ⋆ R)) mV := by
                      dsimp only [tmp1Ptr, oneSlotPtr, tmp3Ptr, T45]
                      rw [htmp1Eq, honeEq, htmp3Eq]; exact br_sep_wp_tmp_split hmV6
                    clear hmV6; have hJoinFail : ∀ ms' fs' bs' t0' t1' t2' t3' m',
                        ms'.length = 16 → fs'.length = fs.length → bs'.length = bs.length →
                        t0'.length = tstr → t1'.length = tstr → t2'.length = tstr → t3'.length =
                          tstr → (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆
                          array64 bstack bs' ⋆ array64 tmp t0' ⋆ array64 tmp1Ptr t1' ⋆
                          array64 oneSlotPtr t2' ⋆ array64 tmp3Ptr t3' ⋆ T45 ⋆ R) m' →
                        Q (0#64, ()) m' := fun ms' fs' bs' t0' t1' t2' t3' m' hml hfl hbl h0 h1
                          h2 h3 hm' => by
                      dsimp only [tmp1Ptr, oneSlotPtr, tmp3Ptr, T45] at hm'
                      rw [htmp1Eq, honeEq, htmp3Eq] at hm'
                      have hsub := bn_tmp_rejoin6_sep (tmp := tmp) (m := m') h0 h1 h2 h3 ht4L ht5L
                        (R := array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆
                          array64 bstack bs' ⋆ R) (br_sep_wp_tmp_re hm')
                      exact hFail0 ms' fs' bs' (t0' ++ t1' ++ t2' ++ t3' ++ t4 ++ t5) m' hml hfl hbl
                        (by simp only [List.length_append, h0, h1, h2, h3, ht4L, ht5L, htsLen]
                            omega) (br_sep_wp_done_fin hsub)
                    refine lia_branch_bn_term_loop hCopy hRead hAddS (ms0 := ms) (ms2 := ms2)
                      (fs0 := fs) (fsV := fsV) (t0 := t0) (t1 := t1) (t3 := t3) (mV := mV)
                      (nVarsBv := ms.getD 0 0#64) (maxLimbsBv := ms.getD 5 0#64) (dstBv := dstBv)
                      (ssBv := ms.getD 6 0#64) hcwords hcsLt (by omega) hms2Same (by omega)
                      (by omega) rfl hnvLe hml1 hml64 rfl hssEq rfl hfstrEq hnfLt hmfLe hdstEq
                      hfsLen hfsVLen (by omega) (by omega) ht0L ht1L ht3L hVPreWf hVPreDec hVk
                      hVNewWf hmVSp (fun ms' fs' t0' t1' t3' m' hml hfl h0 h1 h3 hm' =>
                        hJoinFail ms' fs' bs t0' t1' t2 t3' m' hml hfl rfl h0 h1 ht2L h3
                          (br_sep_wp_tloop_fail hm')) ?_
                    intro msJ fsJ t0J t1J t3J mJ hmsJLen hfsJLen ht0JL ht1JL ht3JL hmJ
                      hmsJSame hoff0J hoffJLe hJPreWf hJPreDec hJk hJNewWf
                    clear hmVSp hm4Re hm3Sl; refine lia_branch_bn_push_and_finish hCopy hAddS
                      (tmp0Ptr := tmp) (tmp1Ptr := tmp1Ptr) (oneSlotPtr := oneSlotPtr)
                      (tmp3Ptr := tmp3Ptr) (cSlotPtr := cSlotPtr) (R := T45 ⋆ R) (msJ := msJ)
                      (fs := fs) (fsJ := fsJ) (bs := bs) (t0J := t0J) (t1J := t1J) (t2 := t2)
                      (t3J := t3J) (mJ := mJ) (nVarsBv := ms.getD 0 0#64) (nfBv := ms.getD 1 0#64)
                      (spBv := ms.getD 3 0#64) (maxLimbsBv := ms.getD 5 0#64)
                      (ssBv := ms.getD 6 0#64) (fstrBv := ms.getD 7 0#64) (dstBv := dstBv) hmsJLen
                      rfl hnvLe hml1 hml64 rfl hssEq rfl hfstrEq rfl hnfLt hmfLe hspLt hmdLe rfl rfl
                      hdstEq hcSlotEq hfsLen hfsJLen hbsLen (by omega) htstrLe ht0JL ht1JL ht2L
                      hJNewWf hBsWf (br_sep_wp_push_in hmJ)
                      (fun bs' t0' t1' t2' m' hbl h0 h1 h2 hm' =>
                        hJoinFail msJ fsJ bs' t0' t1' t2' t3J m' hmsJLen hfsJLen hbl h0 h1 h2 ht3JL
                          (br_sep_wp_push_fail hm')) ?_
                    intro mp2 bsF t0' t1' t2' mm2 hmp2Len hbsFLen ht0'L ht1'L ht2'L hmm2 hmp2Eq
                      hBFPreWf hBFPreDec hBFN hBFK hBFSpWf hBFCDec hBFNeg
                    dsimp only [tmp1Ptr, oneSlotPtr, tmp3Ptr, T45] at hmm2
                    rw [htmp1Eq, honeEq, htmp3Eq] at hmm2
                    have hmm2Re := bn_tmp_rejoin6_sep (tmp := tmp) (m := mm2) ht0'L ht1'L ht2'L
                      ht3JL ht4L ht5L (R := array64 cert cs ⋆ array64 mPtr mp2 ⋆ array64 facts fsJ ⋆
                      array64 bstack bsF ⋆ R) (br_sep_wp_done_re hmm2)
                    refine hQ 1#64 mp2 fsJ bsF (t0' ++ t1' ++ t2' ++ t3J ++ t4 ++ t5) mm2
                      (Or.inr rfl) hmp2Len hfsJLen hbsFLen (by simp only [List.length_append, ht0'L,
                        ht1'L, ht2'L, ht3JL, ht4L, ht5L, htsLen]; omega)
                      (br_sep_wp_done_fin hmm2Re) (fun _ => ?_)
                    have ⟨_, hCfg, hmp1, hmp3, hmp10⟩ := bn_meta_branch_set13 ms msJ hmsLen hmsJLen
                      (by omega) (by omega) hmsJSame
                    rw [← hmp2Eq] at hCfg hmp1 hmp3 hmp10
                    have hFsWf' : ∀ i < nFacts + 1, bnFactSlotsWf fsJ nVars maxLimbs ss fstr i :=
                      fun i hi => if h : i < nFacts then hJPreWf i h else by
                        rw [show i = nFacts by omega]; exact hJNewWf
                    have hBsWf' : ∀ j < sp + 1, bnFrameSlotsWf bsF nVars maxLimbs ss fstr j :=
                      fun j hj => if h : j < sp then hBFPreWf j h else by
                        rw [show j = sp by omega]; exact hBFSpWf
                    refine ⟨hCfg, hmp1, by omega, hmp3, by omega, by rw [hmp10]; exact hoff0J,
                      by rw [hmp10]; exact hoffJLe, hFsWf', hBsWf', fun hBsPre => ?_,
                      fun ctx hI => ?_⟩
                    · exact GrindScalarCoeff.bnBStackBounds_push bs bsF nVars ss fstr nFacts sp
                        hBFPreDec hBFN hBsPre
                    · rw [GrindScalarCoeff.bnSemInv_eq] at hI ⊢
                      rcases hCfg with ⟨_, hm0, hm2, hm4, hm5, hm6, hm7, hm8, hm9⟩
                      rw [hm0, hm2, hm4, hm5, hm6, hm7, hm8, hm9, hmp1, hmp3]
                      exact (GrindScalarCoeff.bigNum nVars maxFacts maxDepth maxLimbs ss fstr
                        (ms.getD 8 0#64).toNat (ms.getD 9 0#64).toNat).branch_rule_sem ctx fs fsJ
                        bs bsF nFacts sp hnfLt hspLt hJPreDec hBFPreDec hFsWf' hBsWf'
                        (by unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only; rw [hJk]; rfl)
                        (by unfold GrindScalarCoeff.bigNum decodeBnFrame; dsimp only; exact hBFN)
                        (by unfold GrindScalarCoeff.bigNum decodeBnFrame
                            dsimp only; rw [hBFK]; rfl)
                        (by unfold GrindScalarCoeff.bigNum decodeBnFrame decodeBnFact
                            dsimp only [fstr, ss] at hBFCDec ⊢; omega)
                        (by unfold GrindScalarCoeff.bigNum decodeBnFrame
                            simp only [List.length_map, List.length_range])
                        (fun u hu => by
                          have hu' : u < nVars := hu
                          unfold GrindScalarCoeff.bigNum decodeBnFrame decodeBnFact; dsimp only
                          simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                            List.getElem?_range hu', Option.map_some, Option.getD_some]
                          exact hBFNeg u hu')
                        hI

/-! ## 3. `lia_unsat_bn` Loop, Contradiction & Pop Helpers + WP Proof -/

private theorem lia_unsat_bn_zero_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {facts : BitVec 64} {fs : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {nVars maxFacts maxLimbs ss fstr idN : Nat} {nVarsBv baseBv ssBv : BitVec 64}
    {exitExpr : Expr Val Cont [i64]} (hnvEq : nVarsBv.toNat = nVars) (hnvLe : nVars ≤ 4096)
    (hml1 : 1 ≤ maxLimbs) (hml64 : maxLimbs ≤ 64) (hssEq : ss = maxLimbs + 2)
    (hssBv : ssBv.toNat = ss) (hfstrEq : fstr = 1 + (nVars + 2) * ss) (hidLt : idN < maxFacts)
    (hmfLe : maxFacts ≤ 4096) (hbaseEq : baseBv.toNat = idN * fstr)
    (hfsLen : fs.length = maxFacts * fstr) (hm1 : (array64 facts fs ⋆ R) m1)
    (hFail : Q (0#64, ()) m1) (hExit : (∀ u, u < nVars → fs.getD (idN * fstr + 1 + (2 + u) * ss +
      1) 0#64 = 0#64) → wp Γ Q X exitExpr m1) :
    wp Γ Q X (Expr.group (sig := [[i64]]) (fun Jv => Blocks.cons (fun pv =>
      cmp2 CmpOp.ult (Arg.var pv.fst) (Arg.var nVarsBv) fun pc => Expr.jnz (Arg.var pc.fst)
        (slotPtr (Arg.var facts) (Arg.var baseBv) (Arg.imm 1) (Arg.var pv.fst) (Arg.var ssBv)
          fun vs => ldIdx (Arg.var vs.fst) (Arg.imm 1) fun ld1 => failIf CmpOp.ne (Arg.var ld1)
          (Arg.imm 0) (op2 (OpCode.add i64) (Arg.var pv.fst) (Arg.imm 1) fun pvN =>
          Expr.jump Jv.fst (Arg.var pvN.fst, ()))) exitExpr) Blocks.nil)
      fun Jv => Expr.jump Jv.fst (Arg.imm 0, ())) m1 := by
  have ⟨hssHi, _, hmaxBnd, _, _⟩ := bn_idx_bounds nVars maxFacts 1 maxLimbs ss fstr hnvLe hmfLe
    (by omega) hml64 hssEq hfstrEq
  have hbaseBnd : idN * fstr + fstr ≤ fs.length := by
    rw [hfsLen]; exact idx_mul_add_le idN maxFacts fstr hidLt
  let I_v : BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨v, ()⟩ mV =>
    mV = m1 ∧ v.toNat ≤ nVars ∧
      ∀ u, u < v.toNat → fs.getD (idN * fstr + 1 + (2 + u) * ss + 1) 0#64 = 0#64
  refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_v
    (fun Jv hJv => hJv (0#64, ()) m1
      ⟨rfl, Nat.zero_le _, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  rintro Jv ⟨v, ⟨⟩⟩ mV ⟨hmV, hvLe, hVZero⟩ hVRec; subst hmV; dsimp only [Blocks.get, id_eq]
  change (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 v nVarsBv = true → _) ∧
    (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 v nVarsBv = false → _)
  constructor
  · intro hvCond
    have hvLt : v.toNat < nVars := by have := ult_true_lt hvCond; omega
    let slotOff := idN * fstr + 1 + (2 + v.toNat) * ss
    have hmulV := slot_mul_le v.toNat nVars ss hvLt
    have hslotBnd : slotOff + ss ≤ fs.length := by omega
    have h2vSs := mul_2add_ss_toNat v ssBv ss (by omega) hssHi hssBv
    have hvsAddr := ptr_off_add3 facts baseBv (1 : BitVec 64) (((2 : BitVec 64) + v) * ssBv)
      (idN * fstr) 1 ((2 + v.toNat) * ss) hbaseEq rfl h2vSs (by omega)
    let sl := (fs.drop slotOff).take ss; have hslLen : sl.length = ss := take_drop_len hslotBnd
    have hmSl : (array64 (facts + baseBv * (8 : BitVec 64) + (1 : BitVec 64) * (8 : BitVec 64) +
        ((2 : BitVec 64) + v) * ssBv * (8 : BitVec 64)) sl ⋆ sliceRest facts fs slotOff ss ⋆ R)
        mV := by
      have h1 := sep_slice_out_at (m := mV) (sl := sl) hslotBnd hvsAddr hm1
      exact sep_assoc_l3 h1
    clear hm1
    have hv1 : (v + 1#64).toNat = v.toNat + 1 := bv64_add1_toNat v (by omega)
    have hStepSlot : ∀ (vsP : BitVec 64), (array64 vsP sl ⋆ sliceRest facts fs slotOff ss ⋆ R) mV →
        wp Γ Q X (ldIdx (Arg.var vsP) (Arg.imm 1) fun ld1 => failIf CmpOp.ne (Arg.var ld1)
          (Arg.imm 0) (op2 (OpCode.add i64) (Arg.var v) (Arg.imm 1) fun pvN =>
            Expr.jump Jv (Arg.var pvN.fst, ()))) mV := fun vsP hmVs => by
      sym =>
        fsteps_nogrp
        · tactic => exact Nat.sub_lt_sub_left hvLt (hv1 ▸ Nat.lt_succ_self _)
        · tactic =>
            have h0 : sl[8 / 8]'(by omega) = 0#64 := by assumption
            have hfs1 : fs.getD (slotOff + 1) 0#64 = 0#64 := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show slotOff + 1 <
                fs.length by omega), Option.getD_some, sl, List.getElem_take, List.getElem_drop]
                at h0 ⊢; exact h0
            refine ⟨rfl, hv1 ▸ hvLt, fun u hu => ?_⟩
            have hu' : u < v.toNat + 1 := hv1 ▸ hu
            by_cases heq : u = v.toNat
            · subst heq; exact hfs1
            · exact hVZero u (by omega)
    sym =>
      fsteps_nogrp
      · tactic => exact hStepSlot _ hmSl
  · intro hvNotCond
    have hvEq : v.toNat = nVars := by have := ult_false_ge hvNotCond; omega
    exact hExit (fun u hu => hVZero u (by omega))

private theorem lia_unsat_bn_contra {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    {facts tmp dPtr cPtr tmp1Ptr kind : BitVec 64} {fs ts : List (BitVec 64)} {R : Mem 64 → Prop}
    {m1 : Mem 64} {nVars maxFacts maxLimbs ss fstr cap idN : Nat} {Jend : Cont []}
    (hnvLe : nVars ≤ 4096) (hml1 : 1 ≤ maxLimbs) (hml64 : maxLimbs ≤ 64)
    (hssEq : ss = maxLimbs + 2) (hfstrEq : fstr = 1 + (nVars + 2) * ss)
    (hcapEq : cap = 2 * maxLimbs + 2) (hidLt : idN < maxFacts) (_hmfLe : maxFacts ≤ 4096)
    (hfsLen : fs.length = maxFacts * fstr) (htsLen : ts.length = 6 * (cap + 2))
    (hdAddr : dPtr = facts + BitVec.ofNat 64 (8 * (idN * fstr + 1)))
    (hcAddr : cPtr = facts + BitVec.ofNat 64 (8 * (idN * fstr + 1 + ss)))
    (htmp1Eq : tmp1Ptr = tmp + BitVec.ofNat 64 (8 * (cap + 2)))
    (hDWf : sbnSlotWf fs (idN * fstr + 1) maxLimbs)
    (hCWf : sbnSlotWf fs (idN * fstr + 1 + ss) maxLimbs)
    (hFactKind : (decodeBnFact fs nVars ss fstr idN).kind = kind.toNat)
    (hCoeffsZero : ∀ u (hu : u < (decodeBnFact fs nVars ss fstr idN).coeffs.length),
      (decodeBnFact fs nVars ss fstr idN).coeffs[u]'hu = 0)
    (hm1 : (array64 facts fs ⋆ array64 tmp ts ⋆ R) m1)
    (hFail : ∀ ts' m', ts'.length = ts.length → (array64 facts fs ⋆ array64 tmp ts' ⋆ R) m' →
      Q (0#64, ()) m')
    (hJend : ∀ ts' mJ, ts'.length = ts.length → (array64 facts fs ⋆ array64 tmp ts' ⋆ R) mJ →
      (∀ ctx, ¬ (decodeBnFact fs nVars ss fstr idN).holds ctx) → Jend () mJ) :
    wp Γ Q X (cmp2 CmpOp.eq (Arg.var kind) (Arg.imm 0) fun k0 => Expr.jnz (Arg.var k0.fst)
      (ldIdx (Arg.var cPtr) (Arg.imm 0) fun c0v => failIf CmpOp.ne (Arg.var c0v) (Arg.imm 0)
      (ldIdx (Arg.var cPtr) (Arg.imm 1) fun c1v => failIf CmpOp.eq (Arg.var c1v) (Arg.imm 0)
        (Expr.jump Jend ())))
      (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump Jend ()) Blocks.nil)
        fun Jend1 => cmp2 CmpOp.eq (Arg.var kind) (Arg.imm 1) fun k1 =>
        Expr.jnz (Arg.var k1.fst) (ldIdx (Arg.var cPtr) (Arg.imm 1) fun c1v =>
          failIf CmpOp.eq (Arg.var c1v) (Arg.imm 0) (Expr.jump Jend1.fst ()))
          (cmp2 CmpOp.eq (Arg.var kind) (Arg.imm 2) fun k2 => Expr.jnz (Arg.var k2.fst)
            (ldIdx (Arg.var dPtr) (Arg.imm 0) fun d0v => failIf CmpOp.ne (Arg.var d0v) (Arg.imm 0)
            (ldIdx (Arg.var dPtr) (Arg.imm 1) fun d1v => failIf CmpOp.eq (Arg.var d1v) (Arg.imm 0)
            (ldIdx (Arg.var cPtr) (Arg.imm 1) fun c1v => failIf CmpOp.eq (Arg.var c1v) (Arg.imm 0)
            (idxPtr (Arg.var cPtr) (Arg.imm 2) fun c2p => ldIdx (Arg.var cPtr) (Arg.imm 1)
              fun c1w => idxPtr (Arg.var dPtr) (Arg.imm 2) fun d2p =>
            ldIdx (Arg.var dPtr) (Arg.imm 1) fun d1w => Expr.call (as := [i64, i64, i64, i64,
              i64, i64]) (bs := []) "bn_divmod" (Arg.var c2p.fst, Arg.var c1w, Arg.var d2p.fst,
              Arg.var d1w, Arg.var tmp, Arg.var tmp1Ptr, ()) fun _ =>
            ldIdx (Arg.var dPtr) (Arg.imm 1) fun d1x => Expr.call (as := [i64, i64]) (bs := [i64])
              "bn_trim" (Arg.var tmp1Ptr, Arg.var d1x, ()) fun tr => failIf CmpOp.eq (Arg.var
              tr.fst) (Arg.imm 0) (Expr.jump Jend1.fst ()))))) (Expr.ret (Arg.imm (t := i64) 0,
              ()))))) m1 := by
  let dOff := idN * fstr + 1; let cOff := idN * fstr + 1 + ss; let tstr := cap + 2
  have h2ssLe : 2 * ss ≤ (nVars + 2) * ss := Nat.mul_le_mul_right ss (by omega)
  have hbaseBnd : idN * fstr + fstr ≤ fs.length := by
    rw [hfsLen]; exact idx_mul_add_le idN maxFacts fstr hidLt
  have hdcBnd : dOff + 2 * ss ≤ fs.length := by omega
  let dcSl := (fs.drop dOff).take (2 * ss); let dSl := dcSl.take ss; let cSl := dcSl.drop ss
  have hdSlEq : dSl = (fs.drop dOff).take ss := by
    simp [dSl, dcSl, List.take_take, Nat.min_eq_left (show ss ≤ 2 * ss by omega)]
  have hcSlEq : cSl = (fs.drop cOff).take ss := by
    apply List.ext_getElem
    · simp only [cSl, dcSl, List.length_drop, List.length_take]; omega
    · intro k hk1 _; have hk : k < ss := by simp [cSl, dcSl] at hk1; omega
      simp only [cSl, dcSl, List.getElem_drop, List.getElem_take]; congr 1; omega
  have hdSlLen : dSl.length = ss := by rw [hdSlEq]; exact take_drop_len (by omega)
  have hcSlLen : cSl.length = ss := by rw [hcSlEq]; exact take_drop_len (by omega)
  let FSf := sliceRest facts fs dOff (2 * ss)
  have hdcSplit : array64 facts fs = (array64 dPtr dSl ⋆ array64 cPtr cSl ⋆ FSf) := by
    dsimp only [FSf]; unfold sliceRest
    rw [array64_slice_out facts fs dOff (2 * ss) hdcBnd,
      array64_split_at _ dcSl ss (by simp [dcSl]; omega), hdAddr, hcAddr]
    have ha : facts + BitVec.ofNat 64 (8 * dOff) + BitVec.ofNat 64 (8 * ss) =
        facts + BitVec.ofNat 64 (8 * cOff) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    rw [ha]
  have hFail1 : Q (0#64, ()) m1 := hFail ts m1 rfl hm1
  have hReM1 : ∀ (hC : ∀ ctx, ¬ (decodeBnFact fs nVars ss fstr idN).holds ctx), Jend () m1 :=
    fun hC => hJend ts m1 rfl hm1 hC
  have hmDC : (array64 dPtr dSl ⋆ array64 cPtr cSl ⋆ (FSf ⋆ array64 tmp ts ⋆ R)) m1 := by
    have h1 := hm1; rw [hdcSplit] at h1; clear hm1; exact br_sep_dc_split h1
  have hdG (k n : Nat) (heq : n = k) (hk : n < ss) (h : k < dSl.length := by omega) :
      dSl[k]'h = fs.getD (dOff + n) 0#64 := by
    subst heq; simp [hdSlEq, List.getD_eq_getElem?_getD, show dOff + n < fs.length by omega]
  have hcG (k n : Nat) (heq : n = k) (hk : n < ss) (h : k < cSl.length := by omega) :
      cSl[k]'h = fs.getD (cOff + n) 0#64 := by
    subst heq; simp [hcSlEq, List.getD_eq_getElem?_getD, show cOff + n < fs.length by omega]
  have hd0 : dSl[0]'(by omega) = fs.getD dOff 0#64 := by simpa using hdG 0 0 rfl (by omega)
  have hd1 := hdG (8 / 8) 1 rfl (by omega); have hc1 := hcG (8 / 8) 1 rfl (by omega)
  have hc0 : cSl[0]'(by omega) = fs.getD cOff 0#64 := by simpa using hcG 0 0 rfl (by omega)
  have hd1t : ∀ h, (dSl.take 2)[8 / 8]'h = fs.getD (dOff + 1) 0#64 := fun _ => by simp [hd1]
  have hZeroD : ∀ u, u < nVars → (decodeBnFact fs nVars ss fstr idN).coeffs.getD u 0 = 0 :=
    fun u hu => by
      have hl : (decodeBnFact fs nVars ss fstr idN).coeffs.length = nVars := by simp [decodeBnFact]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl.symm ▸ hu), Option.getD_some]
      exact hCoeffsZero u (hl.symm ▸ hu)
  let C : GrindScalarCoeff := .bigNum nVars maxFacts 0 maxLimbs ss fstr cap 0
  clear hm1
  sym =>
    fsteps_nogrp
    · tactic => exact hFail1
    · tactic => exact hFail1
    · tactic =>
        have hk0 : kind = 0#64 := by assumption
        have hc0z : fs.getD cOff 0#64 = 0#64 := by rw [← hc0]; assumption
        have hc1ne : fs.getD (cOff + 1) 0#64 ≠ 0#64 := by rw [← hc1]; assumption
        exact hReM1 (C.unsat_fact_contra fs idN hZeroD
          (Or.inl ⟨by dsimp only [C, GrindScalarCoeff.bigNum]; rw [hFactKind, hk0]; rfl,
            decodeSbnAt_pos_of_wf fs cOff maxLimbs hCWf hc0z hc1ne⟩))
    · tactic =>
        refine wp_join_tup _ _ (fun _ mJ => ∃ ts' : List (BitVec 64), ts'.length = ts.length ∧
          (array64 facts fs ⋆ array64 tmp ts' ⋆ R) mJ ∧ ∀ ctx,
          ¬ (decodeBnFact fs nVars ss fstr idN).holds ctx) (fun _ mJ ⟨ts', hl, hm', hc⟩ =>
          hJend ts' mJ hl hm' hc) ?_
        intro Jend1 hJend1
        sym =>
          fsteps_nogrp
          · tactic => exact hFail1
          · tactic =>
              have hk1 : kind = 1#64 := by assumption
              have hc1ne : fs.getD (cOff + 1) 0#64 ≠ 0#64 := by rw [← hc1]; assumption
              have hm1Back : (array64 facts fs ⋆ array64 tmp ts ⋆ R) m1 := by
                have h1 : ((array64 dPtr dSl ⋆ array64 cPtr cSl ⋆ FSf) ⋆ (array64 tmp ts ⋆ R))
                    m1 := br_sep_dc_back hmDC
                rw [← hdcSplit] at h1; clear hmDC; exact sep_assoc_l3 h1
              exact hJend1 () m1 ⟨ts, rfl, hm1Back, C.unsat_fact_contra fs idN hZeroD
                (Or.inr (Or.inl ⟨by dsimp only [C, GrindScalarCoeff.bigNum]; rw [hFactKind, hk1]
                                    rfl,
                  decodeSbnAt_ne_zero_of_wf fs cOff maxLimbs hCWf hc1ne⟩))⟩
          · tactic => exact hFail1
          · tactic => exact hFail1
          · tactic => exact hFail1
          · tactic =>
              have hk2 : kind = 2#64 := by assumption
              have hd0z : fs.getD dOff 0#64 = 0#64 := by rw [← hd0]; assumption
              have hd1ne : fs.getD (dOff + 1) 0#64 ≠ 0#64 := by rw [← hd1]; assumption
              have hc1ne : fs.getD (cOff + 1) 0#64 ≠ 0#64 := by rw [← hc1]; assumption
              have hdSlWf : sbnSlotWf dSl 0 maxLimbs := by
                rw [hdSlEq]; exact sbnSlotWf_slice_of fs dOff maxLimbs ss hssEq (by omega) hDWf
              have hdLenLe : (fs.getD (dOff + 1) 0#64).toNat ≤ maxLimbs := hDWf.2.2.1
              have hcLenLe : (fs.getD (cOff + 1) 0#64).toNat ≤ maxLimbs := hCWf.2.2.1
              have hd1Pos := bv64_toNat_pos_of_ne hd1ne; have hc1Pos := bv64_toNat_pos_of_ne hc1ne
              obtain ⟨t0, t1, t2, t3, t4, t5, ht0L, ht1L, ht2L, ht3L, ht4L, ht5L, hm6⟩ :=
                bn_tmp_split6_sep (m := m1) htsLen (R := array64 dPtr dSl ⋆ array64 cPtr cSl ⋆
                  FSf ⋆ R) (br_sep_dc_tmp_in hmDC)
              clear hmDC; let T25 := array64 (tmp + BitVec.ofNat 64 (8 * (2 * tstr))) t2 ⋆
                array64 (tmp + BitVec.ofNat 64 (8 * (3 * tstr))) t3 ⋆ array64 (tmp + BitVec.ofNat 64
                (8 * (4 * tstr))) t4 ⋆ array64 (tmp + BitVec.ofNat 64 (8 * (5 * tstr))) t5
              have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
              have hmDiv : (array64 (cPtr + (2 : BitVec 64) * (8 : BitVec 64)) (cSl.drop 2) ⋆
                  array64 (dPtr + (2 : BitVec 64) * (8 : BitVec 64)) (dSl.drop 2) ⋆ array64 tmp t0 ⋆
                  array64 tmp1Ptr t1 ⋆ (array64 cPtr (cSl.take 2) ⋆ array64 dPtr (dSl.take 2) ⋆
                  T25 ⋆ FSf ⋆ R)) m1 := by
                rw [htmp1Eq, h16]; have h1 := hm6; rw [sbnSlot_split2 dPtr dSl (by omega),
                  sbnSlot_split2 cPtr cSl (by omega)] at h1
                clear hm6; dsimp only [T25]; exact br_sep_dc_div h1
              clear hm6; have hdMsb : (dSl.drop 2)[(fs.getD (dOff + 1) 0#64).toNat - 1]! ≠
                  0#64 := by
                have h1 : dSl.getD 1 0#64 = fs.getD (dOff + 1) 0#64 := by
                  rw [← hd1]; simp [List.getD_eq_getElem?_getD, show 1 < dSl.length by omega]
                have h2 := sbnSlot_msb_nonzero_drop2 dSl maxLimbs hdSlWf (by rw [h1]; exact hd1ne)
                rwa [h1] at h2
              apply wp_call_of_spec; apply hDivMod
              dsimp only [bnDivModSpec, vals, Tup.map]; simp only [arg_val_var]
              refine ⟨cSl.drop 2, dSl.drop 2, t0, t1, array64 cPtr (cSl.take 2) ⋆
                  array64 dPtr (dSl.take 2) ⋆ T25 ⋆ FSf ⋆ R, by rw [hc1]; exact hc1Pos,
                by rw [hd1]; exact hd1Pos, by simp only [hc1, List.length_drop, hcSlLen]; omega,
                by simp only [hd1, List.length_drop, hdSlLen]; omega, by rw [hc1, ht0L]; omega,
                by rw [hd1, ht1L]; omega, by rw [hd1]; exact hdMsb, hmDiv,
                fun t0' t1' m2 ht0'L ht1'L _ hremVal hm2 => ?_⟩
              have hremVal' : limbsVal (t1'.take (fs.getD (dOff + 1) 0#64).toNat) =
                  limbsVal ((fs.drop (cOff + 2)).take (fs.getD (cOff + 1) 0#64).toNat) %
                  limbsVal ((fs.drop (dOff + 2)).take (fs.getD (dOff + 1) 0#64).toNat) := by
                rw [hc1, hd1, take_drop2_slice hcSlEq (by omega) (by omega),
                  take_drop2_slice hdSlEq (by omega) (by omega)] at hremVal; exact hremVal
              sym =>
                fsteps
                · tactic =>
                    apply wp_call_of_spec; apply hTrim
                    dsimp only [bnTrimSpec, vals, Tup.map]; simp only [arg_val_var]
                    refine ⟨t1', _, by rw [hd1t, ht1'L, ht1L]; omega,
                      br_sep_dc_trim hm2, ?_⟩
                    let ts' := t0' ++ t1' ++ t2 ++ t3 ++ t4 ++ t5
                    have hts'Len : ts'.length = ts.length := by
                      simp [ts', ht0'L, ht1'L, ht0L, ht1L, ht2L, ht3L, ht4L, ht5L, htsLen]; omega
                    have hm2Re : (array64 facts fs ⋆ array64 tmp ts' ⋆ R) m2 := by
                      rw [h16, htmp1Eq] at hm2; dsimp only [T25] at hm2
                      have h1 := bn_tmp_rejoin6_sep (tmp := tmp) (t0 := t0') (t1 := t1')
                        (t2 := t2) (t3 := t3) (t4 := t4) (t5 := t5) (m := m2) (by omega)
                        (by omega) ht2L ht3L ht4L ht5L (R := (array64 dPtr (dSl.take 2) ⋆
                          array64 (dPtr + 16#64) (dSl.drop 2)) ⋆ (array64 cPtr (cSl.take 2) ⋆
                          array64 (cPtr + 16#64) (cSl.drop 2)) ⋆ FSf ⋆ R)
                        (br_sep_dc_rejoin_in hm2)
                      rw [← sbnSlot_split2 dPtr dSl (by omega),
                        ← sbnSlot_split2 cPtr cSl (by omega)] at h1
                      have h2 : ((array64 dPtr dSl ⋆ array64 cPtr cSl ⋆ FSf) ⋆
                          (array64 tmp ts' ⋆ R)) m2 := br_sep_dc_rejoin_out h1
                      rw [← hdcSplit] at h2; exact sep_assoc_l3 h2
                    clear hm2
                    sym =>
                      fsteps_nogrp
                      · tactic => exact hFail ts' m2 hts'Len hm2Re
                      · tactic =>
                          have htrNe : BitVec.ofNat 64 (trimLenLoop t1' ((dSl.take 2)[8 / 8]'(by
                              rw [List.length_take_of_le (by omega)]; decide)).toNat) ≠ 0#64 := by
                            assumption
                          rw [hd1t] at htrNe
                          have hremNe0 : limbsVal (t1'.take (fs.getD (dOff + 1) 0#64).toNat) ≠ 0 :=
                            fun h0 => htrNe (by rw [(trimLenLoop_eq_zero_iff t1' _
                              (by rw [ht1'L, ht1L]; omega)).mpr h0])
                          rw [hremVal'] at hremNe0
                          exact hJend1 () m2 ⟨ts', hts'Len, hm2Re, C.unsat_fact_contra fs idN hZeroD
                            (Or.inr (Or.inr
                              ⟨by dsimp only [C, GrindScalarCoeff.bigNum]; rw [hFactKind, hk2]; rfl,
                                decodeSbnAt_pos_of_wf fs dOff maxLimbs hDWf hd0z hd1ne,
                                decodeSbnAt_not_dvd_of_mod_ne fs dOff cOff hd0z hremNe0⟩))⟩
          · tactic => exact hFail1

private theorem lia_unsat_bn_pop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) {mPtr facts bstack : BitVec 64}
    {ms ms1 fs bs : List (BitVec 64)} {R : Mem 64 → Prop} {mJ : Mem 64}
    {nVars nFacts maxFacts sp maxDepth maxLimbs ss fstr idN : Nat} {spBv fstrBv : BitVec 64}
    (hms1Len : ms1.length = 16) (hnvLe : nVars ≤ 4096) (hml1 : 1 ≤ maxLimbs)
    (hml64 : maxLimbs ≤ 64) (hssEq : ss = maxLimbs + 2) (hfstrEq : fstr = 1 + (nVars + 2) * ss)
    (hspPos : 0 < sp) (hspLe : sp ≤ maxDepth) (hmdLe : maxDepth ≤ 256) (hidLt : idN < nFacts)
    (hnfLe : nFacts ≤ maxFacts) (hmfLe : maxFacts ≤ 4096) (hspBv : spBv = ms.getD 3 0#64)
    (hspVal : sp = (ms.getD 3 0#64).toNat) (hfstrBv : fstrBv.toNat = fstr)
    (hfsLen : fs.length = maxFacts * fstr) (hbsLen : bs.length = maxDepth * (fstr + 1))
    (hFsWf : ∀ i, i < nFacts → bnFactSlotsWf fs nVars maxLimbs ss fstr i)
    (hBsWf : ∀ j, j < sp → bnFrameSlotsWf bs nVars maxLimbs ss fstr j)
    (hBsLt : ∀ j, j < sp → (bs.getD (j * (fstr + 1)) 0#64).toNat < nFacts)
    (hContra : ∀ ctx, ¬ (decodeBnFact fs nVars ss fstr idN).holds ctx)
    (hmJ : (array64 mPtr ms1 ⋆ array64 facts fs ⋆ array64 bstack bs ⋆ R) mJ)
    (hDone : ∀ (savedNBv : BitVec 64) (mp3 fs' : List (BitVec 64)) (m3 : Mem 64),
      savedNBv = bs.getD ((sp - 1) * (fstr + 1)) 0#64 → savedNBv.toNat < nFacts → mp3.length = 16 →
      fs'.length = fs.length → (array64 mPtr mp3 ⋆ array64 facts fs' ⋆ array64 bstack bs ⋆ R) m3 →
      mp3 = (ms1.set 1 (savedNBv + 1#64)).set 3 (spBv - 1#64) → (∀ i, i < savedNBv.toNat + 1 →
      bnFactSlotsWf fs' nVars maxLimbs ss fstr i) → (∀ ctx, BStackWf nFacts (decodeBnBStack bs nVars
      ss fstr maxDepth) sp ∧ StackInv ctx (decodeBnFacts fs nVars ss fstr maxFacts) nFacts
      (decodeBnBStack bs nVars ss fstr maxDepth) sp → BStackWf (savedNBv.toNat + 1) (decodeBnBStack
      bs nVars ss fstr maxDepth) (sp - 1) ∧ StackInv ctx (decodeBnFacts fs' nVars ss fstr maxFacts)
      (savedNBv.toNat + 1) (decodeBnBStack bs nVars ss fstr maxDepth) (sp - 1)) → Q (1#64, ()) m3) :
    wp Γ Q X (Expr.load i64 (Arg.var (bstack + (spBv - 1#64) * (fstrBv + 1#64) * 8#64))
      fun savedN => op2 (OpCode.mul i64) (Arg.var savedN) (Arg.var fstrBv) fun dst =>
      idxPtr (Arg.var facts) (Arg.var dst.fst) fun dp => idxPtr (Arg.var bstack) (Arg.var ((spBv -
        1#64) * (fstrBv + 1#64))) fun s2 => idxPtr (Arg.var s2.fst) (Arg.imm 1) fun sp1 =>
      Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy" (Arg.var dp.fst, Arg.var sp1.fst,
        Arg.var fstrBv, ()) fun _ => idxPtr (Arg.var mPtr) (Arg.imm 1) fun m1p =>
      op2 (OpCode.add i64) (Arg.var savedN) (Arg.imm 1) fun sn1 => Expr.store (t := i64)
        (Arg.var sn1.fst) (Arg.var m1p.fst) (stIdx (Arg.var mPtr) (Arg.imm 3)
        (Arg.var (spBv - 1#64)) (Expr.ret (Arg.imm (t := i64) 1, ())))) mJ := by
  have ⟨_, _, hmaxFBnd, hmaxBBnd, _⟩ := bn_idx_bounds nVars maxFacts maxDepth maxLimbs ss fstr
    hnvLe hmfLe hmdLe hml64 hssEq hfstrEq
  have hnspEq : (spBv - 1#64).toNat = sp - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hspBv, ← hspVal]; exact hspPos),
      hspBv, ← hspVal]; rfl
  have hbstrEq : (fstrBv + 1#64).toNat = fstr + 1 :=
    (bv64_add1_toNat fstrBv (by omega)).trans (by rw [hfstrBv])
  have hbbLe : (sp - 1) * (fstr + 1) ≤ maxDepth * (fstr + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hbbEq : ((spBv - 1#64) * (fstrBv + 1#64)).toNat = (sp - 1) * (fstr + 1) := by
    rw [BitVec.toNat_mul, hnspEq, hbstrEq, Nat.mod_eq_of_lt (by omega)]
  have hbbBnd : (sp - 1) * (fstr + 1) + (fstr + 1) ≤ bs.length := by
    rw [hbsLen]; exact idx_mul_add_le (sp - 1) maxDepth (fstr + 1) (by omega)
  have hbb0 : (((spBv - 1#64) * (fstrBv + 1#64)) * 8#64).toNat / 8 = (sp - 1) * (fstr + 1) :=
    (bv64_mul8_div8 _ (by omega)).trans hbbEq
  sym =>
    fsteps
    · tactic =>
        let savedNBv := bs[(sp - 1) * (fstr + 1)]'(by omega)
        have hsnLt : savedNBv.toNat < nFacts := by
          have h := hBsLt (sp - 1) (by omega)
          simpa [savedNBv, List.getD_eq_getElem?_getD, show (sp - 1) * (fstr + 1) < bs.length by
            omega] using h
        simp only [show ∀ h, bs[(((spBv - 1#64) * (fstrBv + 1#64)) * 8#64).toNat / 8]'h = savedNBv
          from fun _ => by simp only [hbb0]; rfl]
        let dstOff := savedNBv.toNat * fstr; let srcOff := (sp - 1) * (fstr + 1) + 1
        have hdstEq : (savedNBv * fstrBv).toNat = dstOff := by
          rw [BitVec.toNat_mul, hfstrBv, Nat.mod_eq_of_lt]
          have := Nat.mul_le_mul (show savedNBv.toNat ≤ maxFacts by omega) (Nat.le_refl fstr); omega
        have hdstBnd : dstOff + fstr ≤ fs.length := by
          rw [hfsLen]; exact idx_mul_add_le savedNBv.toNat maxFacts fstr (by omega)
        have hsrcBnd : srcOff + fstr ≤ bs.length := by omega
        have hdstAddr := ptr_off_add1 facts (savedNBv * fstrBv) dstOff hdstEq (by omega)
        have hsrcAddr := ptr_off_add2 bstack ((spBv - 1#64) * (fstrBv + 1#64)) (1 : BitVec 64)
          ((sp - 1) * (fstr + 1)) 1 hbbEq rfl (by omega)
        let dstSl := (fs.drop dstOff).take fstr; let srcSl := (bs.drop srcOff).take fstr
        have hdstSlLen := take_drop_len hdstBnd; have hsrcSlLen := take_drop_len hsrcBnd
        have hmSp : (array64 (facts + (savedNBv * fstrBv) * (8 : BitVec 64)) dstSl ⋆
            array64 (bstack + ((spBv - 1#64) * (fstrBv + 1#64)) * (8 : BitVec 64) +
              (1 : BitVec 64) * (8 : BitVec 64)) srcSl ⋆ (sliceRest facts fs dstOff fstr ⋆
              sliceRest bstack bs srcOff fstr ⋆ array64 mPtr ms1 ⋆ R)) mJ := by
          have h1 := sep_slice_out_at (m := mJ) (sl := dstSl) hdstBnd hdstAddr
            (R := array64 mPtr ms1 ⋆ array64 bstack bs ⋆ R) (hm := br_sep_pop_in1 hmJ)
          rw [hdstAddr] at h1
          have h2 := sep_slice_out_at (m := mJ) (sl := srcSl) hsrcBnd hsrcAddr (R := array64
            (facts + BitVec.ofNat 64 (8 * dstOff)) dstSl ⋆ sliceRest facts fs dstOff fstr ⋆
            array64 mPtr ms1 ⋆ R) (hm := br_sep_pop_in2 h1)
          rw [← hdstAddr] at h2; exact br_sep_pop_out h2
        clear hmJ; apply wp_call_of_spec; apply hCopy
        dsimp only [bnCopySpec, vals, Tup.map]; simp only [arg_val_var]
        refine ⟨dstSl, srcSl, sliceRest facts fs dstOff fstr ⋆ sliceRest bstack bs srcOff fstr ⋆
          array64 mPtr ms1 ⋆ R, by rw [hfstrBv, hdstSlLen]; exact Nat.le_refl _,
          by rw [hfstrBv, hsrcSlLen]; exact Nat.le_refl _, hmSp, ?_⟩
        intro m2 hm2
        have hcopyEq : srcSl.take fstrBv.toNat ++ dstSl.drop fstrBv.toNat = srcSl := by
          rw [hfstrBv, List.take_of_length_le (by rw [hsrcSlLen]; exact Nat.le_refl _),
            List.drop_eq_nil_of_le (by rw [hdstSlLen]; exact Nat.le_refl _), List.append_nil]
        let fs' := fs.take dstOff ++ srcSl ++ fs.drop (dstOff + fstr)
        have hfs'Len := list_splice_length fs srcSl dstOff fstr hdstBnd hsrcSlLen
        have hm2Re : (array64 mPtr ms1 ⋆ array64 facts fs' ⋆ array64 bstack bs ⋆ R) m2 := by
          rw [hcopyEq] at hm2
          have h1 := sep_slice_in_at (m := m2) (ys := srcSl) hdstBnd hsrcSlLen hdstAddr
            (R := array64 (bstack + ((spBv - 1#64) * (fstrBv + 1#64)) * (8 : BitVec 64) +
              (1 : BitVec 64) * (8 : BitVec 64)) srcSl ⋆ sliceRest bstack bs srcOff fstr ⋆
              array64 mPtr ms1 ⋆ R) (br_sep_pop_re1 hm2)
          have h2 := sep_slice_back_at (m := m2) (sl := srcSl)
            (R := array64 mPtr ms1 ⋆ array64 facts fs' ⋆ R) hsrcBnd hsrcAddr
            (hm := br_sep_pop_re2 h1)
          exact br_sep_pop_back h2
        clear hm2
        sym =>
          fsteps
          · tactic =>
              rename_i mm2 mp2 mp2Eq hmp2 hmm2 mm3 mp3 mp3Eq hmp3 hmm3
              have hCopyGet : ∀ k, k < fstr →
                  fs'.getD (dstOff + k) 0#64 = bs.getD (srcOff + k) 0#64 := fun k hk => by
                rw [list_splice_getD_mid fs srcSl dstOff fstr k hdstBnd hsrcSlLen hk]
                simp only [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (show k < srcSl.length by rw [hsrcSlLen]; exact hk),
                  List.getElem?_eq_getElem (show srcOff + k < bs.length by omega),
                  Option.getD_some, srcSl, List.getElem_take, List.getElem_drop]
              have ⟨hNewWf, hNewDec⟩ := bnFact_of_frame_copy fs' bs nVars maxLimbs ss fstr
                savedNBv.toNat (sp - 1) hssEq hfstrEq (by rw [hfs'Len]; exact hdstBnd)
                (hBsWf (sp - 1) (by omega)) hCopyGet
              have hKeep := bnFact_splice_keep fs fs srcSl nVars maxLimbs ss fstr savedNBv.toNat
                dstOff fstr hssEq hfstrEq hdstBnd hsrcSlLen (Nat.le_refl _)
                (fun i hi => hFsWf i (by omega)) (fun _ _ => rfl)
              refine hDone savedNBv mp3 fs' mm3 (by simp only [savedNBv, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (show (sp - 1) * (fstr + 1) < bs.length by omega),
                  Option.getD_some]) hsnLt (by omega) hfs'Len (br_sep_pop_done (by assumption))
                (by rw [mp3Eq, mp2Eq]) (fun i hi => if hlt : i < savedNBv.toNat then hKeep.1 i hlt
                  else by rw [show i = savedNBv.toNat by omega]; exact hNewWf) fun ctx ⟨hwf0,
                    hinv0⟩ => by
                let C : GrindScalarCoeff := .bigNum nVars maxFacts maxDepth maxLimbs ss fstr 0 0
                have hSavedN : (C.decodeFrame bs (sp - 1)).savedN = savedNBv.toNat := by
                  unfold C GrindScalarCoeff.bigNum decodeBnFrame; dsimp only
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
                exact (C.unsat_pop_sem ctx fs fs' bs nFacts sp idN savedNBv.toNat hspPos hspLe
                  hidLt hnfLe (Nat.lt_of_lt_of_le hsnLt hnfLe) hSavedN (hContra ctx) hKeep.2 hNewDec
                  (fun i hi => if hlt : i < savedNBv.toNat then hKeep.1 i hlt
                    else by rw [show i = savedNBv.toNat by omega]; exact hNewWf)
                  ⟨hFsWf, hBsWf, hwf0, hinv0⟩).2.2

/-- WP soundness of `lia_unsat_bn(cert, cwords, meta, facts, bstack, tmp)`. -/
public theorem lia_unsat_bn_wp (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec) :
    ∀ xs m Q X, liaUnsatBnSpec xs m Q X → Func.wp Γ lia_unsat_bn_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, bstack, tmp, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, bs, ts, R, hcwords, hcsLt, hcfg, hnfLe, hspLe, hoffLe,
      hfsLen, hbsLen, htsLen, hFsWf, hBsWf, hBsBnd, hm, hQ⟩
  rcases hcfg with ⟨hmsLen, hml1, hml64, hnvLe, hmfLe, hmdLe, hmf1, hmd1,
    hssEq, hfstrEq, hcapEq, hastrEq⟩
  let nVars := (ms.getD 0 0#64).toNat; let nFacts := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat; let sp := (ms.getD 3 0#64).toNat
  let maxDepth := (ms.getD 4 0#64).toNat; let maxLimbs := (ms.getD 5 0#64).toNat
  let ss := (ms.getD 6 0#64).toNat; let fstr := (ms.getD 7 0#64).toNat
  let cap := (ms.getD 8 0#64).toNat; let tstr := cap + 2
  have ⟨_, _, hmaxFBnd, _, _⟩ :=
    bn_idx_bounds nVars maxFacts maxDepth maxLimbs ss fstr hnvLe hmfLe hmdLe hml64 hssEq hfstrEq
  have hmsG (k n : Nat) (heq : k = n) (hn : n < 16) (h : k < ms.length := by omega) :
      ms[k]'h = ms.getD n 0#64 := by subst heq; simp [List.getD_eq_getElem?_getD, hmsLen, hn]
  have hms0 := hmsG 0 0 rfl (by decide); have hms1 := hmsG (8 / 8) 1 rfl (by decide)
  have hms3 := hmsG (24 / 8) 3 rfl (by decide); have hms6 := hmsG (48 / 8) 6 rfl (by decide)
  have hms7 := hmsG (56 / 8) 7 rfl (by decide); have hms8 := hmsG (64 / 8) 8 rfl (by decide)
  have hms10 := hmsG (80 / 8) 10 rfl (by decide); have hFail0 : ∀ (ms' fs' ts' : List (BitVec 64))
      (m' : Mem 64), ms'.length = 16 → fs'.length = fs.length → ts'.length = ts.length →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 bstack bs ⋆ array64 tmp ts'
        ⋆ R) m' → Q (0#64, ()) m' := fun ms' fs' ts' m' hml hfl htl hm' =>
    hQ 0#64 ms' fs' ts' m' (Or.inl rfl) hml hfl htl hm'
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  unfold Func.wp lia_unsat_bn_body
  sym =>
    fsteps
    · tactic => exact hFail0 ms fs ts m hmsLen rfl rfl hm
    · tactic =>
        rename_i m1 ms1 ms1Eq hms1Len hm1
        exact hFail0 ms1 fs ts m1 (by omega) rfl rfl (br_sep_unsat_fail1 hm1)
    · tactic =>
        rename_i hcOff m1 ms1 ms1Eq hms1Len hm1
        have hoffLt : (ms.getD 10 0#64).toNat < cs.length := by rw [hms10, hcwords] at hcOff; omega
        have hoffLt58 : (ms.getD 10 0#64).toNat < 2 ^ 58 := Nat.lt_trans hoffLt hcsLt
        have hms1Eq : ms1 = ms.set 10 (ms.getD 10 0#64 + 1#64) := by rw [ms1Eq, hms10]
        have ⟨hidIdx, hidIdx2⟩ := bn_cert_idx8 ms hmsLen hoffLt58
        let idBv := cs[(ms.getD 10 0#64).toNat]'hoffLt
        have hidLt : idBv.toNat < nFacts := by
          have hcId : ¬ (ms[8 / 8]'(by omega)).toNat ≤ (cs[(ms[80 / 8]'(by omega)).toNat *
              (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by rw [hidIdx]; exact hoffLt)).toNat := by assumption
          simp only [hidIdx, hms1] at hcId; dsimp only [idBv, nFacts]; omega
        simp only [show cs[(ms[80 / 8]'(by omega) * 8#64).toNat / 8]'(by rw [hidIdx2]; exact hoffLt)
            = idBv from by simp only [hidIdx2]; rfl, hms0, hms3, hms6, hms7, hms8]
        clear hidIdx hidIdx2; have hbaseLt32 : idBv.toNat * fstr < 2 ^ 32 := Nat.lt_of_le_of_lt
          (Nat.mul_le_mul (show idBv.toNat ≤ maxFacts by omega) (Nat.le_refl fstr)) hmaxFBnd
        have hbaseEq : (idBv * ms.getD 7 0#64).toNat = idBv.toNat * fstr := by
          rw [BitVec.toNat_mul, Nat.mod_eq_of_lt]; exact Nat.lt_trans hbaseLt32 (by decide)
        have hbaseBnd : idBv.toNat * fstr + fstr ≤ fs.length := by
          rw [hfsLen]; exact idx_mul_add_le idBv.toNat maxFacts fstr (by omega)
        generalize hbaseV : idBv * ms.getD 7 0#64 = baseBv at hbaseEq ⊢
        have hb0 : (baseBv * 8#64).toNat / 8 = idBv.toNat * fstr :=
          (bv64_mul8_div8 baseBv (by omega)).trans hbaseEq
        sym =>
          fsteps_nogrp
          · tactic =>
              let kind := fs[idBv.toNat * fstr]'(by omega)
              simp only [show fs[(baseBv * 8#64).toNat / 8]'(by rw [hb0]; omega) = kind from by
                simp only [hb0]; rfl]
              have hIdWf := hFsWf idBv.toNat hidLt
              have hDWf : sbnSlotWf fs (idBv.toNat * fstr + 1) maxLimbs := by
                simpa only [Nat.zero_mul, Nat.add_zero] using hIdWf 0 (by omega)
              have hCWf : sbnSlotWf fs (idBv.toNat * fstr + 1 + ss) maxLimbs := by
                simpa only [Nat.one_mul] using hIdWf 1 (by omega)
              refine lia_unsat_bn_zero_loop (R := array64 cert cs ⋆ array64 mPtr ms1 ⋆
                  array64 bstack bs ⋆ array64 tmp ts ⋆ R) (nVarsBv := ms.getD 0 0#64)
                (baseBv := baseBv) (ssBv := ms.getD 6 0#64) rfl hnvLe hml1 hml64 hssEq rfl
                hfstrEq (by omega) hmfLe hbaseEq hfsLen (br_sep_unsat_zloop hm1)
                (hFail0 ms1 fs ts m1 (by omega) rfl rfl (br_sep_unsat_fail1 hm1)) ?_
              intro hVZero
              have hCoeffsZero : ∀ u (hu : u < (decodeBnFact fs nVars ss fstr
                    idBv.toNat).coeffs.length),
                  (decodeBnFact fs nVars ss fstr idBv.toNat).coeffs[u]'hu = 0 := fun u hu => by
                simp only [decodeBnFact, List.getElem_map, List.getElem_range]
                exact decodeSbnAt_zero_of_len_zero fs _ (hVZero u (by
                  simpa only [decodeBnFact, List.length_map, List.length_range] using hu))
              have hFactKind : (decodeBnFact fs nVars ss fstr idBv.toNat).kind = kind.toNat := by
                unfold decodeBnFact; dsimp only
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
              sym =>
                fsteps_nogrp
                · tactic =>
                    refine wp_join_tup _ _ (fun _ mJ => ∃ ts' : List (BitVec 64),
                      ts'.length = ts.length ∧ (array64 cert cs ⋆ array64 mPtr ms1 ⋆
                        array64 facts fs ⋆ array64 bstack bs ⋆ array64 tmp ts' ⋆ R) mJ ∧
                      ∀ ctx, ¬ (decodeBnFact fs nVars ss fstr idBv.toNat).holds ctx) ?_ ?_
                    · rintro ⟨⟩ mJ ⟨ts', hts'Len, hmJ, hContra⟩
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have hsp0 : sp = 0 := by
                              have h : ms.getD 3 0#64 = 0#64 := by assumption
                              dsimp only [sp]; rw [h]; rfl
                            refine hQ 2#64 ms1 fs ts' mJ (Or.inr (Or.inr rfl)) (by omega) rfl
                              hts'Len hmJ (fun h => absurd h (by decide)) fun _ ctx hInv => by
                                rw [GrindScalarCoeff.bnSemInv_eq] at hInv
                                exact (GrindScalarCoeff.bigNum nVars maxFacts maxDepth maxLimbs ss
                                  fstr (ms.getD 8 0#64).toNat (ms.getD 9 0#64).toNat).unsat_root_sem
                                  ctx fs bs nFacts idBv.toNat hidLt hnfLe (hContra ctx)
                                  (hsp0 ▸ hInv)
                        · tactic =>
                            have hspPos : 0 < sp :=
                              Nat.pos_of_ne_zero fun h0 => (by assumption : ms.getD 3 0#64 ≠ 0#64)
                                (BitVec.eq_of_toNat_eq h0)
                            refine lia_unsat_bn_pop hCopy (R := array64 cert cs ⋆ array64 tmp ts' ⋆
                                R) (ms := ms) (ms1 := ms1) (mJ := mJ) (spBv := ms.getD 3 0#64)
                              (fstrBv := ms.getD 7 0#64) (by omega) hnvLe hml1 hml64 hssEq hfstrEq
                              hspPos hspLe hmdLe hidLt hnfLe hmfLe rfl rfl rfl hfsLen hbsLen hFsWf
                              hBsWf hBsBnd.1 hContra (br_sep_unsat_pop_in hmJ)
                              fun savedNBv mp3 fs' m3 hsnEq hsnLt hmp3Len hfs'Len hm3 hmp3Eq hFsWf'
                              hPopSem => ?_
                            have hmp3Eq' : mp3 = ((ms.set 10 (ms.getD 10 0#64 + 1#64)).set 1
                                (savedNBv + 1#64)).set 3 (ms.getD 3 0#64 - 1#64) := by
                              rw [hmp3Eq, hms1Eq]
                            refine hQ 1#64 mp3 fs' ts' m3 (Or.inr (Or.inl rfl)) hmp3Len hfs'Len
                              hts'Len (br_sep_unsat_pop_done hm3) (fun _ => ?_)
                              (fun h => absurd h (by decide))
                            have ⟨_, hCfg, hmp1, hmp3s', hmp10'⟩ := bn_meta_pop_set13 ms ms1
                              savedNBv hmsLen (by omega) (by omega) hspPos
                              (fun k _ h10 => by rw [hms1Eq, getD0_set_ne _ _ _ _ h10])
                            rw [← hmp3Eq] at hCfg hmp1 hmp3s' hmp10'
                            have hmp3s : (mp3.getD 3 0#64).toNat = sp - 1 := by omega
                            have hmp10 : (mp3.getD 10 0#64).toNat =
                                (ms.getD 10 0#64).toNat + 1 := by
                              rw [hmp10', hms1Eq, getD0_set_self _ _ _ (by omega)]
                              exact bv64_add1_toNat _ (by omega)
                            refine ⟨hCfg, by omega, by omega, by omega, by omega,
                              hmp1 ▸ hFsWf', ?_, fun ctx ⟨_, hbwf, hBwf, hSinv⟩ => ?_⟩
                            · rw [hmp1, hmp3s, hsnEq]
                              exact (GrindScalarCoeff.bnBStackBounds_pop bs fstr nFacts sp hspPos
                                hBsBnd).2
                            unfold BnSemInv; dsimp only; rcases hCfg with ⟨_, hm0, hm2, hm4, hm5,
                              hm6, hm7, _, _⟩; rw [hm0, hm2, hm4, hm5, hm6, hm7, hmp1, hmp3s]
                            exact ⟨hFsWf', fun j hj => hbwf j (by omega), hPopSem ctx ⟨hBwf, hSinv⟩⟩
                    · intro Jend hJend
                      let tsBv := ms.getD 8 0#64 + (2 : BitVec 64)
                      have htsBv : tsBv.toNat = tstr := bv64_add_k_toNat _ 2 (by omega)
                      exact lia_unsat_bn_contra hTrim hDivMod (R := array64 cert cs ⋆
                          array64 mPtr ms1 ⋆ array64 bstack bs ⋆ R) hnvLe hml1 hml64 hssEq hfstrEq
                        hcapEq (by omega) hmfLe hfsLen htsLen (ptr_off_add2 facts baseBv
                          (1 : BitVec 64) (idBv.toNat * fstr) 1 hbaseEq rfl (by omega))
                        (ptr_off_add3 facts baseBv (1 : BitVec 64) (ms.getD 6 0#64)
                          (idBv.toNat * fstr) 1 ss hbaseEq rfl rfl (by omega)) (ptr_off_add1 tmp
                          tsBv tstr htsBv (by omega)) hDWf hCWf hFactKind hCoeffsZero
                          (br_sep_unsat_contra hm1)
                        (fun ts' m' hl hm' => hFail0 ms1 fs ts' m' (by omega) rfl hl
                          (br_sep_unsat_done hm'))
                        (fun ts' mJ hl hmJ hC => hJend () mJ ⟨ts', hl,
                          br_sep_unsat_done hmJ, hC⟩)

end LeanQbe.T.Examples.GrindCheckers.Cutsat
