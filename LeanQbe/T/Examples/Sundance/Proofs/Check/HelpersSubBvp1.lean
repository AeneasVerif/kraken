/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.SubBvpLrat
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubLfk2b
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes

/-!
# FrameCalc WP Proofs: `BVP1` Polynomial Helpers Part 1 (`HelpersSubBvp1`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings):
- `sc_bv_neg_poly_acc` (append negated `BVP1` polynomial terms onto SoA accumulator)
- `sc_bv_read_monom` (parse multiplicative BV monomial into `(coeff, m0, m1)`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check.SubBvpLrat
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.BvPoly
open scoped LeanQbe.T.FC

public section

/-! ## 1. Shared SoA / `BVP1` Pure Lemmas -/

theorem bv_termsSlice_snoc (ws : List (BitVec 64)) (cap lo n : Nat) :
    termsSlice ws cap lo (n + 1) = termsSlice ws cap lo n ++ [termAt ws cap (lo + n)] := by
  simp [termsSlice, List.range_succ]

theorem bv_termAt_write_self (ws : List (BitVec 64)) (cap i : Nat) (c m0 m1 : BitVec 64)
    (hi : i < cap) (hlen : 3 * cap ≤ ws.length) :
    termAt (((ws.set i c).set (cap + i) m0).set (2 * cap + i) m1) cap i = ⟨c, m0, m1⟩ := by
  unfold termAt
  rw [list_getD_set_ne (by omega), list_getD_set_ne (by omega), list_getD_set_eq (by omega),
    list_getD_set_ne (by omega), list_getD_set_eq (by simp; omega),
    list_getD_set_eq (by simp; omega)]

theorem bv_termAt_write_ne (ws : List (BitVec 64)) (cap i j : Nat) (c m0 m1 : BitVec 64)
    (hi : i < cap) (hj : j < cap) (hne : j ≠ i) :
    termAt (((ws.set i c).set (cap + i) m0).set (2 * cap + i) m1) cap j = termAt ws cap j := by
  unfold termAt
  rw [list_getD_set_ne (by omega), list_getD_set_ne (by omega), list_getD_set_ne (by omega),
    list_getD_set_ne (by omega), list_getD_set_ne (by omega), list_getD_set_ne (by omega),
    list_getD_set_ne (by omega), list_getD_set_ne (by omega), list_getD_set_ne (by omega)]

theorem bv_termsSlice_write_snoc (ws : List (BitVec 64)) (cap len : Nat) (c m0 m1 : BitVec 64)
    (hlenLt : len < cap) (hwsLen : 3 * cap ≤ ws.length) :
    termsSlice (((ws.set len c).set (cap + len) m0).set (2 * cap + len) m1) cap 0 (len + 1) =
      termsSlice ws cap 0 len ++ [⟨c, m0, m1⟩] := by
  rw [bv_termsSlice_snoc, Nat.zero_add, bv_termAt_write_self ws cap len c m0 m1 hlenLt hwsLen]
  congr 1; unfold termsSlice; apply List.map_congr_left
  intro k hk; rw [List.mem_range] at hk; rw [Nat.zero_add]
  exact bv_termAt_write_ne ws cap len k c m0 m1 hlenLt (by omega) (by omega)

theorem bv_parsePolyAt_elim {ws : List (BitVec 64)} {poly : List BvTerm}
    (h : parsePolyAt ws 0 = some (poly, ws.length)) :
    0 < ws.length ∧
    let nt := (ws.getD 0 0#64).toNat
    nt ≤ 0x10000000 ∧ ws.length = 1 + 3 * nt ∧ poly.length = nt ∧
    ∀ j < nt, poly[j]? = some ⟨ws.getD (1 + 3 * j) 0#64, ws.getD (2 + 3 * j) 0#64,
      ws.getD (3 + 3 * j) 0#64⟩ := by
  unfold parsePolyAt at h
  split at h
  · rename_i hpos; dsimp only at h
    split at h
    · rename_i hok
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨hpoly, hlen⟩
      have hdtLen : ∀ (pos k : Nat), (decodeTermsAt ws pos k).length = k := by
        intro pos k; induction k generalizing pos with
        | zero => rfl
        | succ k ih => simp [decodeTermsAt, ih]
      have hdtGet : ∀ (pos k j : Nat), j < k →
          (decodeTermsAt ws pos k)[j]? =
            some ⟨ws.getD (pos + 3 * j) 0#64, ws.getD (pos + 3 * j + 1) 0#64,
              ws.getD (pos + 3 * j + 2) 0#64⟩ := by
        intro pos k; induction k generalizing pos with
        | zero => intro j hj; omega
        | succ k ih =>
          intro j hj; cases j with
          | zero => simp [decodeTermsAt]
          | succ j =>
            simp only [decodeTermsAt, List.getElem?_cons_succ]
            rw [ih (pos + 3) j (by omega)]
            congr 2 <;> exact congrArg (fun idx => ws.getD idx 0#64) (by omega)
      refine ⟨hpos, hok.1, by omega, by rw [← hpoly, hdtLen], fun j hj => ?_⟩
      rw [← hpoly, hdtGet 1 _ j hj]
      congr 2 <;> exact congrArg (fun idx => ws.getD idx 0#64) (by omega)
    · cases h
  · cases h

theorem bv_bytesOf_i64_length (ws : List (BitVec 64)) :
    (bytesOf (t := i64) ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    unfold bytesOf at ih ⊢
    rw [List.flatMap_cons, List.length_append, ih, Int.toBytes_length]
    change 8 + 8 * rest.length = 8 * (rest.length + 1); omega

theorem bv_rd64Bv64_of_bytesOf {ws : List (BitVec 64)} {bs : List UInt8} {k : Nat}
    (hb : bytesOf (t := i64) ws = bs) (hk : k < ws.length) :
    rd64Bv64 bs (8 * k) = ws.getD k 0#64 := by
  unfold rd64Bv64
  rw [bytesOf_i64_getD_rd64Bs hb hk]

theorem bv_soa_store0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {soaPtr accBv c : BitVec 64} {soaWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]}
    (hacc : accBv.toNat < soaWs.length) (hlen : soaWs.length < 2 ^ 32)
    (hm : (array (t := i64) soaPtr soaWs ⋆ R) m)
    (hk : ∀ m', (array (t := i64) soaPtr (soaWs.set accBv.toNat c) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var accBv, Arg.imm 8, ())) fun o0 =>
      .let_ (Op.mk (.add i64) (Arg.var soaPtr, Arg.var o0.fst, ())) fun p0 =>
      .store (t := i64) (Arg.var c) (Arg.var p0.fst) k) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      apply hk
      have he0 : (accBv * 8#64).toNat / 8 = accBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      simp only [he0] at *; framecalc

theorem bv_soa_store1 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {soaPtr capBv accBv m0 : BitVec 64} {soaWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]}
    (hcap : capBv.toNat < 2 ^ 30) (hacc : accBv.toNat < capBv.toNat)
    (hlen : soaWs.length = 3 * capBv.toNat)
    (hm : (array (t := i64) soaPtr soaWs ⋆ R) m)
    (hk : ∀ m', (array (t := i64) soaPtr (soaWs.set (capBv.toNat + accBv.toNat) m0) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var capBv, Arg.var accBv, ())) fun i1 =>
      .let_ (Op.mk (.mul i64) (Arg.var i1.fst, Arg.imm 8, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (Arg.var soaPtr, Arg.var o1.fst, ())) fun p1 =>
      .store (t := i64) (Arg.var m0) (Arg.var p1.fst) k) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      apply hk
      have he1 : ((capBv + accBv) * 8#64).toNat / 8 = capBv.toNat + accBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [he1] at *; framecalc

theorem bv_soa_store2 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {soaPtr capBv accBv m1 : BitVec 64} {soaWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]}
    (hcap : capBv.toNat < 2 ^ 30) (hacc : accBv.toNat < capBv.toNat)
    (hlen : soaWs.length = 3 * capBv.toNat)
    (hm : (array (t := i64) soaPtr soaWs ⋆ R) m)
    (hk : ∀ m', (array (t := i64) soaPtr (soaWs.set (2 * capBv.toNat + accBv.toNat) m1) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.var capBv, ())) fun i2a =>
      .let_ (Op.mk (.add i64) (Arg.var i2a.fst, Arg.var accBv, ())) fun i2 =>
      .let_ (Op.mk (.mul i64) (Arg.var i2.fst, Arg.imm 8, ())) fun o2 =>
      .let_ (Op.mk (.add i64) (Arg.var soaPtr, Arg.var o2.fst, ())) fun p2 =>
      .store (t := i64) (Arg.var m1) (Arg.var p2.fst) k) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      apply hk
      have he2 : ((2#64 * capBv + accBv) * 8#64).toNat / 8 = 2 * capBv.toNat + accBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [he2] at *; framecalc

theorem bv_soa_store0_sub0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {soaPtr accBv c : BitVec 64} {soaWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]}
    (hacc : accBv.toNat < soaWs.length) (hlen : soaWs.length < 2 ^ 32)
    (hm : (array (t := i64) soaPtr soaWs ⋆ R) m)
    (hk : ∀ m', (array (t := i64) soaPtr (soaWs.set accBv.toNat (0#64 - c)) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var accBv, Arg.imm 8, ())) fun o0 =>
      .let_ (Op.mk (.add i64) (Arg.var soaPtr, Arg.var o0.fst, ())) fun p0 =>
      .let_ (Op.mk (.sub i64) (Arg.imm 0, Arg.var c, ())) fun nc =>
      .store (t := i64) (Arg.var nc.fst) (Arg.var p0.fst) k) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      apply hk
      have he0 : (accBv * 8#64).toNat / 8 = accBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      simp only [he0] at *; framecalc

/-! ## 2. `sc_bv_neg_poly_acc_wp` -/

private theorem wp_let_sub0_var {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {c : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (0#64 - c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (Arg.imm 0, Arg.var c, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_let_bv_poly_term_off {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {base j : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k ((base + 3#64 * j) * 8#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.imm 3, Arg.var j, ())) fun m1 =>
      .let_ (Op.mk (.add i64) (Arg.imm base, Arg.var m1.fst, ())) fun s1 =>
      .let_ (Op.mk (.mul i64) (Arg.var s1.fst, Arg.imm 8, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_let_cmp_ugt_ret_val {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b retVal : BitVec 64} {e : Expr Val Cont [i64]}
    (hfail : Q (retVal, ()) m)
    (hle : a.toNat ≤ b.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var a, Arg.var b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm retVal, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hle (by bv_omega)

private theorem wp_let_sub_ugt_ret_val {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b c retVal : BitVec 64} {e : Expr Val Cont [i64]}
    (hfail : Q (retVal, ()) m)
    (hle : c.toNat ≤ (a - b).toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (Arg.var a, Arg.var b, ())) fun ⟨d, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var c, Arg.var d, ()))
        fun ⟨r, ⟨⟩⟩ => .jnz (Arg.var r) (.ret (Arg.imm retVal, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hle (by bv_omega)

private theorem bv_neg_poly_step_eval {soaWs0 soaWs : List (BitVec 64)} {poly : List BvTerm}
    {cap acc0 acc j : Nat} {c m0 m1 : BitVec 64}
    (haccLt : acc < cap) (hwsLen : soaWs.length = 3 * cap)
    (hget : poly[j]? = some ⟨c, m0, m1⟩)
    (hprev : ∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
      evalPoly env (termsSlice soaWs cap 0 acc) =
        evalPoly env (termsSlice soaWs0 cap 0 acc0) +
        evalPoly env ((poly.take j).map fun t => ⟨0#64 - t.coeff, t.m0, t.m1⟩)) :
    let soaWs' := ((soaWs.set acc (0#64 - c)).set (cap + acc) m0).set (2 * cap + acc) m1
    ∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
      evalPoly env (termsSlice soaWs' cap 0 (acc + 1)) =
        evalPoly env (termsSlice soaWs0 cap 0 acc0) +
        evalPoly env ((poly.take (j + 1)).map fun t => ⟨0#64 - t.coeff, t.m0, t.m1⟩) := by
  intro soaWs' w hw env
  have hjLt : j < poly.length := by
    cases Nat.lt_or_ge j poly.length with
    | inl h => exact h
    | inr h => rw [List.getElem?_eq_none h] at hget; cases hget
  have htk : poly.take (j + 1) = poly.take j ++ [⟨c, m0, m1⟩] := by
    rw [List.take_add_one, hget]; simp
  rw [bv_termsSlice_write_snoc soaWs cap acc (0#64 - c) m0 m1 haccLt (by omega),
    evalPoly_snoc, hprev w hw env, htk, List.map_append, List.map_singleton,
    evalPoly_snoc, BitVec.add_assoc]

theorem wp_let_add_imm_bv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var a, Arg.imm b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem sc_bv_neg_poly_acc_wp (Γ : Env) (hRd64 : Γ.Has "sc_rd64" scRd64Spec) :
    ∀ xs m Q X, scBvNegPolyAccSpec xs m Q X → Func.wp Γ sc_bv_neg_poly_acc_body xs m Q X := by
  rintro ⟨polyPtr, soaPtr, capBv, accLen0, ⟨⟩⟩ mem Q X
    ⟨polyBytes, polyWs, soaWs0, poly, R, hm, hbo, hparse, hpb60, hcapPos, hcap30, hsoaLen,
     hacc0Le, hQ⟩
  unfold Func.wp sc_bv_neg_poly_acc_body
  obtain ⟨hwsPos, hntLe, hwsLen, hpolyLen, hpolyGet⟩ := bv_parsePolyAt_elim hparse
  have hpbLen : polyBytes.length = 8 * polyWs.length := by rw [← hbo]; exact bv_bytesOf_i64_length _
  have hretFail : Q (0xFFFFFFFFFFFFFFFF, ()) mem :=
    hQ 0xFFFFFFFFFFFFFFFF soaWs0 mem hsoaLen hm (fun h => absurd BitVec.ofNat_eq_ofNat.symm h)
  have hpbMem : (bytes polyPtr polyBytes ⋆ (array (t := i64) soaPtr soaWs0 ⋆ R)) mem := by
    framecalc using hm
  dsimp only
  refine wp_rd64_imm hRd64 hpbMem hpb60 (by change 0 + 8 ≤ _; omega) ?_; dsimp only
  let ntBv := rd64Bv64 polyBytes (0 : BitVec 64).toNat
  have hntEq : ntBv = polyWs.getD 0 0#64 := by
    dsimp only [ntBv]
    rw [show (0 : BitVec 64).toNat = 8 * 0 by decide]
    exact bv_rd64Bv64_of_bytesOf (k := 0) hbo hwsPos
  have hntToNat : ntBv.toNat = (polyWs.getD 0 0#64).toNat := congrArg BitVec.toNat hntEq
  have hntNat : ntBv.toNat = poly.length := by rw [hntToNat, hpolyLen]
  refine wp_let_cmp_ugt_ret_val (by exact hretFail) fun hntLeCap => ?_
  refine wp_let_sub_ugt_ret_val (by exact hretFail) fun hntLeRem => ?_
  change ntBv.toNat ≤ (capBv - accLen0).toNat at hntLeRem
  have hsumLe : accLen0.toNat + ntBv.toNat ≤ capBv.toNat := by
    rw [bv64_sub_toNat_eq hacc0Le] at hntLeRem; omega
  refine wp_loop_inv (ts := [i64, i64])
    (fun (accBv, jBv, ()) ml =>
      jBv.toNat ≤ ntBv.toNat ∧ accBv.toNat = accLen0.toNat + jBv.toNat ∧
      ∃ soaWs : List (BitVec 64), soaWs.length = 3 * capBv.toNat ∧
        (bytes polyPtr polyBytes ⋆ array (t := i64) soaPtr soaWs ⋆ R) ml ∧
        ∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
          evalPoly env (termsSlice soaWs capBv.toNat 0 accBv.toNat) =
            evalPoly env (termsSlice soaWs0 capBv.toNat 0 accLen0.toNat) +
            evalPoly env ((poly.take jBv.toNat).map fun t => ⟨0#64 - t.coeff, t.m0, t.m1⟩))
    (fun (_, jBv, ()) _ => ntBv.toNat - jBv.toNat)
    (by rintro J hJ; simp only [wp]
        exact hJ (accLen0, 0#64, ()) mem ⟨Nat.zero_le _, by simp, soaWs0, hsoaLen, hm,
          fun w _ env => by simp [evalPoly]⟩) ?_
  rintro J ⟨accBv, jBv, ⟨⟩⟩ ml ⟨hjLe, haccEq, soaWs, hsoaL, hmL, heval⟩ ih
  try dsimp only [Blocks.get]
  refine wp_let_cmp_ult_split (fun hjLt => ?_) (fun hjGe => ?_)
  · dsimp only at hjLt; change jBv.toNat < ntBv.toNat at hjLt
    have ho1 : ((1#64 + 3#64 * jBv) * 8#64).toNat = 8 * (1 + 3 * jBv.toNat) := by
      simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have ho2 : ((2#64 + 3#64 * jBv) * 8#64).toNat = 8 * (2 + 3 * jBv.toNat) := by
      simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have ho3 : ((3#64 + 3#64 * jBv) * 8#64).toNat = 8 * (3 + 3 * jBv.toNat) := by
      simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hpbL : (bytes polyPtr polyBytes ⋆ (array (t := i64) soaPtr soaWs ⋆ R)) ml := by
      framecalc using hmL
    refine wp_let_bv_poly_term_off ?_; dsimp only
    refine wp_rd64_at hRd64 hpbL hpb60
      (by change ((1#64 + 3#64 * jBv) * 8#64).toNat + 8 ≤ _; rw [ho1]; omega) ?_; dsimp only
    refine wp_let_bv_poly_term_off ?_; dsimp only
    refine wp_rd64_at hRd64 hpbL hpb60
      (by change ((2#64 + 3#64 * jBv) * 8#64).toNat + 8 ≤ _; rw [ho2]; omega) ?_; dsimp only
    refine wp_let_bv_poly_term_off ?_; dsimp only
    refine wp_rd64_at hRd64 hpbL hpb60
      (by change ((3#64 + 3#64 * jBv) * 8#64).toNat + 8 ≤ _; rw [ho3]; omega) ?_; dsimp only
    let cBv := rd64Bv64 polyBytes ((1 + 3 * jBv) * 8).toNat
    let m0Bv := rd64Bv64 polyBytes ((2 + 3 * jBv) * 8).toNat
    let m1Bv := rd64Bv64 polyBytes ((3 + 3 * jBv) * 8).toNat
    have hcEq : cBv = polyWs.getD (1 + 3 * jBv.toNat) 0#64 := by
      change rd64Bv64 polyBytes ((1#64 + 3#64 * jBv) * 8#64).toNat = _
      rw [ho1]; exact bv_rd64Bv64_of_bytesOf hbo (by omega)
    have hm0Eq : m0Bv = polyWs.getD (2 + 3 * jBv.toNat) 0#64 := by
      change rd64Bv64 polyBytes ((2#64 + 3#64 * jBv) * 8#64).toNat = _
      rw [ho2]; exact bv_rd64Bv64_of_bytesOf hbo (by omega)
    have hm1Eq : m1Bv = polyWs.getD (3 + 3 * jBv.toNat) 0#64 := by
      change rd64Bv64 polyBytes ((3#64 + 3#64 * jBv) * 8#64).toNat = _
      rw [ho3]; exact bv_rd64Bv64_of_bytesOf hbo (by omega)
    have hsoaL' : (array (t := i64) soaPtr soaWs ⋆ (bytes polyPtr polyBytes ⋆ R)) ml := by
      framecalc using hmL
    refine bv_soa_store0_sub0 (by omega) (by omega) hsoaL' fun m0a hm0a => ?_
    refine bv_soa_store1 hcap30 (by omega) (by rw [List.length_set]; exact hsoaL) hm0a
      fun m0b hm0b => ?_
    refine bv_soa_store2 hcap30 (by omega) (by rw [List.length_set, List.length_set]; exact hsoaL)
      hm0b fun m1 hm1 => ?_
    refine wp_let_add_imm_bv ?_; dsimp only; refine wp_let_add_imm_bv ?_; dsimp only
    simp only [wp]
    have hacc1 : (accBv + 1#64).toNat = accBv.toNat + 1 := bv64_toNat_add_one (by omega)
    have hj1 : (jBv + 1#64).toNat = jBv.toNat + 1 := bv64_toNat_add_one (by omega)
    refine ih (accBv + 1#64, jBv + 1#64, ()) m1 (by dsimp only; rw [hj1]; omega)
      ⟨by omega, by omega,
       ((soaWs.set accBv.toNat (0#64 - cBv)).set (capBv.toNat + accBv.toNat) m0Bv).set
         (2 * capBv.toNat + accBv.toNat) m1Bv,
       by rw [List.length_set, List.length_set, List.length_set]; exact hsoaL,
       by framecalc using hm1, fun w hw env => ?_⟩
    rw [hacc1, hj1]
    have hget := hpolyGet jBv.toNat (by omega)
    rw [← hcEq, ← hm0Eq, ← hm1Eq] at hget
    exact bv_neg_poly_step_eval (by omega) hsoaL hget heval w hw env
  · dsimp only at hjGe; change ntBv.toNat ≤ jBv.toNat at hjGe; simp only [wp]
    have hjEq : jBv.toNat = poly.length := by omega
    refine hQ accBv soaWs ml (by omega) hmL fun _ => ⟨by omega, by omega, fun w hw env => ?_⟩
    rw [heval w hw env, hjEq, List.take_length, evalPoly_neg_map hw env poly,
      ← BitVec.sub_eq_add_neg]

/-! ## 3. `sc_bv_read_monom_wp` -/

private theorem bv_prodStack_get_eq {w : Nat} (evalFn : Nat → BitVec w)
    (stk : List (BitVec 64)) (n : Nat) :
    evalBvProdStack evalFn ((List.range (n + 1)).map fun i => (stk.getD i 0#64).toNat) =
      evalBvProdStack evalFn ((List.range n).map fun i => (stk.getD i 0#64).toNat) *
        evalFn (stk.getD n 0#64).toNat := by
  rw [List.range_succ, List.map_append, List.map_singleton, evalBvProdStack_snoc]

private theorem bv_prodStack_set_congr (stk : List (BitVec 64)) (n k : Nat) (v : BitVec 64)
    (hk : n ≤ k) :
    ((List.range n).map fun i => ((stk.set k v).getD i 0#64).toNat) =
      ((List.range n).map fun i => (stk.getD i 0#64).toNat) := by
  apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
  rw [list_getD_set_ne (by omega)]

theorem bv_vmap_env_eq {prob : SundanceProb} (M : Model (probToSig prob)) (ρ : VarEnv M)
    {vmapBytes : List UInt8} {nVars w v : Nat} (hv : v < nVars) :
    mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVars) v =
      evalBvNode prob M ρ w (rd32Bs vmapBytes (4 * (1 + v))).toNat := by
  unfold mkBvPolyEnv bvVmapFromBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]
  rfl

private theorem wp_bv_stk_init {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {stkPtr rootTid : BitVec 64} {stkWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]}
    (hlen : stkWs.length = 32) (hm : (array (t := i64) stkPtr stkWs ⋆ R) m)
    (hk : ∀ m', (array (t := i64) stkPtr (stkWs.set 0 rootTid) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (Arg.var p0.fst, Arg.imm 8, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (Arg.var stkPtr, Arg.var p1.fst, ())) fun p2 =>
      .store (t := i64) (Arg.var rootTid) (Arg.var p2.fst) k) m := by
  sym => fsteps_nogrp; tactic => apply hk; framecalc

private theorem wp_bv_stk_load {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {stkPtr spBv : BitVec 64} {stkWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val Cont [i64]}
    (hspLt : spBv.toNat < stkWs.length) (hlen : stkWs.length = 32)
    (hm : (array (t := i64) stkPtr stkWs ⋆ R) m)
    (hk : wp Γ Q X (k (stkWs.getD spBv.toNat 0#64)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var spBv, Arg.imm 8, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (Arg.var stkPtr, Arg.var o1.fst, ())) fun p1 =>
      .load i64 (Arg.var p1.fst) k) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      have heq : (spBv * 8#64).toNat / 8 = spBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      have hget : stkWs[(spBv * 8#64).toNat / 8]'(by omega) = stkWs.getD spBv.toNat 0#64 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hcongr : ∀ a b (ha : a < stkWs.length) (hb : b < stkWs.length),
            a = b → stkWs[a]'ha = stkWs[b]'hb := by rintro a _ _ _ rfl; rfl
        exact hcongr _ _ _ _ heq
      simpa only [hget] using hk

private theorem wp_bv_stk_store1 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {stkPtr spBv v : BitVec 64} {stkWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]}
    (hspLt : spBv.toNat < 32) (hlen : stkWs.length = 32)
    (hm : (array (t := i64) stkPtr stkWs ⋆ R) m)
    (hk : ∀ m', (array (t := i64) stkPtr (stkWs.set spBv.toNat v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var spBv, Arg.imm 8, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (Arg.var stkPtr, Arg.var o1.fst, ())) fun p1 =>
      .store (t := i64) (Arg.var v) (Arg.var p1.fst) k) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      apply hk
      have heq : (spBv * 8#64).toNat / 8 = spBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      simp only [heq] at *; framecalc

private theorem wp_bv_stk_store2 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {stkPtr spBv v0 v1 : BitVec 64} {stkWs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]}
    (hspLt : spBv.toNat + 2 ≤ 32) (hlen : stkWs.length = 32)
    (hm : (array (t := i64) stkPtr stkWs ⋆ R) m)
    (hk : ∀ m', (array (t := i64) stkPtr
      ((stkWs.set spBv.toNat v0).set (spBv.toNat + 1) v1) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var spBv, Arg.imm 8, ())) fun o0 =>
      .let_ (Op.mk (.add i64) (Arg.var stkPtr, Arg.var o0.fst, ())) fun p0 =>
      .store (t := i64) (Arg.var v0) (Arg.var p0.fst)
      (.let_ (Op.mk (.add i64) (Arg.var spBv, Arg.imm 1, ())) fun s1 =>
      .let_ (Op.mk (.mul i64) (Arg.var s1.fst, Arg.imm 8, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (Arg.var stkPtr, Arg.var o1.fst, ())) fun p1 =>
      .store (t := i64) (Arg.var v1) (Arg.var p1.fst) k)) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      apply hk
      have he0 : (spBv * 8#64).toNat / 8 = spBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      have he1 : ((spBv + 1#64) * 8#64).toNat / 8 = spBv.toNat + 1 := by
        simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [he0, he1] at *; framecalc

private theorem wp_bv_out_store3_ret1 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {outPtr c m0 m1 o0 o1 o2 : BitVec 64} {R : Mem 64 → Prop}
    (hm : (array (t := i64) outPtr [o0, o1, o2] ⋆ R) m)
    (hk : ∀ m', (array (t := i64) outPtr [c, m0, m1] ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun i0 =>
      .let_ (Op.mk (.mul i64) (Arg.var i0.fst, Arg.imm 8, ())) fun o0' =>
      .let_ (Op.mk (.add i64) (Arg.var outPtr, Arg.var o0'.fst, ())) fun p0 =>
      .store (t := i64) (Arg.var c) (Arg.var p0.fst)
      (.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun i1 =>
      .let_ (Op.mk (.mul i64) (Arg.var i1.fst, Arg.imm 8, ())) fun o1' =>
      .let_ (Op.mk (.add i64) (Arg.var outPtr, Arg.var o1'.fst, ())) fun p1 =>
      .store (t := i64) (Arg.var m0) (Arg.var p1.fst)
      (.let_ (Op.mk (.sext 32 64) (Arg.imm 2, ())) fun i2 =>
      .let_ (Op.mk (.mul i64) (Arg.var i2.fst, Arg.imm 8, ())) fun o2' =>
      .let_ (Op.mk (.add i64) (Arg.var outPtr, Arg.var o2'.fst, ())) fun p2 =>
      .store (t := i64) (Arg.var m1) (Arg.var p2.fst) (.ret (Arg.imm 1, ()))))) m := by
  sym => fsteps_nogrp; tactic => framecalc

theorem wp_join_grp2_bv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {P : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {body : Tup Val [i64, i64] → Expr Val Cont [i64]}
    {e : Tup Cont [[i64, i64]] → Expr Val Cont [i64]}
    (hbody : ∀ a b m', P a b m' → wp Γ Q X (body (a, b, ())) m')
    (he : ∀ Js : Tup Cont [[i64, i64]],
      (∀ a b m', P a b m' → Js.fst (a, b, ()) m') → wp Γ Q X (e Js) m) :
    wp Γ Q X (.group (sig := [[i64, i64]]) (fun _ => .cons body .nil) e) m := by
  simp only [wp]
  rintro ⟨J, ⟨⟩⟩ hCl
  exact he (J, ()) fun a b m' hp => hCl.1 (a, b, ()) m' (hbody a b m' hp)

private theorem wp_bv_shl_add_lo {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {v m0 m1 : BitVec 64} {J : Cont [i64, i64]}
    (hlt : v.toNat < 8)
    (hJ : J (m0 + (1#64 <<< (8 * v.toNat)), m1, ()) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var v, Arg.imm 8, ())) fun s0 =>
      .let_ (Op.mk (.shl i64) (Arg.imm 1, Arg.var s0.fst, ())) fun b0 =>
      .let_ (Op.mk (.add i64) (Arg.var m0, Arg.var b0.fst, ())) fun n0 =>
      .jump J (Arg.var n0.fst, Arg.var m1, ())) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      have hsh : (v * 8).toNat % 64 = 8 * v.toNat := by
        rw [BitVec.toNat_mul]; change (v.toNat * 8 % 2 ^ 64) % 64 = 8 * v.toNat; omega
      rw [hsh]; exact hJ

private theorem wp_bv_shl_add_hi {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {v m0 m1 : BitVec 64} {J : Cont [i64, i64]}
    (hge : 8 ≤ v.toNat) (hlt : v.toNat < 16)
    (hJ : J (m0, m1 + (1#64 <<< (8 * (v.toNat - 8))), ()) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (Arg.var v, Arg.imm 8, ())) fun d1 =>
      .let_ (Op.mk (.mul i64) (Arg.var d1.fst, Arg.imm 8, ())) fun s1 =>
      .let_ (Op.mk (.shl i64) (Arg.imm 1, Arg.var s1.fst, ())) fun b1 =>
      .let_ (Op.mk (.add i64) (Arg.var m1, Arg.var b1.fst, ())) fun n1 =>
      .jump J (Arg.var m0, Arg.var n1.fst, ())) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      have hsh : ((v - 8) * 8).toNat % 64 = 8 * (v.toNat - 8) := by
        rw [BitVec.toNat_mul, BitVec.toNat_sub]
        change ((2 ^ 64 - 8 + v.toNat) % 2 ^ 64 * 8 % 2 ^ 64) % 64 = 8 * (v.toNat - 8); omega
      rw [hsh]; exact hJ

private theorem wp_let_cmp_ult_imm_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : a.toNat < b.toNat → wp Γ Q X eT m) (hF : b.toNat ≤ a.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun c => .jnz (Arg.var c.fst) eT eF) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by bv_omega)
    · tactic => exact hF (by bv_omega)

private theorem wp_bv_vmap_add_lane {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {v m0 m1 : BitVec 64} {body : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hv : v.toNat < 16)
    (hk : let m0' := if v.toNat < 8 then m0 + (1#64 <<< (8 * v.toNat)) else m0
      let m1' := if v.toNat < 8 then m1 else m1 + (1#64 <<< (8 * (v.toNat - 8)))
      wp Γ Q X (body (m0', m1', ())) m) :
    wp Γ Q X (.group (sig := [[i64, i64]]) (fun _ => .cons body .nil) fun J =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var v, Arg.imm 8, ())) fun c =>
      .jnz (Arg.var c.fst)
        (.let_ (Op.mk (.mul i64) (Arg.var v, Arg.imm 8, ())) fun s0 =>
         .let_ (Op.mk (.shl i64) (Arg.imm 1, Arg.var s0.fst, ())) fun b0 =>
         .let_ (Op.mk (.add i64) (Arg.var m0, Arg.var b0.fst, ())) fun n0 =>
         .jump J.fst (Arg.var n0.fst, Arg.var m1, ()))
        (.let_ (Op.mk (.sub i64) (Arg.var v, Arg.imm 8, ())) fun d1 =>
         .let_ (Op.mk (.mul i64) (Arg.var d1.fst, Arg.imm 8, ())) fun s1 =>
         .let_ (Op.mk (.shl i64) (Arg.imm 1, Arg.var s1.fst, ())) fun b1 =>
         .let_ (Op.mk (.add i64) (Arg.var m1, Arg.var b1.fst, ())) fun n1 =>
         .jump J.fst (Arg.var m0, Arg.var n1.fst, ()))) m := by
  refine wp_join_grp2_bv
    (P := fun a b m' => m' = m ∧
      a = (if v.toNat < 8 then m0 + (1#64 <<< (8 * v.toNat)) else m0) ∧
      b = (if v.toNat < 8 then m1 else m1 + (1#64 <<< (8 * (v.toNat - 8)))))
    (by rintro _ _ _ ⟨rfl, rfl, rfl⟩; exact hk) fun J hJ => ?_
  refine wp_let_cmp_ult_imm_split (fun hlt => ?_) (fun hge => ?_)
  · change v.toNat < 8 at hlt
    exact wp_bv_shl_add_lo hlt (hJ _ _ _ ⟨rfl, by simp [hlt], by simp [hlt]⟩)
  · change 8 ≤ v.toNat at hge
    have hnot : ¬ v.toNat < 8 := by omega
    exact wp_bv_shl_add_hi hge hv (hJ _ _ _ ⟨rfl, by simp [hnot], by simp [hnot]⟩)

private theorem wp_bv_hi_mask_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {m0 m1 : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m)
    (hval : monomValid m0 m1 → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.or i64) (Arg.var m0, Arg.var m1, ())) fun u =>
      .let_ (Op.mk (.and i64) (Arg.var u.fst, Arg.imm 0x8080808080808080, ())) fun a =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var a.fst, Arg.imm 0, ())) fun c =>
      .jnz (Arg.var c.fst) (.ret (Arg.imm 0, ())) e) m := by
  sym =>
    fsteps_nogrp
    tactic => exact hval (monomValid_of_or_and_eq_zero (by assumption))

theorem wp_bv_add1_mul4 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {v : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k ((1#64 + v) * 4#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.imm 1, Arg.var v, ())) fun s =>
      .let_ (Op.mk (.mul i64) (Arg.var s.fst, Arg.imm 4, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem wp_let_mul_var {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var a, Arg.var b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem wp_let_sub_imm_bv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (Arg.var a, Arg.imm b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_let_add_imm_bv1 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var a, Arg.imm b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem wp_let_cmp_ugt_imm_split_bv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : b.toNat < a.toNat → wp Γ Q X eT m) (hF : a.toNat ≤ b.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) eT eF) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact hT (by bv_omega)
    · tactic => exact hF (by bv_omega)

private theorem wp_let_cmp_uge_imm_ret0_bv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hlt : a.toNat < b.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hlt (by bv_omega)

private theorem wp_let_add2_ugt_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b c : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hle : (a + b).toNat ≤ c.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var a, Arg.imm b, ())) fun s =>
      .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var s.fst, Arg.imm c, ())) fun r =>
      .jnz (Arg.var r.fst) (.ret (Arg.imm 0, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hle (by bv_omega)

private theorem wp_let_eq_and_eq_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b c d : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hT : a = b → c = d → wp Γ Q X eT m)
    (hF : (a ≠ b ∨ c ≠ d) → wp Γ Q X eF m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => eF) .nil) fun Jf =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var a, Arg.imm b, ())) fun r1 =>
      .jnz (Arg.var r1.fst)
        (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var c, Arg.imm d, ())) fun r2 =>
         .jnz (Arg.var r2.fst) eT (.jump Jf.fst ()))
        (.jump Jf.fst ())) m := by
  refine wp_join_grp_mem (fun () => a ≠ b ∨ c ≠ d) (fun _ h => hF h) ?_
  rintro Jf hJf
  refine wp_let_cmp_eq_imm_split (fun hab => ?_) (fun hne => by
    simp only [wp]; exact hJf () (Or.inl hne))
  exact wp_let_cmp_eq_imm_split (fun hcd => hT hab hcd) (fun hne => by
    simp only [wp]; exact hJf () (Or.inr hne))

private theorem bv_monom_step_var {prob : SundanceProb} {vmapBytes : List UInt8}
    {nVars w v : Nat} {rootTid c m0 m1 tid : BitVec 64} {stkWs : List (BitVec 64)} {sp : Nat}
    (hv : v < nVars) (hnv16 : nVars ≤ 16) (hval : monomValid m0 m1)
    (hmatch : (rd32Bs vmapBytes (4 * (1 + v))).toNat = tid.toNat)
    (hinv : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVars)
      evalTerm env ⟨c, m0, m1⟩ *
        (evalBvProdStack (evalBvNode prob M ρ w)
          ((List.range sp).map fun i => (stkWs.getD i 0#64).toNat) *
        evalBvNode prob M ρ w tid.toNat) = evalBvNode prob M ρ w rootTid.toNat) :
    let m0' := if v < 8 then m0 + (1#64 <<< (8 * v)) else m0
    let m1' := if v < 8 then m1 else m1 + (1#64 <<< (8 * (v - 8)))
    ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVars)
      evalTerm env ⟨c, m0', m1'⟩ *
        evalBvProdStack (evalBvNode prob M ρ w)
          ((List.range sp).map fun i => (stkWs.getD i 0#64).toNat) =
        evalBvNode prob M ρ w rootTid.toNat := by
  intro m0' m1' M ρ env
  have heq := hinv M ρ
  have hvEq : env v = evalBvNode prob M ρ w tid.toNat := by
    dsimp only [env]; rw [bv_vmap_env_eq M ρ hv, hmatch]
  have hmul : evalTerm env ⟨c, m0', m1'⟩ =
      evalTerm env ⟨c, m0, m1⟩ * evalBvNode prob M ρ w tid.toNat := by
    unfold evalTerm; dsimp only [m0', m1']
    by_cases h8 : v < 8
    · simp only [h8, ↓reduceIte]
      rw [evalMonom_add_var_lo h8 hval env, hvEq, BitVec.mul_assoc]
    · simp only [h8, ↓reduceIte]
      rw [evalMonom_add_var_hi (by omega) (by omega) hval env, hvEq, BitVec.mul_assoc]
  rw [hmul]; rw [← heq]; ac_rfl

private theorem bv_monom_step_lit0 {prob : SundanceProb} {vmapBytes : List UInt8}
    {nVars w : Nat} {rootTid c m0 m1 tid : BitVec 64} {stkWs : List (BitVec 64)} {sp : Nat}
    {nd : NodeRec} {sr : SortRec}
    (htyp : ProbTyped prob) (hw : ValidWidth w) (hnd : prob.nodes[tid.toNat]? = some nd)
    (hop : nd.op = NodeOp.bvLit.toUInt16) (har : nd.ar = .literal) (ha1 : nd.a1.toNat = 0)
    (hsr : prob.sorts[nd.sortId.toNat]? = some sr) (hbv : sr.kind = .bv) (hsw : sr.a.toNat = w)
    (hinv : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVars)
      evalTerm env ⟨c, m0, m1⟩ *
        (evalBvProdStack (evalBvNode prob M ρ w)
          ((List.range sp).map fun i => (stkWs.getD i 0#64).toNat) *
        evalBvNode prob M ρ w tid.toNat) = evalBvNode prob M ρ w rootTid.toNat) :
    ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVars)
      evalTerm env ⟨0#64, m0, m1⟩ *
        evalBvProdStack (evalBvNode prob M ρ w)
          ((List.range sp).map fun i => (stkWs.getD i 0#64).toNat) =
        evalBvNode prob M ρ w rootTid.toNat := by
  intro M ρ env
  have heq := hinv M ρ
  have hl0 :=
    (evalBvNode_lit htyp M ρ (validWidth_pos hw) (validWidth_le64 hw) hnd hop har hsr hbv hsw).1 ha1
  simp only [hl0, BitVec.mul_zero] at heq
  unfold evalTerm; simp only [truncate_zero, BitVec.zero_mul]; exact heq

private theorem bv_monom_step_lit {prob : SundanceProb} {vmapBytes : List UInt8}
    {nVars w : Nat} {rootTid c m0 m1 tid w0Bv : BitVec 64} {stkWs : List (BitVec 64)} {sp : Nat}
    {nd : NodeRec} {sr : SortRec} {w0 : UInt64}
    (htyp : ProbTyped prob) (hw : ValidWidth w) (hnd : prob.nodes[tid.toNat]? = some nd)
    (hop : nd.op = NodeOp.bvLit.toUInt16) (har : nd.ar = .literal) (ha1 : 0 < nd.a1.toNat)
    (hlit : prob.lits[nd.a0.toNat]? = some w0) (hw0 : w0Bv = w0.toBitVec)
    (hsr : prob.sorts[nd.sortId.toNat]? = some sr) (hbv : sr.kind = .bv) (hsw : sr.a.toNat = w)
    (hinv : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVars)
      evalTerm env ⟨c, m0, m1⟩ *
        (evalBvProdStack (evalBvNode prob M ρ w)
          ((List.range sp).map fun i => (stkWs.getD i 0#64).toNat) *
        evalBvNode prob M ρ w tid.toNat) = evalBvNode prob M ρ w rootTid.toNat) :
    ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVars)
      evalTerm env ⟨c * w0Bv, m0, m1⟩ *
        evalBvProdStack (evalBvNode prob M ρ w)
          ((List.range sp).map fun i => (stkWs.getD i 0#64).toNat) =
        evalBvNode prob M ρ w rootTid.toNat := by
  intro M ρ env
  have heq := hinv M ρ
  have hlv :=
    (evalBvNode_lit htyp M ρ (validWidth_pos hw) (validWidth_le64 hw) hnd hop har hsr hbv hsw).2
      w0 ha1 hlit
  rw [hlv, ← hw0] at heq
  unfold evalTerm at heq ⊢; dsimp only at heq ⊢
  rw [truncate_mul (validWidth_le64 hw), ← heq]; ac_rfl

theorem probTyped_bv1_child {prob : SundanceProb} (htyp : ProbTyped prob)
    {tid : Nat} {nd : NodeRec} (hnd : prob.nodes[tid]? = some nd)
    (har : nd.ar = .inline1) (hop : nd.op = NodeOp.bvneg.toUInt16) :
    ∃ c0, prob.nodes[nd.a0.toNat]? = some c0 ∧ c0.sortId = nd.sortId := by
  have hlt : tid < prob.nodes.size := by
    cases Nat.lt_or_ge tid prob.nodes.size with
    | inl h => exact h | inr h => rw [Array.getElem?_eq_none h] at hnd; cases hnd
  obtain ⟨n', hn', _, _, hbody⟩ := htyp.2 tid hlt
  rw [hnd, Option.some.injEq] at hn'; subst hn'; rw [har] at hbody
  obtain ⟨c0, hc0, _, _, hcases⟩ := hbody
  rcases hcases with ⟨ho, _, _⟩ | ⟨ho, _, _⟩ | ⟨ho, _, _⟩ | ⟨_, _, hsid⟩ | ⟨ho, _, _⟩
  · rw [hop] at ho; cases ho
  · rw [hop] at ho; cases ho
  · rw [hop] at ho; cases ho
  · exact ⟨c0, hc0, hsid⟩
  · rw [hop] at ho; cases ho

theorem probTyped_bv2_children {prob : SundanceProb} (htyp : ProbTyped prob)
    {tid : Nat} {nd : NodeRec} (hnd : prob.nodes[tid]? = some nd)
    (har : nd.ar = .inline2)
    (hop : nd.op = NodeOp.bvadd.toUInt16 ∨ nd.op = NodeOp.bvsub.toUInt16 ∨
      nd.op = NodeOp.bvmul.toUInt16) :
    ∃ c0 c1, prob.nodes[nd.a0.toNat]? = some c0 ∧ prob.nodes[nd.a1.toNat]? = some c1 ∧
      c0.sortId = nd.sortId ∧ c1.sortId = nd.sortId := by
  have hlt : tid < prob.nodes.size := by
    cases Nat.lt_or_ge tid prob.nodes.size with
    | inl h => exact h | inr h => rw [Array.getElem?_eq_none h] at hnd; cases hnd
  obtain ⟨n', hn', _, _, hbody⟩ := htyp.2 tid hlt
  rw [hnd, Option.some.injEq] at hn'; subst hn'; rw [har] at hbody
  obtain ⟨c0, c1, hc0, hc1, _, _, _, _, hcases⟩ := hbody
  rcases hcases with ⟨ho, _, _, _⟩ | ⟨ho, _, _⟩ | ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ |
    ⟨ho, _, _, _⟩ | ⟨ho, _, _, _⟩ | ⟨_, _, h01, h0n⟩
  · rcases hop with h | h | h <;> (rcases ho with ho | ho | ho | ho <;> (rw [h] at ho; cases ho))
  · rcases hop with h | h | h <;> (rcases ho with ho | ho <;> (rw [h] at ho; cases ho))
  · rcases hop with h | h | h <;> (rcases ho with ho | ho | ho <;> (rw [h] at ho; cases ho))
  · rcases hop with h | h | h <;> (rcases ho with ho | ho | ho | ho <;> (rw [h] at ho; cases ho))
  · rcases hop with h | h | h <;> (rcases ho with ho | ho | ho <;> (rw [h] at ho; cases ho))
  · rcases hop with h | h | h <;> (rcases ho with ho | ho | ho | ho <;> (rw [h] at ho; cases ho))
  · exact ⟨c0, c1, hc0, hc1, h0n, h01.symm.trans h0n⟩

private theorem bv_monom_step_neg {prob : SundanceProb} {vmapBytes : List UInt8}
    {nVars w : Nat} {rootTid c m0 m1 tid a0Bv : BitVec 64} {stkWs : List (BitVec 64)} {sp : Nat}
    {nd : NodeRec} {sr : SortRec}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob) (hw : ValidWidth w)
    (hnd : prob.nodes[tid.toNat]? = some nd)
    (hop : nd.op = NodeOp.bvneg.toUInt16) (har : nd.ar = .inline1)
    (hsr : prob.sorts[nd.sortId.toNat]? = some sr) (hbv : sr.kind = .bv) (hsw : sr.a.toNat = w)
    (ha0 : a0Bv.toNat = nd.a0.toNat) (hspLt : sp < stkWs.length)
    (hstkOk : ∀ i < sp, NodeHasBvWidth prob (stkWs.getD i 0#64).toNat w)
    (hinv : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVars)
      evalTerm env ⟨c, m0, m1⟩ *
        (evalBvProdStack (evalBvNode prob M ρ w)
          ((List.range sp).map fun i => (stkWs.getD i 0#64).toNat) *
        evalBvNode prob M ρ w tid.toNat) = evalBvNode prob M ρ w rootTid.toNat) :
    let stk' := stkWs.set sp a0Bv
    (∀ i < sp + 1, NodeHasBvWidth prob (stk'.getD i 0#64).toNat w) ∧
    ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVars)
      evalTerm env ⟨c * 0xFFFFFFFFFFFFFFFF#64, m0, m1⟩ *
        evalBvProdStack (evalBvNode prob M ρ w)
          ((List.range (sp + 1)).map fun i => (stk'.getD i 0#64).toNat) =
        evalBvNode prob M ρ w rootTid.toNat := by
  intro stk'
  obtain ⟨c0, hc0, hs0⟩ := probTyped_bv1_child htyp hnd har hop
  have ha0Lt : nd.a0.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge nd.a0.toNat prob.nodes.size with
    | inl h => exact h | inr h => rw [Array.getElem?_eq_none h] at hc0; cases hc0
  refine ⟨fun i hi => ?_, fun M ρ => ?_⟩
  · by_cases hie : i = sp
    · subst hie; dsimp only [stk']; rw [list_getD_set_eq hspLt, ha0]
      exact ⟨ha0Lt, c0, hc0, sr, hs0 ▸ hsr, hbv, hsw⟩
    · dsimp only [stk']; rw [list_getD_set_ne (Ne.symm hie)]; exact hstkOk i (by omega)
  · dsimp only
    have heq := hinv M ρ
    have hev := ((evalBvNode_ops hwf htyp M ρ (validWidth_pos hw) hnd hsr hbv hsw).1 ⟨har, hop⟩).2
    rw [hev] at heq
    rw [bv_prodStack_get_eq, bv_prodStack_set_congr stkWs sp sp a0Bv (Nat.le_refl _),
      list_getD_set_eq hspLt, ha0]
    unfold evalTerm at heq ⊢; dsimp only at heq ⊢
    rw [truncate_mul (validWidth_le64 hw), truncate_neg_one (validWidth_le64 hw), ← heq]
    simp only [BitVec.mul_neg, BitVec.neg_mul, BitVec.mul_one]

private theorem bv_monom_step_mul {prob : SundanceProb} {vmapBytes : List UInt8}
    {nVars w : Nat} {rootTid c m0 m1 tid a0Bv a1Bv : BitVec 64} {stkWs : List (BitVec 64)}
    {sp : Nat} {nd : NodeRec} {sr : SortRec}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob) (hw : ValidWidth w)
    (hnd : prob.nodes[tid.toNat]? = some nd)
    (hop : nd.op = NodeOp.bvmul.toUInt16) (har : nd.ar = .inline2)
    (hsr : prob.sorts[nd.sortId.toNat]? = some sr) (hbv : sr.kind = .bv) (hsw : sr.a.toNat = w)
    (ha0 : a0Bv.toNat = nd.a0.toNat) (ha1 : a1Bv.toNat = nd.a1.toNat)
    (hsp2 : sp + 2 ≤ stkWs.length)
    (hstkOk : ∀ i < sp, NodeHasBvWidth prob (stkWs.getD i 0#64).toNat w)
    (hinv : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVars)
      evalTerm env ⟨c, m0, m1⟩ *
        (evalBvProdStack (evalBvNode prob M ρ w)
          ((List.range sp).map fun i => (stkWs.getD i 0#64).toNat) *
        evalBvNode prob M ρ w tid.toNat) = evalBvNode prob M ρ w rootTid.toNat) :
    let stk' := (stkWs.set sp a0Bv).set (sp + 1) a1Bv
    (∀ i < sp + 2, NodeHasBvWidth prob (stk'.getD i 0#64).toNat w) ∧
    ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVars)
      evalTerm env ⟨c, m0, m1⟩ *
        evalBvProdStack (evalBvNode prob M ρ w)
          ((List.range (sp + 2)).map fun i => (stk'.getD i 0#64).toNat) =
        evalBvNode prob M ρ w rootTid.toNat := by
  intro stk'
  obtain ⟨c0, c1, hc0, hc1, hs0, hs1⟩ := probTyped_bv2_children htyp hnd har (Or.inr (Or.inr hop))
  have ha0Lt : nd.a0.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge nd.a0.toNat prob.nodes.size with
    | inl h => exact h | inr h => rw [Array.getElem?_eq_none h] at hc0; cases hc0
  have ha1Lt : nd.a1.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge nd.a1.toNat prob.nodes.size with
    | inl h => exact h | inr h => rw [Array.getElem?_eq_none h] at hc1; cases hc1
  refine ⟨fun i hi => ?_, fun M ρ => ?_⟩
  · by_cases hi1 : i = sp + 1
    · subst hi1; dsimp only [stk']; rw [list_getD_set_eq (by simp; omega), ha1]
      exact ⟨ha1Lt, c1, hc1, sr, hs1 ▸ hsr, hbv, hsw⟩
    · dsimp only [stk']; rw [list_getD_set_ne (Ne.symm hi1)]
      by_cases hi0 : i = sp
      · subst hi0; rw [list_getD_set_eq (by omega), ha0]
        exact ⟨ha0Lt, c0, hc0, sr, hs0 ▸ hsr, hbv, hsw⟩
      · rw [list_getD_set_ne (Ne.symm hi0)]; exact hstkOk i (by omega)
  · dsimp only
    have heq := hinv M ρ
    have hev := ((evalBvNode_ops hwf htyp M ρ (validWidth_pos hw) hnd hsr hbv hsw).2.2.2
      ⟨har, hop⟩).2
    rw [hev] at heq
    rw [bv_prodStack_get_eq, bv_prodStack_get_eq,
      bv_prodStack_set_congr (stkWs.set sp a0Bv) sp (sp + 1) a1Bv (by omega),
      bv_prodStack_set_congr stkWs sp sp a0Bv (Nat.le_refl _),
      list_getD_set_eq (by simp; omega),
      list_getD_set_ne (by omega), list_getD_set_eq (by omega), ha0, ha1]
    rw [← heq]; ac_rfl

private theorem wp_join_grp4_bv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {P : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {body : Tup Val [i64, i64, i64, i64] → Expr Val Cont [i64]}
    {e : Tup Cont [[i64, i64, i64, i64]] → Expr Val Cont [i64]}
    (hbody : ∀ a b c d m', P a b c d m' → wp Γ Q X (body (a, b, c, d, ())) m')
    (he : ∀ Js : Tup Cont [[i64, i64, i64, i64]],
      (∀ a b c d m', P a b c d m' → Js.fst (a, b, c, d, ()) m') → wp Γ Q X (e Js) m) :
    wp Γ Q X (.group (sig := [[i64, i64, i64, i64]]) (fun _ => .cons body .nil) e) m := by
  simp only [wp]
  rintro ⟨J, ⟨⟩⟩ hCl
  exact he (J, ()) fun a b c d m' hp => hCl.1 (a, b, c, d, ()) m' (hbody a b c d m' hp)

private theorem wp_join_grp4_fwd {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {Jout : Cont [i64, i64, i64, i64]}
    {e : Tup Cont [[i64, i64, i64, i64]] → Expr Val Cont [i64]}
    (he : ∀ Js : Tup Cont [[i64, i64, i64, i64]],
      (∀ a b c d m', Jout (a, b, c, d, ()) m' → Js.fst (a, b, c, d, ()) m') → wp Γ Q X (e Js) m) :
    wp Γ Q X (.group (sig := [[i64, i64, i64, i64]])
      (fun _ => .cons (fun p => .jump Jout (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1,
        Arg.var p.2.2.2.1, ())) .nil) e) m :=
  wp_join_grp4_bv (P := fun a b c d m' => Jout (a, b, c, d, ()) m') (fun _ _ _ _ _ h => h) he

theorem wp_join_grp2_fwd_bv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {Jout : Cont [i64, i64]}
    {e : Tup Cont [[i64, i64]] → Expr Val Cont [i64]}
    (he : ∀ Js : Tup Cont [[i64, i64]],
      (∀ a b m', Jout (a, b, ()) m' → Js.fst (a, b, ()) m') → wp Γ Q X (e Js) m) :
    wp Γ Q X (.group (sig := [[i64, i64]])
      (fun _ => .cons (fun p => .jump Jout (Arg.var p.1, Arg.var p.2.1, ())) .nil) e) m :=
  wp_join_grp2_bv (P := fun a b m' => Jout (a, b, ()) m') (fun _ _ _ h => h) he

theorem wp_join_grp1_bv {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {P : BitVec 64 → Mem 64 → Prop}
    {body : Tup Val [i64] → Expr Val Cont [i64]}
    {e : Tup Cont [[i64]] → Expr Val Cont [i64]}
    (hbody : ∀ a m', P a m' → wp Γ Q X (body (a, ())) m')
    (he : ∀ Js : Tup Cont [[i64]],
      (∀ a m', P a m' → Js.fst (a, ()) m') → wp Γ Q X (e Js) m) :
    wp Γ Q X (.group (sig := [[i64]]) (fun _ => .cons body .nil) e) m := by
  simp only [wp]
  rintro ⟨J, ⟨⟩⟩ hCl
  exact he (J, ()) fun a m' hp => hCl.1 (a, ()) m' (hbody a m' hp)

theorem bv_ar_from_u16 {ar : ArityCode} :
    (ar.toUInt16.toNat = 1 → ar = .inline1) ∧
    (ar.toUInt16.toNat = 2 → ar = .inline2) ∧
    (ar.toUInt16.toNat = 4 → ar = .literal) := by
  cases ar <;> decide

private theorem bv_monom_carve_stk {probPtr vmapPtr stkPtr outPtr : BitVec 64}
    {probBytes vmapBytes : List UInt8} {o0 o1 o2 : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
      region stkPtr 256 ⋆ array (t := i64) outPtr [o0, o1, o2] ⋆ R) mem) :
    ∃ stkWs : List (BitVec 64), stkWs.length = 32 ∧
      (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
        array (t := i64) stkPtr stkWs ⋆ array (t := i64) outPtr [o0, o1, o2] ⋆ R) mem ∧
      ∀ (stkWs' : List (BitVec 64)) (c m0 m1 : BitVec 64) (m' : Mem 64),
        stkWs'.length = 32 →
        (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
          array (t := i64) stkPtr stkWs' ⋆ array (t := i64) outPtr [c, m0, m1] ⋆ R) m' →
        (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
          region stkPtr 256 ⋆ array (t := i64) outPtr [c, m0, m1] ⋆ R) m' := by
  have h1 : (region stkPtr 256 ⋆ (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
      array (t := i64) outPtr [o0, o1, o2] ⋆ R)) mem := by framecalc using hm
  obtain ⟨stkWs, hlen, h2⟩ := region_carve_array64_frame (cnt := 32) (by decide) (by decide) h1
  rw [array64_eq_array, show 256 - 8 * 32 = 0 from rfl, region_zero] at h2
  refine ⟨stkWs, hlen, by framecalc using h2, fun stkWs' c m0 m1 m' hlen' hm' => ?_⟩
  have ha : (array64 stkPtr stkWs' ⋆ (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
      array (t := i64) outPtr [c, m0, m1] ⋆ R)) m' := by
    rw [array64_eq_array]; framecalc using hm'
  have hb := sep_mono (fun _ h => array64_to_region_len hlen' (by decide) h) ha
  change (region stkPtr 256 ⋆ _) m' at hb; framecalc using hb

theorem sc_bv_read_monom_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec) (hRd64 : Γ.Has "sc_rd64" scRd64Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec) :
    ∀ xs m Q X, scBvReadMonomSpec xs m Q X → Func.wp Γ sc_bv_read_monom_body xs m Q X := by
  rintro ⟨probPtr, rootTid, vmapPtr, nVarsBv, stkPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, vmapBytes, w, o0, o1, o2, R, hm, hprob, hwf, htyp, hw, hvmap, hroot, hQ⟩
  unfold Func.wp sc_bv_read_monom_body
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hnoB := hpv.node_bound; have hloB := hpv.lit_bound
  obtain ⟨hnv16, hvmLen, hvmOk⟩ := hvmap
  have hvm60 : vmapBytes.length < 2 ^ 60 := by omega
  obtain ⟨stk0, hstk0L, hmCarv, hUnCarv⟩ := bv_monom_carve_stk hm
  have hpbMem : (bytes probPtr probBytes ⋆ (bytes vmapPtr vmapBytes ⋆
      array (t := i64) stkPtr stk0 ⋆ array (t := i64) outPtr [o0, o1, o2] ⋆ R)) mem := by
    framecalc using hmCarv
  dsimp only
  refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
  refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
  refine wp_rd32_imm hRd32 hpbMem hplen60 (by change 24 + 4 ≤ _; omega) ?_
  have hnoEq := probSecOff_bv64_toNat hph 2#64 (by change prob.hdr.layout.nodeOff < _; omega)
  have hloEq := probSecOff_bv64_toNat hph 4#64 (by change prob.hdr.layout.litOff < _; omega)
  have hnlEq := rd32Bv64_eq_of_off 24#64 rfl hpv.nLit_eq
  generalize hgno : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout (2#64).toNat)
    = nodeOff
  generalize hglo : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout (4#64).toNat)
    = litOff
  generalize hgnl : rd32Bv64 probBytes (24#64).toNat = nLit
  rw [hgno] at hnoEq; rw [hglo] at hloEq; rw [hgnl] at hnlEq
  clear hgno hglo hgnl; dsimp only
  change nodeOff.toNat = prob.hdr.layout.nodeOff at hnoEq
  change litOff.toNat = prob.hdr.layout.litOff at hloEq
  have hstkInitM : (array (t := i64) stkPtr stk0 ⋆ (bytes probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ array (t := i64) outPtr [o0, o1, o2] ⋆ R)) mem := by
    framecalc using hmCarv
  refine wp_bv_stk_init hstk0L hstkInitM fun m0 hm0 => ?_
  refine wp_loop_inv (ts := [i64, i64, i64, i64, i64])
    (fun (cBv, m0Bv, m1Bv, spBv, budBv, ()) ml =>
      spBv.toNat ≤ 32 ∧ monomValid m0Bv m1Bv ∧
      ∃ stkWs : List (BitVec 64), stkWs.length = 32 ∧
        (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
          array (t := i64) stkPtr stkWs ⋆ array (t := i64) outPtr [o0, o1, o2] ⋆ R) ml ∧
        (∀ i < spBv.toNat, NodeHasBvWidth prob (stkWs.getD i 0#64).toNat w) ∧
        ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
          let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVarsBv.toNat)
          evalTerm env ⟨cBv, m0Bv, m1Bv⟩ *
            evalBvProdStack (evalBvNode prob M ρ w)
              ((List.range spBv.toNat).map fun i => (stkWs.getD i 0#64).toNat) =
            evalBvNode prob M ρ w rootTid.toNat)
    (fun (_, _, _, _, budBv, ()) _ => budBv.toNat)
    (by rintro J hJ; simp only [wp]
        refine hJ (1#64, 0#64, 0#64, 1#64, 128#64, ()) m0
          ⟨by decide, ⟨by decide, by decide⟩, stk0.set 0 rootTid, by simp [hstk0L],
           by framecalc using hm0, fun i hi => by
            change i < 1 at hi; have : i = 0 := by omega
            subst this; rw [list_getD_set_eq (by omega)]; exact hroot,
           fun M ρ => by
            dsimp only; rw [show (1#64 : BitVec 64).toNat = 1 from rfl, List.range_one,
              List.map_singleton, list_getD_set_eq (by omega)]
            unfold evalTerm evalBvProdStack
            rw [truncate_one (validWidth_pos hw), evalMonom_zero, BitVec.mul_one,
              List.foldl_cons, List.foldl_nil, BitVec.one_mul, BitVec.one_mul]⟩) ?_
  rintro J ⟨cBv, m0Bv, m1Bv, spBv, budBv, ⟨⟩⟩ ml ⟨hspLe, hval, stkWs, hstkL, hmL, hstkOk, hinv⟩ ih
  try dsimp only [Blocks.get]
  have hret0L : Q (0#64, ()) ml :=
    hQ 0#64 o0 o1 o2 ml (Or.inl rfl) (hUnCarv stkWs o0 o1 o2 ml hstkL hmL)
      (fun h => absurd h (by decide))
  refine wp_join_grp_mem (fun () => spBv = 0#64 ∨ budBv = 0#64) (fun _ _ => by
    refine wp_let_cmp_ne_imm_ret0 hret0L fun hsp0 => ?_
    have houtM : (array (t := i64) outPtr [o0, o1, o2] ⋆ (bytes probPtr probBytes ⋆
        bytes vmapPtr vmapBytes ⋆ array (t := i64) stkPtr stkWs ⋆ R)) ml := by framecalc using hmL
    refine wp_bv_out_store3_ret1 houtM fun m1 hm1 => ?_
    refine hQ 1#64 cBv m0Bv m1Bv m1 (Or.inr rfl)
      (hUnCarv stkWs cBv m0Bv m1Bv m1 hstkL (by framecalc using hm1)) fun _ =>
      ⟨hval, fun M ρ => ?_⟩
    have h1 := hinv M ρ; dsimp only at hsp0; rw [hsp0] at h1
    simpa [evalBvProdStack] using h1) ?_
  rintro Jexit hJexit
  refine wp_let_cmp_ugt_imm_split_bv (fun hspPos => ?_) (fun hsp0 => by
    dsimp only at hsp0; change spBv.toNat ≤ 0 at hsp0
    simp only [wp]; exact hJexit () (Or.inl (BitVec.eq_of_toNat_eq (by change _ = 0; omega))))
  refine wp_let_cmp_ugt_imm_split_bv (fun hbudPos => ?_) (fun hbud0 => by
    dsimp only at hbud0; change budBv.toNat ≤ 0 at hbud0
    simp only [wp]; exact hJexit () (Or.inr (BitVec.eq_of_toNat_eq (by change _ = 0; omega))))
  dsimp only at hspPos hbudPos; change 0 < spBv.toNat at hspPos; change 0 < budBv.toNat at hbudPos
  have hbud1 : (budBv - 1#64).toNat < budBv.toNat := by
    rw [bv64_sub_toNat_eq (by change 1 ≤ budBv.toNat; omega)]
    change budBv.toNat - 1 < budBv.toNat; omega
  have hsp1 : (spBv - 1#64).toNat = spBv.toNat - 1 := by
    rw [bv64_sub_toNat_eq (by change 1 ≤ spBv.toNat; omega)]; rfl
  refine wp_let_sub_imm_bv ?_; dsimp only; refine wp_let_sub_imm_bv ?_; dsimp only
  have hstkM : (array (t := i64) stkPtr stkWs ⋆ (bytes probPtr probBytes ⋆
      bytes vmapPtr vmapBytes ⋆ array (t := i64) outPtr [o0, o1, o2] ⋆ R)) ml := by
    framecalc using hmL
  refine wp_bv_stk_load (by change (spBv - 1#64).toNat < stkWs.length; rw [hsp1]; omega)
    hstkL hstkM ?_
  let tidBv := stkWs.getD (spBv - 1#64).toNat 0#64
  have htidOk : NodeHasBvWidth prob tidBv.toNat w := hstkOk (spBv - 1#64).toNat (by omega)
  have hinvSplit : ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVarsBv.toNat)
      evalTerm env ⟨cBv, m0Bv, m1Bv⟩ *
        (evalBvProdStack (evalBvNode prob M ρ w)
          ((List.range (spBv - 1#64).toNat).map fun i => (stkWs.getD i 0#64).toNat) *
        evalBvNode prob M ρ w tidBv.toNat) = evalBvNode prob M ρ w rootTid.toNat := by
    intro M ρ; have h := hinv M ρ
    rw [show spBv.toNat = (spBv - 1#64).toNat + 1 by omega, bv_prodStack_get_eq] at h; exact h
  have hvmM : (bytes vmapPtr vmapBytes ⋆ (bytes probPtr probBytes ⋆
      array (t := i64) stkPtr stkWs ⋆ array (t := i64) outPtr [o0, o1, o2] ⋆ R)) ml := by
    framecalc using hmL
  -- Inner variable-map scan `while (v < n_vars)`
  refine wp_loop_inv (ts := [i64, i64, i64, i64])
    (fun (m0C, m1C, matC, vC, ()) mlV =>
      mlV = ml ∧ vC.toNat ≤ nVarsBv.toNat ∧ monomValid m0C m1C ∧
      (matC = 0#64 ∧ m0C = m0Bv ∧ m1C = m1Bv ∨
       matC = 1#64 ∧ vC.toNat = nVarsBv.toNat ∧
       ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
         let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVarsBv.toNat)
         evalTerm env ⟨cBv, m0C, m1C⟩ *
           evalBvProdStack (evalBvNode prob M ρ w)
             ((List.range (spBv - 1#64).toNat).map fun i => (stkWs.getD i 0#64).toNat) =
           evalBvNode prob M ρ w rootTid.toNat))
    (fun (_, _, _, vC, ()) _ => nVarsBv.toNat - vC.toNat)
    (by rintro Jv hJv; simp only [wp]
        exact hJv (m0Bv, m1Bv, 0#64, 0#64, ()) ml
          ⟨rfl, Nat.zero_le _, hval, Or.inl ⟨rfl, rfl, rfl⟩⟩) ?_
  rintro Jv ⟨m0C, m1C, matC, vC, ⟨⟩⟩ mlV ⟨hmlEq, hvLe, hvalC, hmatSt⟩ ihV
  subst mlV; try dsimp only [Blocks.get]
  refine wp_let_cmp_ult_split (fun hvLt => ?_) (fun hvGe => ?_)
  · dsimp only at hvLt
    have hvo : ((1#64 + vC) * 4#64).toNat = 4 * (1 + vC.toNat) := by
      simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine wp_join_grp4_bv
      (P := fun m0N m1N matN vN mN =>
        mN = ml ∧ vN.toNat ≤ nVarsBv.toNat ∧ nVarsBv.toNat - vN.toNat < nVarsBv.toNat - vC.toNat ∧
        monomValid m0N m1N ∧
        (matN = 0#64 ∧ m0N = m0Bv ∧ m1N = m1Bv ∨
         matN = 1#64 ∧ vN.toNat = nVarsBv.toNat ∧
         ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
           let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVarsBv.toNat)
           evalTerm env ⟨cBv, m0N, m1N⟩ *
             evalBvProdStack (evalBvNode prob M ρ w)
               ((List.range (spBv - 1#64).toNat).map fun i => (stkWs.getD i 0#64).toNat) =
             evalBvNode prob M ρ w rootTid.toNat))
      (fun m0N m1N matN vN mN ⟨h1, h2, hdec, h3, h4⟩ =>
        ihV (m0N, m1N, matN, vN, ()) mN hdec ⟨h1, h2, h3, h4⟩) ?_
    rintro Jvi hJvi
    refine wp_bv_add1_mul4 ?_; dsimp only
    refine wp_rd32_at hRd32 hvmM hvm60
      (by change ((1#64 + vC) * 4#64).toNat + 4 ≤ _; rw [hvo]; omega) ?_
    dsimp only
    refine wp_let_cmp_eq_split (fun hveq => ?_) (fun _ => ?_)
    · refine wp_bv_vmap_add_lane (by omega) ?_; dsimp only
      refine wp_bv_hi_mask_ret0 hret0L fun hvalN => ?_
      simp only [wp]
      have hmeq : (rd32Bs vmapBytes (4 * (1 + vC.toNat))).toNat = tidBv.toNat := by
        have h := congrArg BitVec.toNat hveq
        rw [rd32Bv64_toNat, hvo] at h; exact h
      refine hJvi _ _ 1#64 nVarsBv ml ⟨rfl, Nat.le_refl _, by omega, hvalN, Or.inr ⟨rfl, rfl, ?_⟩⟩
      rcases hmatSt with ⟨_, rfl, rfl⟩ | ⟨_, hvEq, _⟩
      · exact bv_monom_step_var hvLt hnv16 hval hmeq hinvSplit
      · omega
    · refine wp_let_add_imm_bv1 ?_; dsimp only; simp only [wp]
      have hv1 : (vC + 1#64).toNat = vC.toNat + 1 := bv64_toNat_add_one (by omega)
      rcases hmatSt with ⟨h0, hm0, hm1⟩ | ⟨_, hvEq, _⟩
      · exact hJvi m0C m1C matC (vC + 1#64) ml
          ⟨rfl, by omega, by omega, hvalC, Or.inl ⟨h0, hm0, hm1⟩⟩
      · omega
  · dsimp only at hvGe
    refine wp_join_grp2_bv
      (P := fun cN spN mN =>
        spN.toNat ≤ 32 ∧ ∃ stkN : List (BitVec 64), stkN.length = 32 ∧
          (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆
            array (t := i64) stkPtr stkN ⋆ array (t := i64) outPtr [o0, o1, o2] ⋆ R) mN ∧
          (∀ i < spN.toNat, NodeHasBvWidth prob (stkN.getD i 0#64).toNat w) ∧
          ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVarsBv.toNat)
            evalTerm env ⟨cN, m0C, m1C⟩ *
              evalBvProdStack (evalBvNode prob M ρ w)
                ((List.range spN.toNat).map fun i => (stkN.getD i 0#64).toNat) =
              evalBvNode prob M ρ w rootTid.toNat)
      (fun cN spN mN ⟨hspN, stkN, hstkNL, hmN, hokN, hinvN⟩ =>
        ih (cN, m0C, m1C, spN, budBv - 1#64, ()) mN hbud1
          ⟨hspN, hvalC, stkN, hstkNL, hmN, hokN, hinvN⟩) ?_
    rintro Jm hJm
    refine wp_let_cmp_eq_imm_split (fun hmat0 => ?_) (fun hmatNe0 => ?_)
    · rcases hmatSt with ⟨_, hm0Eq, hm1Eq⟩ | ⟨hmat1, _, _⟩
      · obtain ⟨htidLt, nd, hndAt, sr, hsrAt, hsrBv, hsrW⟩ := htidOk
        obtain ⟨nd', hnd', ha0W, ha1W, hopW, harW, _⟩ := hpv.node_get tidBv.toNat htidLt
        rw [hndAt, Option.some.injEq] at hnd'; subst hnd'
        have hrec : (nodeOff + tidBv * 16#64).toNat =
            prob.hdr.layout.nodeOff + 16 * tidBv.toNat := by
          rw [bv64_add_mul16_toNat_fast (by rw [hnoEq]; omega), hnoEq]
        have hr4 : (nodeOff + tidBv * 16#64 + 4#64).toNat =
            prob.hdr.layout.nodeOff + 16 * tidBv.toNat + 4 := by
          rw [bv64_add_toNat_eq (by rw [hrec]; change _ + 4 < _; omega), hrec]; rfl
        have hr8 : (nodeOff + tidBv * 16#64 + 8#64).toNat =
            prob.hdr.layout.nodeOff + 16 * tidBv.toNat + 8 := by
          rw [bv64_add_toNat_eq (by rw [hrec]; change _ + 8 < _; omega), hrec]; rfl
        have hpbL : (bytes probPtr probBytes ⋆ (bytes vmapPtr vmapBytes ⋆
            array (t := i64) stkPtr stkWs ⋆ array (t := i64) outPtr [o0, o1, o2] ⋆ R)) ml := by
          framecalc using hmL
        refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
        refine wp_rd32_at hRd32 hpbL hplen60
          (by change (nodeOff + tidBv * 16#64).toNat + 4 ≤ _; rw [hrec]; omega) ?_; dsimp only
        refine wp_let_add_imm_rd32 hRd32 hpbL hplen60
          (by change (nodeOff + tidBv * 16#64 + 4#64).toNat + 4 ≤ _; rw [hr4]; omega) ?_
        refine wp_let_add_imm_rd32 hRd32 hpbL hplen60
          (by change (nodeOff + tidBv * 16#64 + 8#64).toNat + 4 ≤ _; rw [hr8]; omega) ?_; dsimp only
        refine wp_let_and_imm ?_; refine wp_let_lshr_imm (n := 16) rfl (by decide) ?_
        have ha0E := rd32Bv64_u32_of_off (nodeOff + tidBv * 16#64) hrec ha0W
        have ha1E := rd32Bv64_u32_of_off (nodeOff + tidBv * 16#64 + 4#64) hr4 ha1W
        have hopE := rd32Bv64_u16_of_off (nodeOff + tidBv * 16#64 + 8#64) hr8 hopW
        have harE := rd32Bv64_hi16_u16_of_off (nodeOff + tidBv * 16#64 + 8#64) hr8 harW
        generalize hga0 : rd32Bv64 probBytes (nodeOff + tidBv * 16#64).toNat = a0Bv
        generalize hga1 : rd32Bv64 probBytes (nodeOff + tidBv * 16#64 + 4).toNat = a1Bv
        generalize hgw2 : rd32Bv64 probBytes (nodeOff + tidBv * 16#64 + 8).toNat = w2Bv
        change (rd32Bv64 probBytes (nodeOff + tidBv * 16#64).toNat).toNat = _ at ha0E
        change (rd32Bv64 probBytes (nodeOff + tidBv * 16#64 + 4).toNat).toNat = _ at ha1E
        change (rd32Bv64 probBytes (nodeOff + tidBv * 16#64 + 8).toNat &&& 65535#64).toNat = _
          at hopE
        change (rd32Bv64 probBytes (nodeOff + tidBv * 16#64 + 8).toNat >>> (16 : Nat)).toNat = _
          at harE
        rw [hga0] at ha0E; rw [hga1] at ha1E; rw [hgw2] at hopE harE
        clear hga0 hga1 hgw2; dsimp only
        refine wp_join_grp2_fwd_bv fun Jb1 hJb1 => ?_
        refine wp_let_eq_and_eq_split (fun har4 hopLit => ?_) (fun _ => ?_)
        · have harEq : nd.ar = .literal := bv_ar_from_u16.2.2 (by
            have h := congrArg BitVec.toNat har4
            change (w2Bv >>> (16 : Nat)).toNat = 4 at h; omega)
          have hopEq : nd.op = NodeOp.bvLit.toUInt16 := u16_eq_of_toNat (by
            have h := congrArg BitVec.toNat hopLit
            change (w2Bv &&& 65535#64).toNat = 6 at h; show nd.op.toNat = 6; omega)
          refine wp_join_grp1_bv
            (P := fun cN mN => mN = ml ∧
              ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
                let env := mkBvPolyEnv prob M ρ w (bvVmapFromBytes vmapBytes nVarsBv.toNat)
                evalTerm env ⟨cN, m0C, m1C⟩ *
                  evalBvProdStack (evalBvNode prob M ρ w)
                    ((List.range (spBv - 1#64).toNat).map fun i => (stkWs.getD i 0#64).toNat) =
                  evalBvNode prob M ρ w rootTid.toNat)
            (fun cN mN ⟨hmEq, hinvN⟩ => by
              subst mN; simp only [wp]
              exact hJb1 _ _ _ (hJm cN (spBv - 1#64) ml ⟨by omega, stkWs, hstkL, hmL,
                fun i hi => hstkOk i (by omega), hinvN⟩)) ?_
          rintro Jl hJl
          refine wp_let_cmp_eq_imm_split (fun ha1_0 => ?_) (fun ha1_ne0 => ?_)
          · simp only [wp]
            refine hJl 0#64 ml ⟨rfl, ?_⟩
            rw [hm0Eq, hm1Eq]
            exact bv_monom_step_lit0 htyp hw hndAt hopEq harEq (by rw [← ha1E, ha1_0]; rfl)
              hsrAt hsrBv hsrW hinvSplit
          · refine wp_let_cmp_ult_split (fun ha0Lt => ?_) (fun _ => by simp only [wp]; exact hret0L)
            have hlo8 : (litOff + a0Bv * 8#64).toNat = prob.hdr.layout.litOff + 8 * a0Bv.toNat := by
              rw [bv64_add_mul8_toNat_fast (by rw [hloEq]; omega), hloEq]
            refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
            refine wp_rd64_at hRd64 hpbL hplen60
              (by change (litOff + a0Bv * 8#64).toNat + 8 ≤ _; rw [hlo8]; omega) ?_; dsimp only
            refine wp_let_mul_var ?_; dsimp only; simp only [wp]
            have hlitAt := hpv.lit_get a0Bv.toNat (by omega)
            have hw0Eq : rd64Bv64 probBytes (litOff + a0Bv * 8#64).toNat =
                (prob.lits.getD nd.a0.toNat 0).toBitVec := by
              rw [rd64Bv64_eq_rd64Bs_of_off probBytes _ _ hlo8, ← ha0E,
                Array.getD_eq_getD_getElem?, hlitAt]; rfl
            have hlitSome : prob.lits[nd.a0.toNat]? = some (prob.lits.getD nd.a0.toNat 0) := by
              rw [← ha0E, Array.getD_eq_getD_getElem?, hlitAt]; rfl
            have ha1Pos : 0 < nd.a1.toNat := by rw [← ha1E]; exact bv64_ne0_toNat_pos ha1_ne0
            refine hJl _ ml ⟨rfl, ?_⟩; rw [hm0Eq, hm1Eq]
            exact bv_monom_step_lit htyp hw hndAt hopEq harEq ha1Pos hlitSome hw0Eq
              hsrAt hsrBv hsrW hinvSplit
        · refine wp_join_grp2_fwd_bv fun Jb2 hJb2 => ?_
          refine wp_let_eq_and_eq_split (fun har1 hopNeg => ?_) (fun _ => ?_)
          · have harEq : nd.ar = .inline1 := bv_ar_from_u16.1 (by
              have h := congrArg BitVec.toNat har1
              change (w2Bv >>> (16 : Nat)).toNat = 1 at h; omega)
            have hopEq : nd.op = NodeOp.bvneg.toUInt16 := u16_eq_of_toNat (by
              have h := congrArg BitVec.toNat hopNeg
              change (w2Bv &&& 65535#64).toNat = 65 at h; show nd.op.toNat = 65; omega)
            refine wp_let_cmp_uge_imm_ret0_bv hret0L fun hspLt32 => ?_
            refine wp_let_mul_imm ?_; dsimp only
            refine wp_bv_stk_store1 (by change (spBv - 1#64).toNat < 32; omega) hstkL hstkM
              fun m1 hm1 => ?_
            refine wp_let_add_imm_bv1 ?_; dsimp only; simp only [wp]
            have hspN : (spBv - 1#64 + 1#64).toNat = (spBv - 1#64).toNat + 1 :=
              bv64_toNat_add_one (by omega)
            obtain ⟨hokN, hinvN⟩ := bv_monom_step_neg hwf htyp hw hndAt hopEq harEq hsrAt hsrBv hsrW
              ha0E (by omega) (fun i hi => hstkOk i (by omega)) hinvSplit
            exact hJb2 _ _ _ (hJb1 _ _ _ (hJm (cBv * 0xFFFFFFFFFFFFFFFF#64) (spBv - 1#64 + 1#64) m1
              ⟨by rw [hspN]; omega, stkWs.set (spBv - 1#64).toNat a0Bv,
               by rw [List.length_set]; exact hstkL, by framecalc using hm1,
               by rw [hspN]; exact hokN, by rw [hspN, hm0Eq, hm1Eq]; exact hinvN⟩))
          · refine wp_let_cmp_eq_imm_split (fun har2 => ?_) (fun _ => hret0L)
            refine wp_let_cmp_eq_imm_split (fun hopMul => ?_) (fun _ => hret0L)
            have harEq : nd.ar = .inline2 := bv_ar_from_u16.2.1 (by
              have h := congrArg BitVec.toNat har2
              change (w2Bv >>> (16 : Nat)).toNat = 2 at h; omega)
            have hopEq : nd.op = NodeOp.bvmul.toUInt16 := u16_eq_of_toNat (by
              have h := congrArg BitVec.toNat hopMul
              change (w2Bv &&& 65535#64).toNat = 75 at h; show nd.op.toNat = 75; omega)
            refine wp_let_add2_ugt_ret0 hret0L fun hsp2Le => ?_
            have hsp2Nat : (spBv - 1#64).toNat + 2 ≤ 32 := by
              rw [bv64_add_toNat_eq (by change (spBv - 1#64).toNat + 2 < 2 ^ 64; rw [hsp1]; omega)]
                at hsp2Le
              change _ + 2 ≤ 32 at hsp2Le; omega
            refine wp_bv_stk_store2 hsp2Nat hstkL hstkM fun m1 hm1 => ?_
            refine wp_let_add_imm_bv1 ?_; dsimp only; simp only [wp]
            have hspN : (spBv - 1#64 + 2#64).toNat = (spBv - 1#64).toNat + 2 := by
              rw [bv64_add_toNat_eq (by change (spBv - 1#64).toNat + 2 < 2 ^ 64; rw [hsp1]; omega)]
              rfl
            obtain ⟨hokN, hinvN⟩ := bv_monom_step_mul hwf htyp hw hndAt hopEq harEq hsrAt hsrBv hsrW
              ha0E ha1E (by omega) (fun i hi => hstkOk i (by omega)) hinvSplit
            exact hJb2 _ _ _ (hJb1 _ _ _ (hJm cBv (spBv - 1#64 + 2#64) m1
              ⟨by rw [hspN]; omega,
               (stkWs.set (spBv - 1#64).toNat a0Bv).set ((spBv - 1#64).toNat + 1) a1Bv,
               by rw [List.length_set, List.length_set]; exact hstkL,
               by framecalc using hm1, by rw [hspN]; exact hokN,
               by rw [hspN, hm0Eq, hm1Eq]; exact hinvN⟩))
      · exact absurd (hmat1.symm.trans hmat0) (by decide)
    · rcases hmatSt with ⟨h0, _, _⟩ | ⟨_, _, hinvDone⟩
      · exact absurd h0 hmatNe0
      · simp only [wp]
        exact hJm cBv (spBv - 1#64) ml ⟨by omega, stkWs, hstkL, hmL,
          fun i hi => hstkOk i (by omega), hinvDone⟩

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
