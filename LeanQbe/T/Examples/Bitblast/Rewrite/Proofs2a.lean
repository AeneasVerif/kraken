/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Rewrite.Proofs1b
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# `Bitblast.Rewrite.Proofs2a`: WP Proofs for `rw_opt_not`, `rw_opt_and`, `rw_opt_or`, `rw_opt_xor`

Defines shared index-arithmetic helpers, uniform BV unary/binary rewriter specs (`rwOptNotSpec`,
`rwBvBinOptSpec`), and proves `Func.wp` (`<= std3`, `0` `sorry`) for `rw_opt_not`, `rw_opt_and`,
`rw_opt_or`, and `rw_opt_xor`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Rewrite

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Rewrite.Program

public section

/-! ## 1. Shared Index-Arithmetic & Bitwise Helpers -/

theorem rw_idx_arith {cap : Nat} (hcap : cap < 0x0FFFFFFF) {a : BitVec 32} (ha : a.toNat < cap) :
    (BitVec.setWidth 64 a).toNat = a.toNat ∧
    (BitVec.setWidth 64 a * 5#64 * 4#64).toNat / 4 = 5 * a.toNat ∧
    (BitVec.setWidth 64 a * 5#64 * 4#64).toNat % 4 = 0 ∧
    ((BitVec.setWidth 64 a * 5#64 + 1#64) * 4#64).toNat / 4 = 5 * a.toNat + 1 ∧
    ((BitVec.setWidth 64 a * 5#64 + 1#64) * 4#64).toNat % 4 = 0 ∧
    ((BitVec.setWidth 64 a * 5#64 + 2#64) * 4#64).toNat / 4 = 5 * a.toNat + 2 ∧
    ((BitVec.setWidth 64 a * 5#64 + 2#64) * 4#64).toNat % 4 = 0 ∧
    ((BitVec.setWidth 64 a * 5#64 + 3#64) * 4#64).toNat / 4 = 5 * a.toNat + 3 ∧
    ((BitVec.setWidth 64 a * 5#64 + 3#64) * 4#64).toNat % 4 = 0 ∧
    (BitVec.setWidth 64 a * 8#64).toNat / 8 = a.toNat ∧
    (BitVec.setWidth 64 a * 8#64).toNat % 8 = 0 := by
  have ha_cap : a.toNat < 0x0FFFFFFF := Nat.lt_trans ha hcap
  have ha64 : (BitVec.setWidth 64 a).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans ha_cap (by decide))]
  have h5_lt : a.toNat * 5 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right ha_cap (by decide)) (by decide)
  have hm5 : (BitVec.setWidth 64 a * 5#64).toNat = 5 * a.toNat := by
    rw [BitVec.toNat_mul, ha64, show (5#64).toNat = 5 from rfl, Nat.mod_eq_of_lt h5_lt,
      Nat.mul_comm]
  have h5ac : 5 * a.toNat < 5 * cap := Nat.mul_lt_mul_of_pos_left ha (by decide)
  have h5a_cap : 5 * a.toNat < 5 * 0x0FFFFFFF := Nat.mul_lt_mul_of_pos_left ha_cap (by decide)
  have hadd : ∀ d < 4, (BitVec.setWidth 64 a * 5#64 + BitVec.ofNat 64 d).toNat =
      5 * a.toNat + d := by
    intro d hd
    rw [BitVec.toNat_add, hm5, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hd (by decide) : d < 2 ^ 64),
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add h5a_cap hd) (by decide))]
  have h4 : (4#64).toNat = 4 := rfl
  have h8 : (8#64).toNat = 8 := rfl
  have hmul4 : ∀ x : BitVec 64, x.toNat < 5 * cap + 5 →
      (x * 4#64).toNat / 4 = x.toNat ∧ (x * 4#64).toNat % 4 = 0 := by
    intro x hx
    have hx_lt : x.toNat < 5 * 0x0FFFFFFF + 5 :=
      Nat.lt_trans hx (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hcap (by decide)) 5)
    have hx4 : x.toNat * 4 < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hx_lt (by decide)) (by decide)
    rw [BitVec.toNat_mul, h4, Nat.mod_eq_of_lt hx4]
    exact ⟨Nat.mul_div_cancel _ (by decide), Nat.mul_mod_left _ _⟩
  have h0 := hmul4 (BitVec.setWidth 64 a * 5#64)
    (by rw [hm5]; exact Nat.lt_of_lt_of_le h5ac (Nat.le_add_right _ _))
  have h1 := hmul4 (BitVec.setWidth 64 a * 5#64 + 1#64)
    (by rw [hadd 1 (by decide)]; exact Nat.add_lt_add h5ac (by decide))
  have h2 := hmul4 (BitVec.setWidth 64 a * 5#64 + 2#64)
    (by rw [hadd 2 (by decide)]; exact Nat.add_lt_add h5ac (by decide))
  have h3 := hmul4 (BitVec.setWidth 64 a * 5#64 + 3#64)
    (by rw [hadd 3 (by decide)]; exact Nat.add_lt_add h5ac (by decide))
  have ha8 : a.toNat * 8 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right ha_cap (by decide)) (by decide)
  refine ⟨ha64, by rw [hm5] at h0; exact h0.1, h0.2,
    by rw [hadd 1 (by decide)] at h1; exact h1.1, h1.2,
    by rw [hadd 2 (by decide)] at h2; exact h2.1, h2.2,
    by rw [hadd 3 (by decide)] at h3; exact h3.1, h3.2, ?_, ?_⟩
  · rw [BitVec.toNat_mul, ha64, h8, Nat.mod_eq_of_lt ha8]; exact Nat.mul_div_cancel _ (by decide)
  · rw [BitVec.toNat_mul, ha64, h8, Nat.mod_eq_of_lt ha8]; exact Nat.mul_mod_left _ _

theorem ndW_of_getElem {nd : List (BitVec 32)} {k : Nat} (hk : k < nd.length) :
    ndW nd k = (nd[k]'hk).toNat := by
  unfold ndW
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

theorem ok_getElem_eq_getD {ok : List (BitVec 64)} {k : Nat} (hk : k < ok.length) :
    ok[k]'hk = ok.getD k 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

theorem ofNat_mask64_eq_allOnes {w : Nat} (hw : w ≤ 64) :
    BitVec.ofNat w (mask64 w).toNat = BitVec.allOnes w := by
  let _ := hw; bv_bit_grind

private theorem ndW_idx_lt {cap x d : Nat} (hx : x < cap) (hd : d < 5) : 5 * x + d < 5 * cap := by
  have h5 : 5 * x + 5 ≤ 5 * cap := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 5 hx
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd _) h5

private theorem ndW_idx_arith {cap x d : Nat} (hCap : cap < 0x0FFFFFFF) (hx : x < cap)
    (hd : d < 5) :
    (x % 2 ^ 64 * (5 % 2 ^ 64) + d) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = 5 * x + d := by
  have hxc : x < 0x0FFFFFFF := Nat.lt_trans hx hCap
  have hx64 : x < 2 ^ 64 := Nat.lt_trans hxc (by decide)
  have hx5 : x * 5 < 0x0FFFFFFF * 5 := Nat.mul_lt_mul_of_pos_right hxc (by decide)
  have hx5d : x * 5 + d < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add hx5 hd) (by decide)
  have hx5d4 : (x * 5 + d) * 4 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add hx5 hd) (by decide)) (by decide)
  rw [Nat.mod_eq_of_lt hx64, show 5 % 2 ^ 64 = 5 from rfl, show 4 % 2 ^ 64 = 4 from rfl,
    Nat.mod_eq_of_lt hx5d, Nat.mod_eq_of_lt hx5d4, Nat.mul_div_cancel _ (by decide), Nat.mul_comm]

theorem ndW_idx0_eq {s : RwState} {cap : Nat} (hCap : cap < 0x0FFFFFFF)
    {x : BitVec 32} (hx : x.toNat < cap) (hLen : s.outNd.length = 5 * cap) (c : BitVec 32)
    {hbi : x.toNat % 2 ^ 64 * (5 % 2 ^ 64) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 <
      s.outNd.length}
    (h : s.outNd[x.toNat % 2 ^ 64 * (5 % 2 ^ 64) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'hbi = c) :
    ndW s.outNd (5 * x.toNat) = c.toNat := by
  have h0 : x.toNat % 2 ^ 64 * (5 % 2 ^ 64) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = 5 * x.toNat :=
    by simpa only [Nat.add_zero] using ndW_idx_arith hCap hx (d := 0) (by decide)
  rw [ndW_of_getElem (hLen ▸ Nat.mul_lt_mul_of_pos_left hx (by decide))]
  exact congrArg BitVec.toNat (by simpa only [h0] using h)

private theorem ndW_idx1_eq {s : RwState} {cap : Nat} (hCap : cap < 0x0FFFFFFF)
    {x : BitVec 32} (hx : x.toNat < cap) (hLen : s.outNd.length = 5 * cap) (c : BitVec 32)
    {hbi : (x.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 1) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 <
      s.outNd.length}
    (h : s.outNd[(x.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 1) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4]'hbi = c) :
    ndW s.outNd (5 * x.toNat + 1) = c.toNat := by
  have h1 := ndW_idx_arith hCap hx (d := 1) (by decide)
  rw [ndW_of_getElem (hLen ▸ ndW_idx_lt hx (by decide))]
  exact congrArg BitVec.toNat (by simpa only [h1] using h)

private theorem ndW_idx2_eq {s : RwState} {cap : Nat} (hCap : cap < 0x0FFFFFFF)
    {x : BitVec 32} (hx : x.toNat < cap) (hLen : s.outNd.length = 5 * cap) (c : BitVec 32)
    {hbi : (x.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 <
      s.outNd.length}
    (h : s.outNd[(x.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 2) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4]'hbi = c) :
    ndW s.outNd (5 * x.toNat + 2) = c.toNat := by
  have h2 := ndW_idx_arith hCap hx (d := 2) (by decide)
  rw [ndW_of_getElem (hLen ▸ ndW_idx_lt hx (by decide))]
  exact congrArg BitVec.toNat (by simpa only [h2] using h)

private theorem ndW_idx3_eq {s : RwState} {cap : Nat} (hCap : cap < 0x0FFFFFFF)
    {x : BitVec 32} (hx : x.toNat < cap) (hLen : s.outNd.length = 5 * cap) (c : BitVec 32)
    {hbi : (x.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 3) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 <
      s.outNd.length}
    (h : s.outNd[(x.toNat % 2 ^ 64 * (5 % 2 ^ 64) + 3) % 2 ^ 64 *
      (4 % 2 ^ 64) % 2 ^ 64 / 4]'hbi = c) :
    ndW s.outNd (5 * x.toNat + 3) = c.toNat := by
  have h3 := ndW_idx_arith hCap hx (d := 3) (by decide)
  rw [ndW_of_getElem (hLen ▸ ndW_idx_lt hx (by decide))]
  exact congrArg BitVec.toNat (by simpa only [h3] using h)

/-! ## 2. Uniform BV Rewriter Contracts -/

@[expose] def rwOptNotSpec : Spec [i64, i32, i32] [i32] :=
  fun ⟨stPtr, w, a, ⟨⟩⟩ mem Q _ =>
    ∃ (cfg : RwCfg) (s : RwState) (ea : BVExpr w.toNat) (R : Mem 64 → Prop),
      stPtr = cfg.stPtr ∧ RwCfgWf cfg ∧ OutDagInv cfg s ∧ (RwMem cfg s ⋆ R) mem ∧
      a.toNat < s.nn ∧ s.ndMap.get? a.toNat = some (.bv w.toNat ea) ∧
      ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
        OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
        (res ≠ rwErr → res.toNat < s'.nn ∧
          ∃ e' : BVExpr w.toNat, s'.ndMap.get? res.toNat = some (.bv w.toNat e') ∧
            ∀ env, e'.eval env = ~~~(ea.eval env)) →
        Q (res, ()) mem'

@[expose] def rwBvBinOptSpec (evalOp : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w) :
    Spec [i64, i32, i32, i32] [i32] :=
  fun ⟨stPtr, w, a, b, ⟨⟩⟩ mem Q _ =>
    ∃ (cfg : RwCfg) (s : RwState) (ea eb : BVExpr w.toNat) (R : Mem 64 → Prop),
      stPtr = cfg.stPtr ∧ RwCfgWf cfg ∧ OutDagInv cfg s ∧ (RwMem cfg s ⋆ R) mem ∧
      a.toNat < s.nn ∧ b.toNat < s.nn ∧
      s.ndMap.get? a.toNat = some (.bv w.toNat ea) ∧
      s.ndMap.get? b.toNat = some (.bv w.toNat eb) ∧
      ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
        OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
        (res ≠ rwErr → res.toNat < s'.nn ∧
          ∃ e' : BVExpr w.toNat, s'.ndMap.get? res.toNat = some (.bv w.toNat e') ∧
            ∀ env, e'.eval env = evalOp (ea.eval env) (eb.eval env)) →
        Q (res, ()) mem'

@[expose] def rwOptAndSpec : Spec [i64, i32, i32, i32] [i32] := rwBvBinOptSpec (· &&& ·)
@[expose] def rwOptOrSpec : Spec [i64, i32, i32, i32] [i32] := rwBvBinOptSpec (· ||| ·)
@[expose] def rwOptXorSpec : Spec [i64, i32, i32, i32] [i32] := rwBvBinOptSpec (· ^^^ ·)
@[expose] def rwOptAddSpec : Spec [i64, i32, i32, i32] [i32] := rwBvBinOptSpec (· + ·)
@[expose] def rwOptMulSpec : Spec [i64, i32, i32, i32] [i32] := rwBvBinOptSpec (· * ·)

abbrev eLet1 {t r : Ty} (c : OpCode [t] [r]) (a : Arg Val t)
    (k : Tup Val [r] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [t], code := c, args := (a, ()) } k

abbrev eLet2 {t1 t2 r : Ty} (c : OpCode [t1, t2] [r]) (a1 : Arg Val t1)
    (a2 : Arg Val t2) (k : Tup Val [r] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [t1, t2], code := c, args := (a1, a2, ()) } k

abbrev cmp32 (op : CmpOp) : OpCode [i32, i32] [.bool] := OpCode.cmp op i32 .bool rfl
abbrev cmp64 (op : CmpOp) : OpCode [i64, i64] [.bool] := OpCode.cmp op i64 .bool rfl

abbrev eGrp1 (ts : List Ty) (b : Tup Val ts → Expr Val Cont [i32])
    (k : Tup Cont [ts] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.group (fun _ => Blocks.cons (ts := ts) b Blocks.nil) k

abbrev ldArr64Expr (ptr : BitVec 64) (idx : BitVec 32)
    (k : BitVec 64 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  eLet1 (OpCode.zext 32 64) (.var idx) fun p0 =>
  eLet2 (OpCode.mul i64) (.var p0.fst) (.imm 8) fun p1 =>
  eLet2 (OpCode.add i64) (.var ptr) (.var p1.fst) fun p2 => Expr.load i64 (.var p2.fst) k

abbrev ldBbOffExpr (ndPtr : BitVec 64) (bb : BitVec 64) (off : BitVec 64)
    (k : BitVec 32 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  eLet2 (OpCode.add i64) (.var bb) (.imm off) fun p1 =>
  eLet2 (OpCode.mul i64) (.var p1.fst) (.imm 4) fun p2 =>
  eLet2 (OpCode.add i64) (.var ndPtr) (.var p2.fst) fun p3 => Expr.load i32 (.var p3.fst) k

abbrev ldNdOffExpr (ndPtr : BitVec 64) (idx : BitVec 32) (off : BitVec 64)
    (k : BitVec 32 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  eLet1 (OpCode.zext 32 64) (.var idx) fun p0 =>
  eLet2 (OpCode.mul i64) (.var p0.fst) (.imm 5) fun p1 => ldBbOffExpr ndPtr p1.fst off k

abbrev ldNd0Expr (ndPtr : BitVec 64) (idx : BitVec 32)
    (k : BitVec 32 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  eLet1 (OpCode.zext 32 64) (.var idx) fun p0 =>
  eLet2 (OpCode.mul i64) (.var p0.fst) (.imm 5) fun p1 =>
  eLet2 (OpCode.mul i64) (.var p1.fst) (.imm 4) fun p2 =>
  eLet2 (OpCode.add i64) (.var ndPtr) (.var p2.fst) fun p3 => Expr.load i32 (.var p3.fst) k

abbrev callRet (as : List Ty) (f : Sym) (args : Tup (Arg Val) as) :
    Expr Val Cont [i32] :=
  Expr.call (as := as) (bs := [i32]) f args fun r => Expr.ret (.var r.fst, ())

abbrev emitC64RetExpr (stPtr : BitVec 64) (w : Arg Val i32) (v : Arg Val i64) :
    Expr Val Cont [i32] :=
  callRet [i64, i32, i64] "rw_emit_const64" (.var stPtr, w, v, ())

structure OptBinCtx (evalOp : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w)
    (cfg : RwCfg) (s : RwState) (w : BitVec 32) (ea0 eb0 : BVExpr w.toNat)
    (R : Mem 64 → Prop) (Q : Post [i32]) where
  hCfg : RwCfgWf cfg
  hInv : OutDagInv cfg s
  hQ   : ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
    OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
    (res ≠ rwErr → res.toNat < s'.nn ∧
      ∃ e' : BVExpr w.toNat, s'.ndMap.get? res.toNat = some (.bv w.toNat e') ∧
        ∀ env, e'.eval env = evalOp (ea0.eval env) (eb0.eval env)) →
    Q (res, ()) mem'

theorem ret_const64_wp {evalOp : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w}
    {cfg : RwCfg} {s : RwState} {w : BitVec 32} {ea0 eb0 : BVExpr w.toNat}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {mem : Mem 64}
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hBox : OptBinCtx evalOp cfg s w ea0 eb0 R Q) (hm : (RwMem cfg s ⋆ R) mem)
    (cval : BitVec 64)
    (heq : ∀ env, evalOp (ea0.eval env) (eb0.eval env) = BitVec.ofNat w.toNat cval.toNat) :
    wp Γ Q X (Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
      (Arg.var cfg.stPtr, Arg.var w, Arg.var cval, ())
      fun r => Expr.ret (Arg.var r.fst, ())) mem := by
  refine wp_call_of_spec _ _ (hConst (cfg.stPtr, w, cval, ()) mem _ X ?_)
  refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ?_⟩
  intro res s' m' hInv' hExt' hm' hres
  refine hBox.hQ res s' m' hInv' hExt' hm' ?_
  intro hne; obtain ⟨_, hlt, e', hget, hev⟩ := hres hne
  exact ⟨hlt, e', hget, fun env => by rw [hev env, heq env]⟩

theorem emit_bin_finish_wp {evalOp : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w}
    {cfg : RwCfg} {s : RwState} {w a b : BitVec 32} {ea0 eb0 ea eb : BVExpr w.toNat}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {mem : Mem 64}
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec)
    (hBox : OptBinCtx evalOp cfg s w ea0 eb0 R Q) (hm : (RwMem cfg s ⋆ R) mem)
    (op : BitVec 32) (bop : BVBinOp) (k0 k1 : BitVec 64)
    (hlo : opAnd ≤ op.toNat) (hhi : op.toNat ≤ opUmod)
    (ha : a.toNat < s.nn) (hb : b.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bv w.toNat ea))
    (hgb : s.ndMap.get? b.toNat = some (.bv w.toNat eb))
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap op.toNat w.toNat a.toNat b.toNat 0 =
      some (.bv w.toNat (.bin ea bop eb)))
    (hev : ∀ env, (BVExpr.bin ea bop eb).eval env = evalOp (ea0.eval env) (eb0.eval env))
    (hkb : ∀ env, KnownBitsSound w.toNat k0 k1 (evalOp (ea0.eval env) (eb0.eval env))) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
        (Arg.var cfg.stPtr, Arg.var op, Arg.var w, Arg.var a, Arg.var b, Arg.imm 0, ()) fun r =>
      Expr.call (as := [i64, i32, i32, i64, i64]) (bs := [i32]) "rw_finish_bv"
        (Arg.var cfg.stPtr, Arg.var r.fst, Arg.var w, Arg.var k0, Arg.var k1, ()) fun r2 =>
        Expr.ret (Arg.var r2.fst, ())) mem := by
  have ⟨hta, hwa, _⟩ := outDag_bv_info hBox.hInv ha hga
  have ⟨htb, hwb, _⟩ := outDag_bv_info hBox.hInv hb hgb
  have hwf := nodeArgsOk_bvBin (inBs := cfg.inBs) (nc := s.nc) hlo hhi ha hb hta htb hwa hwb
  refine wp_call_of_spec _ _ (hRaw (cfg.stPtr, op, w, a, b, 0#32, ()) mem _ X ?_)
  refine ⟨cfg, s, .bv w.toNat (.bin ea bop eb), R, rfl, hBox.hCfg, hBox.hInv, hm, hwf, hdec, ?_⟩
  intro idx s1 m1 hInv1 hExt1 hm1 hres1
  refine wp_call_of_spec _ _ (hFin (cfg.stPtr, idx, w, k0, k1, ()) m1 _ X ?_)
  refine ⟨cfg, s1, R, rfl, hBox.hCfg, hInv1, hm1, ?_, ?_⟩
  · intro hne
    obtain ⟨hlt1, hget1⟩ := hres1 hne
    exact ⟨hlt1, .bin ea bop eb, hget1, fun env => by rw [hev env]; exact hkb env⟩
  · intro res s2 m2 hInv2 hExt2 hm2 hres2
    refine hBox.hQ res s2 m2 hInv2 (hExt1.trans hExt2) hm2 ?_
    intro hne
    obtain ⟨hne1, hlt2, e0, e', hget0, hget', hev'⟩ := hres2 hne
    obtain ⟨_, hget1⟩ := hres1 hne1
    rw [hget1] at hget0; cases hget0
    exact ⟨hlt2, e', hget', fun env => by rw [hev' env, hev env]⟩

end

/-! ## 3. Context Boxes & Reusable Tail Helpers -/

private theorem ndW_eq_of_getElem {nd : List (BitVec 32)} {k : Nat} {hk : k < nd.length}
    {c : BitVec 32} (h : nd[k]'hk = c) : ndW nd k = c.toNat := by
  rw [ndW_of_getElem hk, h]

private theorem outDag_ok_bounds {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {x : Nat} (hx : x < s.nn) :
    x < s.ok0.length ∧ x < s.ok1.length := by
  rw [hInv.ok0Len, hInv.ok1Len]
  exact ⟨Nat.lt_of_lt_of_le hx hInv.nnLe, Nat.lt_of_lt_of_le hx hInv.nnLe⟩

private theorem outDag_nd_bounds {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {x : Nat} (hx : x < s.nn) :
    5 * x + 3 < s.outNd.length ∧ 5 * x + 2 < s.outNd.length := by
  have hle := Nat.lt_of_lt_of_le hx hInv.nnLe
  rw [hInv.outNdLen]
  exact ⟨ndW_idx_lt hle (by decide), ndW_idx_lt hle (by decide)⟩

private structure OptNotCtx (cfg : RwCfg) (s : RwState) (w a : BitVec 32)
    (ea : BVExpr w.toNat) (R : Mem 64 → Prop) (Q : Post [i32]) where
  hCfg : RwCfgWf cfg
  hInv : OutDagInv cfg s
  ha   : a.toNat < s.nn
  hga  : s.ndMap.get? a.toNat = some (.bv w.toNat ea)
  hQ   : ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
    OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
    (res ≠ rwErr → res.toNat < s'.nn ∧
      ∃ e' : BVExpr w.toNat, s'.ndMap.get? res.toNat = some (.bv w.toNat e') ∧
        ∀ env, e'.eval env = ~~~(ea.eval env)) →
    Q (res, ()) mem'

private theorem reassoc_bin_const_wp {evalOp : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w}
    {cfg : RwCfg} {s : RwState} {w a : BitVec 32} {ea0 eb0 ex : BVExpr w.toNat}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {mem : Mem 64}
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec)
    (hBox : OptBinCtx evalOp cfg s w ea0 eb0 R Q) (hm : (RwMem cfg s ⋆ R) mem)
    (opImm : Int) (bop : BVBinOp) (cval k0v k1v : BitVec 64)
    (hlo : opAnd ≤ (BitVec.ofInt 32 opImm).toNat)
    (hhi : (BitVec.ofInt 32 opImm).toNat ≤ opUmod)
    (ha : a.toNat < s.nn) (hx_lt : ndW s.outNd (5 * a.toNat + 2) < a.toNat)
    (hgx : s.ndMap.get? (ndW s.outNd (5 * a.toNat + 2)) = some (.bv w.toNat ex))
    (hdec : ∀ (cw : BinTree Nat) (nm : BinTree ProgNode) (xi yi : Nat) (ey : BVExpr w.toNat),
      nm.get? xi = some (.bv w.toNat ex) → nm.get? yi = some (.bv w.toNat ey) →
      decodeNode cfg.vars cw nm (BitVec.ofInt 32 opImm).toNat w.toNat xi yi 0 =
        some (.bv w.toNat (.bin ex bop ey)))
    (hreassoc : ∀ (enc : BVExpr w.toNat),
      (∀ env, enc.eval env = BitVec.ofNat w.toNat cval.toNat) →
      ∀ env, (BVExpr.bin ex bop enc).eval env = evalOp (ea0.eval env) (eb0.eval env))
    (hkb : ∀ env, KnownBitsSound w.toNat k0v k1v (evalOp (ea0.eval env) (eb0.eval env))) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
        (Arg.var cfg.stPtr, Arg.var w, Arg.var cval, ()) fun p =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
            args := (Arg.var p.fst, Arg.imm 4294967295, ()) } fun p_1 =>
          Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 4294967295, ()))
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (BitVec.setWidth 64 a * 5#64), Arg.imm 2, ()) } fun p_2 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_2.fst, Arg.imm 4, ()) } fun p_3 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var cfg.outNdPtr, Arg.var p_3.fst, ()) } fun p_4 =>
                  Expr.load i32 (Arg.var p_4.fst) fun ld =>
                    Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
                      (Arg.var cfg.stPtr, Arg.imm opImm, Arg.var w, Arg.var ld, Arg.var p.fst,
                        Arg.imm 0, ()) fun p_5 =>
                      Expr.call (as := [i64, i32, i32, i64, i64]) (bs := [i32]) "rw_finish_bv"
                        (Arg.var cfg.stPtr, Arg.var p_5.fst, Arg.var w,
                          Arg.var k0v, Arg.var k1v, ())
                        fun p_6 => Expr.ret (Arg.var p_6.fst, ()))) mem := by
  have hndCapLt := hBox.hCfg.ndCapLt; have hnnLe := hBox.hInv.nnLe
  refine wp_call_of_spec _ _ (hConst (cfg.stPtr, w, cval, ()) mem _ X ?_)
  refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ?_⟩
  intro nc s1 m1 hInv1 hExt1 hm1 hres1
  sym =>
    fsteps_nogrp
    · ftactic => exact hBox.hQ rwErr s1 m1 hInv1 hExt1 hm1 (fun h => (h rfl).elim)
    · ftactic =>
      obtain ⟨_, hnc_lt, enc, hgnc, hevnc⟩ := hres1 (by assumption)
      have ha_lt1 : a.toNat < s1.nn := Nat.lt_of_lt_of_le ha hExt1.nnLe
      have hnd1 := (outDag_nd_bounds hInv1 ha_lt1).2
      have hnd0 := (outDag_nd_bounds hBox.hInv ha).2
      let xn := s1.outNd[5 * a.toNat + 2]'hnd1
      have hxn_eq : xn = s.outNd[5 * a.toNat + 2]'hnd0 := by
        have hgd := (hExt1.ndEq a.toNat ha).1 2 (by decide)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnd1,
          List.getElem?_eq_getElem hnd0, Option.getD_some] at hgd
        exact hgd
      have hxn_nat : xn.toNat = ndW s.outNd (5 * a.toNat + 2) := by
        rw [hxn_eq, ndW_of_getElem hnd0]
      have hxn_lt1 : xn.toNat < s1.nn := by
        rw [hxn_nat]; exact Nat.lt_of_lt_of_le (Nat.lt_trans hx_lt ha) hExt1.nnLe
      have hgx1 : s1.ndMap.get? xn.toNat = some (.bv w.toNat ex) := by
        rw [hxn_nat, (hExt1.ndEq _ (Nat.lt_trans hx_lt ha)).2]; exact hgx
      have hBox1 : OptBinCtx evalOp cfg s1 w ea0 eb0 R Q :=
        ⟨hBox.hCfg, hInv1, fun res s' m' hi he hm' hr =>
          hBox.hQ res s' m' hi (hExt1.trans he) hm' hr⟩
      have hnnLe1 := hInv1.nnLe; have hndLen1 := hInv1.outNdLen
      have hre := hreassoc enc hevnc
      unfold RwMem at hm1
      sym => fsteps_nogrp; ftactic =>
      exact emit_bin_finish_wp hRaw hFin hBox1 hm1 (BitVec.ofInt 32 opImm) bop k0v k1v
        hlo hhi hxn_lt1 hnc_lt hgx1 hgnc (hdec s1.cwMap s1.ndMap _ _ enc hgx1 hgnc) hre hkb

private theorem ret_opt_not_wp {evalOp : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w}
    {cfg : RwCfg} {s : RwState} {w x : BitVec 32} {ea0 eb0 ex : BVExpr w.toNat}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {mem : Mem 64}
    (hNot : Γ.Has "rw_opt_not" rwOptNotSpec)
    (hBox : OptBinCtx evalOp cfg s w ea0 eb0 R Q) (hm : (RwMem cfg s ⋆ R) mem)
    (hx : x.toNat < s.nn) (hgx : s.ndMap.get? x.toNat = some (.bv w.toNat ex))
    (hev : ∀ env, ~~~(ex.eval env) = evalOp (ea0.eval env) (eb0.eval env)) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := [i32]) "rw_opt_not"
      (Arg.var cfg.stPtr, Arg.var w, Arg.var x, ())
      fun r => Expr.ret (Arg.var r.fst, ())) mem := by
  refine wp_call_of_spec _ _ (hNot (cfg.stPtr, w, x, ()) mem _ X ?_)
  refine ⟨cfg, s, ex, R, rfl, hBox.hCfg, hBox.hInv, hm, hx, hgx, ?_⟩
  intro res s' m' hInv' hExt' hm' hres
  refine hBox.hQ res s' m' hInv' hExt' hm' ?_
  intro hne; obtain ⟨hlt, e', hget, hev'⟩ := hres hne
  exact ⟨hlt, e', hget, fun env => by rw [hev' env, hev env]⟩

private theorem wp_not_pair_check {cfg : RwCfg} {s : RwState} {a b : BitVec 32}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {mem : Mem 64}
    {JZ J1 : Cont []}
    (hCfg : RwCfgWf cfg) (hInv : OutDagInv cfg s) (hm : (RwMem cfg s ⋆ R) mem)
    (ha : a.toNat < s.nn) (hb : b.toNat < s.nn)
    (hHitA : ndW s.outNd (5 * a.toNat) = opNot → ndW s.outNd (5 * a.toNat + 2) = b.toNat →
      JZ () mem)
    (hHitB : ndW s.outNd (5 * b.toNat) = opNot → ndW s.outNd (5 * b.toNat + 2) = a.toNat →
      JZ () mem)
    (hMiss : J1 () mem) :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _Js =>
          Blocks.cons (ts := [])
            (fun _ =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var (BitVec.setWidth 64 b * 5#64), Arg.imm 4, ()) } fun p1 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var cfg.outNdPtr, Arg.var p1.fst, ()) } fun p2 =>
                  Expr.load i32 (Arg.var p2.fst) fun ld0 =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                        args := (Arg.var ld0, Arg.imm 10, ()) } fun p3 =>
                      Expr.jnz (Arg.var p3.fst)
                        (Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (BitVec.setWidth 64 b * 5#64), Arg.imm 2, ()) }
                          fun p4 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p4.fst, Arg.imm 4, ()) } fun p5 =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var cfg.outNdPtr, Arg.var p5.fst, ()) } fun p6 =>
                              Expr.load i32 (Arg.var p6.fst) fun ld2 =>
                                Expr.let_
                                  { sig := [i32, i32],
                                    code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                                    args := (Arg.var ld2, Arg.var a, ()) } fun p7 =>
                                  Expr.jnz (Arg.var p7.fst) (Expr.jump JZ ()) (Expr.jump J1 ()))
                        (Expr.jump J1 ()))
            Blocks.nil)
        fun Js =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var (BitVec.setWidth 64 a * 5#64), Arg.imm 4, ()) } fun p1 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var cfg.outNdPtr, Arg.var p1.fst, ()) } fun p2 =>
              Expr.load i32 (Arg.var p2.fst) fun ld0 =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                    args := (Arg.var ld0, Arg.imm 10, ()) } fun p3 =>
                  Expr.jnz (Arg.var p3.fst)
                    (Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var (BitVec.setWidth 64 a * 5#64), Arg.imm 2, ()) }
                      fun p4 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p4.fst, Arg.imm 4, ()) } fun p5 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var cfg.outNdPtr, Arg.var p5.fst, ()) } fun p6 =>
                          Expr.load i32 (Arg.var p6.fst) fun ld2 =>
                            Expr.let_
                              { sig := [i32, i32],
                                code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                                args := (Arg.var ld2, Arg.var b, ()) } fun p7 =>
                              Expr.jnz (Arg.var p7.fst) (Expr.jump JZ ()) (Expr.jump Js.fst ()))
                    (Expr.jump Js.fst ())) mem := by
  have hndCapLt := hCfg.ndCapLt; have hnnLe := hInv.nnLe; have hndLen := hInv.outNdLen
  unfold RwMem at hm
  refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mN => mN = mem) ?_ ?_
  · intro _JN _ mN rfl
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i hop_b
        exact hHitB (ndW_eq_of_getElem hop_b) (ndW_eq_of_getElem hc)
  · intro JN hJN
    sym =>
      fsteps_nogrp
      · ftactic =>
        rename_i hop_a
        exact hHitA (ndW_eq_of_getElem hop_a) (ndW_eq_of_getElem hc)
      · ftactic => exact hJN () mem rfl
      · ftactic => exact hJN () mem rfl

private theorem wp_absorb_bin_check {cfg : RwCfg} {s : RwState} {u v : BitVec 32}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {mem : Mem 64}
    {J : Cont []}
    (hCfg : RwCfgWf cfg) (hInv : OutDagInv cfg s) (hm : (RwMem cfg s ⋆ R) mem)
    (opImm : Int) (hu : u.toNat < s.nn)
    (hHit : ndW s.outNd (5 * u.toNat) = (BitVec.ofInt 32 opImm).toNat →
      (ndW s.outNd (5 * u.toNat + 2) = v.toNat ∨ ndW s.outNd (5 * u.toNat + 3) = v.toNat) →
      Q (v, ()) mem)
    (hMiss : J () mem) :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var (BitVec.setWidth 64 u * 5#64), Arg.imm 4, ()) } fun p1 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var cfg.outNdPtr, Arg.var p1.fst, ()) } fun p2 =>
          Expr.load i32 (Arg.var p2.fst) fun ld0 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                args := (Arg.var ld0, Arg.imm opImm, ()) } fun p3 =>
              Expr.jnz (Arg.var p3.fst)
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (BitVec.setWidth 64 u * 5#64), Arg.imm 2, ()) } fun p4 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p4.fst, Arg.imm 4, ()) } fun p5 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var cfg.outNdPtr, Arg.var p5.fst, ()) } fun p6 =>
                      Expr.load i32 (Arg.var p6.fst) fun ld2 =>
                        Expr.let_
                          { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                            args := (Arg.var ld2, Arg.var v, ()) } fun p7 =>
                          Expr.jnz (Arg.var p7.fst) (Expr.ret (Arg.var v, ()))
                            (Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var (BitVec.setWidth 64 u * 5#64), Arg.imm 3, ()) }
                              fun p8 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var p8.fst, Arg.imm 4, ()) } fun p9 =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var cfg.outNdPtr, Arg.var p9.fst, ()) }
                                  fun p10 =>
                                  Expr.load i32 (Arg.var p10.fst) fun ld3 =>
                                    Expr.let_
                                      { sig := [i32, i32],
                                        code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                                        args := (Arg.var ld3, Arg.var v, ()) } fun p11 =>
                                      Expr.jnz (Arg.var p11.fst) (Expr.ret (Arg.var v, ()))
                                        (Expr.jump J ())))
                (Expr.jump J ())) mem := by
  have hndCapLt := hCfg.ndCapLt; have hnnLe := hInv.nnLe; have hndLen := hInv.outNdLen
  unfold RwMem at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
      rename_i hop_u
      exact ndW_eq_of_getElem hop_u
    · ftactic =>
      exact .inl (ndW_eq_of_getElem hc)
    · ftactic =>
      rename_i hop_u _
      exact ndW_eq_of_getElem hop_u
    · ftactic =>
      exact .inr (ndW_eq_of_getElem hc)

private theorem wp_xor_cancel_check {cfg : RwCfg} {s : RwState} {w u v : BitVec 32}
    {ea0 eb0 eu ev : BVExpr w.toNat}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {mem : Mem 64}
    {J : Cont []}
    (hBox : OptBinCtx (· ^^^ ·) cfg s w ea0 eb0 R Q) (hm : (RwMem cfg s ⋆ R) mem)
    (hu : u.toNat < s.nn)
    (hgu : s.ndMap.get? u.toNat = some (.bv w.toNat eu))
    (hgv : s.ndMap.get? v.toNat = some (.bv w.toNat ev))
    (hcomm : ∀ env, eu.eval env ^^^ ev.eval env = ea0.eval env ^^^ eb0.eval env)
    (hMiss : J () mem) :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var (BitVec.setWidth 64 u * 5#64), Arg.imm 4, ()) } fun p1 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var cfg.outNdPtr, Arg.var p1.fst, ()) } fun p2 =>
          Expr.load i32 (Arg.var p2.fst) fun ld0 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                args := (Arg.var ld0, Arg.imm 5, ()) } fun p3 =>
              Expr.jnz (Arg.var p3.fst)
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (BitVec.setWidth 64 u * 5#64), Arg.imm 2, ()) } fun p4 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p4.fst, Arg.imm 4, ()) } fun p5 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var cfg.outNdPtr, Arg.var p5.fst, ()) } fun p6 =>
                      Expr.load i32 (Arg.var p6.fst) fun ld2 =>
                        Expr.let_
                          { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                            args := (Arg.var ld2, Arg.var v, ()) } fun p7 =>
                          Expr.jnz (Arg.var p7.fst)
                            (Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var (BitVec.setWidth 64 u * 5#64), Arg.imm 3, ()) }
                              fun p8 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var p8.fst, Arg.imm 4, ()) } fun p9 =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var cfg.outNdPtr, Arg.var p9.fst, ()) }
                                  fun p10 =>
                                  Expr.load i32 (Arg.var p10.fst) fun ld3 =>
                                    Expr.ret (Arg.var ld3, ()))
                            (Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var (BitVec.setWidth 64 u * 5#64), Arg.imm 3, ()) }
                              fun p8 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var p8.fst, Arg.imm 4, ()) } fun p9 =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var cfg.outNdPtr, Arg.var p9.fst, ()) }
                                  fun p10 =>
                                  Expr.load i32 (Arg.var p10.fst) fun ld3 =>
                                    Expr.let_
                                      { sig := [i32, i32],
                                        code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                                        args := (Arg.var ld3, Arg.var v, ()) } fun p11 =>
                                      Expr.jnz (Arg.var p11.fst)
                                        (Expr.let_
                                          { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var (BitVec.setWidth 64 u * 5#64),
                                              Arg.imm 2, ()) } fun p12 =>
                                          Expr.let_
                                            { sig := [i64, i64], code := OpCode.mul i64,
                                              args := (Arg.var p12.fst, Arg.imm 4, ()) }
                                            fun p13 =>
                                            Expr.let_
                                              { sig := [i64, i64], code := OpCode.add i64,
                                                args := (Arg.var cfg.outNdPtr, Arg.var p13.fst,
                                                  ()) } fun p14 =>
                                              Expr.load i32 (Arg.var p14.fst) fun ld2' =>
                                                Expr.ret (Arg.var ld2', ()))
                                        (Expr.jump J ())))
                (Expr.jump J ())) mem := by
  have hndCapLt := hBox.hCfg.ndCapLt; have hnnLe := hBox.hInv.nnLe
  have hndLen := hBox.hInv.outNdLen
  have ⟨hnd3, hnd2⟩ := outDag_nd_bounds hBox.hInv hu
  unfold RwMem at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
      rename_i hop_u
      have hop_x : ndW s.outNd (5 * u.toNat) = opXor := ndW_eq_of_getElem hop_u
      have harg := ndW_eq_of_getElem hc
      obtain ⟨_, h3lt, e2, e3, hg2, hg3, _, _, hxor, _, _⟩ :=
        outDag_inv_bin hBox.hInv hu hgu hop_x (by decide) (by decide)
      rw [harg, hgv] at hg2; cases hg2
      refine hBox.hQ _ s mem hBox.hInv (OutDagExt.refl s) hm ?_
      intro _; rw [← ndW_of_getElem hnd3]
      exact ⟨Nat.lt_trans h3lt hu, e3, hg3, fun env => by
        rw [← hcomm env, hxor rfl env, BitVec.xor_comm (ev.eval env), rw_xor_cancel_right]⟩
    · ftactic =>
      rename_i hop_u _
      have hop_x : ndW s.outNd (5 * u.toNat) = opXor := ndW_eq_of_getElem hop_u
      have harg := ndW_eq_of_getElem hc
      obtain ⟨h2lt, _, e2, e3, hg2, hg3, _, _, hxor, _, _⟩ :=
        outDag_inv_bin hBox.hInv hu hgu hop_x (by decide) (by decide)
      rw [harg, hgv] at hg3; cases hg3
      refine hBox.hQ _ s mem hBox.hInv (OutDagExt.refl s) hm ?_
      intro _; rw [← ndW_of_getElem hnd2]
      exact ⟨Nat.lt_trans h2lt hu, e2, hg2, fun env => by
        rw [← hcomm env, hxor rfl env, rw_xor_cancel_right]⟩

/-! ## 4. WP Proofs: `rw_opt_not`, `rw_opt_and`, `rw_opt_or`, `rw_opt_xor` -/

public theorem rw_opt_not_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec) :
    ∀ xs m Q X, rwOptNotSpec xs m Q X → Func.wp Γ rw_opt_not_body xs m Q X := by
  rintro ⟨stPtr, w, a, ⟨⟩⟩ mem Q X ⟨cfg, s, ea, R, rfl, hCfg, hInv, hm, ha, hga, hQ⟩
  dsimp only [Func.wp, rw_opt_not_body]
  have hndCapLt := hCfg.ndCapLt; have hnnLe := hInv.nnLe
  have hndLen := hInv.outNdLen; have hok0Len := hInv.ok0Len; have hok1Len := hInv.ok1Len
  have ⟨_, hnd2⟩ := outDag_nd_bounds hInv ha
  have ⟨ha_ok0, ha_ok1⟩ := outDag_ok_bounds hInv ha
  have hBox : OptNotCtx cfg s w a ea R Q := ⟨hCfg, hInv, ha, hga, hQ⟩
  clear hCfg hInv hga hQ
  unfold RwMem rwStWords at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hop_not : ndW s.outNd (5 * a.toNat) = opNot := ndW_eq_of_getElem hc
      obtain ⟨hx_lt, ex, hgx, hev⟩ := outDag_inv_not hBox.hInv ha hBox.hga hop_not
      refine hBox.hQ _ s mem hBox.hInv (OutDagExt.refl s) hm ?_
      intro _; rw [← ndW_of_getElem hnd2]
      exact ⟨Nat.lt_trans hx_lt ha, ex, hgx, fun env => by rw [hev env, rw_not_not]⟩
    · ftactic =>
      refine wp_join_state (ts := [i64, i64]) (fun (k0, k1) => (k0, k1, ()))
        (fun (k0, k1) mJ => mJ = mem ∧
          ∀ env, KnownBitsSound w.toNat k0 k1 (~~~(ea.eval env))) ?_ ?_
      · intro _J ⟨k0, k1⟩ mJ ⟨rfl, hkb⟩
        have ⟨hta, hwa, _⟩ := outDag_bv_info hBox.hInv ha hBox.hga
        have hwf := nodeArgsOk_bvUn (inBs := cfg.inBs) (nc := s.nc) (op := opNot) (b := 0)
          (by decide) (by decide) ha hta hwa
        have hdec : decodeNode cfg.vars s.cwMap s.ndMap 10 w.toNat a.toNat 0 0 =
            some (.bv w.toNat (.un .not ea)) :=
          mkBvUn_eq_some.mpr ⟨_, hBox.hga, rfl⟩
        refine wp_call_of_spec _ _ (hRaw (cfg.stPtr, 10#32, w, a, 0#32, 0#32, ()) mJ _ X ?_)
        refine ⟨cfg, s, .bv w.toNat (.un .not ea), R, rfl, hBox.hCfg, hBox.hInv, hm,
          hwf, hdec, ?_⟩
        intro idx s1 m1 hInv1 hExt1 hm1 hres1
        refine wp_call_of_spec _ _ (hFin (cfg.stPtr, idx, w, k0, k1, ()) m1 _ X ?_)
        refine ⟨cfg, s1, R, rfl, hBox.hCfg, hInv1, hm1, ?_, ?_⟩
        · intro hne
          obtain ⟨hlt1, hget1⟩ := hres1 hne
          exact ⟨hlt1, .un .not ea, hget1, hkb⟩
        · intro res s2 m2 hInv2 hExt2 hm2 hres2
          refine hBox.hQ res s2 m2 hInv2 (hExt1.trans hExt2) hm2 ?_
          intro hne
          obtain ⟨hne1, hlt2, e0, e', hget0, hget', hev'⟩ := hres2 hne
          obtain ⟨_, hget1⟩ := hres1 hne1
          rw [hget1] at hget0; cases hget0
          exact ⟨hlt2, e', hget', hev'⟩
      · intro J hJ
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hw64 : w.toNat ≤ 64 := by wnf_omega
            refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
            dsimp (config := { zeta := false }) only [rwMask64Spec]
            sym =>
              fsteps_nogrp
              · ftactic =>
                have ⟨_, _, hkb_a⟩ := outDag_bv_info hBox.hInv ha hBox.hga
                have hfull : (((s.ok1[a.toNat]'ha_ok1 &&& mask64 w.toNat) |||
                    (s.ok0[a.toNat]'ha_ok0 &&& mask64 w.toNat)) &&& mask64 w.toNat) =
                    mask64 w.toNat := by assumption
                have hkb_n : ∀ env, KnownBitsSound w.toNat
                    (s.ok1[a.toNat]'ha_ok1 &&& mask64 w.toNat)
                    (s.ok0[a.toNat]'ha_ok0 &&& mask64 w.toNat) (~~~(ea.eval env)) := by
                  intro env
                  rw [ok_getElem_eq_getD ha_ok1, ok_getElem_eq_getD ha_ok0]
                  exact kb_not (hkb_a env)
                refine wp_call_of_spec _ _ (hConst (cfg.stPtr, w,
                  s.ok0[a.toNat]'ha_ok0 &&& mask64 w.toNat, ()) mem _ X ?_)
                refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ?_⟩
                intro res s' m' hInv' hExt' hm' hres
                refine hBox.hQ res s' m' hInv' hExt' hm' ?_
                intro hne; obtain ⟨_, hlt, e', hget, hev⟩ := hres hne
                exact ⟨hlt, e', hget, fun env => by
                  rw [hev env]; exact (kb_is_const hw64 (hkb_n env) hfull).symm⟩
              · ftactic =>
                have ⟨_, _, hkb_a⟩ := outDag_bv_info hBox.hInv ha hBox.hga
                refine hJ (_, _) mem ⟨rfl, fun env => ?_⟩
                rw [ok_getElem_eq_getD ha_ok1, ok_getElem_eq_getD ha_ok0]
                exact kb_not (hkb_a env)
          · ftactic => exact hJ (0#64, 0#64) mem ⟨rfl, fun _ => kb_top _ _⟩

/-! ### Helper for `rw_opt_and` / `rw_opt_or` / `rw_opt_xor` Commutative Swap -/

private theorem opt_and_not_pair {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {w : Nat} {a b : BitVec 32} {ea eb : BVExpr w} (ha : a.toNat < s.nn) (_hb : b.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bv w ea))
    (hgb : s.ndMap.get? b.toNat = some (.bv w eb))
    (hop : ndW s.outNd (5 * a.toNat) = opNot) (harg : ndW s.outNd (5 * a.toNat + 2) = b.toNat) :
    ∀ env, ea.eval env &&& eb.eval env = 0#w := by
  obtain ⟨_, eb', hgb', hev⟩ := outDag_inv_not hInv ha hga hop
  rw [harg, hgb] at hgb'; cases hgb'
  intro env; rw [hev env, BitVec.and_comm, rw_and_not_self]

private theorem opt_and_or_absorb {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {w : Nat} {a b : BitVec 32} {ea eb : BVExpr w} (hb : b.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bv w ea))
    (hgb : s.ndMap.get? b.toNat = some (.bv w eb))
    (hop : ndW s.outNd (5 * b.toNat) = opOr)
    (harg : ndW s.outNd (5 * b.toNat + 2) = a.toNat ∨ ndW s.outNd (5 * b.toNat + 3) = a.toNat) :
    ∀ env, ea.eval env &&& eb.eval env = ea.eval env := by
  obtain ⟨_, _, e0, e1, hg0, hg1, _, hor, _, _, _⟩ :=
    outDag_inv_bin hInv hb hgb hop (by decide) (by decide)
  have hor' := hor rfl
  rcases harg with h0 | h1
  · rw [h0, hga] at hg0; cases hg0
    intro env; rw [hor' env]; exact rw_and_or_absorb _ _
  · rw [h1, hga] at hg1; cases hg1
    intro env; rw [hor' env, BitVec.or_comm]; exact rw_and_or_absorb _ _

private theorem opt_or_not_pair {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {w : Nat} {a b : BitVec 32} {ea eb : BVExpr w} (ha : a.toNat < s.nn) (_hb : b.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bv w ea))
    (hgb : s.ndMap.get? b.toNat = some (.bv w eb))
    (hop : ndW s.outNd (5 * a.toNat) = opNot) (harg : ndW s.outNd (5 * a.toNat + 2) = b.toNat) :
    ∀ env, ea.eval env ||| eb.eval env = BitVec.allOnes w := by
  obtain ⟨_, eb', hgb', hev⟩ := outDag_inv_not hInv ha hga hop
  rw [harg, hgb] at hgb'; cases hgb'
  intro env; rw [hev env, BitVec.or_comm, rw_or_not_self]

private theorem opt_or_and_absorb {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {w : Nat} {a b : BitVec 32} {ea eb : BVExpr w} (hb : b.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bv w ea))
    (hgb : s.ndMap.get? b.toNat = some (.bv w eb))
    (hop : ndW s.outNd (5 * b.toNat) = opAnd)
    (harg : ndW s.outNd (5 * b.toNat + 2) = a.toNat ∨ ndW s.outNd (5 * b.toNat + 3) = a.toNat) :
    ∀ env, ea.eval env ||| eb.eval env = ea.eval env := by
  obtain ⟨_, _, e0, e1, hg0, hg1, hand, _, _, _, _⟩ :=
    outDag_inv_bin hInv hb hgb hop (by decide) (by decide)
  have hand' := hand rfl
  rcases harg with h0 | h1
  · rw [h0, hga] at hg0; cases hg0
    intro env; rw [hand' env]; exact rw_or_and_absorb _ _
  · rw [h1, hga] at hg1; cases hg1
    intro env; rw [hand' env, BitVec.and_comm]; exact rw_or_and_absorb _ _

private theorem opt_xor_not_pair {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {w : Nat} {a b : BitVec 32} {ea eb : BVExpr w} (ha : a.toNat < s.nn) (_hb : b.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bv w ea))
    (hgb : s.ndMap.get? b.toNat = some (.bv w eb))
    (hop : ndW s.outNd (5 * a.toNat) = opNot) (harg : ndW s.outNd (5 * a.toNat + 2) = b.toNat) :
    ∀ env, ea.eval env ^^^ eb.eval env = BitVec.allOnes w := by
  obtain ⟨_, eb', hgb', hev⟩ := outDag_inv_not hInv ha hga hop
  rw [harg, hgb] at hgb'; cases hgb'
  intro env; rw [hev env, BitVec.xor_comm, rw_xor_not_self]

public theorem rw_opt_and_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec) :
    ∀ xs m Q X, rwOptAndSpec xs m Q X → Func.wp Γ rw_opt_and_body xs m Q X := by
  rintro ⟨stPtr, w, a0, b0, ⟨⟩⟩ mem Q X
    ⟨cfg, s, ea0, eb0, R, rfl, hCfg, hInv, hm, ha0, hb0, hga0, hgb0, hQ⟩
  dsimp only [Func.wp, rw_opt_and_body]
  have hndCapLt := hCfg.ndCapLt; have hnnLe := hInv.nnLe
  have hndLen := hInv.outNdLen; have hok0Len := hInv.ok0Len; have hok1Len := hInv.ok1Len
  have hBox : OptBinCtx (· &&& ·) cfg s w ea0 eb0 R Q := ⟨hCfg, hInv, hQ⟩
  clear hCfg hInv hQ
  -- Join after `if (a > b) swap(a, b)`
  refine wp_join_state (ts := [i32, i32]) (fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ()))
    (fun p mJ => mJ = mem ∧ p.1.toNat < s.nn ∧ p.2.toNat < s.nn ∧
      ∃ ea eb : BVExpr w.toNat,
        s.ndMap.get? p.1.toNat = some (.bv w.toNat ea) ∧
        s.ndMap.get? p.2.toNat = some (.bv w.toNat eb) ∧
        ∀ env, ea.eval env &&& eb.eval env = ea0.eval env &&& eb0.eval env) ?_ ?_
  · intro _J ⟨a, b⟩ mJ ⟨rfl, ha, hb, ea, eb, hga, hgb, hcomm⟩
    dsimp only at ha hb hga hgb ⊢
    have hSem : s.ndMap.get? a.toNat = some (.bv w.toNat ea) ∧
        s.ndMap.get? b.toNat = some (.bv w.toNat eb) ∧
        ∀ env, ea.eval env &&& eb.eval env = ea0.eval env &&& eb0.eval env :=
      ⟨hga, hgb, hcomm⟩
    clear hga hgb hcomm ha0 hb0 hga0 hgb0
    unfold RwMem rwStWords at hm
    sym =>
      fsteps_nogrp
      · ftactic =>
        -- a == b -> return a
        have hab : a = b := by assumption
        subst hab
        obtain ⟨hga, hgb, hcomm⟩ := hSem
        rw [hga] at hgb; cases hgb
        exact hBox.hQ a s mJ hBox.hInv (OutDagExt.refl s) hm
          (fun _ => ⟨ha, ea, hga, fun env => by rw [← hcomm env, rw_and_self]⟩)
      · ftactic =>
        -- After `if (a == b)`, join over `if (w <= 64u) { not-pair }`
        refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mJ1 => mJ1 = mJ) ?_ ?_
        · intro _J1 _ mJ1 rfl
          -- Join over `if (nd[bb] == OR && ...)`
          refine wp_join_state (ts := []) (fun _ : Unit => ())
            (fun _ mJ2 => mJ2 = mJ1) ?_ ?_
          · intro _J2 _ mJ2 rfl
            -- Join over `if (nd[ab] == OR && ...)`
            refine wp_join_state (ts := []) (fun _ : Unit => ())
              (fun _ mJ3 => mJ3 = mJ2) ?_ ?_
            · intro _J3 _ mJ3 rfl
              -- Final join over `if (w <= 64u)` computing (k0, k1)
              sym => fsteps_nogrp; ftactic =>
              refine wp_join_state (ts := [i64, i64])
                (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
                (fun p mJ4 => mJ4 = mJ3 ∧
                  ∀ env, KnownBitsSound w.toNat p.1 p.2
                    (ea0.eval env &&& eb0.eval env)) ?_ ?_
              · intro _J4 ⟨k0, k1⟩ mJ4 ⟨rfl, hkb⟩
                obtain ⟨hga, hgb, hcomm⟩ := hSem
                exact emit_bin_finish_wp hRaw hFin hBox hm 3#32 .and k0 k1
                  (by decide) (by decide) ha hb hga hgb
                  (mkBvBin_eq_some.mpr ⟨_, _, hga, hgb, rfl⟩)
                  hcomm hkb
              · intro J4 hJ4
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hw64 : w.toNat ≤ 64 := by wnf_omega
                    refine wp_call_of_spec _ _ (hMask (w, ()) mJ3 _ X ?_)
                    dsimp (config := { zeta := false }) only [rwMask64Spec]
                    obtain ⟨hga, hgb, hcomm⟩ := hSem
                    have ⟨_, _, hkba⟩ := outDag_bv_info hBox.hInv ha hga
                    have ⟨_, _, hkbb⟩ := outDag_bv_info hBox.hInv hb hgb
                    let m := mask64 w.toNat
                    let k0 := (s.ok0.getD a.toNat 0#64 |||
                      s.ok0.getD b.toNat 0#64) &&& m
                    let k1 := (s.ok1.getD a.toNat 0#64 &&&
                      s.ok1.getD b.toNat 0#64) &&& m
                    have hkb_ab : ∀ env, KnownBitsSound w.toNat k0 k1
                        (ea0.eval env &&& eb0.eval env) := fun env => by
                      rw [← hcomm env]; exact kb_and (hkba env) (hkbb env)
                    clear hkba hkbb
                    have ⟨ha_ok0, ha_ok1⟩ := outDag_ok_bounds hBox.hInv ha
                    have ⟨hb_ok0, hb_ok1⟩ := outDag_ok_bounds hBox.hInv hb
                    have hk0_eq : (s.ok0[a.toNat]'ha_ok0 |||
                        s.ok0[b.toNat]'hb_ok0) &&& m = k0 := by
                      simp only [k0, m, ok_getElem_eq_getD ha_ok0,
                        ok_getElem_eq_getD hb_ok0]
                    have hk1_eq : (s.ok1[a.toNat]'ha_ok1 &&&
                        s.ok1[b.toNat]'hb_ok1) &&& m = k1 := by
                      simp only [k1, m, ok_getElem_eq_getD ha_ok1,
                        ok_getElem_eq_getD hb_ok1]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have hfull : ((k0 ||| k1) &&& m) = m := by
                          rw [← hk0_eq, ← hk1_eq]; exact hc
                        rw [hk1_eq]
                        exact ret_const64_wp hConst hBox hm k1
                          (fun env => kb_is_const hw64 (hkb_ab env) hfull)
                      · ftactic =>
                        refine wp_join_state (ts := []) (fun _ : Unit => ())
                          (fun _ mJ5 => mJ5 = mJ3) ?_ ?_
                        · intro _J5 _ mJ5 rfl
                          refine wp_join_state (ts := [])
                            (fun _ : Unit => ())
                            (fun _ mJ6 => mJ6 = mJ5) ?_ ?_
                          · intro _J6 _ mJ6 rfl
                            rw [hk0_eq, hk1_eq]
                            exact hJ4 (k0, k1) mJ6 ⟨rfl, hkb_ab⟩
                          · intro J6 hJ6
                            refine wp_call_of_spec _ _
                              (hIsC (cfg.stPtr, a, w, ()) mJ5 _ X ?_)
                            refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv,
                              hm, ha, ?_⟩
                            intro isca hisca
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hta : isca = true := by assumption
                                have ⟨_, hfulla⟩ := hisca hta
                                have habs : (((s.ok1[a.toNat]'ha_ok1 &&& m)
                                    ||| s.ok0[b.toNat]'hb_ok0) &&& m) = m := by
                                  assumption
                                have hcva := outDag_const_val hBox.hInv
                                  ha hw64 hga hfulla
                                have ⟨_, _, hkbb⟩ := outDag_bv_info
                                  hBox.hInv hb hgb
                                have habs' : (((s.ok1.getD a.toNat 0#64 &&& m)
                                    ||| s.ok0.getD b.toNat 0#64) &&& m) = m := by
                                  rwa [← ok_getElem_eq_getD ha_ok1, ← ok_getElem_eq_getD hb_ok0]
                                exact hBox.hQ b s mJ5 hBox.hInv
                                  (OutDagExt.refl s) hm (fun _ =>
                                    ⟨hb, eb, hgb, fun env => by
                                      rw [← hcomm env, hcva env, BitVec.and_comm]
                                      exact (kb_and_absorb hw64 (hkbb env) habs').symm⟩)
                              · ftactic => exact hJ6 () mJ5 rfl
                              · ftactic => exact hJ6 () mJ5 rfl
                        · intro J5 hJ5
                          sym => fsteps_nogrp; ftactic =>
                          refine wp_call_of_spec _ _
                            (hIsC (cfg.stPtr, b, w, ()) mJ3 _ X ?_)
                          refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv,
                            hm, hb, ?_⟩
                          intro iscb hiscb
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                              have htb : iscb = true := by assumption
                              have ⟨_, hfullb⟩ := hiscb htb
                              have habs : (((s.ok1[b.toNat]'hb_ok1 &&& m)
                                  ||| s.ok0[a.toNat]'ha_ok0) &&& m) = m := by
                                assumption
                              have hcvb := outDag_const_val hBox.hInv
                                hb hw64 hgb hfullb
                              have ⟨_, _, hkba⟩ := outDag_bv_info
                                hBox.hInv ha hga
                              have habs' : (((s.ok1.getD b.toNat 0#64 &&& m)
                                  ||| s.ok0.getD a.toNat 0#64) &&& m) = m := by
                                rwa [← ok_getElem_eq_getD hb_ok1, ← ok_getElem_eq_getD ha_ok0]
                              exact hBox.hQ a s mJ3 hBox.hInv
                                (OutDagExt.refl s) hm (fun _ =>
                                  ⟨ha, ea, hga, fun env => by
                                    rw [← hcomm env, hcvb env]
                                    exact (kb_and_absorb hw64 (hkba env) habs').symm⟩)
                            · ftactic =>
                              have htb : iscb = true := by assumption
                              have ⟨_, hfullb⟩ := hiscb htb
                              have hop_and : ndW s.outNd (5 * a.toNat) = opAnd :=
                                ndW_eq_of_getElem hc
                              obtain ⟨hx_lt, hc1_lt, ex, ec1, hgx, hgc1, hand_ev, _, _, _, _⟩ :=
                                outDag_inv_bin hBox.hInv ha hga hop_and (by decide) (by decide)
                              have hand_ev' := hand_ev rfl
                              have ⟨hnd3, _⟩ := outDag_nd_bounds hBox.hInv ha
                              generalize hc1_eq : s.outNd[5 * a.toNat + 3]'hnd3 = c1n
                              have hc1_nat : c1n.toNat = ndW s.outNd (5 * a.toNat + 3) :=
                                (ndW_eq_of_getElem hc1_eq).symm
                              have hc1_lt' : c1n.toNat < s.nn := by
                                rw [hc1_nat]; exact Nat.lt_trans hc1_lt ha
                              refine wp_call_of_spec _ _
                                (hIsC (cfg.stPtr, c1n, w, ()) mJ3 _ X ?_)
                              refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv,
                                hm, hc1_lt', ?_⟩
                              intro iscc1 hiscc1
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  have ⟨_, hfullc1⟩ := hiscc1 (by assumption)
                                  have hc1_ok1 := (outDag_ok_bounds hBox.hInv hc1_lt').2
                                  let c1v := s.ok1[c1n.toNat]'hc1_ok1 &&& m
                                  let cbv := s.ok1[b.toNat]'hb_ok1 &&& m
                                  have hcvb := outDag_const_val hBox.hInv hb hw64 hgb hfullb
                                  have hcvc1 := outDag_const_val hBox.hInv hc1_lt' hw64
                                    (by rwa [hc1_nat]) hfullc1
                                  simp only [hc1_eq]
                                  rw [hk0_eq, hk1_eq]
                                  exact reassoc_bin_const_wp hRaw hConst hFin hBox hm 3 .and
                                    (c1v &&& cbv) k0 k1 (by decide) (by decide) ha hx_lt hgx
                                    (fun _ _ _ _ _ hx' hy' =>
                                      mkBvBin_eq_some.mpr ⟨_, _, hx', hy', rfl⟩)
                                    (fun enc hevnc env => by
                                      dsimp (config := { zeta := false }) only
                                        [BVExpr.eval, BVBinOp.eval]
                                      rw [hevnc env, ← hcomm env, hand_ev' env, hcvb env,
                                        hcvc1 env]
                                      simp only [c1v, cbv, m, ok_getElem_eq_getD hc1_ok1,
                                        ok_getElem_eq_getD hb_ok1]
                                      bv_bit_grind)
                                    hkb_ab
                                · ftactic => exact hJ5 () mJ3 rfl
                            · ftactic => exact hJ5 () mJ3 rfl
                            · ftactic => exact hJ5 () mJ3 rfl
                  · ftactic => exact hJ4 (0#64, 0#64) mJ3 ⟨rfl, fun _ => kb_top _ _⟩
            · intro J3 hJ3
              obtain ⟨hga, hgb, hcomm⟩ := hSem
              exact wp_absorb_bin_check hBox.hCfg hBox.hInv hm 4 ha
                (fun hop harg => hBox.hQ b s mJ2 hBox.hInv (OutDagExt.refl s) hm (fun _ =>
                  ⟨hb, eb, hgb, fun env => by
                    rw [← hcomm env, BitVec.and_comm]
                    exact (opt_and_or_absorb hBox.hInv ha hgb hga hop harg env).symm⟩))
                (hJ3 () mJ2 rfl)
          · intro J2 hJ2
            obtain ⟨hga, hgb, hcomm⟩ := hSem
            exact wp_absorb_bin_check hBox.hCfg hBox.hInv hm 4 hb
              (fun hop harg => hBox.hQ a s mJ1 hBox.hInv (OutDagExt.refl s) hm (fun _ =>
                ⟨ha, ea, hga, fun env => by
                  rw [← hcomm env]
                  exact (opt_and_or_absorb hBox.hInv hb hga hgb hop harg env).symm⟩))
              (hJ2 () mJ1 rfl)
        · intro J1 hJ1
          sym =>
            fsteps_nogrp
            · ftactic =>
              refine wp_join_state (ts := []) (fun _ : Unit => ())
                (fun _ mZ => mZ = mJ ∧
                  ∀ env, ea0.eval env &&& eb0.eval env = 0#w.toNat) ?_ ?_
              · intro _JZ _ mZ ⟨rfl, hzero⟩
                exact ret_const64_wp hConst hBox hm 0#64 hzero
              · intro JZ hJZ
                obtain ⟨hga, hgb, hcomm⟩ := hSem
                exact wp_not_pair_check hBox.hCfg hBox.hInv hm ha hb
                  (fun hop harg => hJZ () mJ ⟨rfl, fun env => by
                    rw [← hcomm env]
                    exact opt_and_not_pair hBox.hInv ha hb hga hgb hop harg env⟩)
                  (fun hop harg => hJZ () mJ ⟨rfl, fun env => by
                    rw [← hcomm env, BitVec.and_comm]
                    exact opt_and_not_pair hBox.hInv hb ha hgb hga hop harg env⟩)
                  (hJ1 () mJ rfl)
            · ftactic => exact hJ1 () mJ rfl
  · intro J hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
        exact hJ (b0, a0) mem ⟨rfl, hb0, ha0, eb0, ea0, hgb0, hga0,
          fun env => BitVec.and_comm _ _⟩
      · ftactic =>
        exact hJ (a0, b0) mem ⟨rfl, ha0, hb0, ea0, eb0, hga0, hgb0, fun _ => rfl⟩

public theorem rw_opt_or_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec) :
    ∀ xs m Q X, rwOptOrSpec xs m Q X → Func.wp Γ rw_opt_or_body xs m Q X := by
  rintro ⟨stPtr, w, a0, b0, ⟨⟩⟩ mem Q X
    ⟨cfg, s, ea0, eb0, R, rfl, hCfg, hInv, hm, ha0, hb0, hga0, hgb0, hQ⟩
  dsimp only [Func.wp, rw_opt_or_body]
  have hndCapLt := hCfg.ndCapLt; have hnnLe := hInv.nnLe
  have hndLen := hInv.outNdLen; have hok0Len := hInv.ok0Len; have hok1Len := hInv.ok1Len
  have hBox : OptBinCtx (· ||| ·) cfg s w ea0 eb0 R Q := ⟨hCfg, hInv, hQ⟩
  clear hCfg hInv hQ
  refine wp_join_state (ts := [i32, i32]) (fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ()))
    (fun p mJ => mJ = mem ∧ p.1.toNat < s.nn ∧ p.2.toNat < s.nn ∧
      ∃ ea eb : BVExpr w.toNat,
        s.ndMap.get? p.1.toNat = some (.bv w.toNat ea) ∧
        s.ndMap.get? p.2.toNat = some (.bv w.toNat eb) ∧
        ∀ env, ea.eval env ||| eb.eval env = ea0.eval env ||| eb0.eval env) ?_ ?_
  · intro _J ⟨a, b⟩ mJ ⟨rfl, ha, hb, ea, eb, hga, hgb, hcomm⟩
    dsimp only at ha hb hga hgb ⊢
    have hSem : s.ndMap.get? a.toNat = some (.bv w.toNat ea) ∧
        s.ndMap.get? b.toNat = some (.bv w.toNat eb) ∧
        ∀ env, ea.eval env ||| eb.eval env = ea0.eval env ||| eb0.eval env := ⟨hga, hgb, hcomm⟩
    clear hga hgb hcomm ha0 hb0 hga0 hgb0
    unfold RwMem rwStWords at hm
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hab : a = b := by assumption
        subst hab
        obtain ⟨hga, hgb, hcomm⟩ := hSem; rw [hga] at hgb; cases hgb
        exact hBox.hQ a s mJ hBox.hInv (OutDagExt.refl s) hm
          (fun _ => ⟨ha, ea, hga, fun env => by rw [← hcomm env, rw_or_self]⟩)
      · ftactic =>
        refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mJ1 => mJ1 = mJ) ?_ ?_
        · intro _J1 _ mJ1 rfl
          refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mJ2 => mJ2 = mJ1) ?_ ?_
          · intro _J2 _ mJ2 rfl
            refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mJ3 => mJ3 = mJ2) ?_ ?_
            · intro _J3 _ mJ3 rfl
              sym => fsteps_nogrp; ftactic =>
              refine wp_join_state (ts := [i64, i64])
                (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
                (fun p mJ4 => mJ4 = mJ3 ∧
                  ∀ env, KnownBitsSound w.toNat p.1 p.2
                    (ea0.eval env ||| eb0.eval env)) ?_ ?_
              · intro _J4 ⟨k0, k1⟩ mJ4 ⟨rfl, hkb⟩
                obtain ⟨hga, hgb, hcomm⟩ := hSem
                exact emit_bin_finish_wp hRaw hFin hBox hm 4#32 .or k0 k1
                  (by decide) (by decide) ha hb hga hgb
                  (mkBvBin_eq_some.mpr ⟨_, _, hga, hgb, rfl⟩)
                  hcomm hkb
              · intro J4 hJ4
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hw64 : w.toNat ≤ 64 := by wnf_omega
                    refine wp_call_of_spec _ _ (hMask (w, ()) mJ3 _ X ?_)
                    dsimp (config := { zeta := false }) only [rwMask64Spec]
                    obtain ⟨hga, hgb, hcomm⟩ := hSem
                    have ⟨_, _, hkba⟩ := outDag_bv_info hBox.hInv ha hga
                    have ⟨_, _, hkbb⟩ := outDag_bv_info hBox.hInv hb hgb
                    let m := mask64 w.toNat
                    let k0 := (s.ok0.getD a.toNat 0#64 &&&
                      s.ok0.getD b.toNat 0#64) &&& m
                    let k1 := (s.ok1.getD a.toNat 0#64 |||
                      s.ok1.getD b.toNat 0#64) &&& m
                    have hkb_ab : ∀ env, KnownBitsSound w.toNat k0 k1
                        (ea0.eval env ||| eb0.eval env) := fun env => by
                      rw [← hcomm env]; exact kb_or (hkba env) (hkbb env)
                    clear hkba hkbb
                    have ⟨ha_ok0, ha_ok1⟩ := outDag_ok_bounds hBox.hInv ha
                    have ⟨hb_ok0, hb_ok1⟩ := outDag_ok_bounds hBox.hInv hb
                    have hk0_eq : (s.ok0[a.toNat]'ha_ok0 &&&
                        s.ok0[b.toNat]'hb_ok0) &&& m = k0 := by
                      simp only [k0, m, ok_getElem_eq_getD ha_ok0,
                        ok_getElem_eq_getD hb_ok0]
                    have hk1_eq : (s.ok1[a.toNat]'ha_ok1 |||
                        s.ok1[b.toNat]'hb_ok1) &&& m = k1 := by
                      simp only [k1, m, ok_getElem_eq_getD ha_ok1,
                        ok_getElem_eq_getD hb_ok1]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have hfull : ((k0 ||| k1) &&& m) = m := by
                          rw [← hk0_eq, ← hk1_eq]; exact hc
                        rw [hk1_eq]
                        exact ret_const64_wp hConst hBox hm k1
                          (fun env => kb_is_const hw64 (hkb_ab env) hfull)
                      · ftactic =>
                        refine wp_join_state (ts := []) (fun _ : Unit => ())
                          (fun _ mJ5 => mJ5 = mJ3) ?_ ?_
                        · intro _J5 _ mJ5 rfl
                          refine wp_join_state (ts := []) (fun _ : Unit => ())
                            (fun _ mJ6 => mJ6 = mJ5) ?_ ?_
                          · intro _J6 _ mJ6 rfl
                            rw [hk0_eq, hk1_eq]
                            exact hJ4 (k0, k1) mJ6 ⟨rfl, hkb_ab⟩
                          · intro J6 hJ6
                            refine wp_call_of_spec _ _
                              (hIsC (cfg.stPtr, a, w, ()) mJ5 _ X ?_)
                            refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ha, ?_⟩
                            intro isca hisca
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hta : isca = true := by assumption
                                have ⟨_, hfulla⟩ := hisca hta
                                have habs : (((s.ok1[a.toNat]'ha_ok1 &&& m)
                                    &&& ~~~(s.ok1[b.toNat]'hb_ok1)) &&& m) = 0#64 := by
                                  assumption
                                have hcva := outDag_const_val hBox.hInv ha hw64 hga hfulla
                                have ⟨_, _, hkbb⟩ := outDag_bv_info hBox.hInv hb hgb
                                have habs' : (((s.ok1.getD a.toNat 0#64 &&& m)
                                    &&& ~~~(s.ok1.getD b.toNat 0#64)) &&& m) = 0#64 := by
                                  rwa [← ok_getElem_eq_getD ha_ok1, ← ok_getElem_eq_getD hb_ok1]
                                exact hBox.hQ b s mJ5 hBox.hInv
                                  (OutDagExt.refl s) hm (fun _ =>
                                    ⟨hb, eb, hgb, fun env => by
                                      rw [← hcomm env, hcva env, BitVec.or_comm]
                                      exact (kb_or_absorb hw64 (hkbb env) habs').symm⟩)
                              · ftactic => exact hJ6 () mJ5 rfl
                              · ftactic => exact hJ6 () mJ5 rfl
                        · intro J5 hJ5
                          sym => fsteps_nogrp; ftactic =>
                          refine wp_call_of_spec _ _
                            (hIsC (cfg.stPtr, b, w, ()) mJ3 _ X ?_)
                          refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, hb, ?_⟩
                          intro iscb hiscb
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                              have htb : iscb = true := by assumption
                              have ⟨_, hfullb⟩ := hiscb htb
                              have habs : (((s.ok1[b.toNat]'hb_ok1 &&& m)
                                  &&& ~~~(s.ok1[a.toNat]'ha_ok1)) &&& m) = 0#64 := by
                                assumption
                              have hcvb := outDag_const_val hBox.hInv hb hw64 hgb hfullb
                              have ⟨_, _, hkba⟩ := outDag_bv_info hBox.hInv ha hga
                              have habs' : (((s.ok1.getD b.toNat 0#64 &&& m)
                                  &&& ~~~(s.ok1.getD a.toNat 0#64)) &&& m) = 0#64 := by
                                rwa [← ok_getElem_eq_getD hb_ok1, ← ok_getElem_eq_getD ha_ok1]
                              exact hBox.hQ a s mJ3 hBox.hInv
                                (OutDagExt.refl s) hm (fun _ =>
                                  ⟨ha, ea, hga, fun env => by
                                    rw [← hcomm env, hcvb env]
                                    exact (kb_or_absorb hw64 (hkba env) habs').symm⟩)
                            · ftactic =>
                              have htb : iscb = true := by assumption
                              have ⟨_, hfullb⟩ := hiscb htb
                              have hop_or : ndW s.outNd (5 * a.toNat) = opOr :=
                                ndW_eq_of_getElem hc
                              obtain ⟨hx_lt, hc1_lt, ex, ec1, hgx, hgc1, _, hor_ev, _, _, _⟩ :=
                                outDag_inv_bin hBox.hInv ha hga hop_or (by decide) (by decide)
                              have hor_ev' := hor_ev rfl
                              have ⟨hnd3, _⟩ := outDag_nd_bounds hBox.hInv ha
                              generalize hc1_eq : s.outNd[5 * a.toNat + 3]'hnd3 = c1n
                              have hc1_nat : c1n.toNat = ndW s.outNd (5 * a.toNat + 3) :=
                                (ndW_eq_of_getElem hc1_eq).symm
                              have hc1_lt' : c1n.toNat < s.nn := by
                                rw [hc1_nat]; exact Nat.lt_trans hc1_lt ha
                              refine wp_call_of_spec _ _
                                (hIsC (cfg.stPtr, c1n, w, ()) mJ3 _ X ?_)
                              refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, hc1_lt', ?_⟩
                              intro iscc1 hiscc1
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  have ⟨_, hfullc1⟩ := hiscc1 (by assumption)
                                  have hc1_ok1 := (outDag_ok_bounds hBox.hInv hc1_lt').2
                                  let c1v := s.ok1[c1n.toNat]'hc1_ok1 &&& m
                                  let cbv := s.ok1[b.toNat]'hb_ok1 &&& m
                                  have hcvb := outDag_const_val hBox.hInv hb hw64 hgb hfullb
                                  have hcvc1 := outDag_const_val hBox.hInv hc1_lt' hw64
                                    (by rwa [hc1_nat]) hfullc1
                                  simp only [hc1_eq]
                                  rw [hk0_eq, hk1_eq]
                                  exact reassoc_bin_const_wp hRaw hConst hFin hBox hm 4 .or
                                    (c1v ||| cbv) k0 k1 (by decide) (by decide) ha hx_lt hgx
                                    (fun _ _ _ _ _ hx' hy' =>
                                      mkBvBin_eq_some.mpr ⟨_, _, hx', hy', rfl⟩)
                                    (fun enc hevnc env => by
                                      dsimp (config := { zeta := false }) only
                                        [BVExpr.eval, BVBinOp.eval]
                                      rw [hevnc env, ← hcomm env, hor_ev' env, hcvb env,
                                        hcvc1 env]
                                      simp only [c1v, cbv, m, ok_getElem_eq_getD hc1_ok1,
                                        ok_getElem_eq_getD hb_ok1]
                                      bv_bit_grind)
                                    hkb_ab
                                · ftactic => exact hJ5 () mJ3 rfl
                            · ftactic => exact hJ5 () mJ3 rfl
                            · ftactic => exact hJ5 () mJ3 rfl
                  · ftactic => exact hJ4 (0#64, 0#64) mJ3 ⟨rfl, fun _ => kb_top _ _⟩
            · intro J3 hJ3
              obtain ⟨hga, hgb, hcomm⟩ := hSem
              exact wp_absorb_bin_check hBox.hCfg hBox.hInv hm 3 ha
                (fun hop harg => hBox.hQ b s mJ2 hBox.hInv (OutDagExt.refl s) hm (fun _ =>
                  ⟨hb, eb, hgb, fun env => by
                    rw [← hcomm env, BitVec.or_comm]
                    exact (opt_or_and_absorb hBox.hInv ha hgb hga hop harg env).symm⟩))
                (hJ3 () mJ2 rfl)
          · intro J2 hJ2
            obtain ⟨hga, hgb, hcomm⟩ := hSem
            exact wp_absorb_bin_check hBox.hCfg hBox.hInv hm 3 hb
              (fun hop harg => hBox.hQ a s mJ1 hBox.hInv (OutDagExt.refl s) hm (fun _ =>
                ⟨ha, ea, hga, fun env => by
                  rw [← hcomm env]
                  exact (opt_or_and_absorb hBox.hInv hb hga hgb hop harg env).symm⟩))
              (hJ2 () mJ1 rfl)
        · intro J1 hJ1
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hw64 : w.toNat ≤ 64 := by wnf_omega
              refine wp_join_state (ts := []) (fun _ : Unit => ())
                (fun _ mZ => mZ = mJ ∧
                  ∀ env, ea0.eval env ||| eb0.eval env = BitVec.allOnes w.toNat) ?_ ?_
              · intro _JZ _ mZ ⟨rfl, hall⟩
                sym => fsteps_nogrp; ftactic =>
                refine wp_call_of_spec _ _ (hMask (w, ()) mZ _ X ?_)
                dsimp (config := { zeta := false }) only [rwMask64Spec]
                exact ret_const64_wp hConst hBox hm (mask64 w.toNat) (fun env => by
                  rw [hall env, ofNat_mask64_eq_allOnes hw64])
              · intro JZ hJZ
                obtain ⟨hga, hgb, hcomm⟩ := hSem
                exact wp_not_pair_check hBox.hCfg hBox.hInv hm ha hb
                  (fun hop harg => hJZ () mJ ⟨rfl, fun env => by
                    rw [← hcomm env]
                    exact opt_or_not_pair hBox.hInv ha hb hga hgb hop harg env⟩)
                  (fun hop harg => hJZ () mJ ⟨rfl, fun env => by
                    rw [← hcomm env, BitVec.or_comm]
                    exact opt_or_not_pair hBox.hInv hb ha hgb hga hop harg env⟩)
                  (hJ1 () mJ rfl)
            · ftactic => exact hJ1 () mJ rfl
  · intro J hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
        exact hJ (b0, a0) mem ⟨rfl, hb0, ha0, eb0, ea0, hgb0, hga0,
          fun env => BitVec.or_comm _ _⟩
      · ftactic =>
        exact hJ (a0, b0) mem ⟨rfl, ha0, hb0, ea0, eb0, hga0, hgb0, fun _ => rfl⟩

public theorem rw_opt_xor_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec)
    (hNot : Γ.Has "rw_opt_not" rwOptNotSpec) :
    ∀ xs m Q X, rwOptXorSpec xs m Q X → Func.wp Γ rw_opt_xor_body xs m Q X := by
  rintro ⟨stPtr, w, a0, b0, ⟨⟩⟩ mem Q X
    ⟨cfg, s, ea0, eb0, R, rfl, hCfg, hInv, hm, ha0, hb0, hga0, hgb0, hQ⟩
  dsimp only [Func.wp, rw_opt_xor_body]
  have hndCapLt := hCfg.ndCapLt; have hnnLe := hInv.nnLe
  have hndLen := hInv.outNdLen; have hok0Len := hInv.ok0Len; have hok1Len := hInv.ok1Len
  have hBox : OptBinCtx (· ^^^ ·) cfg s w ea0 eb0 R Q := ⟨hCfg, hInv, hQ⟩
  clear hCfg hInv hQ
  refine wp_join_state (ts := [i32, i32]) (fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ()))
    (fun p mJ => mJ = mem ∧ p.1.toNat < s.nn ∧ p.2.toNat < s.nn ∧
      ∃ ea eb : BVExpr w.toNat,
        s.ndMap.get? p.1.toNat = some (.bv w.toNat ea) ∧
        s.ndMap.get? p.2.toNat = some (.bv w.toNat eb) ∧
        ∀ env, ea.eval env ^^^ eb.eval env = ea0.eval env ^^^ eb0.eval env) ?_ ?_
  · intro _J ⟨a, b⟩ mJ ⟨rfl, ha, hb, ea, eb, hga, hgb, hcomm⟩
    dsimp only at ha hb hga hgb ⊢
    have hSem : s.ndMap.get? a.toNat = some (.bv w.toNat ea) ∧
        s.ndMap.get? b.toNat = some (.bv w.toNat eb) ∧
        ∀ env, ea.eval env ^^^ eb.eval env = ea0.eval env ^^^ eb0.eval env := ⟨hga, hgb, hcomm⟩
    clear hga hgb hcomm ha0 hb0 hga0 hgb0
    unfold RwMem rwStWords at hm
    sym => fsteps_nogrp; ftactic =>
    refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mJ0 => mJ0 = mJ) ?_ ?_
    · intro _J0 _ mJ0 rfl
      sym => fsteps_nogrp; ftactic =>
      refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mJ1 => mJ1 = mJ0) ?_ ?_
      · intro _J1 _ mJ1 rfl
        refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mJ2 => mJ2 = mJ1) ?_ ?_
        · intro _J2 _ mJ2 rfl
          refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mJ3 => mJ3 = mJ2) ?_ ?_
          · intro _J3 _ mJ3 rfl
            sym => fsteps_nogrp; ftactic =>
            refine wp_join_state (ts := [i64, i64])
              (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
              (fun p mJ4 => mJ4 = mJ3 ∧
                ∀ env, KnownBitsSound w.toNat p.1 p.2
                  (ea0.eval env ^^^ eb0.eval env)) ?_ ?_
            · intro _J4 ⟨k0, k1⟩ mJ4 ⟨rfl, hkb⟩
              obtain ⟨hga, hgb, hcomm⟩ := hSem
              exact emit_bin_finish_wp hRaw hFin hBox hm 5#32 .xor k0 k1
                (by decide) (by decide) ha hb hga hgb
                (mkBvBin_eq_some.mpr ⟨_, _, hga, hgb, rfl⟩)
                hcomm hkb
            · intro J4 hJ4
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hw64 : w.toNat ≤ 64 := by wnf_omega
                  refine wp_call_of_spec _ _ (hMask (w, ()) mJ3 _ X ?_)
                  dsimp (config := { zeta := false }) only [rwMask64Spec]
                  obtain ⟨hga, hgb, hcomm⟩ := hSem
                  have ⟨_, _, hkba⟩ := outDag_bv_info hBox.hInv ha hga
                  have ⟨_, _, hkbb⟩ := outDag_bv_info hBox.hInv hb hgb
                  let m := mask64 w.toNat
                  let k0 := ((s.ok0.getD a.toNat 0#64 &&& s.ok0.getD b.toNat 0#64) |||
                    (s.ok1.getD a.toNat 0#64 &&& s.ok1.getD b.toNat 0#64)) &&& m
                  let k1 := ((s.ok0.getD a.toNat 0#64 &&& s.ok1.getD b.toNat 0#64) |||
                    (s.ok1.getD a.toNat 0#64 &&& s.ok0.getD b.toNat 0#64)) &&& m
                  have hkb_ab : ∀ env, KnownBitsSound w.toNat k0 k1
                      (ea0.eval env ^^^ eb0.eval env) := fun env => by
                    rw [← hcomm env]; exact kb_xor (hkba env) (hkbb env)
                  clear hkba hkbb
                  have ⟨ha_ok0, ha_ok1⟩ := outDag_ok_bounds hBox.hInv ha
                  have ⟨hb_ok0, hb_ok1⟩ := outDag_ok_bounds hBox.hInv hb
                  have hk0_eq : ((s.ok0[a.toNat]'ha_ok0 &&& s.ok0[b.toNat]'hb_ok0) |||
                      (s.ok1[a.toNat]'ha_ok1 &&& s.ok1[b.toNat]'hb_ok1)) &&& m = k0 := by
                    simp only [k0, m, ok_getElem_eq_getD ha_ok0, ok_getElem_eq_getD hb_ok0,
                      ok_getElem_eq_getD ha_ok1, ok_getElem_eq_getD hb_ok1]
                  have hk1_eq : ((s.ok0[a.toNat]'ha_ok0 &&& s.ok1[b.toNat]'hb_ok1) |||
                      (s.ok1[a.toNat]'ha_ok1 &&& s.ok0[b.toNat]'hb_ok0)) &&& m = k1 := by
                    simp only [k1, m, ok_getElem_eq_getD ha_ok0, ok_getElem_eq_getD hb_ok0,
                      ok_getElem_eq_getD ha_ok1, ok_getElem_eq_getD hb_ok1]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hfull : ((k0 ||| k1) &&& m) = m := by
                        rw [← hk0_eq, ← hk1_eq]; exact hc
                      rw [hk1_eq]
                      exact ret_const64_wp hConst hBox hm k1
                        (fun env => kb_is_const hw64 (hkb_ab env) hfull)
                    · ftactic =>
                      refine wp_join_state (ts := []) (fun _ : Unit => ())
                        (fun _ mJ5 => mJ5 = mJ3) ?_ ?_
                      · intro _J5 _ mJ5 rfl
                        refine wp_join_state (ts := []) (fun _ : Unit => ())
                          (fun _ mJ6 => mJ6 = mJ5) ?_ ?_
                        · intro _J6 _ mJ6 rfl
                          rw [hk0_eq, hk1_eq]
                          exact hJ4 (k0, k1) mJ6 ⟨rfl, hkb_ab⟩
                        · intro J6 hJ6
                          refine wp_call_of_spec _ _
                            (hIsC (cfg.stPtr, a, w, ()) mJ5 _ X ?_)
                          refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ha, ?_⟩
                          intro isca hisca
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                              have hta : isca = true := by assumption
                              have ⟨_, hfulla⟩ := hisca hta
                              have hz : (s.ok1[a.toNat]'ha_ok1 &&& m) = 0#64 := by assumption
                              have hcva := outDag_const_val hBox.hInv ha hw64 hga hfulla
                              have hz' : (s.ok1.getD a.toNat 0#64 &&& m) = 0#64 := by
                                rwa [← ok_getElem_eq_getD ha_ok1]
                              exact hBox.hQ b s mJ5 hBox.hInv (OutDagExt.refl s) hm
                                (fun _ => ⟨hb, eb, hgb, fun env => by
                                  rw [← hcomm env, hcva env, hz']
                                  change eb.eval env = 0#w.toNat ^^^ eb.eval env
                                  rw [BitVec.zero_xor]⟩)
                            · ftactic =>
                              have ⟨_, hfulla⟩ := hisca (by assumption)
                              have hall : (s.ok1[a.toNat]'ha_ok1 &&& m) = m := by assumption
                              have hcva := outDag_const_val hBox.hInv ha hw64 hga hfulla
                              have hall' : (s.ok1.getD a.toNat 0#64 &&& m) = m := by
                                rwa [← ok_getElem_eq_getD ha_ok1]
                              exact ret_opt_not_wp hNot hBox hm hb hgb fun env => by
                                rw [← hcomm env, hcva env, hall',
                                  ofNat_mask64_eq_allOnes hw64, BitVec.xor_comm, rw_xor_allOnes]
                            · ftactic => exact hJ6 () mJ5 rfl
                            · ftactic => exact hJ6 () mJ5 rfl
                      · intro J5 hJ5
                        sym => fsteps_nogrp; ftactic =>
                        refine wp_call_of_spec _ _
                          (hIsC (cfg.stPtr, b, w, ()) mJ3 _ X ?_)
                        refine ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, hb, ?_⟩
                        intro iscb hiscb
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            have ⟨_, hfullb⟩ := hiscb (by assumption)
                            have hz : (s.ok1[b.toNat]'hb_ok1 &&& m) = 0#64 := by assumption
                            have hcvb := outDag_const_val hBox.hInv hb hw64 hgb hfullb
                            have hz' : (s.ok1.getD b.toNat 0#64 &&& m) = 0#64 := by
                              rwa [← ok_getElem_eq_getD hb_ok1]
                            exact hBox.hQ a s mJ3 hBox.hInv (OutDagExt.refl s) hm
                              (fun _ => ⟨ha, ea, hga, fun env => by
                                rw [← hcomm env, hcvb env, hz']
                                change ea.eval env = ea.eval env ^^^ 0#w.toNat
                                rw [rw_xor_zero]⟩)
                          · ftactic =>
                            have ⟨_, hfullb⟩ := hiscb (by assumption)
                            have hall : (s.ok1[b.toNat]'hb_ok1 &&& m) = m := by assumption
                            have hcvb := outDag_const_val hBox.hInv hb hw64 hgb hfullb
                            have hall' : (s.ok1.getD b.toNat 0#64 &&& m) = m := by
                              rwa [← ok_getElem_eq_getD hb_ok1]
                            exact ret_opt_not_wp hNot hBox hm ha hga fun env => by
                              rw [← hcomm env, hcvb env, hall',
                                ofNat_mask64_eq_allOnes hw64, rw_xor_allOnes]
                          · ftactic => exact hJ5 () mJ3 rfl
                          · ftactic => exact hJ5 () mJ3 rfl
                · ftactic => exact hJ4 (0#64, 0#64) mJ3 ⟨rfl, fun _ => kb_top _ _⟩
          · intro J3 hJ3
            obtain ⟨hga, hgb, hcomm⟩ := hSem
            exact wp_xor_cancel_check hBox hm hb hgb hga
              (fun env => by rw [BitVec.xor_comm, hcomm env]) (hJ3 () mJ2 rfl)
        · intro J2 hJ2
          obtain ⟨hga, hgb, hcomm⟩ := hSem
          exact wp_xor_cancel_check hBox hm ha hga hgb hcomm (hJ2 () mJ1 rfl)
      · intro J1 hJ1
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hw64 : w.toNat ≤ 64 := by wnf_omega
            refine wp_join_state (ts := []) (fun _ : Unit => ())
              (fun _ mZ => mZ = mJ0 ∧
                ∀ env, ea0.eval env ^^^ eb0.eval env = BitVec.allOnes w.toNat) ?_ ?_
            · intro _JZ _ mZ ⟨rfl, hall⟩
              sym => fsteps_nogrp; ftactic =>
              refine wp_call_of_spec _ _ (hMask (w, ()) mZ _ X ?_)
              dsimp (config := { zeta := false }) only [rwMask64Spec]
              exact ret_const64_wp hConst hBox hm (mask64 w.toNat) (fun env => by
                rw [hall env, ofNat_mask64_eq_allOnes hw64])
            · intro JZ hJZ
              obtain ⟨hga, hgb, hcomm⟩ := hSem
              exact wp_not_pair_check hBox.hCfg hBox.hInv hm ha hb
                (fun hop harg => hJZ () mJ0 ⟨rfl, fun env => by
                  rw [← hcomm env]
                  exact opt_xor_not_pair hBox.hInv ha hb hga hgb hop harg env⟩)
                (fun hop harg => hJZ () mJ0 ⟨rfl, fun env => by
                  rw [← hcomm env, BitVec.xor_comm]
                  exact opt_xor_not_pair hBox.hInv hb ha hgb hga hop harg env⟩)
                (hJ1 () mJ0 rfl)
          · ftactic => exact hJ1 () mJ0 rfl
    · intro J0 hJ0
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hab : a = b := by assumption
          subst hab
          obtain ⟨hga, hgb, hcomm⟩ := hSem; rw [hga] at hgb; cases hgb
          exact ret_const64_wp hConst hBox hm 0#64 (fun env => by
            rw [← hcomm env, rw_xor_self]; rfl)
        · ftactic => exact hJ0 () mJ rfl
        · ftactic => exact hJ0 () mJ rfl
  · intro J hJ
    sym =>
      fsteps_nogrp
      · ftactic =>
        exact hJ (b0, a0) mem ⟨rfl, hb0, ha0, eb0, ea0, hgb0, hga0,
          fun env => BitVec.xor_comm _ _⟩
      · ftactic =>
        exact hJ (a0, b0) mem ⟨rfl, ha0, hb0, ea0, eb0, hga0, hgb0, fun _ => rfl⟩

end LeanQbe.T.Examples.Bitblast.Rewrite
