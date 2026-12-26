/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Rewrite.Proofs1b
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# `Bitblast.Rewrite.Proofs2a`: WP Proofs for `rw_opt_not`, `rw_opt_and`, `rw_opt_or`, `rw_opt_xor`

Defines shared index-arithmetic helpers, uniform BV unary/binary rewriter specs (`rwOptNotSpec`,
`rwBvBinOptSpec`), and proves `Func.wp` (`<= std3`, `0` `sorry`) for `rw_opt_not`, `rw_opt_and`,
`rw_opt_or`, and `rw_opt_xor`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Rewrite

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T FC.Head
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
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ofNat, BitVec.testBit_toNat, mask64_getLsbD, BitVec.getLsbD_allOnes,
    hi, Nat.lt_of_lt_of_le hi hw, and_self, decide_true, Bool.true_and]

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

/-! ## 3. `FC.Head` Micro-Kit & Reusable Tail Helpers -/

private theorem ndW_eq_of_getElem {nd : List (BitVec 32)} {k : Nat} {hk : k < nd.length}
    {c : BitVec 32} (h : nd[k]'hk = c) : ndW nd k = c.toNat := by
  rw [ndW_of_getElem hk, h]

private theorem outDag_ok_bounds {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {x : Nat} (hx : x < s.nn) : x < s.ok0.length ∧ x < s.ok1.length := by
  rw [hInv.ok0Len, hInv.ok1Len]
  exact ⟨Nat.lt_of_lt_of_le hx hInv.nnLe, Nat.lt_of_lt_of_le hx hInv.nnLe⟩

private theorem outDag_nd_off_lt {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {x d : Nat} (hx : x < s.nn) (hd : d < 5) : 5 * x + d < s.outNd.length := by
  rw [hInv.outNdLen]
  exact ndW_idx_lt (Nat.lt_of_lt_of_le hx hInv.nnLe) hd

private theorem outDag_nd0_lt {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {x : Nat} (hx : x < s.nn) : 5 * x < s.outNd.length :=
  outDag_nd_off_lt hInv hx (d := 0) (by decide)

private theorem bv32_zext64_eq_ofNat (x : BitVec 32) :
    x.setWidth 64 = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem ofNat_and64 {w : Nat} (hw : w ≤ 64) (a b : BitVec 64) :
    BitVec.ofNat w ((a &&& mask64 w) &&& (b &&& mask64 w)).toNat =
      BitVec.ofNat w (a &&& mask64 w).toNat &&& BitVec.ofNat w (b &&& mask64 w).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ofNat, BitVec.testBit_toNat, BitVec.getLsbD_and, mask64_getLsbD,
    hi, Nat.lt_of_lt_of_le hi hw, and_self, decide_true, Bool.true_and, Bool.and_true]

private theorem ofNat_or64 {w : Nat} (hw : w ≤ 64) (a b : BitVec 64) :
    BitVec.ofNat w ((a &&& mask64 w) ||| (b &&& mask64 w)).toNat =
      BitVec.ofNat w (a &&& mask64 w).toNat ||| BitVec.ofNat w (b &&& mask64 w).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ofNat, BitVec.testBit_toNat, BitVec.getLsbD_or, BitVec.getLsbD_and,
    mask64_getLsbD, hi, Nat.lt_of_lt_of_le hi hw, and_self, decide_true, Bool.true_and,
    Bool.and_true]

section MicroKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem rwMem_st {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop}
    (hm : (RwMem cfg s ⋆ R) m) :
    ∃ R', (array (t := i64) cfg.stPtr (rwStWords cfg s) ⋆ R') m := by
  unfold RwMem at hm; rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc] at hm
  exact ⟨_, hm⟩

private theorem rwMem_nd {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop}
    (hm : (RwMem cfg s ⋆ R) m) :
    ∃ R', (array (t := i32) cfg.outNdPtr s.outNd ⋆ R') m := by
  unfold RwMem at hm
  rw [sep_assoc, sep_assoc, sep_assoc, sep_comm (_ ⋆ _) (array (t := i32) cfg.outNdPtr s.outNd),
    sep_assoc] at hm; exact ⟨_, hm⟩

private theorem rwMem_ok0 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop}
    (hm : (RwMem cfg s ⋆ R) m) :
    ∃ R', (array (t := i64) cfg.ok0Ptr s.ok0 ⋆ R') m := by
  unfold RwMem at hm
  rw [sep_assoc, sep_assoc, sep_comm _ (array (t := i64) cfg.ok0Ptr s.ok0), sep_assoc] at hm
  exact ⟨_, hm⟩

private theorem rwMem_ok1 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop}
    (hm : (RwMem cfg s ⋆ R) m) :
    ∃ R', (array (t := i64) cfg.ok1Ptr s.ok1 ⋆ R') m := by
  unfold RwMem at hm
  rw [sep_assoc, sep_comm _ (array (t := i64) cfg.ok1Ptr s.ok1), sep_assoc] at hm; exact ⟨_, hm⟩

private theorem wp_ld_st {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {idx : BitVec 64}
    {k : Val i64 → Expr Val Cont rs} (hlt : idx.toNat < 16) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k ((rwStWords cfg s)[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm idx, .imm 8, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var cfg.stPtr, .var p1.1, ())) fun p2 =>
        .load i64 (.var p2.1) k) m := by
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl ?_ hk
  obtain ⟨R', hst⟩ := rwMem_st hm
  have haddr : cfg.stPtr + idx * 8#64 = cfg.stPtr + BitVec.ofNat 64 (i64.bytes * idx.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
      Nat.mul_comm]; rfl
  exact haddr ▸ loadVal_array (t := i64) (by decide) hlt hst

private theorem wp_ld_ok0 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    {k : Val i64 → Expr Val Cont rs}
    (hInv : OutDagInv cfg s) (hx : x.toNat < s.nn) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k (s.ok0[x.toNat]'(outDag_ok_bounds hInv hx).1)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.1, .imm 8, ())) fun p1 =>
        .let_ (Op.mk (.add i64) (.var cfg.ok0Ptr, .var p1.1, ())) fun p2 =>
          .load i64 (.var p2.1) k) m := by
  refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl ?_ hk
  obtain ⟨R', hok⟩ := rwMem_ok0 hm
  have haddr : cfg.ok0Ptr + x.setWidth 64 * 8#64 =
      cfg.ok0Ptr + BitVec.ofNat 64 (i64.bytes * x.toNat) := by
    congr 1; rw [bv32_zext64_eq_ofNat, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_mul, Nat.mul_comm]; rfl
  exact haddr ▸ loadVal_array (t := i64) (by decide) (outDag_ok_bounds hInv hx).1 hok

private theorem wp_ld_ok1 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    {k : Val i64 → Expr Val Cont rs}
    (hInv : OutDagInv cfg s) (hx : x.toNat < s.nn) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k (s.ok1[x.toNat]'(outDag_ok_bounds hInv hx).2)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.1, .imm 8, ())) fun p1 =>
        .let_ (Op.mk (.add i64) (.var cfg.ok1Ptr, .var p1.1, ())) fun p2 =>
          .load i64 (.var p2.1) k) m := by
  refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl ?_ hk
  obtain ⟨R', hok⟩ := rwMem_ok1 hm
  have haddr : cfg.ok1Ptr + x.setWidth 64 * 8#64 =
      cfg.ok1Ptr + BitVec.ofNat 64 (i64.bytes * x.toNat) := by
    congr 1; rw [bv32_zext64_eq_ofNat, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_mul, Nat.mul_comm]; rfl
  exact haddr ▸ loadVal_array (t := i64) (by decide) (outDag_ok_bounds hInv hx).2 hok

private theorem wp_ld_bb0 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hInv : OutDagInv cfg s) (hx : x.toNat < s.nn) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k (s.outNd[5 * x.toNat]'(outDag_nd0_lt hInv hx))) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var (x.setWidth 64 * 5#64), .imm 4, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var cfg.outNdPtr, .var p1.1, ())) fun p2 =>
        .load i32 (.var p2.1) k) m := by
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl ?_ hk
  obtain ⟨R', hnd⟩ := rwMem_nd hm
  have haddr : cfg.outNdPtr + x.setWidth 64 * 5#64 * 4#64 =
      cfg.outNdPtr + BitVec.ofNat 64 (i32.bytes * (5 * x.toNat)) := by
    congr 1; rw [bv32_zext64_eq_ofNat, show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl,
      show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul,
      ← BitVec.ofNat_mul, Nat.mul_comm x.toNat 5, Nat.mul_comm _ 4]; rfl
  exact haddr ▸ loadVal_array (t := i32) (by decide) (outDag_nd0_lt hInv hx) hnd

private theorem wp_ld_bb_off {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    (d : Nat) {k : Val i32 → Expr Val Cont rs}
    (hInv : OutDagInv cfg s) (hx : x.toNat < s.nn) (hd : d < 5) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k (s.outNd[5 * x.toNat + d]'(outDag_nd_off_lt hInv hx hd))) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var (x.setWidth 64 * 5#64), .imm (BitVec.ofNat 64 d), ()))
      fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4, ())) fun p2 =>
        .let_ (Op.mk (.add i64) (.var cfg.outNdPtr, .var p2.1, ())) fun p3 =>
          .load i32 (.var p3.1) k) m := by
  refine head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl ?_ hk
  obtain ⟨R', hnd⟩ := rwMem_nd hm
  have haddr : cfg.outNdPtr + (x.setWidth 64 * 5#64 + BitVec.ofNat 64 d) * 4#64 =
      cfg.outNdPtr + BitVec.ofNat 64 (i32.bytes * (5 * x.toNat + d)) := by
    congr 1; rw [bv32_zext64_eq_ofNat, show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl,
      show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
      ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul,
      Nat.mul_comm x.toNat 5, Nat.mul_comm _ 4]; rfl
  exact haddr ▸ loadVal_array (t := i32) (by decide) (outDag_nd_off_lt hInv hx hd) hnd

private theorem wp_ld_nd0 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hInv : OutDagInv cfg s) (hx : x.toNat < s.nn) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k (s.outNd[5 * x.toNat]'(outDag_nd0_lt hInv hx))) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.1, .imm 5, ())) fun p1 =>
        .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4, ())) fun p2 =>
          .let_ (Op.mk (.add i64) (.var cfg.outNdPtr, .var p2.1, ())) fun p3 =>
            .load i32 (.var p3.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| wp_ld_bb0 hInv hx hm hk

private theorem wp_ld_nd_off {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    (d : Nat) {k : Val i32 → Expr Val Cont rs}
    (hInv : OutDagInv cfg s) (hx : x.toNat < s.nn) (hd : d < 5) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k (s.outNd[5 * x.toNat + d]'(outDag_nd_off_lt hInv hx hd))) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.1, .imm 5, ())) fun p1 =>
        .let_ (Op.mk (.add i64) (.var p1.1, .imm (BitVec.ofNat 64 d), ())) fun p2 =>
          .let_ (Op.mk (.mul i64) (.var p2.1, .imm 4, ())) fun p3 =>
            .let_ (Op.mk (.add i64) (.var cfg.outNdPtr, .var p3.1, ())) fun p4 =>
              .load i32 (.var p4.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| wp_ld_bb_off d hInv hx hd hm hk

private theorem wp_join0_eq {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs}
    (hbody : ∀ (J : Cont []), wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m)
    (hentry : ∀ (J : Cont []), J () m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) bodies entry) m :=
  wp_join0 (· = m) (fun J _ hm => hm ▸ hbody J) (fun J hJ => hentry J (hJ m rfl))

private theorem wp_jnz_b {b : Bool} {e₁ e₂ : Expr Val Cont rs}
    (ht : b = true → wp Γ Q X e₁ m) (hf : b = false → wp Γ Q X e₂ m) :
    wp Γ Q X (.jnz (.var b) e₁ e₂) m := head_wp_jnz rfl ht hf

private theorem wp_jnz_eq_vv {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : va = vb → wp Γ Q X e₁ m) (hf : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .var vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| wp_jnz_iff (va = vb) beq_iff_eq ht hf

private theorem wp_jnz_eq_vi {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : va = vb → wp Γ Q X e₁ m) (hf : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .imm vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| wp_jnz_iff (va = vb) beq_iff_eq ht hf

private theorem wp_jnz_ule_vi {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hf : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (.var va, .imm vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ule rfl rfl <|
    wp_jnz_decide (va.toNat ≤ vb.toNat) rfl ht fun h => hf (Nat.lt_of_not_le h)

private theorem wp_jnz_ugt_vv {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hf : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (.var va, .var vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <|
    wp_jnz_decide (vb.toNat < va.toNat) rfl ht fun h => hf (Nat.le_of_not_lt h)

private theorem wp_and_vv {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (va &&& vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and (.bits n)) (.var va, .var vb, ())) k) m := head_wp_and rfl rfl h

private theorem wp_or_vv {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (va ||| vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or (.bits n)) (.var va, .var vb, ())) k) m := head_wp_or rfl rfl h

private theorem wp_not_v {n : Nat} {va : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (~~~va, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.not (.bits n)) (.var va, ())) k) m := head_wp_not_bits rfl h

private theorem wp_mul_vi {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (va * vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul (.bits n)) (.var va, .imm vb, ())) k) m := head_wp_mul rfl rfl h

private theorem wp_zext_v {n w : Nat} {va : BitVec n} {k : K1 rs (.bits w)} (hle : n ≤ w)
    (h : wp Γ Q X (k (va.setWidth w, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext n w) (.var va, ())) k) m := head_wp_zext rfl hle h

private theorem wp_call_mask64 {w : BitVec 32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hk : wp Γ Q X (k (mask64 w.toNat, ())) m) :
    wp Γ Q X (.call (as := [i32]) (bs := [i64]) "rw_mask64" (.var w, ()) k) m :=
  head_wp_call rfl (hMask (w, ()) m _ X hk)

private theorem wp_call_isConst {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {idx w : BitVec 32}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hCfg : RwCfgWf cfg) (hInv : OutDagInv cfg s) (hm : (RwMem cfg s ⋆ R) m)
    (hidx : idx.toNat < s.nn)
    (hk : ∀ b : Bool,
      (b = true → w.toNat ≤ 64 ∧
        ((s.ok0.getD idx.toNat 0#64 ||| s.ok1.getD idx.toNat 0#64) &&& mask64 w.toNat) =
          mask64 w.toNat) →
      wp Γ Q X (k (b, ())) m) :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [.bool]) "rw_is_const"
      (.var cfg.stPtr, .var idx, .var w, ()) k) m :=
  head_wp_call rfl (hIsC (cfg.stPtr, idx, w, ()) m _ X ⟨cfg, s, R, rfl, hCfg, hInv, hm, hidx, hk⟩)

end MicroKit

private theorem reassoc_bin_const_wp {evalOp : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w}
    {cfg : RwCfg} {s : RwState} {w a : BitVec 32} {ea0 eb0 ex : BVExpr w.toNat}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {mem : Mem 64}
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec)
    (hBox : OptBinCtx evalOp cfg s w ea0 eb0 R Q) (hm : (RwMem cfg s ⋆ R) mem)
    (opImm : BitVec 32) (bop : BVBinOp) (cval k0v k1v : BitVec 64)
    (hlo : opAnd ≤ opImm.toNat) (hhi : opImm.toNat ≤ opUmod)
    (ha : a.toNat < s.nn) (hx_lt : ndW s.outNd (5 * a.toNat + 2) < a.toNat)
    (hgx : s.ndMap.get? (ndW s.outNd (5 * a.toNat + 2)) = some (.bv w.toNat ex))
    (hdec : ∀ (cw : BinTree Nat) (nm : BinTree ProgNode) (xi yi : Nat) (ey : BVExpr w.toNat),
      nm.get? xi = some (.bv w.toNat ex) → nm.get? yi = some (.bv w.toNat ey) →
      decodeNode cfg.vars cw nm opImm.toNat w.toNat xi yi 0 =
        some (.bv w.toNat (.bin ex bop ey)))
    (hreassoc : ∀ (enc : BVExpr w.toNat),
      (∀ env, enc.eval env = BitVec.ofNat w.toNat cval.toNat) →
      ∀ env, (BVExpr.bin ex bop enc).eval env = evalOp (ea0.eval env) (eb0.eval env))
    (hkb : ∀ env, KnownBitsSound w.toNat k0v k1v (evalOp (ea0.eval env) (eb0.eval env))) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
        (.var cfg.stPtr, .var w, .var cval, ()) fun p =>
      eLet2 (cmp32 .eq) (.var p.fst) (.imm 4294967295) fun p1 =>
      Expr.jnz (.var p1.fst) (Expr.ret (.imm 4294967295, ()))
        (ldBbOffExpr cfg.outNdPtr (a.setWidth 64 * 5#64) 2 fun ld =>
        Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
          (.var cfg.stPtr, .imm opImm, .var w, .var ld, .var p.fst, .imm 0, ()) fun p5 =>
        callRet [i64, i32, i32, i64, i64] "rw_finish_bv"
          (.var cfg.stPtr, .var p5.fst, .var w, .var k0v, .var k1v, ()))) mem := by
  refine head_wp_call rfl (hConst (cfg.stPtr, w, cval, ()) mem _ X
    ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ?_⟩)
  intro nc s1 m1 hInv1 hExt1 hm1 hres1
  refine wp_jnz_eq_vi
    (fun _ => head_wp_ret rfl <| hBox.hQ rwErr s1 m1 hInv1 hExt1 hm1 (fun h => (h rfl).elim))
    (fun hne => ?_)
  obtain ⟨_, hnc_lt, enc, hgnc, hevnc⟩ := hres1 hne
  have ha_lt1 : a.toNat < s1.nn := Nat.lt_of_lt_of_le ha hExt1.nnLe
  refine wp_ld_bb_off 2 hInv1 ha_lt1 (by decide) hm1 ?_
  have hnd1 := outDag_nd_off_lt hInv1 ha_lt1 (d := 2) (by decide)
  have hnd0 := outDag_nd_off_lt hBox.hInv ha (d := 2) (by decide)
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
  exact emit_bin_finish_wp hRaw hFin hBox1 hm1 opImm bop k0v k1v
    hlo hhi hxn_lt1 hnc_lt hgx1 hgnc (hdec s1.cwMap s1.ndMap _ _ enc hgx1 hgnc)
    (hreassoc enc hevnc) hkb

private theorem ret_opt_not_wp {evalOp : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w}
    {cfg : RwCfg} {s : RwState} {w x : BitVec 32} {ea0 eb0 ex : BVExpr w.toNat}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {mem : Mem 64}
    (hNot : Γ.Has "rw_opt_not" rwOptNotSpec)
    (hBox : OptBinCtx evalOp cfg s w ea0 eb0 R Q) (hm : (RwMem cfg s ⋆ R) mem)
    (hx : x.toNat < s.nn) (hgx : s.ndMap.get? x.toNat = some (.bv w.toNat ex))
    (hev : ∀ env, ~~~(ex.eval env) = evalOp (ea0.eval env) (eb0.eval env)) :
    wp Γ Q X (callRet [i64, i32, i32] "rw_opt_not" (.var cfg.stPtr, .var w, .var x, ())) mem := by
  refine head_wp_call_ret rfl rfl (hNot (cfg.stPtr, w, x, ()) mem _ X
    ⟨cfg, s, ex, R, rfl, hBox.hCfg, hBox.hInv, hm, hx, hgx, ?_⟩)
  intro res s' m' hInv' hExt' hm' hres
  refine hBox.hQ res s' m' hInv' hExt' hm' fun hne => ?_
  obtain ⟨hlt, e', hget, hev'⟩ := hres hne
  exact ⟨hlt, e', hget, fun env => by rw [hev' env, hev env]⟩

private theorem wp_not_pair_check {cfg : RwCfg} {s : RwState} {a b : BitVec 32}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {mem : Mem 64}
    {JZ J1 : Cont []}
    (hInv : OutDagInv cfg s) (hm : (RwMem cfg s ⋆ R) mem)
    (ha : a.toNat < s.nn) (hb : b.toNat < s.nn)
    (hHitA : ndW s.outNd (5 * a.toNat) = opNot → ndW s.outNd (5 * a.toNat + 2) = b.toNat →
      JZ () mem)
    (hHitB : ndW s.outNd (5 * b.toNat) = opNot → ndW s.outNd (5 * b.toNat + 2) = a.toNat →
      JZ () mem)
    (hMiss : J1 () mem) :
    wp Γ Q X
      (eGrp1 []
        (fun _ =>
          eLet2 (OpCode.mul i64) (.var (b.setWidth 64 * 5#64)) (.imm 4) fun p1 =>
          eLet2 (OpCode.add i64) (.var cfg.outNdPtr) (.var p1.fst) fun p2 =>
          Expr.load i32 (.var p2.fst) fun ld0 =>
          eLet2 (cmp32 .eq) (.var ld0) (.imm 10) fun p3 =>
          Expr.jnz (.var p3.fst)
            (ldBbOffExpr cfg.outNdPtr (b.setWidth 64 * 5#64) 2 fun ld2 =>
            eLet2 (cmp32 .eq) (.var ld2) (.var a) fun p7 =>
            Expr.jnz (.var p7.fst) (Expr.jump JZ ()) (Expr.jump J1 ()))
            (Expr.jump J1 ()))
        fun Js =>
          eLet2 (OpCode.mul i64) (.var (a.setWidth 64 * 5#64)) (.imm 4) fun p1 =>
          eLet2 (OpCode.add i64) (.var cfg.outNdPtr) (.var p1.fst) fun p2 =>
          Expr.load i32 (.var p2.fst) fun ld0 =>
          eLet2 (cmp32 .eq) (.var ld0) (.imm 10) fun p3 =>
          Expr.jnz (.var p3.fst)
            (ldBbOffExpr cfg.outNdPtr (a.setWidth 64 * 5#64) 2 fun ld2 =>
            eLet2 (cmp32 .eq) (.var ld2) (.var b) fun p7 =>
            Expr.jnz (.var p7.fst) (Expr.jump JZ ()) (Expr.jump Js.fst ()))
            (Expr.jump Js.fst ())) mem := by
  refine wp_join0_eq (fun _ => ?_) (fun JN hJN => ?_)
  · exact wp_ld_bb0 hInv hb hm <|
      wp_jnz_eq_vi (fun hop => wp_ld_bb_off 2 hInv hb (by decide) hm <|
        wp_jnz_eq_vv (fun hc => head_wp_jump rfl rfl <|
            hHitB (ndW_eq_of_getElem hop) (ndW_eq_of_getElem hc))
          (fun _ => head_wp_jump rfl rfl hMiss))
        (fun _ => head_wp_jump rfl rfl hMiss)
  · exact wp_ld_bb0 hInv ha hm <|
      wp_jnz_eq_vi (fun hop => wp_ld_bb_off 2 hInv ha (by decide) hm <|
        wp_jnz_eq_vv (fun hc => head_wp_jump rfl rfl <|
            hHitA (ndW_eq_of_getElem hop) (ndW_eq_of_getElem hc))
          (fun _ => head_wp_jump rfl rfl hJN))
        (fun _ => head_wp_jump rfl rfl hJN)

private theorem wp_absorb_bin_check {cfg : RwCfg} {s : RwState} {u v : BitVec 32}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {mem : Mem 64}
    {J : Cont []}
    (hInv : OutDagInv cfg s) (hm : (RwMem cfg s ⋆ R) mem)
    (opImm : BitVec 32) (hu : u.toNat < s.nn)
    (hHit : ndW s.outNd (5 * u.toNat) = opImm.toNat →
      (ndW s.outNd (5 * u.toNat + 2) = v.toNat ∨ ndW s.outNd (5 * u.toNat + 3) = v.toNat) →
      Q (v, ()) mem)
    (hMiss : J () mem) :
    wp Γ Q X
      (eLet2 (OpCode.mul i64) (.var (u.setWidth 64 * 5#64)) (.imm 4) fun p1 =>
      eLet2 (OpCode.add i64) (.var cfg.outNdPtr) (.var p1.fst) fun p2 =>
      Expr.load i32 (.var p2.fst) fun ld0 =>
      eLet2 (cmp32 .eq) (.var ld0) (.imm opImm) fun p3 =>
      Expr.jnz (.var p3.fst)
        (ldBbOffExpr cfg.outNdPtr (u.setWidth 64 * 5#64) 2 fun ld2 =>
        eLet2 (cmp32 .eq) (.var ld2) (.var v) fun p7 =>
        Expr.jnz (.var p7.fst) (Expr.ret (.var v, ()))
          (ldBbOffExpr cfg.outNdPtr (u.setWidth 64 * 5#64) 3 fun ld3 =>
          eLet2 (cmp32 .eq) (.var ld3) (.var v) fun p11 =>
          Expr.jnz (.var p11.fst) (Expr.ret (.var v, ())) (Expr.jump J ())))
        (Expr.jump J ())) mem :=
  wp_ld_bb0 hInv hu hm <|
    wp_jnz_eq_vi (fun hop => wp_ld_bb_off 2 hInv hu (by decide) hm <|
      wp_jnz_eq_vv
        (fun hc => head_wp_ret rfl <| hHit (ndW_eq_of_getElem hop) (.inl (ndW_eq_of_getElem hc)))
        (fun _ => wp_ld_bb_off 3 hInv hu (by decide) hm <|
          wp_jnz_eq_vv
            (fun hc => head_wp_ret rfl <|
              hHit (ndW_eq_of_getElem hop) (.inr (ndW_eq_of_getElem hc)))
            (fun _ => head_wp_jump rfl rfl hMiss)))
      (fun _ => head_wp_jump rfl rfl hMiss)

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
      (eLet2 (OpCode.mul i64) (.var (u.setWidth 64 * 5#64)) (.imm 4) fun p1 =>
      eLet2 (OpCode.add i64) (.var cfg.outNdPtr) (.var p1.fst) fun p2 =>
      Expr.load i32 (.var p2.fst) fun ld0 =>
      eLet2 (cmp32 .eq) (.var ld0) (.imm 5) fun p3 =>
      Expr.jnz (.var p3.fst)
        (ldBbOffExpr cfg.outNdPtr (u.setWidth 64 * 5#64) 2 fun ld2 =>
        eLet2 (cmp32 .eq) (.var ld2) (.var v) fun p7 =>
        Expr.jnz (.var p7.fst)
          (ldBbOffExpr cfg.outNdPtr (u.setWidth 64 * 5#64) 3 fun ld3 => Expr.ret (.var ld3, ()))
          (ldBbOffExpr cfg.outNdPtr (u.setWidth 64 * 5#64) 3 fun ld3 =>
          eLet2 (cmp32 .eq) (.var ld3) (.var v) fun p11 =>
          Expr.jnz (.var p11.fst)
            (ldBbOffExpr cfg.outNdPtr (u.setWidth 64 * 5#64) 2 fun ld2' =>
              Expr.ret (.var ld2', ()))
            (Expr.jump J ())))
        (Expr.jump J ())) mem := by
  have hnd2 := outDag_nd_off_lt hBox.hInv hu (d := 2) (by decide)
  have hnd3 := outDag_nd_off_lt hBox.hInv hu (d := 3) (by decide)
  refine wp_ld_bb0 hBox.hInv hu hm <|
    wp_jnz_eq_vi (fun hop_u => ?_) (fun _ => head_wp_jump rfl rfl hMiss)
  have hop_x : ndW s.outNd (5 * u.toNat) = opXor := ndW_eq_of_getElem hop_u
  obtain ⟨h2lt, h3lt, e2, e3, hg2, hg3, _, _, hxor, _, _⟩ :=
    outDag_inv_bin hBox.hInv hu hgu hop_x (by decide) (by decide)
  refine wp_ld_bb_off 2 hBox.hInv hu (by decide) hm <| wp_jnz_eq_vv (fun hc => ?_) (fun _ => ?_)
  · refine wp_ld_bb_off 3 hBox.hInv hu (by decide) hm <| head_wp_ret rfl ?_
    rw [ndW_eq_of_getElem hc, hgv] at hg2; cases hg2
    refine hBox.hQ (s.outNd[5 * u.toNat + 3]'hnd3) s mem hBox.hInv (OutDagExt.refl s) hm fun _ => ?_
    rw [← ndW_of_getElem hnd3]
    exact ⟨Nat.lt_trans h3lt hu, e3, hg3, fun env => by
      rw [← hcomm env, hxor rfl env, BitVec.xor_comm (ev.eval env), rw_xor_cancel_right]⟩
  · refine wp_ld_bb_off 3 hBox.hInv hu (by decide) hm <|
      wp_jnz_eq_vv (fun hc => ?_) (fun _ => head_wp_jump rfl rfl hMiss)
    refine wp_ld_bb_off 2 hBox.hInv hu (by decide) hm <| head_wp_ret rfl ?_
    rw [ndW_eq_of_getElem hc, hgv] at hg3; cases hg3
    refine hBox.hQ (s.outNd[5 * u.toNat + 2]'hnd2) s mem hBox.hInv (OutDagExt.refl s) hm fun _ => ?_
    rw [← ndW_of_getElem hnd2]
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
  have hnd2 := outDag_nd_off_lt hInv ha (d := 2) (by decide)
  have ⟨ha_ok0, ha_ok1⟩ := outDag_ok_bounds hInv ha
  refine wp_ld_st (by decide) hm <| wp_ld_nd0 hInv ha hm <|
    wp_jnz_eq_vi (fun hc => ?_) (fun _ => ?_)
  · refine wp_ld_nd_off 2 hInv ha (by decide) hm <| head_wp_ret rfl ?_
    obtain ⟨hx_lt, ex, hgx, hev⟩ := outDag_inv_not hInv ha hga (ndW_eq_of_getElem hc)
    refine hQ (s.outNd[5 * a.toNat + 2]'hnd2) s mem hInv (OutDagExt.refl s) hm fun _ => ?_
    rw [← ndW_of_getElem hnd2]
    exact ⟨Nat.lt_trans hx_lt ha, ex, hgx, fun env => by rw [hev env, rw_not_not]⟩
  · refine wp_join_state (ts := [i64, i64]) (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
      (fun p mJ => mJ = mem ∧ ∀ env, KnownBitsSound w.toNat p.1 p.2 (~~~(ea.eval env))) ?_ ?_
    · intro _J ⟨k0, k1⟩ mJ ⟨rfl, hkb⟩
      have ⟨hta, hwa, _⟩ := outDag_bv_info hInv ha hga
      have hwf := nodeArgsOk_bvUn (inBs := cfg.inBs) (nc := s.nc) (op := opNot) (b := 0)
        (by decide) (by decide) ha hta hwa
      have hdec : decodeNode cfg.vars s.cwMap s.ndMap 10 w.toNat a.toNat 0 0 =
          some (.bv w.toNat (.un .not ea)) := mkBvUn_eq_some.mpr ⟨_, hga, rfl⟩
      refine head_wp_call rfl (hRaw (cfg.stPtr, 10#32, w, a, 0#32, 0#32, ()) mJ _ X
        ⟨cfg, s, .bv w.toNat (.un .not ea), R, rfl, hCfg, hInv, hm, hwf, hdec, ?_⟩)
      intro idx s1 m1 hInv1 hExt1 hm1 hres1
      refine head_wp_call_ret rfl rfl (hFin (cfg.stPtr, idx, w, k0, k1, ()) m1 _ X
        ⟨cfg, s1, R, rfl, hCfg, hInv1, hm1, ?_, ?_⟩)
      · intro hne; obtain ⟨hlt1, hget1⟩ := hres1 hne; exact ⟨hlt1, .un .not ea, hget1, hkb⟩
      · intro res s2 m2 hInv2 hExt2 hm2 hres2
        refine hQ res s2 m2 hInv2 (hExt1.trans hExt2) hm2 fun hne => ?_
        obtain ⟨hne1, hlt2, e0, e', hget0, hget', hev'⟩ := hres2 hne
        obtain ⟨_, hget1⟩ := hres1 hne1; rw [hget1] at hget0; cases hget0
        exact ⟨hlt2, e', hget', hev'⟩
    · intro J hJ
      refine wp_jnz_ule_vi (fun hw64 => ?_)
        (fun _ => head_wp_jump rfl rfl <| hJ (0#64, 0#64) mem ⟨rfl, fun _ => kb_top _ _⟩)
      refine wp_call_mask64 hMask <| wp_ld_st (by decide) hm <| wp_ld_ok1 hInv ha hm <| wp_and_vv <|
        wp_ld_st (by decide) hm <| wp_ld_ok0 hInv ha hm <| wp_and_vv <| wp_or_vv <| wp_and_vv <|
        wp_jnz_eq_vv (fun hfull => ?_) (fun _ => ?_)
      · have ⟨_, _, hkb_a⟩ := outDag_bv_info hInv ha hga
        have hkb_n : ∀ env, KnownBitsSound w.toNat
            (s.ok1[a.toNat]'ha_ok1 &&& mask64 w.toNat)
            (s.ok0[a.toNat]'ha_ok0 &&& mask64 w.toNat) (~~~(ea.eval env)) := fun env => by
          rw [ok_getElem_eq_getD ha_ok1, ok_getElem_eq_getD ha_ok0]; exact kb_not (hkb_a env)
        refine head_wp_call_ret rfl rfl (hConst (cfg.stPtr, w,
          s.ok0[a.toNat]'ha_ok0 &&& mask64 w.toNat, ()) mem _ X
          ⟨cfg, s, R, rfl, hCfg, hInv, hm, ?_⟩)
        intro res s' m' hInv' hExt' hm' hres
        refine hQ res s' m' hInv' hExt' hm' fun hne => ?_
        obtain ⟨_, hlt, e', hget, hev⟩ := hres hne
        exact ⟨hlt, e', hget, fun env => by
          rw [hev env]; exact (kb_is_const hw64 (hkb_n env) hfull).symm⟩
      · have ⟨_, _, hkb_a⟩ := outDag_bv_info hInv ha hga
        refine head_wp_jump rfl rfl <| hJ (_, _) mem ⟨rfl, fun env => ?_⟩
        rw [ok_getElem_eq_getD ha_ok1, ok_getElem_eq_getD ha_ok0]; exact kb_not (hkb_a env)

/-! ### Semantic Helpers for `rw_opt_and` / `rw_opt_or` / `rw_opt_xor` -/

private theorem opt_and_not_pair {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {w : Nat} {a b : BitVec 32} {ea eb : BVExpr w} (ha : a.toNat < s.nn)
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
    {w : Nat} {a b : BitVec 32} {ea eb : BVExpr w} (ha : a.toNat < s.nn)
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
    {w : Nat} {a b : BitVec 32} {ea eb : BVExpr w} (ha : a.toNat < s.nn)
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
  have hBox : OptBinCtx (· &&& ·) cfg s w ea0 eb0 R Q := ⟨hCfg, hInv, hQ⟩
  clear hCfg hInv hQ
  refine wp_join_state (ts := [i32, i32]) (fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ()))
    (fun p mJ => mJ = mem ∧ p.1.toNat < s.nn ∧ p.2.toNat < s.nn ∧
      ∃ ea eb : BVExpr w.toNat,
        s.ndMap.get? p.1.toNat = some (.bv w.toNat ea) ∧
        s.ndMap.get? p.2.toNat = some (.bv w.toNat eb) ∧
        ∀ env, ea.eval env &&& eb.eval env = ea0.eval env &&& eb0.eval env) ?_ ?_; rotate_left
  · intro J hJ
    exact wp_jnz_ugt_vv
      (fun _ => head_wp_jump rfl rfl <|
        hJ (b0, a0) mem ⟨rfl, hb0, ha0, eb0, ea0, hgb0, hga0, fun _ => BitVec.and_comm _ _⟩)
      (fun _ => head_wp_jump rfl rfl <|
        hJ (a0, b0) mem ⟨rfl, ha0, hb0, ea0, eb0, hga0, hgb0, fun _ => rfl⟩)
  intro _J ⟨a, b⟩ mJ ⟨rfl, ha, hb, ea, eb, hga, hgb, hcomm⟩; dsimp only at ha hb hga hgb ⊢
  clear ha0 hb0 hga0 hgb0
  refine wp_jnz_eq_vv (fun hab => ?_) (fun _ => ?_)
  · dsimp only at hab; subst hab; rw [hga] at hgb; cases hgb
    exact head_wp_ret rfl <| hBox.hQ a s mJ hBox.hInv (OutDagExt.refl s) hm fun _ =>
      ⟨ha, ea, hga, fun env => by rw [← hcomm env, rw_and_self]⟩
  refine wp_ld_st (by decide) hm <| wp_zext_v (by decide) <| wp_mul_vi <|
    wp_zext_v (by decide) <| wp_mul_vi ?_
  refine wp_join0_eq (fun _ => ?_) (fun J1 hJ1 => ?_); rotate_left
  · refine wp_jnz_ule_vi (fun _ => ?_) (fun _ => head_wp_jump rfl rfl hJ1)
    refine wp_join0 (fun mZ => mZ = mJ ∧ ∀ env, ea0.eval env &&& eb0.eval env = 0#w.toNat)
      (fun _ _ ⟨rfl, hzero⟩ => ret_const64_wp hConst hBox hm 0#64 hzero) (fun JZ hJZ => ?_)
    exact wp_not_pair_check hBox.hInv hm ha hb
      (fun hop harg => hJZ mJ ⟨rfl, fun env => by
        rw [← hcomm env]; exact opt_and_not_pair hBox.hInv ha hga hgb hop harg env⟩)
      (fun hop harg => hJZ mJ ⟨rfl, fun env => by
        rw [← hcomm env, BitVec.and_comm]
        exact opt_and_not_pair hBox.hInv hb hgb hga hop harg env⟩)
      hJ1
  refine wp_join0_eq (fun _ => ?_) (fun J2 hJ2 => ?_); rotate_left
  · exact wp_absorb_bin_check hBox.hInv hm 4#32 hb
      (fun hop harg => hBox.hQ a s mJ hBox.hInv (OutDagExt.refl s) hm fun _ =>
        ⟨ha, ea, hga, fun env => by
          rw [← hcomm env]; exact (opt_and_or_absorb hBox.hInv hb hga hgb hop harg env).symm⟩)
      hJ2
  refine wp_join0_eq (fun _ => ?_) (fun J3 hJ3 => ?_); rotate_left
  · exact wp_absorb_bin_check hBox.hInv hm 4#32 ha
      (fun hop harg => hBox.hQ b s mJ hBox.hInv (OutDagExt.refl s) hm fun _ =>
        ⟨hb, eb, hgb, fun env => by
          rw [← hcomm env, BitVec.and_comm]
          exact (opt_and_or_absorb hBox.hInv ha hgb hga hop harg env).symm⟩)
      hJ3
  refine wp_ld_st (by decide) hm <| wp_ld_st (by decide) hm ?_
  refine wp_join_state (ts := [i64, i64]) (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
    (fun p mJ4 => mJ4 = mJ ∧ ∀ env, KnownBitsSound w.toNat p.1 p.2 (ea0.eval env &&& eb0.eval env))
    ?_ ?_
  · intro _J4 ⟨k0, k1⟩ mJ4 ⟨rfl, hkb⟩
    exact emit_bin_finish_wp hRaw hFin hBox hm 3#32 .and k0 k1 (by decide) (by decide) ha hb hga
      hgb (mkBvBin_eq_some.mpr ⟨_, _, hga, hgb, rfl⟩) hcomm hkb
  intro J4 hJ4
  refine wp_jnz_ule_vi (fun hw64 => ?_)
    (fun _ => head_wp_jump rfl rfl <| hJ4 (0#64, 0#64) mJ ⟨rfl, fun _ => kb_top _ _⟩)
  have ⟨_, _, hkba⟩ := outDag_bv_info hBox.hInv ha hga
  have ⟨_, _, hkbb⟩ := outDag_bv_info hBox.hInv hb hgb
  have ⟨ha_ok0, ha_ok1⟩ := outDag_ok_bounds hBox.hInv ha
  have ⟨hb_ok0, hb_ok1⟩ := outDag_ok_bounds hBox.hInv hb
  let m := mask64 w.toNat
  let k0 := (s.ok0.getD a.toNat 0#64 ||| s.ok0.getD b.toNat 0#64) &&& m
  let k1 := (s.ok1.getD a.toNat 0#64 &&& s.ok1.getD b.toNat 0#64) &&& m
  have hkb_ab : ∀ env, KnownBitsSound w.toNat k0 k1 (ea0.eval env &&& eb0.eval env) := fun env => by
    rw [← hcomm env]; exact kb_and (hkba env) (hkbb env)
  have hk0_eq : (s.ok0[a.toNat]'ha_ok0 ||| s.ok0[b.toNat]'hb_ok0) &&& m = k0 := by
    simp only [k0, m, ok_getElem_eq_getD ha_ok0, ok_getElem_eq_getD hb_ok0]
  have hk1_eq : (s.ok1[a.toNat]'ha_ok1 &&& s.ok1[b.toNat]'hb_ok1) &&& m = k1 := by
    simp only [k1, m, ok_getElem_eq_getD ha_ok1, ok_getElem_eq_getD hb_ok1]
  refine wp_call_mask64 hMask <| wp_ld_ok0 hBox.hInv ha hm <| wp_ld_ok0 hBox.hInv hb hm <|
    wp_or_vv <| wp_and_vv <| wp_ld_ok1 hBox.hInv ha hm <| wp_ld_ok1 hBox.hInv hb hm <|
    wp_and_vv <| wp_and_vv <| wp_or_vv <| wp_and_vv <|
    wp_jnz_eq_vv (fun hfull => ?_) (fun _ => ?_)
  · rw [hk0_eq, hk1_eq] at hfull
    rw [hk1_eq]
    exact ret_const64_wp hConst hBox hm k1 (fun env => kb_is_const hw64 (hkb_ab env) hfull)
  refine wp_join0_eq (fun _ => ?_) (fun J5 hJ5 => ?_); rotate_left
  · refine wp_call_isConst hIsC hBox.hCfg hBox.hInv hm hb fun iscb hiscb =>
      wp_jnz_b (fun htb => ?_) (fun _ => head_wp_jump rfl rfl hJ5)
    have ⟨_, hfullb⟩ := hiscb htb
    refine wp_ld_ok1 hBox.hInv hb hm <| wp_and_vv <| wp_ld_ok0 hBox.hInv ha hm <|
      wp_or_vv <| wp_and_vv <| wp_jnz_eq_vv (fun habs => ?_) (fun _ => ?_)
    · have hcvb := outDag_const_val hBox.hInv hb hw64 hgb hfullb
      have habs' : (((s.ok1.getD b.toNat 0#64 &&& m) ||| s.ok0.getD a.toNat 0#64) &&& m) = m := by
        rwa [← ok_getElem_eq_getD hb_ok1, ← ok_getElem_eq_getD ha_ok0]
      exact head_wp_ret rfl <| hBox.hQ a s mJ hBox.hInv (OutDagExt.refl s) hm fun _ =>
        ⟨ha, ea, hga, fun env => by
          rw [← hcomm env, hcvb env]; exact (kb_and_absorb hw64 (hkba env) habs').symm⟩
    · refine wp_ld_bb0 hBox.hInv ha hm <|
        wp_jnz_eq_vi (fun hop => ?_) (fun _ => head_wp_jump rfl rfl hJ5)
      obtain ⟨hx_lt, hc1_lt, ex, ec1, hgx, hgc1, hand_ev, _, _, _, _⟩ :=
        outDag_inv_bin hBox.hInv ha hga (ndW_eq_of_getElem hop) (by decide) (by decide)
      refine wp_ld_bb_off 3 hBox.hInv ha (by decide) hm ?_
      generalize hc1_eq : s.outNd[5 * a.toNat + 3]'_ = c1n
      have hc1_nat : c1n.toNat = ndW s.outNd (5 * a.toNat + 3) := (ndW_eq_of_getElem hc1_eq).symm
      have hc1_lt' : c1n.toNat < s.nn := by rw [hc1_nat]; exact Nat.lt_trans hc1_lt ha
      refine wp_call_isConst hIsC hBox.hCfg hBox.hInv hm hc1_lt' fun iscc1 hiscc1 =>
        wp_jnz_b (fun htc1 => ?_) (fun _ => head_wp_jump rfl rfl hJ5)
      have ⟨_, hfullc1⟩ := hiscc1 htc1
      have hc1_ok1 := (outDag_ok_bounds hBox.hInv hc1_lt').2
      refine wp_ld_bb_off 3 hBox.hInv ha (by decide) hm ?_
      simp only [hc1_eq]
      refine wp_ld_ok1 hBox.hInv hc1_lt' hm <| wp_and_vv <| wp_and_vv ?_
      have hcvb := outDag_const_val hBox.hInv hb hw64 hgb hfullb
      have hcvc1 := outDag_const_val hBox.hInv hc1_lt' hw64 (by rwa [hc1_nat]) hfullc1
      rw [hk0_eq, hk1_eq]
      exact reassoc_bin_const_wp hRaw hConst hFin hBox hm 3#32 .and _ k0 k1
        (by decide) (by decide) ha hx_lt hgx
        (fun _ _ _ _ _ hx' hy' => mkBvBin_eq_some.mpr ⟨_, _, hx', hy', rfl⟩)
        (fun enc hevnc env => by
          dsimp only [BVExpr.eval, BVBinOp.eval]
          rw [hevnc env, ← hcomm env, hand_ev rfl env, hcvb env, hcvc1 env,
            ok_getElem_eq_getD hc1_ok1, ok_getElem_eq_getD hb_ok1, ofNat_and64 hw64,
            BitVec.and_assoc])
        hkb_ab
  refine wp_join0_eq (fun _ => ?_) (fun J6 hJ6 => ?_)
  · rw [hk0_eq, hk1_eq]; exact head_wp_jump rfl rfl <| hJ4 (k0, k1) mJ ⟨rfl, hkb_ab⟩
  refine wp_call_isConst hIsC hBox.hCfg hBox.hInv hm ha fun isca hisca =>
    wp_jnz_b (fun hta => ?_) (fun _ => head_wp_jump rfl rfl hJ6)
  have ⟨_, hfulla⟩ := hisca hta
  refine wp_ld_ok1 hBox.hInv ha hm <| wp_and_vv <| wp_ld_ok0 hBox.hInv hb hm <|
    wp_or_vv <| wp_and_vv <|
    wp_jnz_eq_vv (fun habs => ?_) (fun _ => head_wp_jump rfl rfl hJ6)
  have hcva := outDag_const_val hBox.hInv ha hw64 hga hfulla
  have habs' : (((s.ok1.getD a.toNat 0#64 &&& m) ||| s.ok0.getD b.toNat 0#64) &&& m) = m := by
    rwa [← ok_getElem_eq_getD ha_ok1, ← ok_getElem_eq_getD hb_ok0]
  exact head_wp_ret rfl <| hBox.hQ b s mJ hBox.hInv (OutDagExt.refl s) hm fun _ =>
    ⟨hb, eb, hgb, fun env => by
      rw [← hcomm env, hcva env, BitVec.and_comm]
      exact (kb_and_absorb hw64 (hkbb env) habs').symm⟩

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
  have hBox : OptBinCtx (· ||| ·) cfg s w ea0 eb0 R Q := ⟨hCfg, hInv, hQ⟩
  clear hCfg hInv hQ
  refine wp_join_state (ts := [i32, i32]) (fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ()))
    (fun p mJ => mJ = mem ∧ p.1.toNat < s.nn ∧ p.2.toNat < s.nn ∧
      ∃ ea eb : BVExpr w.toNat,
        s.ndMap.get? p.1.toNat = some (.bv w.toNat ea) ∧
        s.ndMap.get? p.2.toNat = some (.bv w.toNat eb) ∧
        ∀ env, ea.eval env ||| eb.eval env = ea0.eval env ||| eb0.eval env) ?_ ?_; rotate_left
  · intro J hJ
    exact wp_jnz_ugt_vv
      (fun _ => head_wp_jump rfl rfl <|
        hJ (b0, a0) mem ⟨rfl, hb0, ha0, eb0, ea0, hgb0, hga0, fun _ => BitVec.or_comm _ _⟩)
      (fun _ => head_wp_jump rfl rfl <|
        hJ (a0, b0) mem ⟨rfl, ha0, hb0, ea0, eb0, hga0, hgb0, fun _ => rfl⟩)
  intro _J ⟨a, b⟩ mJ ⟨rfl, ha, hb, ea, eb, hga, hgb, hcomm⟩; dsimp only at ha hb hga hgb ⊢
  clear ha0 hb0 hga0 hgb0
  refine wp_jnz_eq_vv (fun hab => ?_) (fun _ => ?_)
  · dsimp only at hab; subst hab; rw [hga] at hgb; cases hgb
    exact head_wp_ret rfl <| hBox.hQ a s mJ hBox.hInv (OutDagExt.refl s) hm fun _ =>
      ⟨ha, ea, hga, fun env => by rw [← hcomm env, rw_or_self]⟩
  refine wp_ld_st (by decide) hm <| wp_zext_v (by decide) <| wp_mul_vi <|
    wp_zext_v (by decide) <| wp_mul_vi ?_
  refine wp_join0_eq (fun _ => ?_) (fun J1 hJ1 => ?_); rotate_left
  · refine wp_jnz_ule_vi (fun hw64 => ?_) (fun _ => head_wp_jump rfl rfl hJ1)
    refine wp_join0
      (fun mZ => mZ = mJ ∧ ∀ env, ea0.eval env ||| eb0.eval env = BitVec.allOnes w.toNat)
      (fun _ _ ⟨rfl, hall⟩ => wp_call_mask64 hMask <|
        ret_const64_wp hConst hBox hm (mask64 w.toNat) fun env => by
          rw [hall env, ofNat_mask64_eq_allOnes hw64])
      (fun JZ hJZ => ?_)
    exact wp_not_pair_check hBox.hInv hm ha hb
      (fun hop harg => hJZ mJ ⟨rfl, fun env => by
        rw [← hcomm env]; exact opt_or_not_pair hBox.hInv ha hga hgb hop harg env⟩)
      (fun hop harg => hJZ mJ ⟨rfl, fun env => by
        rw [← hcomm env, BitVec.or_comm]
        exact opt_or_not_pair hBox.hInv hb hgb hga hop harg env⟩)
      hJ1
  refine wp_join0_eq (fun _ => ?_) (fun J2 hJ2 => ?_); rotate_left
  · exact wp_absorb_bin_check hBox.hInv hm 3#32 hb
      (fun hop harg => hBox.hQ a s mJ hBox.hInv (OutDagExt.refl s) hm fun _ =>
        ⟨ha, ea, hga, fun env => by
          rw [← hcomm env]; exact (opt_or_and_absorb hBox.hInv hb hga hgb hop harg env).symm⟩)
      hJ2
  refine wp_join0_eq (fun _ => ?_) (fun J3 hJ3 => ?_); rotate_left
  · exact wp_absorb_bin_check hBox.hInv hm 3#32 ha
      (fun hop harg => hBox.hQ b s mJ hBox.hInv (OutDagExt.refl s) hm fun _ =>
        ⟨hb, eb, hgb, fun env => by
          rw [← hcomm env, BitVec.or_comm]
          exact (opt_or_and_absorb hBox.hInv ha hgb hga hop harg env).symm⟩)
      hJ3
  refine wp_ld_st (by decide) hm <| wp_ld_st (by decide) hm ?_
  refine wp_join_state (ts := [i64, i64]) (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
    (fun p mJ4 => mJ4 = mJ ∧ ∀ env, KnownBitsSound w.toNat p.1 p.2 (ea0.eval env ||| eb0.eval env))
    ?_ ?_
  · intro _J4 ⟨k0, k1⟩ mJ4 ⟨rfl, hkb⟩
    exact emit_bin_finish_wp hRaw hFin hBox hm 4#32 .or k0 k1 (by decide) (by decide) ha hb hga
      hgb (mkBvBin_eq_some.mpr ⟨_, _, hga, hgb, rfl⟩) hcomm hkb
  intro J4 hJ4
  refine wp_jnz_ule_vi (fun hw64 => ?_)
    (fun _ => head_wp_jump rfl rfl <| hJ4 (0#64, 0#64) mJ ⟨rfl, fun _ => kb_top _ _⟩)
  have ⟨_, _, hkba⟩ := outDag_bv_info hBox.hInv ha hga
  have ⟨_, _, hkbb⟩ := outDag_bv_info hBox.hInv hb hgb
  have ⟨ha_ok0, ha_ok1⟩ := outDag_ok_bounds hBox.hInv ha
  have ⟨hb_ok0, hb_ok1⟩ := outDag_ok_bounds hBox.hInv hb
  let m := mask64 w.toNat
  let k0 := (s.ok0.getD a.toNat 0#64 &&& s.ok0.getD b.toNat 0#64) &&& m
  let k1 := (s.ok1.getD a.toNat 0#64 ||| s.ok1.getD b.toNat 0#64) &&& m
  have hkb_ab : ∀ env, KnownBitsSound w.toNat k0 k1 (ea0.eval env ||| eb0.eval env) := fun env => by
    rw [← hcomm env]; exact kb_or (hkba env) (hkbb env)
  have hk0_eq : (s.ok0[a.toNat]'ha_ok0 &&& s.ok0[b.toNat]'hb_ok0) &&& m = k0 := by
    simp only [k0, m, ok_getElem_eq_getD ha_ok0, ok_getElem_eq_getD hb_ok0]
  have hk1_eq : (s.ok1[a.toNat]'ha_ok1 ||| s.ok1[b.toNat]'hb_ok1) &&& m = k1 := by
    simp only [k1, m, ok_getElem_eq_getD ha_ok1, ok_getElem_eq_getD hb_ok1]
  refine wp_call_mask64 hMask <| wp_ld_ok0 hBox.hInv ha hm <| wp_ld_ok0 hBox.hInv hb hm <|
    wp_and_vv <| wp_and_vv <| wp_ld_ok1 hBox.hInv ha hm <| wp_ld_ok1 hBox.hInv hb hm <|
    wp_or_vv <| wp_and_vv <| wp_or_vv <| wp_and_vv <|
    wp_jnz_eq_vv (fun hfull => ?_) (fun _ => ?_)
  · rw [hk0_eq, hk1_eq] at hfull
    rw [hk1_eq]
    exact ret_const64_wp hConst hBox hm k1 (fun env => kb_is_const hw64 (hkb_ab env) hfull)
  refine wp_join0_eq (fun _ => ?_) (fun J5 hJ5 => ?_); rotate_left
  · refine wp_call_isConst hIsC hBox.hCfg hBox.hInv hm hb fun iscb hiscb =>
      wp_jnz_b (fun htb => ?_) (fun _ => head_wp_jump rfl rfl hJ5)
    have ⟨_, hfullb⟩ := hiscb htb
    refine wp_ld_ok1 hBox.hInv hb hm <| wp_and_vv <| wp_ld_ok1 hBox.hInv ha hm <|
      wp_not_v <| wp_and_vv <| wp_and_vv <| wp_jnz_eq_vi (fun habs => ?_) (fun _ => ?_)
    · have hcvb := outDag_const_val hBox.hInv hb hw64 hgb hfullb
      have habs' : (((s.ok1.getD b.toNat 0#64 &&& m) &&& ~~~(s.ok1.getD a.toNat 0#64)) &&& m) =
          0#64 := by rwa [← ok_getElem_eq_getD hb_ok1, ← ok_getElem_eq_getD ha_ok1]
      exact head_wp_ret rfl <| hBox.hQ a s mJ hBox.hInv (OutDagExt.refl s) hm fun _ =>
        ⟨ha, ea, hga, fun env => by
          rw [← hcomm env, hcvb env]; exact (kb_or_absorb hw64 (hkba env) habs').symm⟩
    · refine wp_ld_bb0 hBox.hInv ha hm <|
        wp_jnz_eq_vi (fun hop => ?_) (fun _ => head_wp_jump rfl rfl hJ5)
      obtain ⟨hx_lt, hc1_lt, ex, ec1, hgx, hgc1, _, hor_ev, _, _, _⟩ :=
        outDag_inv_bin hBox.hInv ha hga (ndW_eq_of_getElem hop) (by decide) (by decide)
      refine wp_ld_bb_off 3 hBox.hInv ha (by decide) hm ?_
      generalize hc1_eq : s.outNd[5 * a.toNat + 3]'_ = c1n
      have hc1_nat : c1n.toNat = ndW s.outNd (5 * a.toNat + 3) := (ndW_eq_of_getElem hc1_eq).symm
      have hc1_lt' : c1n.toNat < s.nn := by rw [hc1_nat]; exact Nat.lt_trans hc1_lt ha
      refine wp_call_isConst hIsC hBox.hCfg hBox.hInv hm hc1_lt' fun iscc1 hiscc1 =>
        wp_jnz_b (fun htc1 => ?_) (fun _ => head_wp_jump rfl rfl hJ5)
      have ⟨_, hfullc1⟩ := hiscc1 htc1
      have hc1_ok1 := (outDag_ok_bounds hBox.hInv hc1_lt').2
      refine wp_ld_bb_off 3 hBox.hInv ha (by decide) hm ?_
      simp only [hc1_eq]
      refine wp_ld_ok1 hBox.hInv hc1_lt' hm <| wp_and_vv <| wp_or_vv ?_
      have hcvb := outDag_const_val hBox.hInv hb hw64 hgb hfullb
      have hcvc1 := outDag_const_val hBox.hInv hc1_lt' hw64 (by rwa [hc1_nat]) hfullc1
      rw [hk0_eq, hk1_eq]
      exact reassoc_bin_const_wp hRaw hConst hFin hBox hm 4#32 .or _ k0 k1
        (by decide) (by decide) ha hx_lt hgx
        (fun _ _ _ _ _ hx' hy' => mkBvBin_eq_some.mpr ⟨_, _, hx', hy', rfl⟩)
        (fun enc hevnc env => by
          dsimp only [BVExpr.eval, BVBinOp.eval]
          rw [hevnc env, ← hcomm env, hor_ev rfl env, hcvb env, hcvc1 env,
            ok_getElem_eq_getD hc1_ok1, ok_getElem_eq_getD hb_ok1, ofNat_or64 hw64,
            BitVec.or_assoc])
        hkb_ab
  refine wp_join0_eq (fun _ => ?_) (fun J6 hJ6 => ?_)
  · rw [hk0_eq, hk1_eq]; exact head_wp_jump rfl rfl <| hJ4 (k0, k1) mJ ⟨rfl, hkb_ab⟩
  refine wp_call_isConst hIsC hBox.hCfg hBox.hInv hm ha fun isca hisca =>
    wp_jnz_b (fun hta => ?_) (fun _ => head_wp_jump rfl rfl hJ6)
  have ⟨_, hfulla⟩ := hisca hta
  refine wp_ld_ok1 hBox.hInv ha hm <| wp_and_vv <| wp_ld_ok1 hBox.hInv hb hm <|
    wp_not_v <| wp_and_vv <| wp_and_vv <|
    wp_jnz_eq_vi (fun habs => ?_) (fun _ => head_wp_jump rfl rfl hJ6)
  have hcva := outDag_const_val hBox.hInv ha hw64 hga hfulla
  have habs' : (((s.ok1.getD a.toNat 0#64 &&& m) &&& ~~~(s.ok1.getD b.toNat 0#64)) &&& m) =
      0#64 := by rwa [← ok_getElem_eq_getD ha_ok1, ← ok_getElem_eq_getD hb_ok1]
  exact head_wp_ret rfl <| hBox.hQ b s mJ hBox.hInv (OutDagExt.refl s) hm fun _ =>
    ⟨hb, eb, hgb, fun env => by
      rw [← hcomm env, hcva env, BitVec.or_comm]
      exact (kb_or_absorb hw64 (hkbb env) habs').symm⟩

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
  have hBox : OptBinCtx (· ^^^ ·) cfg s w ea0 eb0 R Q := ⟨hCfg, hInv, hQ⟩
  clear hCfg hInv hQ
  refine wp_join_state (ts := [i32, i32]) (fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ()))
    (fun p mJ => mJ = mem ∧ p.1.toNat < s.nn ∧ p.2.toNat < s.nn ∧
      ∃ ea eb : BVExpr w.toNat,
        s.ndMap.get? p.1.toNat = some (.bv w.toNat ea) ∧
        s.ndMap.get? p.2.toNat = some (.bv w.toNat eb) ∧
        ∀ env, ea.eval env ^^^ eb.eval env = ea0.eval env ^^^ eb0.eval env) ?_ ?_; rotate_left
  · intro J hJ
    exact wp_jnz_ugt_vv
      (fun _ => head_wp_jump rfl rfl <|
        hJ (b0, a0) mem ⟨rfl, hb0, ha0, eb0, ea0, hgb0, hga0, fun _ => BitVec.xor_comm _ _⟩)
      (fun _ => head_wp_jump rfl rfl <|
        hJ (a0, b0) mem ⟨rfl, ha0, hb0, ea0, eb0, hga0, hgb0, fun _ => rfl⟩)
  intro _J ⟨a, b⟩ mJ ⟨rfl, ha, hb, ea, eb, hga, hgb, hcomm⟩; dsimp only at ha hb hga hgb ⊢
  clear ha0 hb0 hga0 hgb0
  refine wp_join0_eq (fun _ => ?_) (fun J0 hJ0 => ?_); rotate_left
  · refine wp_jnz_ule_vi (fun _ => wp_jnz_eq_vv (fun hab => ?_)
        (fun _ => head_wp_jump rfl rfl hJ0))
      (fun _ => head_wp_jump rfl rfl hJ0)
    dsimp only at hab; subst hab; rw [hga] at hgb; cases hgb
    exact ret_const64_wp hConst hBox hm 0#64 fun env => by rw [← hcomm env, rw_xor_self]; rfl
  refine wp_ld_st (by decide) hm <| wp_zext_v (by decide) <| wp_mul_vi <|
    wp_zext_v (by decide) <| wp_mul_vi ?_
  refine wp_join0_eq (fun _ => ?_) (fun J1 hJ1 => ?_); rotate_left
  · refine wp_jnz_ule_vi (fun hw64 => ?_) (fun _ => head_wp_jump rfl rfl hJ1)
    refine wp_join0
      (fun mZ => mZ = mJ ∧ ∀ env, ea0.eval env ^^^ eb0.eval env = BitVec.allOnes w.toNat)
      (fun _ _ ⟨rfl, hall⟩ => wp_call_mask64 hMask <|
        ret_const64_wp hConst hBox hm (mask64 w.toNat) fun env => by
          rw [hall env, ofNat_mask64_eq_allOnes hw64])
      (fun JZ hJZ => ?_)
    exact wp_not_pair_check hBox.hInv hm ha hb
      (fun hop harg => hJZ mJ ⟨rfl, fun env => by
        rw [← hcomm env]; exact opt_xor_not_pair hBox.hInv ha hga hgb hop harg env⟩)
      (fun hop harg => hJZ mJ ⟨rfl, fun env => by
        rw [← hcomm env, BitVec.xor_comm]
        exact opt_xor_not_pair hBox.hInv hb hgb hga hop harg env⟩)
      hJ1
  refine wp_join0_eq (fun _ => ?_) (fun J2 hJ2 => ?_); rotate_left
  · exact wp_xor_cancel_check hBox hm ha hga hgb hcomm hJ2
  refine wp_join0_eq (fun _ => ?_) (fun J3 hJ3 => ?_); rotate_left
  · exact wp_xor_cancel_check hBox hm hb hgb hga
      (fun env => by rw [BitVec.xor_comm, hcomm env]) hJ3
  refine wp_ld_st (by decide) hm <| wp_ld_st (by decide) hm ?_
  refine wp_join_state (ts := [i64, i64]) (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
    (fun p mJ4 => mJ4 = mJ ∧
      ∀ env, KnownBitsSound w.toNat p.1 p.2 (ea0.eval env ^^^ eb0.eval env)) ?_ ?_
  · intro _J4 ⟨k0, k1⟩ mJ4 ⟨rfl, hkb⟩
    exact emit_bin_finish_wp hRaw hFin hBox hm 5#32 .xor k0 k1 (by decide) (by decide) ha hb hga
      hgb (mkBvBin_eq_some.mpr ⟨_, _, hga, hgb, rfl⟩) hcomm hkb
  intro J4 hJ4
  refine wp_jnz_ule_vi (fun hw64 => ?_)
    (fun _ => head_wp_jump rfl rfl <| hJ4 (0#64, 0#64) mJ ⟨rfl, fun _ => kb_top _ _⟩)
  have ⟨_, _, hkba⟩ := outDag_bv_info hBox.hInv ha hga
  have ⟨_, _, hkbb⟩ := outDag_bv_info hBox.hInv hb hgb
  have ⟨ha_ok0, ha_ok1⟩ := outDag_ok_bounds hBox.hInv ha
  have ⟨hb_ok0, hb_ok1⟩ := outDag_ok_bounds hBox.hInv hb
  let m := mask64 w.toNat
  let k0 := ((s.ok0.getD a.toNat 0#64 &&& s.ok0.getD b.toNat 0#64) |||
    (s.ok1.getD a.toNat 0#64 &&& s.ok1.getD b.toNat 0#64)) &&& m
  let k1 := ((s.ok0.getD a.toNat 0#64 &&& s.ok1.getD b.toNat 0#64) |||
    (s.ok1.getD a.toNat 0#64 &&& s.ok0.getD b.toNat 0#64)) &&& m
  have hkb_ab : ∀ env, KnownBitsSound w.toNat k0 k1 (ea0.eval env ^^^ eb0.eval env) := fun env => by
    rw [← hcomm env]; exact kb_xor (hkba env) (hkbb env)
  have hk0_eq : ((s.ok0[a.toNat]'ha_ok0 &&& s.ok0[b.toNat]'hb_ok0) |||
      (s.ok1[a.toNat]'ha_ok1 &&& s.ok1[b.toNat]'hb_ok1)) &&& m = k0 := by
    simp only [k0, m, ok_getElem_eq_getD ha_ok0, ok_getElem_eq_getD hb_ok0,
      ok_getElem_eq_getD ha_ok1, ok_getElem_eq_getD hb_ok1]
  have hk1_eq : ((s.ok0[a.toNat]'ha_ok0 &&& s.ok1[b.toNat]'hb_ok1) |||
      (s.ok1[a.toNat]'ha_ok1 &&& s.ok0[b.toNat]'hb_ok0)) &&& m = k1 := by
    simp only [k1, m, ok_getElem_eq_getD ha_ok0, ok_getElem_eq_getD hb_ok0,
      ok_getElem_eq_getD ha_ok1, ok_getElem_eq_getD hb_ok1]
  refine wp_call_mask64 hMask <|
    wp_ld_ok0 hBox.hInv ha hm <| wp_ld_ok0 hBox.hInv hb hm <| wp_and_vv <|
    wp_ld_ok1 hBox.hInv ha hm <| wp_ld_ok1 hBox.hInv hb hm <| wp_and_vv <| wp_or_vv <| wp_and_vv <|
    wp_ld_ok0 hBox.hInv ha hm <| wp_ld_ok1 hBox.hInv hb hm <| wp_and_vv <|
    wp_ld_ok1 hBox.hInv ha hm <| wp_ld_ok0 hBox.hInv hb hm <| wp_and_vv <| wp_or_vv <| wp_and_vv <|
    wp_or_vv <| wp_and_vv <| wp_jnz_eq_vv (fun hfull => ?_) (fun _ => ?_)
  · rw [hk0_eq, hk1_eq] at hfull
    rw [hk1_eq]
    exact ret_const64_wp hConst hBox hm k1 (fun env => kb_is_const hw64 (hkb_ab env) hfull)
  refine wp_join0_eq (fun _ => ?_) (fun J5 hJ5 => ?_); rotate_left
  · refine wp_call_isConst hIsC hBox.hCfg hBox.hInv hm hb fun iscb hiscb =>
      wp_jnz_b (fun htb => ?_) (fun _ => head_wp_jump rfl rfl hJ5)
    have ⟨_, hfullb⟩ := hiscb htb
    have hcvb := outDag_const_val hBox.hInv hb hw64 hgb hfullb
    refine wp_ld_ok1 hBox.hInv hb hm <| wp_and_vv <|
      wp_jnz_eq_vi (fun hz => ?_) (fun _ => wp_jnz_eq_vv (fun hall => ?_)
        (fun _ => head_wp_jump rfl rfl hJ5))
    · have hz' : (s.ok1.getD b.toNat 0#64 &&& m) = 0#64 := by rwa [← ok_getElem_eq_getD hb_ok1]
      exact head_wp_ret rfl <| hBox.hQ a s mJ hBox.hInv (OutDagExt.refl s) hm fun _ =>
        ⟨ha, ea, hga, fun env => by
          rw [← hcomm env, hcvb env, hz']
          change ea.eval env = ea.eval env ^^^ 0#w.toNat; rw [rw_xor_zero]⟩
    · have hall' : (s.ok1.getD b.toNat 0#64 &&& m) = m := by rwa [← ok_getElem_eq_getD hb_ok1]
      exact ret_opt_not_wp hNot hBox hm ha hga fun env => by
        rw [← hcomm env, hcvb env, hall', ofNat_mask64_eq_allOnes hw64, rw_xor_allOnes]
  refine wp_join0_eq (fun _ => ?_) (fun J6 hJ6 => ?_)
  · rw [hk0_eq, hk1_eq]; exact head_wp_jump rfl rfl <| hJ4 (k0, k1) mJ ⟨rfl, hkb_ab⟩
  refine wp_call_isConst hIsC hBox.hCfg hBox.hInv hm ha fun isca hisca =>
    wp_jnz_b (fun hta => ?_) (fun _ => head_wp_jump rfl rfl hJ6)
  have ⟨_, hfulla⟩ := hisca hta
  have hcva := outDag_const_val hBox.hInv ha hw64 hga hfulla
  refine wp_ld_ok1 hBox.hInv ha hm <| wp_and_vv <|
    wp_jnz_eq_vi (fun hz => ?_) (fun _ => wp_jnz_eq_vv (fun hall => ?_)
      (fun _ => head_wp_jump rfl rfl hJ6))
  · have hz' : (s.ok1.getD a.toNat 0#64 &&& m) = 0#64 := by rwa [← ok_getElem_eq_getD ha_ok1]
    exact head_wp_ret rfl <| hBox.hQ b s mJ hBox.hInv (OutDagExt.refl s) hm fun _ =>
      ⟨hb, eb, hgb, fun env => by
        rw [← hcomm env, hcva env, hz']
        change eb.eval env = 0#w.toNat ^^^ eb.eval env; rw [BitVec.zero_xor]⟩
  · have hall' : (s.ok1.getD a.toNat 0#64 &&& m) = m := by rwa [← ok_getElem_eq_getD ha_ok1]
    exact ret_opt_not_wp hNot hBox hm hb hgb fun env => by
      rw [← hcomm env, hcva env, hall', ofNat_mask64_eq_allOnes hw64,
        BitVec.xor_comm, rw_xor_allOnes]

end LeanQbe.T.Examples.Bitblast.Rewrite
