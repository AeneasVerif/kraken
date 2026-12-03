/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.SubstHelpers
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof of `kissat_sweep_substitute_literal`
(`Proofs.Sweep.kissat_sweep_substitute_literal`)

Proves `kissat_sweep_substitute_literal_wp` against `sweepElsLitSpec` (`21`-array `ArrSet`
footprint, direct carving of only `[.watch_vec, .watch_stk]`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. Direct-Array Carving (`watch_vec`, `watch_stk`) & Local Helpers -/

private def elsLitDirect : List ArrayFieldTag := [.watch_vec, .watch_stk]

private def elsLitRest : List ArrayFieldTag := sweepElsArArrs.filter (· ∉ elsLitDirect)

private theorem elsLitDirect_sub : elsLitDirect ⊆ sweepElsArArrs := by decide

private theorem elsLitDirect_nodup : elsLitDirect.Nodup := by decide

private theorem elsLit_sep_unpack {P0 P1 P2 PR R : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ (P1 ⋆ (P2 ⋆ PR)) ⋆ R) m ↔ (P0 ⋆ P1 ⋆ P2 ⋆ PR ⋆ R) m := by
  have heq : (P0 ⋆ (P1 ⋆ (P2 ⋆ PR)) ⋆ R) = (P0 ⋆ P1 ⋆ P2 ⋆ PR ⋆ R) := by ac_rfl
  rw [heq]

private theorem elsLit_unpack_mem {hp : BitVec 64} {h0 h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h0.CfgEq h)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h0.watch_vec vs.watch_vec ⋆
      array (t := i32) h0.watch_stk vs.watch_stk ⋆ ArrSet h0 elsLitRest vs ⋆ R) m := by
  have hcarve := ArrSet.carve (h := h) (as := sweepElsArArrs) (vs := vs) elsLitDirect
    elsLitDirect_sub sweepElsArArrs_nodup elsLitDirect_nodup
  rw [show sweepElsArArrs.filter (· ∉ elsLitDirect) = elsLitRest from rfl] at hcarve
  simp only [elsLitDirect, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hcarve
  rw [hcarve] at hm
  have hm' := elsLit_sep_unpack.mp hm
  have h1 : h.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hcfg
  have h2 : h.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hcfg
  have hr : ArrSet h elsLitRest vs = ArrSet h0 elsLitRest vs := ArrSet.congr_hdr hcfg.symm
  rwa [h1, h2, hr] at hm'

private theorem elsLit_pack_mem {hp : BitVec 64} {h0 h : FullHdr} {vs vsR : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h0.CfgEq h)
    (hrest : ∀ a ∈ elsLitRest, vs a = vsR a)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h0.watch_vec vs.watch_vec ⋆
      array (t := i32) h0.watch_stk vs.watch_stk ⋆ ArrSet h0 elsLitRest vsR ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m := by
  have hcarve := ArrSet.carve (h := h) (as := sweepElsArArrs) (vs := vs) elsLitDirect
    elsLitDirect_sub sweepElsArArrs_nodup elsLitDirect_nodup
  rw [show sweepElsArArrs.filter (· ∉ elsLitDirect) = elsLitRest from rfl] at hcarve
  simp only [elsLitDirect, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hcarve
  rw [hcarve]
  have h1 : h.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hcfg
  have h2 : h.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hcfg
  have hr : ArrSet h elsLitRest vs = ArrSet h0 elsLitRest vsR := by
    rw [ArrSet.congr_hdr hcfg.symm]; exact ArrSet.congr_vals hrest
  rw [h1, h2, hr]
  exact elsLit_sep_unpack.mpr hm

private theorem elsLit_ret {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]}
    {ok : Bool} (st : ElsState sweepElsArArrs F0 F_cur h0 vs0 h vs)
    (hfail : ok = false → F0.Unsat ∧ h.inconsistent ≠ 0#64)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SweepDenseFrame h0 h' → h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel →
      SweepHdrBounds h' → SweepDenseInvW F0 F_cur h' vs' → ArrLensOk h' sweepElsArArrs vs' →
      (∀ a : ArrayFieldTag, a ∉ sweepElsArArrs → vs' a = vs0 a) →
      arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
      CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs' ⋆ R) m' → Q (ok, ()) m') :
    Q (ok, ()) m :=
  hQ ok h vs m st.frame st.cur_vars st.fuel st.bounds st.inv st.lens st.unowned st.refs st.repr
    hfail hm

private theorem elsLit_denseWatches {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} (st : ElsState sweepElsArArrs F0 F_cur h0 vs0 h vs) :
    DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
  have hmw := st.inv.witness.watches
  have hdm : h.dense_mode ≠ 0#64 := st.inv.dense_nz
  simp only [ModeWatchesInv, hdm, ↓reduceIte] at hmw
  exact hmw

private theorem elsLit_watchOff_eq {wvec : List (BitVec 32)} {l : Nat}
    (hbd : 2 * l < wvec.length) :
    watchOff wvec l = (wvec[2 * l]'hbd).toNat := by
  unfold watchOff; rw [List.getElem?_eq_getElem hbd, Option.getD_some]

private theorem elsLit_watchSize_eq {wvec : List (BitVec 32)} {l : Nat}
    (hbd : 2 * l + 1 < wvec.length) :
    watchSize wvec l = (wvec[2 * l + 1]'hbd).toNat := by
  unfold watchSize; rw [List.getElem?_eq_getElem hbd, Option.getD_some]

private theorem elsLit_bv64_shl1 {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    ((x.setWidth 64) <<< 1#64).toNat = 2 * x.toNat := by
  have h : 2 * (x.setWidth 64).toNat < 2 ^ 64 := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]; omega
  have h1 := bv64_shl1_bv_toNat h
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)] at h1
  exact h1

private theorem elsLit_setWidth32_eq {x : BitVec 64} :
    BitVec.setWidth 32 x = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem elsLit_compact_step_bin {F_cur : List (List Nat)} {cv al ooff oq op oend ot : Nat}
    {ar wstk : List (BitVec 32)} {ow : BitVec 32}
    (hbd : ooff ≤ oq ∧ oq ≤ op ∧ op < oend ∧ oend ≤ wstk.length)
    (hpre : DenseWatchSliceOk F_cur cv al ar wstk ot ooff (oq - ooff))
    (htail : DenseWatchSliceOk F_cur cv al ar wstk ot op (oend - op))
    (how_eq : wstk[op]? = some ow) (hbin : (ow &&& 0x80000000#32) ≠ 0#32) :
    let wstk' := wstk.set oq ow
    DenseWatchSliceOk F_cur cv al ar wstk' ot ooff (oq + 1 - ooff) ∧
    DenseWatchSliceOk F_cur cv al ar wstk' ot (op + 1) (oend - (op + 1)) := by
  intro wstk'
  obtain ⟨_, hlt, hent, hrest⟩ := denseSlice_step_bin htail (by omega) how_eq hbin
  have hne : ow ≠ 0xFFFFFFFF#32 := by
    have hns := denseWatchSliceOk_ne_sentinel htail 0 (by omega)
    simpa [how_eq] using hns
  constructor
  · have hsub : oq + 1 - ooff = (oq - ooff) + 1 := by omega
    rw [hsub]
    refine denseWatchSliceOk_append_bin (fun k hk => ?_) hpre ?_ hbin hne hlt hent
    · dsimp only [wstk']; rw [List.getElem?_set_ne (by omega)]
    · dsimp only [wstk']
      have hidx : ooff + (oq - ooff) = oq := by omega
      rw [hidx, List.getElem?_set_self (by omega)]
  · refine denseWatchSliceOk_relocate (wstk := wstk) (p := op + 1) (fun k hk => ?_) ?_
    · dsimp only [wstk']; rw [List.getElem?_set_ne (by omega)]
    · have : oend - (op + 1) = oend - op - 1 := by omega
      rw [this]; exact hrest

private theorem elsLit_compact_step_occ {F_cur : List (List Nat)} {cv al ooff oq op oend ot : Nat}
    {ar wstk : List (BitVec 32)} {ow cref : BitVec 32}
    (hbd : ooff ≤ oq ∧ oq ≤ op ∧ op + 1 < oend ∧ oend ≤ wstk.length)
    (hpre : DenseWatchSliceOk F_cur cv al ar wstk ot ooff (oq - ooff))
    (htail : DenseWatchSliceOk F_cur cv al ar wstk ot op (oend - op))
    (how_eq : wstk[op]? = some ow) (hcr_eq : wstk[op + 1]? = some cref)
    (hocc : (ow &&& 0x80000000#32) = 0#32) :
    let wstk' := (wstk.set oq ow).set (oq + 1) cref
    DenseWatchSliceOk F_cur cv al ar wstk' ot ooff (oq + 2 - ooff) ∧
    DenseWatchSliceOk F_cur cv al ar wstk' ot (op + 2) (oend - (op + 2)) := by
  intro wstk'
  obtain ⟨cr0, _, hcr0, hsz3, hcr_lt, href, hrest⟩ :=
    denseSlice_step_occ htail (by omega) how_eq hocc
  rw [hcr_eq] at hcr0; cases hcr0
  constructor
  · have hsub : oq + 2 - ooff = (oq - ooff) + 2 := by omega
    rw [hsub]
    refine denseWatchSliceOk_append_occ (fun k hk => ?_) hpre ?_ ?_ hocc hsz3 hcr_lt href
    · dsimp only [wstk']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    · dsimp only [wstk']
      have hidx : ooff + (oq - ooff) = oq := by omega
      rw [hidx, List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
    · dsimp only [wstk']
      have hidx : ooff + (oq - ooff) + 1 = oq + 1 := by omega
      rw [hidx, List.getElem?_set_self (by rw [List.length_set]; omega)]
  · refine denseWatchSliceOk_relocate (wstk := wstk) (p := op + 2) (fun k hk => ?_) ?_
    · dsimp only [wstk']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    · have : oend - (op + 2) = oend - op - 2 := by omega
      rw [this]; exact hrest

/-! ## 2. Extracted Compaction Sub-Proof (`if (osz > 0ULL) { ... }`) -/

private abbrev ltA64 (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.add i64) (a, b, ())) k
private abbrev ltS64 (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.sub i64) (a, b, ())) k
private abbrev ltM64 (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.mul i64) (a, b, ())) k
private abbrev ltShl64 (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.shl i64) (a, b, ())) k
private abbrev ltZ32 (a : Arg Val i32) (k : Tup Val [i64] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.zext 32 64) (a, ())) k
private abbrev ltSx (a : Arg Val i32) (k : Tup Val [i64] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.sext 32 64) (a, ())) k
private abbrev ltTr (a : Arg Val i64) (k : Tup Val [i32] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.trunc 64 32) (a, ())) k
private abbrev ltN32 (a b : Arg Val i32) (k : Tup Val [i32] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.and i32) (a, b, ())) k
private abbrev ltC32 (op : CmpOp) (a b : Arg Val i32)
    (k : Tup Val [.bool] → Expr Val Cont [.bool]) :=
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp op i32 .bool (by decide), args := (a, b, ()) } k
private abbrev ltC64 (op : CmpOp) (a b : Arg Val i64)
    (k : Tup Val [.bool] → Expr Val Cont [.bool]) :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp op i64 .bool (by decide), args := (a, b, ()) } k

private abbrev elsLitCompactAst (hp wvecPtr wstkPtr ooff64 oend64 : BitVec 64)
    (l ot : BitVec 32) (cont : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i64, i64, .bool]]) (fun Js => Blocks.cons (fun p =>
    ltC64 .ult (Arg.var p.1) (Arg.var oend64) fun p1 =>
    Expr.jnz (Arg.var p1.1)
      (ltM64 (Arg.var p.1) (Arg.imm 4) fun p2 =>
      ltA64 (Arg.var wstkPtr) (Arg.var p2.1) fun p3 =>
      Expr.load i32 (Arg.var p3.1) fun ld =>
      ltA64 (Arg.var p.1) (Arg.imm 1) fun p4 =>
      Expr.group (sig := [[i64, i64, .bool]]) (fun _ => Blocks.cons (fun p =>
        Expr.jump Js.1 (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, ())) Blocks.nil) fun Js =>
      ltN32 (Arg.var ld) (Arg.imm 2147483648) fun p5 =>
      ltC32 .ne (Arg.var p5.1) (Arg.imm 0) fun p6 =>
      Expr.jnz (Arg.var p6.1)
        (Expr.group (sig := [[i64, .bool]]) (fun _ => Blocks.cons (fun p =>
          Expr.jump Js.1 (Arg.var p4.1, Arg.var p.1, Arg.var p.2.1, ())) Blocks.nil) fun Js =>
        Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
          ltM64 (Arg.var p.2.1) (Arg.imm 4) fun p8 =>
          ltA64 (Arg.var wstkPtr) (Arg.var p8.1) fun p9 =>
          Expr.store (t := i32) (Arg.var ld) (Arg.var p9.1)
            (ltA64 (Arg.var p.2.1) (Arg.imm 1) fun p10 =>
            Expr.jump Js.1 (Arg.var p10.1, Arg.var p.2.2.1, ()))) Blocks.nil) fun Js1 =>
        Expr.jnz (Arg.var p.2.2.1) (Expr.jump Js1.1 ())
          (ltN32 (Arg.var ld) (Arg.imm 2147483647) fun p7 =>
          ltC32 .eq (Arg.var p7.1) (Arg.var l) fun p8 =>
          Expr.jnz (Arg.var p8.1)
            (Expr.jump Js.1 (Arg.var p.2.1, Arg.imm true, ())) (Expr.jump Js1.1 ())))
        (Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun p7 =>
          Expr.jump Js.1 (Arg.var p7.1, Arg.var p7.2.1, Arg.var p.2.2.1, ())) Blocks.nil) fun Js =>
        ltC64 .ult (Arg.var p4.1) (Arg.var oend64) fun p7 =>
        Expr.jnz (Arg.var p7.1)
          (ltM64 (Arg.var p.2.1) (Arg.imm 4) fun p8 =>
          ltA64 (Arg.var wstkPtr) (Arg.var p8.1) fun p9 =>
          Expr.store (t := i32) (Arg.var ld) (Arg.var p9.1)
            (ltA64 (Arg.var p.2.1) (Arg.imm 1) fun p10 =>
            ltM64 (Arg.var p10.1) (Arg.imm 4) fun p11 =>
            ltA64 (Arg.var wstkPtr) (Arg.var p11.1) fun p12 =>
            ltM64 (Arg.var p4.1) (Arg.imm 4) fun p13 =>
            ltA64 (Arg.var wstkPtr) (Arg.var p13.1) fun p14 =>
            Expr.load i32 (Arg.var p14.1) fun ld =>
            Expr.store (t := i32) (Arg.var ld) (Arg.var p12.1)
              (ltA64 (Arg.var p.2.1) (Arg.imm 2) fun p =>
              ltA64 (Arg.var p4.1) (Arg.imm 1) fun p15 =>
              Expr.jump Js.1 (Arg.var p15.1, Arg.var p.1, ()))))
          (Expr.jump Js.1 (Arg.var p4.1, Arg.var p.2.1, ()))))
      (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p2 =>
        ltC64 .ult (Arg.var p2.1) (Arg.var oend64) fun p3 =>
        Expr.jnz (Arg.var p3.1)
          (ltM64 (Arg.var p2.1) (Arg.imm 4) fun p =>
          ltA64 (Arg.var wstkPtr) (Arg.var p.1) fun p =>
          Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.1)
            (ltA64 (Arg.var p2.1) (Arg.imm 1) fun p => Expr.jump Js.1 (Arg.var p.1, ())))
          (ltZ32 (Arg.var ot) fun p4 => ltSx (Arg.imm 1) fun p5 =>
          ltShl64 (Arg.var p4.1) (Arg.var p5.1) fun p6 =>
          ltA64 (Arg.var p6.1) (Arg.imm 1) fun p7 =>
          ltM64 (Arg.var p7.1) (Arg.imm 4) fun p8 =>
          ltA64 (Arg.var wvecPtr) (Arg.var p8.1) fun p9 =>
          ltS64 (Arg.var p.2.1) (Arg.var ooff64) fun p10 =>
          ltTr (Arg.var p10.1) fun p11 =>
          Expr.store (t := i32) (Arg.var p11.1) (Arg.var p9.1)
            (ltA64 (Arg.var hp) (Arg.imm 464) fun p12 =>
            Expr.load i64 (Arg.var p12.1) fun ld =>
            ltS64 (Arg.var oend64) (Arg.var p.2.1) fun p13 =>
            ltA64 (Arg.var ld) (Arg.var p13.1) fun p14 =>
            ltA64 (Arg.var hp) (Arg.imm 464) fun p15 =>
            Expr.store (t := i64) (Arg.var p14.1) (Arg.var p15.1)
              (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => cont) Blocks.nil) fun Js =>
              Expr.jnz (Arg.var p.2.2.1)
                (ltA64 (Arg.var hp) (Arg.imm 504) fun p =>
                Expr.load i64 (Arg.var p.1) fun ld =>
                ltC64 .ugt (Arg.var ld) (Arg.imm 0) fun p =>
                Expr.jnz (Arg.var p.1)
                  (ltA64 (Arg.var hp) (Arg.imm 504) fun p =>
                  Expr.load i64 (Arg.var p.1) fun ld =>
                  ltS64 (Arg.var ld) (Arg.imm 1) fun p1 =>
                  ltA64 (Arg.var hp) (Arg.imm 504) fun p2 =>
                  Expr.store (t := i64) (Arg.var p1.1) (Arg.var p2.1) (Expr.jump Js.1 ()))
                  (Expr.jump Js.1 ()))
                (Expr.jump Js.1 ()))))) Blocks.nil) fun Js =>
        Expr.jump Js.1 (Arg.var p.2.1, ()))) Blocks.nil) fun Js =>
  Expr.jump Js.1 (Arg.var ooff64, Arg.var ooff64, Arg.imm false, ())

private theorem elsLit_compact_ot_wp (Γ : Env) {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hP : FullHdr}
    {vs0 vsP : ArrVals} {l ot : BitVec 32} {ooff64 oend64 : BitVec 64}
    {R : Mem 64 → Prop} {mP : Mem 64} {cont : Expr Val Cont [.bool]}
    (stP : ElsState sweepElsArArrs F0 F_cur h0 vs0 hP vsP)
    (hot_lt : ot.toNat < 2 * hP.cur_vars.toNat)
    (hooff_n : ooff64.toNat = watchOff vsP.watch_vec ot.toNat)
    (hoend_n : oend64.toNat = watchOff vsP.watch_vec ot.toNat + watchSize vsP.watch_vec ot.toNat)
    (hmP : (Eq (hP.At hp) ⋆ array (t := i32) h0.watch_vec vsP.watch_vec ⋆
      array (t := i32) h0.watch_stk vsP.watch_stk ⋆ ArrSet h0 elsLitRest vsP ⋆ R) mP)
    (hK : ∀ (hC : FullHdr) (vsC : ArrVals) (mC : Mem 64),
      ElsState sweepElsArArrs F0 F_cur h0 vs0 hC vsC →
      (Eq (hC.At hp) ⋆ array (t := i32) h0.watch_vec vsC.watch_vec ⋆
        array (t := i32) h0.watch_stk vsC.watch_stk ⋆ ArrSet h0 elsLitRest vsC ⋆ R) mC →
      wp Γ Q X cont mC) :
    wp Γ Q X (elsLitCompactAst hp h0.watch_vec h0.watch_stk ooff64 oend64 l ot cont) mP := by
  have hcfgP : h0.CfgEq hP := stP.frame.hdr.cfg
  have hmvP : hP.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hcfgP
  have hwcP : hP.wcap = h0.wcap := congrArg FullHdrCfg.wcap hcfgP
  have hmv_lt := stP.bounds.dense.max_vars_lt; have hwc_lt := stP.bounds.dense.wcap_lt
  unfold dimacsBound at hmv_lt hwc_lt
  have hcv_le := stP.bounds.dense.cur_vars_le; have hwl_le := stP.bounds.dense.wlen_le
  rw [hwcP] at hwl_le
  have hwv_len : vsP.watch_vec.length = 4 * h0.max_vars.toNat := by
    rw [← hmvP]; exact stP.lens .watch_vec (by decide)
  have hws_len : vsP.watch_stk.length = h0.wcap.toNat := by
    rw [← hwcP]; exact stP.lens .watch_stk (by decide)
  have hdwP := elsLit_denseWatches stP
  have hbd_ot := hdwP.layout.bounds ot.toNat hot_lt
  have hot2 : ((ot.setWidth 64) <<< 1#64).toNat = 2 * ot.toNat := elsLit_bv64_shl1 (by omega)
  have hot2_1 : (((ot.setWidth 64) <<< 1#64) + 1#64).toNat = 2 * ot.toNat + 1 := by
    rw [BitVec.toNat_add, hot2]; simp; omega
  unfold elsLitCompactAst
  refine wp_while_state (ts := [i64, i64, .bool])
    (α := BitVec 64 × BitVec 64 × Bool × List (BitVec 32))
    (fun s => (s.1, s.2.1, s.2.2.1, ())) (fun s => oend64.toNat - s.1.toNat)
    (fun (op, oq, _orem, wsA) mA =>
      ooff64.toNat ≤ oq.toNat ∧ oq.toNat ≤ op.toNat ∧ op.toNat ≤ oend64.toNat ∧
      wsA.length = h0.wcap.toNat ∧
      (∀ idx, idx < ooff64.toNat ∨ oend64.toNat ≤ idx → wsA[idx]? = vsP.watch_stk[idx]?) ∧
      DenseWatchSliceOk F_cur hP.cur_vars.toNat hP.arena_len.toNat vsP.arena wsA ot.toNat
        ooff64.toNat (oq.toNat - ooff64.toNat) ∧
      DenseWatchSliceOk F_cur hP.cur_vars.toNat hP.arena_len.toNat vsP.arena wsA ot.toNat
        op.toNat (oend64.toNat - op.toNat) ∧
      (Eq (hP.At hp) ⋆ array (t := i32) h0.watch_vec vsP.watch_vec ⋆
        array (t := i32) h0.watch_stk wsA ⋆ ArrSet h0 elsLitRest vsP ⋆ R) mA) ?_ ?_
  · intro _ hLA
    sym =>
      fsteps_nogrp
      ftactic =>
        refine hLA (ooff64, ooff64, false, vsP.watch_stk) mP
          ⟨Nat.le_refl _, Nat.le_refl _, by omega, hws_len, fun _ _ => rfl,
           by simpa using DenseWatchSliceOk.empty, ?_, hmP⟩
        have hs : oend64.toNat - ooff64.toNat = watchSize vsP.watch_vec ot.toNat := by omega
        rw [hs, hooff_n]; exact hdwP.slices ot.toNat hot_lt
  · rintro _ ⟨op, oq, orem, wsA⟩ mA ⟨hq_ge, hq_le, hp_le, hwsA_l, houtA, hpreA, htailA, hmA⟩ hLA
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hop_lt : op.toNat < oend64.toNat := by assumption
          have hop1 : (op + 1#64).toNat = op.toNat + 1 := by grind
          have how_bd : op.toNat < wsA.length := by omega
          refine wp_join_state (ts := [i64, i64, .bool])
            (α := BitVec 64 × BitVec 64 × Bool × List (BitVec 32))
            (fun s => (s.1, s.2.1, s.2.2.1, ()))
            (fun (op', oq', _orem', ws') m' =>
              op.toNat < op'.toNat ∧ ooff64.toNat ≤ oq'.toNat ∧ oq'.toNat ≤ op'.toNat ∧
              op'.toNat ≤ oend64.toNat ∧ ws'.length = h0.wcap.toNat ∧
              (∀ idx, idx < ooff64.toNat ∨ oend64.toNat ≤ idx →
                ws'[idx]? = vsP.watch_stk[idx]?) ∧
              DenseWatchSliceOk F_cur hP.cur_vars.toNat hP.arena_len.toNat vsP.arena ws' ot.toNat
                ooff64.toNat (oq'.toNat - ooff64.toNat) ∧
              DenseWatchSliceOk F_cur hP.cur_vars.toNat hP.arena_len.toNat vsP.arena ws' ot.toNat
                op'.toNat (oend64.toNat - op'.toNat) ∧
              (Eq (hP.At hp) ⋆ array (t := i32) h0.watch_vec vsP.watch_vec ⋆
                array (t := i32) h0.watch_stk ws' ⋆ ArrSet h0 elsLitRest vsP ⋆ R) m') ?_ ?_
          · rintro _ ⟨op', oq', orem', ws'⟩ m' ⟨hgt, h1, h2, h3, h4, h5, h6, h7, h8⟩
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hLA (op', oq', orem', ws') m' (by dsimp only; omega)
                  ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
          · intro _ hJA
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hbinA : (wsA[op.toNat]'how_bd &&& 0x80000000#32) ≠ 0#32 := by grind
                  have how_at : wsA[op.toNat]? = some (wsA[op.toNat]'how_bd) :=
                    List.getElem?_eq_getElem how_bd
                  refine wp_join_state (ts := [i64, .bool])
                    (α := BitVec 64 × Bool × List (BitVec 32)) (fun s => (s.1, s.2.1, ()))
                    (fun (oq', _orem', ws') m' =>
                      ooff64.toNat ≤ oq'.toNat ∧ oq'.toNat ≤ op.toNat + 1 ∧
                      ws'.length = h0.wcap.toNat ∧
                      (∀ idx, idx < ooff64.toNat ∨ oend64.toNat ≤ idx →
                        ws'[idx]? = vsP.watch_stk[idx]?) ∧
                      DenseWatchSliceOk F_cur hP.cur_vars.toNat hP.arena_len.toNat vsP.arena ws'
                        ot.toNat ooff64.toNat (oq'.toNat - ooff64.toNat) ∧
                      DenseWatchSliceOk F_cur hP.cur_vars.toNat hP.arena_len.toNat vsP.arena ws'
                        ot.toNat (op.toNat + 1) (oend64.toNat - (op.toNat + 1)) ∧
                      (Eq (hP.At hp) ⋆ array (t := i32) h0.watch_vec vsP.watch_vec ⋆
                        array (t := i32) h0.watch_stk ws' ⋆ ArrSet h0 elsLitRest vsP ⋆ R) m') ?_ ?_
                  · rintro _ ⟨oq', orem', ws'⟩ m' ⟨h1, h2, h3, h4, h5, h6, h7⟩
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact hJA (op + 1#64, oq', orem', ws') m'
                          ⟨by omega, h1, by omega, by omega, h3, h4, h5,
                           by simpa only [hop1] using h6, h7⟩
                  · intro _ hJB
                    refine wp_join_state0 (α := Unit) (fun _ mE => mE = mA) ?_ ?_
                    · rintro _ ⟨⟩ mE hmE; subst hmE; rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i m' ws' ws'_h _ hm'
                          have hoq1 : (oq + 1#64).toNat = oq.toNat + 1 := by grind
                          obtain ⟨hpre', htail'⟩ := elsLit_compact_step_bin
                            ⟨hq_ge, hq_le, hop_lt, by omega⟩ hpreA htailA how_at hbinA
                          refine hJB (oq + 1#64, orem, ws') m'
                            ⟨by omega, by omega, by rw [ws'_h, List.length_set]; exact hwsA_l,
                             fun idx hi => by
                               rw [ws'_h, List.getElem?_set_ne (by omega)]; exact houtA idx hi,
                             by rw [ws'_h, hoq1]; exact hpre', by rw [ws'_h]; exact htail',
                             by simpa only [sep_assoc] using hm'⟩
                    · intro _ hJE
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact hJE () mA rfl
                        · ftactic =>
                            obtain ⟨_, _, _, hrest⟩ :=
                              denseSlice_step_bin htailA (by omega) how_at hbinA
                            have hrem_eq : oend64.toNat - (op.toNat + 1) =
                                oend64.toNat - op.toNat - 1 := by omega
                            exact hJB (oq, true, wsA) mA
                              ⟨hq_ge, by omega, hwsA_l, houtA, hpreA,
                               by rw [hrem_eq]; exact hrest, hmA⟩
                        · ftactic => exact hJE () mA rfl
              · ftactic =>
                  have hoccA : (wsA[op.toNat]'how_bd &&& 0x80000000#32) = 0#32 := by grind
                  have how_at : wsA[op.toNat]? = some (wsA[op.toNat]'how_bd) :=
                    List.getElem?_eq_getElem how_bd
                  obtain ⟨crA, h2rem, hcrA, _, _, _, _⟩ :=
                    denseSlice_step_occ htailA (by omega) how_at hoccA
                  refine wp_join_state (ts := [i64, i64])
                    (α := BitVec 64 × BitVec 64 × List (BitVec 32)) (fun s => (s.1, s.2.1, ()))
                    (fun (op', oq', ws') m' =>
                      op.toNat < op'.toNat ∧ ooff64.toNat ≤ oq'.toNat ∧ oq'.toNat ≤ op'.toNat ∧
                      op'.toNat ≤ oend64.toNat ∧ ws'.length = h0.wcap.toNat ∧
                      (∀ idx, idx < ooff64.toNat ∨ oend64.toNat ≤ idx →
                        ws'[idx]? = vsP.watch_stk[idx]?) ∧
                      DenseWatchSliceOk F_cur hP.cur_vars.toNat hP.arena_len.toNat vsP.arena ws'
                        ot.toNat ooff64.toNat (oq'.toNat - ooff64.toNat) ∧
                      DenseWatchSliceOk F_cur hP.cur_vars.toNat hP.arena_len.toNat vsP.arena ws'
                        ot.toNat op'.toNat (oend64.toNat - op'.toNat) ∧
                      (Eq (hP.At hp) ⋆ array (t := i32) h0.watch_vec vsP.watch_vec ⋆
                        array (t := i32) h0.watch_stk ws' ⋆ ArrSet h0 elsLitRest vsP ⋆ R) m') ?_ ?_
                  · rintro _ ⟨op', oq', ws'⟩ m' hst
                    rw [Blocks.get_here]; dsimp only
                    sym => fsteps_nogrp; ftactic => exact hJA (op', oq', orem, ws') m' hst
                  · intro _ hJO
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rename_i m1 ws1 ws1_h _ _ m2 ws2 ws2_h _ hm2
                          have hoq2 : (oq + 2#64).toNat = oq.toNat + 2 := by grind
                          have hop2 : (op + 1#64 + 1#64).toNat = op.toNat + 2 := by grind
                          have hws1_rd : (ws1[op.toNat + 1]'(by
                              rw [ws1_h, List.length_set]; omega)) = crA := by
                            have hq : ws1[op.toNat + 1]? = some crA := by
                              rw [ws1_h, List.getElem?_set_ne (by omega)]; exact hcrA
                            have hg := List.getElem?_eq_getElem (l := ws1) (i := op.toNat + 1)
                              (by rw [ws1_h, List.length_set]; omega)
                            exact Option.some.inj (hg.symm.trans hq)
                          have hws2_eq : ws2 = (wsA.set oq.toNat (wsA[op.toNat]'how_bd)).set
                              (oq.toNat + 1) crA := by
                            rw [ws2_h]
                            calc ws1.set (oq.toNat + 1) _ = ws1.set (oq.toNat + 1) crA := by
                                  rw [hws1_rd]
                              _ = (wsA.set oq.toNat (wsA[op.toNat]'how_bd)).set (oq.toNat + 1)
                                    crA := by rw [ws1_h]
                          obtain ⟨hpre', htail'⟩ := elsLit_compact_step_occ
                            ⟨hq_ge, hq_le, by omega, by omega⟩ hpreA htailA how_at hcrA hoccA
                          refine hJO (op + 1#64 + 1#64, oq + 2#64, ws2) m2
                            ⟨by omega, by omega, by omega, by omega,
                             by rw [hws2_eq, List.length_set, List.length_set]; exact hwsA_l,
                             fun idx hi => by
                               rw [hws2_eq, List.getElem?_set_ne (by omega),
                                 List.getElem?_set_ne (by omega)]
                               exact houtA idx hi,
                             by rw [hws2_eq, hoq2]; exact hpre',
                             by rw [hws2_eq, hop2]; exact htail',
                             by simpa only [sep_assoc] using hm2⟩
      · ftactic =>
          refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
            (fun s => s.1) (fun s => oend64.toNat - s.1.toNat)
            (fun (ok, wsB) mB =>
              oq.toNat ≤ ok.toNat ∧ ok.toNat ≤ oend64.toNat ∧ wsB.length = h0.wcap.toNat ∧
              (∀ idx, idx < ooff64.toNat ∨ oend64.toNat ≤ idx →
                wsB[idx]? = vsP.watch_stk[idx]?) ∧
              DenseWatchSliceOk F_cur hP.cur_vars.toNat hP.arena_len.toNat vsP.arena wsB ot.toNat
                ooff64.toNat (oq.toNat - ooff64.toNat) ∧
              (Eq (hP.At hp) ⋆ array (t := i32) h0.watch_vec vsP.watch_vec ⋆
                array (t := i32) h0.watch_stk wsB ⋆ ArrSet h0 elsLitRest vsP ⋆ R) mB) ?_ ?_
          · intro _ hLB
            sym =>
              fsteps_nogrp
              ftactic => exact hLB (oq, wsA) mA ⟨Nat.le_refl _, by omega, hwsA_l, houtA, hpreA, hmA⟩
          · rintro _ ⟨ok, wsB⟩ mB ⟨hok_ge, hok_le, hwsB_l, houtB, hpreB, hmB⟩ hLB
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i mB' wsB' wsB'_h _ hmB'
                  have hok_lt : ok.toNat < oend64.toNat := by assumption
                  have hok1 : (ok + 1#64).toNat = ok.toNat + 1 := by grind
                  refine hLB (ok + 1#64, wsB') mB' (by dsimp only; omega)
                    ⟨by omega, by omega, by rw [wsB'_h, List.length_set]; exact hwsB_l,
                     fun idx hi => by
                       rw [wsB'_h, List.getElem?_set_ne (by omega)]; exact houtB idx hi,
                     denseWatchSliceOk_relocate (wstk := wsB) (p := ooff64.toNat) (fun k hk => by
                       rw [wsB'_h, List.getElem?_set_ne (by omega)]) hpreB,
                     by simpa only [sep_assoc] using hmB'⟩
              · ftactic =>
                  rename_i m1 wvC wvC_h _ _ m2 hm2
                  let newSz := oq.toNat - ooff64.toNat
                  have hwvC_eq : wvC = vsP.watch_vec.set (2 * ot.toNat + 1)
                      (BitVec.ofNat 32 newSz) := by
                    rw [wvC_h]; congr 1; rw [elsLit_setWidth32_eq]; congr 1; grind
                  let wuC := hP.wusable + (oend64 - oq)
                  let hC0 := hP.set_wusable wuC
                  let vsC : ArrVals := { vsP with watch_vec := wvC, watch_stk := wsB }
                  have hstC : ∀ nb' : BitVec 64,
                      ElsState sweepElsArArrs F0 F_cur h0 vs0 (hC0.set_num_binary nb') vsC :=
                    fun nb' => by
                      have h := elsState_watchCompact (newSz := newSz) stP (by decide) (by decide)
                        hot_lt (by dsimp only [newSz]; omega)
                        (by rw [hwcP]; exact hwsB_l) (by simpa only [hooff_n, hoend_n] using houtB)
                        (by simpa only [hooff_n, newSz] using hpreB) wuC nb'
                      simpa only [vsC, hwvC_eq, hC0] using h
                  refine wp_join_state0 (α := FullHdr) (fun hF mF =>
                    ElsState sweepElsArArrs F0 F_cur h0 vs0 hF vsC ∧
                    (Eq (hF.At hp) ⋆ array (t := i32) h0.watch_vec wvC ⋆
                      array (t := i32) h0.watch_stk wsB ⋆ ArrSet h0 elsLitRest vsP ⋆ R) mF) ?_ ?_
                  · intro _ hF mF ⟨stF, hmF⟩
                    rw [Blocks.get_here]
                    exact hK hF vsC mF stF hmF
                  · intro _ hJnb
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine hJnb (hC0.set_num_binary (hC0.num_binary - 1#64)) _ ⟨hstC _, ?_⟩
                          simpa only [hC0, wuC, sep_assoc] using (by assumption :
                            (Eq ((hC0.set_num_binary _).toBytes.At hp) ⋆ _) _)
                      · ftactic =>
                          have hEq : hC0.set_num_binary hC0.num_binary = hC0 := by cases hC0; rfl
                          refine hJnb hC0 m2 ⟨hEq ▸ hstC hC0.num_binary, ?_⟩
                          simpa only [hC0, wuC, sep_assoc] using hm2
                      · ftactic =>
                          have hEq : hC0.set_num_binary hC0.num_binary = hC0 := by cases hC0; rfl
                          refine hJnb hC0 m2 ⟨hEq ▸ hstC hC0.num_binary, ?_⟩
                          simpa only [hC0, wuC, sep_assoc] using hm2

/-! ## 3. `kissat_sweep_substitute_literal_wp` -/

/-- FrameCalc WP soundness proof for `kissat_sweep_substitute_literal`. -/
public theorem kissat_sweep_substitute_literal_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hElsAr : Γ.Has "kissat_sweep_substitute_arena" sweepElsArSpec) :
    ∀ args m Q X, sweepElsLitSpec args m Q X →
      Func.wp Γ kissat_sweep_substitute_literal_body args m Q X := by
  rintro ⟨hp, l, rl, ⟨⟩⟩ m Q X
    ⟨h0, F0, F_cur, vs0, R, hb0, hinv0, hlen0, hl_lt, hrl_lt, heqv, hrepr0, hm0, hQ⟩
  unfold Func.wp kissat_sweep_substitute_literal_body
  have hmv_lt := hb0.dense.max_vars_lt; have hwc_lt := hb0.dense.wcap_lt
  unfold dimacsBound at hmv_lt hwc_lt
  have hcv_le := hb0.dense.cur_vars_le
  have hwv_len0 : vs0.watch_vec.length = 4 * h0.max_vars.toNat := hlen0 .watch_vec (by decide)
  have hws_len0 : vs0.watch_stk.length = h0.wcap.toNat := hlen0 .watch_stk (by decide)
  have hnlits : (h0.cur_vars <<< 1#64).toNat = 2 * h0.cur_vars.toNat :=
    bv64_shl1_bv_toNat (by omega)
  have hl2 : ((l.setWidth 64) <<< 1#64).toNat = 2 * l.toNat := elsLit_bv64_shl1 (by omega)
  have hl2_1 : (((l.setWidth 64) <<< 1#64) + 1#64).toNat = 2 * l.toNat + 1 := by
    rw [BitVec.toNat_add, hl2]; simp; omega
  have st0 : ElsState sweepElsArArrs F0 F_cur h0 vs0 h0 vs0 :=
    elsState_refl hb0 hinv0 hlen0 hrepr0
  have hm0' := elsLit_unpack_mem rfl hm0
  clear hm0
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state (ts := [i64]) (α := BitVec 64 × FullHdr × ArrVals) (fun s => (s.1, ()))
        (fun (_, hB, vsB) mB =>
          ElsState sweepElsArArrs F0 F_cur h0 vs0 hB vsB ∧
          (Eq (hB.At hp) ⋆ array (t := i32) h0.watch_vec vsB.watch_vec ⋆
            array (t := i32) h0.watch_stk vsB.watch_stk ⋆ ArrSet h0 elsLitRest vsB ⋆ R) mB) ?_ ?_
      · rintro _ ⟨_, hB, vsB⟩ mB ⟨stB, hmB⟩
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          ftactic =>
            have hmB_p := elsLit_pack_mem stB.frame.hdr.cfg (fun _ _ => rfl) hmB
            refine elsLit_ret (ok := decide (hB.inconsistent = 0#64)) stB ?_ hmB_p hQ
            intro hfalse
            have hinc : hB.inconsistent ≠ 0#64 := by
              simpa [decide_eq_false_iff_not] using hfalse
            exact ⟨sweepDenseInvW_unsat_of_inconsistent stB.inv hinc, hinc⟩
      · intro _ hBrk
        refine wp_while_state1 (t := i64) (α := BitVec 64 × FullHdr × ArrVals)
          (fun s => s.1) (fun s => s.1.toNat)
          (fun (_, hL, vsL) mL =>
            ElsState sweepElsArArrs F0 F_cur h0 vs0 hL vsL ∧
            (Eq (hL.At hp) ⋆ array (t := i32) h0.watch_vec vsL.watch_vec ⋆
              array (t := i32) h0.watch_stk vsL.watch_stk ⋆ ArrSet h0 elsLitRest vsL ⋆ R) mL) ?_ ?_
        · intro _ hLp
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hLp ((vs0.watch_vec[2 * l.toNat + 1]'(by omega)).setWidth 64, h0, vs0) m
                ⟨st0, hm0'⟩
        · rintro _ ⟨gL, hL, vsL⟩ mL ⟨stL, hmL⟩ hLp
          rw [Blocks.get_here]; dsimp only
          have hcfgL : h0.CfgEq hL := stL.frame.hdr.cfg
          have hcvL : hL.cur_vars = h0.cur_vars := stL.cur_vars
          have hmvL : hL.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hcfgL
          have hwcL : hL.wcap = h0.wcap := congrArg FullHdrCfg.wcap hcfgL
          have hwv_lenL : vsL.watch_vec.length = 4 * h0.max_vars.toNat := by
            rw [← hmvL]; exact stL.lens .watch_vec (by decide)
          have hws_lenL : vsL.watch_stk.length = h0.wcap.toNat := by
            rw [← hwcL]; exact stL.lens .watch_stk (by decide)
          have hdwL := elsLit_denseWatches stL
          have hl_ltL : l.toNat < 2 * hL.cur_vars.toNat := by rw [hcvL]; exact hl_lt
          have hrl_ltL : rl.toNat < 2 * hL.cur_vars.toNat := by rw [hcvL]; exact hrl_lt
          have hwl_leL := stL.bounds.dense.wlen_le
          rw [hwcL] at hwl_leL
          have hbd_l := hdwL.layout.bounds l.toNat hl_ltL
          have hoff_eq := elsLit_watchOff_eq (wvec := vsL.watch_vec) (l := l.toNat) (by omega)
          have hsz_eq := elsLit_watchSize_eq (wvec := vsL.watch_vec) (l := l.toNat) (by omega)
          sym =>
            fsteps_nogrp
            · ftactic =>
                -- Binary watch branch: `(w0 & PW_BIN_FLAG) != 0`
                rename_i m1 wv1 wv1_h _ _ m2 wv2 wv2_h _ _ mP hmP
                have hg_pos : 0 < gL.toNat := by grind
                have hg1 : (gL - 1#64).toNat = gL.toNat - 1 := by grind
                have hsz_pos : 0 < (vsL.watch_vec[2 * l.toNat + 1]'(by omega)).toNat := by grind
                have hoff_lt : (vsL.watch_vec[2 * l.toNat]'(by omega)).toNat <
                    vsL.watch_stk.length := by omega
                have hw0_at : vsL.watch_stk[(vsL.watch_vec[2 * l.toNat]'(by omega)).toNat]? =
                    some (vsL.watch_stk[(vsL.watch_vec[2 * l.toNat]'(by omega)).toNat]'hoff_lt) :=
                  List.getElem?_eq_getElem hoff_lt
                have hbin : (vsL.watch_stk[(vsL.watch_vec[2 * l.toNat]'(by omega)).toNat] &&&
                    0x80000000#32) ≠ 0#32 := by grind
                obtain ⟨hsz1, hot_lt, hent_bin, hsl_pop⟩ :=
                  denseSlice_step_bin (hdwL.slices l.toNat hl_ltL) (by omega)
                    (by rw [hoff_eq]; exact hw0_at) hbin
                let ot := vsL.watch_stk[(vsL.watch_vec[2 * l.toNat]'(by omega)).toNat] &&&
                  0x7FFFFFFF#32
                let hP := hL.set_wusable (hL.wusable + 1#64)
                let wvP := (vsL.watch_vec.set (2 * l.toNat)
                  (BitVec.ofNat 32 (watchOff vsL.watch_vec l.toNat + 1))).set
                  (2 * l.toNat + 1) (BitVec.ofNat 32 (watchSize vsL.watch_vec l.toNat - 1))
                let vsP := { vsL with watch_vec := wvP }
                have stP : ElsState sweepElsArArrs F0 F_cur h0 vs0 hP vsP :=
                  elsState_watchPop stL (by decide) hl_ltL (by omega) (hL.wusable + 1#64) hsl_pop
                have hwv2_eq : wv2 = wvP := by
                  rw [wv2_h, wv1_h]; dsimp only [wvP]
                  congr 1
                  · congr 1; rw [elsLit_setWidth32_eq]; congr 1; grind
                  · rw [elsLit_setWidth32_eq]; congr 1; grind
                have hmP' : (Eq (hP.At hp) ⋆ array (t := i32) h0.watch_vec wvP ⋆
                    array (t := i32) h0.watch_stk vsL.watch_stk ⋆
                    ArrSet h0 elsLitRest vsL ⋆ R) mP := by
                  rw [← hwv2_eq]; simpa only [hP, sep_assoc] using hmP
                clear hmP
                refine wp_join_state0 (α := FullHdr × ArrVals) (fun (hC, vsC) mC =>
                  ElsState sweepElsArArrs F0 F_cur h0 vs0 hC vsC ∧
                  (Eq (hC.At hp) ⋆ array (t := i32) h0.watch_vec vsC.watch_vec ⋆
                    array (t := i32) h0.watch_stk vsC.watch_stk ⋆
                    ArrSet h0 elsLitRest vsC ⋆ R) mC) ?_ ?_
                · rintro _ ⟨hC, vsC⟩ mC ⟨stC, hmC⟩
                  rw [Blocks.get_here]
                  have hcfgC : h0.CfgEq hC := stC.frame.hdr.cfg
                  have hcvC : hC.cur_vars = h0.cur_vars := stC.cur_vars
                  have hent_sub : (cnfOfClauses F_cur).EntailsClause
                      (cnfClause [rl.toNat, ot.toNat]) :=
                    els_entails_bin_subst heqv (litEquiv_refl _ _) hent_bin
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact hLp (gL - 1#64, hC, vsC) mC (by dsimp only; omega) ⟨stC, hmC⟩
                    · ftactic =>
                        exact hLp (gL - 1#64, hC, vsC) mC (by dsimp only; omega) ⟨stC, hmC⟩
                    · ftactic =>
                        have hrl_eq : ot.toNat = rl.toNat := by grind
                        have hent_u : (cnfOfClauses F_cur).EntailsClause
                            (cnfClause [rl.toNat]) :=
                          els_entails_unit_of_dup (by rwa [hrl_eq] at hent_sub)
                        have hmC_p := elsLit_pack_mem hcfgC (fun _ _ => rfl) hmC
                        refine els_call_assign_unit hUnit sweepElsArArrs_nodup
                          assignUnitArrs_sub_sweepElsAr stC (by rw [hcvC]; exact hrl_lt)
                          hent_u hmC_p fun okU hU vsU mU stU _ _ hfail hmU => ?_
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              exact hLp (gL - 1#64, hU, vsU) mU (by dsimp only; omega)
                                ⟨stU, elsLit_unpack_mem stU.frame.hdr.cfg hmU⟩
                          · ftactic =>
                              have hokf : okU = false := by
                                cases okU <;> first | rfl | contradiction
                              exact elsLit_ret (ok := false) stU (fun _ => hfail hokf) hmU hQ
                    · ftactic =>
                        have hmC_p := elsLit_pack_mem hcfgC (fun _ _ => rfl) hmC
                        refine els_call_add_bin hAddBin sweepElsArArrs_nodup
                          addBinArrs_sub_sweepElsAr stC hent_sub hmC_p
                          fun rB hB vsB mB stB _ hr20 hmB => ?_
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              exact elsLit_ret (ok := false) stB (fun _ => hr20 (by grind)) hmB hQ
                          · ftactic =>
                              refine elsLit_ret (ok := true) (elsState_set_oom stB 1#64)
                                (by simp) ?_ hQ
                              rw [← ArrSet.congr_hdr (h := hB) (h' := hB.set_oom 1#64) rfl]
                              simpa only [sep_assoc] using (by assumption :
                                (Eq ((hB.set_oom 1#64).toBytes.At hp) ⋆
                                  (ArrSet hB sweepElsArArrs vsB ⋆ R)) _)
                          · ftactic =>
                              exact hLp (gL - 1#64, hB, vsB) mB (by dsimp only; omega)
                                ⟨stB, elsLit_unpack_mem stB.frame.hdr.cfg hmB⟩
                · intro _ hJot
                  have hot_lt0 : ot.toNat < 2 * h0.cur_vars.toNat := by rw [← hcvL]; exact hot_lt
                  have hdwP := elsLit_denseWatches stP
                  have hwvP_len : wvP.length = 4 * h0.max_vars.toNat := by
                    rw [← hmvL]; exact stP.lens .watch_vec (by decide)
                  have hbd_ot := hdwP.layout.bounds ot.toNat hot_lt
                  have hooff_eq := elsLit_watchOff_eq (wvec := wvP) (l := ot.toNat) (by omega)
                  have hosz_eq := elsLit_watchSize_eq (wvec := wvP) (l := ot.toNat) (by omega)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine wp_join_state0 (α := FullHdr × ArrVals) (fun (hC, vsC) mC =>
                          ElsState sweepElsArArrs F0 F_cur h0 vs0 hC vsC ∧
                          (Eq (hC.At hp) ⋆ array (t := i32) h0.watch_vec vsC.watch_vec ⋆
                            array (t := i32) h0.watch_stk vsC.watch_stk ⋆
                            ArrSet h0 elsLitRest vsC ⋆ R) mC) ?_ ?_
                        · rintro _ ⟨hC, vsC⟩ mC hC_st
                          rw [Blocks.get_here]
                          sym => fsteps_nogrp; ftactic => exact hJot (hC, vsC) mC hC_st
                        · intro _ hJosz
                          let ooff64 := (wvP[2 * ot.toNat]'(by omega)).setWidth 64
                          let osz64 := (wvP[2 * ot.toNat + 1]'(by omega)).setWidth 64
                          let oend64 := ooff64 + osz64
                          have hooff_n : ooff64.toNat = watchOff wvP ot.toNat := by
                            rw [hooff_eq]; dsimp only [ooff64]
                            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                          have hosz_n : osz64.toNat = watchSize wvP ot.toNat := by
                            rw [hosz_eq]; dsimp only [osz64]
                            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                          have hoend_n : oend64.toNat =
                              watchOff wvP ot.toNat + watchSize wvP ot.toNat := by
                            dsimp only [oend64]
                            rw [BitVec.toNat_add, hooff_n, hosz_n, Nat.mod_eq_of_lt (by omega)]
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hot_eq : vsL.watch_stk[(vsL.watch_vec[2 * l.toNat]'(by
                                    omega)).toNat].toNat % 2 ^ 31 = ot.toNat := by
                                  dsimp only [ot]
                                  rw [BitVec.toNat_and,
                                    show (0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 from rfl,
                                    Nat.and_two_pow_sub_one_eq_mod]
                                simp only [hot_eq]
                                exact elsLit_compact_ot_wp Γ stP hot_lt hooff_n hoend_n hmP'
                                  fun hC vsC mC stC hmC => by
                                    sym =>
                                      fsteps_nogrp
                                      ftactic => exact hJosz (hC, vsC) mC ⟨stC, hmC⟩
                            · ftactic => exact hJosz (hP, vsP) mP ⟨stP, hmP'⟩
                    · ftactic => exfalso; dsimp only [ot] at *; grind
            · ftactic =>
                -- Occurrence watch branch, `sz < 2`: dead by `denseSlice_step_occ`
                have hsz_pos : 0 < (vsL.watch_vec[2 * l.toNat + 1]'(by omega)).toNat := by grind
                have hoff_lt : (vsL.watch_vec[2 * l.toNat]'(by omega)).toNat <
                    vsL.watch_stk.length := by omega
                have hw0_at : vsL.watch_stk[(vsL.watch_vec[2 * l.toNat]'(by omega)).toNat]? =
                    some (vsL.watch_stk[(vsL.watch_vec[2 * l.toNat]'(by omega)).toNat]'hoff_lt) :=
                  List.getElem?_eq_getElem hoff_lt
                have hocc : (vsL.watch_stk[(vsL.watch_vec[2 * l.toNat]'(by omega)).toNat] &&&
                    0x80000000#32) = 0#32 := by grind
                obtain ⟨_, hsz2, _, _, _, _, _⟩ :=
                  denseSlice_step_occ (hdwL.slices l.toNat hl_ltL) (by omega)
                    (by rw [hoff_eq]; exact hw0_at) hocc
                exfalso; grind
            · ftactic =>
                -- Occurrence watch branch, `sz ≥ 2`: pop 2 and call `substitute_arena`
                rename_i m1 wv1 wv1_h _ _ m2 wv2 wv2_h _ _ mP hmP
                have hg_pos : 0 < gL.toNat := by grind
                have hg1 : (gL - 1#64).toNat = gL.toNat - 1 := by grind
                have hsz_pos : 0 < (vsL.watch_vec[2 * l.toNat + 1]'(by omega)).toNat := by grind
                have hoff_lt : (vsL.watch_vec[2 * l.toNat]'(by omega)).toNat <
                    vsL.watch_stk.length := by omega
                have hw0_at : vsL.watch_stk[(vsL.watch_vec[2 * l.toNat]'(by omega)).toNat]? =
                    some (vsL.watch_stk[(vsL.watch_vec[2 * l.toNat]'(by omega)).toNat]'hoff_lt) :=
                  List.getElem?_eq_getElem hoff_lt
                have hocc : (vsL.watch_stk[(vsL.watch_vec[2 * l.toNat]'(by omega)).toNat] &&&
                    0x80000000#32) = 0#32 := by grind
                obtain ⟨cr, hsz2, hcr_at, _, _, hcr_ref, hsl_pop⟩ :=
                  denseSlice_step_occ (hdwL.slices l.toNat hl_ltL) (by omega)
                    (by rw [hoff_eq]; exact hw0_at) hocc
                have hcr_eq :
                    vsL.watch_stk[(vsL.watch_vec[2 * l.toNat]'(by omega)).toNat + 1]'(by
                      omega) = cr := by
                  have hg := List.getElem?_eq_getElem (l := vsL.watch_stk)
                    (i := (vsL.watch_vec[2 * l.toNat]'(by omega)).toNat + 1) (by omega)
                  rw [hoff_eq] at hcr_at; rw [hcr_at] at hg
                  exact Option.some.inj hg.symm
                let hP := hL.set_wusable (hL.wusable + 2#64)
                let wvP := (vsL.watch_vec.set (2 * l.toNat)
                  (BitVec.ofNat 32 (watchOff vsL.watch_vec l.toNat + 2))).set
                  (2 * l.toNat + 1) (BitVec.ofNat 32 (watchSize vsL.watch_vec l.toNat - 2))
                let vsP := { vsL with watch_vec := wvP }
                have stP : ElsState sweepElsArArrs F0 F_cur h0 vs0 hP vsP :=
                  elsState_watchPop stL (by decide) hl_ltL (by omega) (hL.wusable + 2#64) hsl_pop
                have hwv2_eq : wv2 = wvP := by
                  rw [wv2_h, wv1_h]; dsimp only [wvP]
                  congr 1
                  · congr 1; rw [elsLit_setWidth32_eq]; congr 1; grind
                  · rw [elsLit_setWidth32_eq]; congr 1; grind
                have hmP' : (Eq (hP.At hp) ⋆ ArrSet hP sweepElsArArrs vsP ⋆ R) mP :=
                  elsLit_pack_mem (vsR := vsL) stP.frame.hdr.cfg (fun a ha => by
                    have hnot : a ∉ elsLitDirect := by
                      simpa [elsLitRest, List.mem_filter] using (List.mem_filter.mp ha).2
                    cases a <;> first | exact absurd (by decide) hnot | rfl)
                    (by dsimp only [vsP]; rw [← hwv2_eq]; simpa only [hP, sep_assoc] using hmP)
                refine els_call_substitute_arena hElsAr stP
                  (by rw [hcr_eq]; exact hcr_ref) hrl_ltL hmP'
                  fun okA hA vsA mA stA hfail hmA => ?_
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact hLp (gL - 1#64, hA, vsA) mA (by dsimp only; omega)
                        ⟨stA, elsLit_unpack_mem stA.frame.hdr.cfg hmA⟩
                  · ftactic =>
                      have hokf : okA = false := by cases okA <;> first | rfl | contradiction
                      exact elsLit_ret (ok := false) stA (fun _ => hfail hokf) hmA hQ
            · ftactic => exact hBrk (gL, hL, vsL) mL ⟨stL, hmL⟩
            · ftactic => exact hBrk (gL, hL, vsL) mL ⟨stL, hmL⟩
            · ftactic => exact hBrk (gL, hL, vsL) mL ⟨stL, hmL⟩
            · ftactic => exact hBrk (gL, hL, vsL) mL ⟨stL, hmL⟩

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
