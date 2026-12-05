/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Gates.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_get_ternary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_equivalence_gate_dir
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_equivalence_gate
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_eliminate_variable_score
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_elim_heap_up
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_elim_heap_down
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_elim_heap_push
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_bve_elim_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_and_gate
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_bve_get_ternary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_match_ternary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_ite_gate_side
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_if_then_else_gate
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.Arith

/-!
# Shared FrameCalc & Pure Helpers for M8 Gates (`Proofs.Gates.BasicM8`)

Provides `Spec.XFree` witnesses for the M8 gate specs and `get_ternary_clause`, pure BitVec /
`List` / `LitMarkClear` / `ScrFrame` / `GateEntryOk` helpers shared across `Proofs/Gates/` M8
leaf proofs (`0` `Proof.*` imports, `0` `FullMem`, `0` `public section`,
`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Ref

/-! ## 1. `Spec.XFree` Witnesses -/

public theorem getTernaryClauseSpec_xfree : getTernaryClauseSpec.XFree := by xfree
public theorem findEquivalenceGateDirSpec_xfree :
    findEquivalenceGateDirSpec.XFree := by xfree
public theorem findEquivalenceGateSpec_xfree : findEquivalenceGateSpec.XFree := by xfree
public theorem eliminateVariableScoreSpec_xfree :
    eliminateVariableScoreSpec.XFree := by xfree
public theorem elimHeapUpSpec_xfree : elimHeapUpSpec.XFree := by xfree
public theorem elimHeapDownSpec_xfree : elimHeapDownSpec.XFree := by xfree
public theorem elimHeapPushSpec_xfree : elimHeapPushSpec.XFree := by xfree
public theorem bveElimClauseSpec_xfree : bveElimClauseSpec.XFree := by xfree
public theorem findAndGateSpec_xfree : findAndGateSpec.XFree := by xfree
public theorem bveGetTernaryClauseSpec_xfree :
    bveGetTernaryClauseSpec.XFree := by xfree
public theorem matchTernaryClauseSpec_xfree : matchTernaryClauseSpec.XFree := by xfree
public theorem findIteGateSideSpec_xfree : findIteGateSideSpec.XFree := by xfree
public theorem findIfThenElseGateSpec_xfree : findIfThenElseGateSpec.XFree := by xfree

/-! ## 2. Pure BitVec & Indexing Helpers -/

public theorem bv32_setWidth64_toNat (x : BitVec 32) :
    (x.setWidth 64).toNat = x.toNat := by grind

public theorem bv32_xor1_toNat (x : BitVec 32) :
    (x ^^^ 1#32).toNat = x.toNat ^^^ 1 := by grind

public theorem nat_xor1_lt {a n : Nat} (ha : a < 2 * n) : a ^^^ 1 < 2 * n := by
  have hparity : (a ^^^ 1) = if a % 2 = 0 then a + 1 else a - 1 := by
    apply Nat.eq_of_testBit_eq; intro k; cases k <;> grind
  rw [hparity]
  split <;> omega

public theorem bv32_pl_nl_eq (v : BitVec 32) (hv : 2 * v.toNat + 1 < 2 ^ 32) :
    (v <<< (1 : Nat)).toNat = 2 * v.toNat ∧
    ((v <<< (1 : Nat)) ||| 1#32).toNat = 2 * v.toNat + 1 := by
  have h1 : (v <<< (1 : Nat)).toNat = 2 * v.toNat := by grind
  have h2 : ((v <<< (1 : Nat)) ||| 1#32).toNat = 2 * v.toNat + 1 := by
    rw [BitVec.toNat_or, h1]; apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind
  exact ⟨h1, h2⟩

public theorem m8_mask_idx_lo (base idx : BitVec 32)
    (hb : base = 4002#32 ∨ base = 4066#32) (hi : idx.toNat < 2001) :
    (base + (idx >>> (5 : Nat))).toNat = base.toNat + idx.toNat / 32 ∧
    4002 ≤ (base + (idx >>> (5 : Nat))).toNat ∧
    (base + (idx >>> (5 : Nat))).toNat < 4130 := by grind

/-! ## 3. `ScrFrame`, `LitMarkClear`, and `GateEntryOk` Helpers -/

public theorem scrFrame_trans_sub {scr0 scr1 scr2 : List (BitVec 32)} {lo0 hi0 lo1 hi1 : Nat}
    (h1 : ScrFrame scr0 scr1 lo0 hi0) (h2 : ScrFrame scr1 scr2 lo1 hi1)
    (hlo : lo0 ≤ lo1) (hhi : hi1 ≤ hi0) :
    ScrFrame scr0 scr2 lo0 hi0 :=
  ⟨h2.1.trans h1.1, fun i hi_lt hor =>
    (h2.2 i (h1.1.symm ▸ hi_lt) (by omega)).trans (h1.2 i hi_lt hor)⟩

public theorem scrFrame_getElem {scr0 scr1 : List (BitVec 32)} {lo hi i : Nat}
    (h : ScrFrame scr0 scr1 lo hi) (hi_lt : i < scr0.length) (hor : i < lo ∨ hi ≤ i) :
    scr1[i]'(h.1.symm ▸ hi_lt) = scr0[i]'hi_lt := by
  have hq := h.2 i hi_lt hor
  rw [List.getElem?_eq_getElem (h.1.symm ▸ hi_lt), List.getElem?_eq_getElem hi_lt] at hq
  exact Option.some.inj hq

public theorem getElem?_getD_eq {α : Type} [Inhabited α] (xs : List α) {i : Nat}
    (hi : i < xs.length) (d : α) : xs[i]?.getD d = xs[i]'hi := by
  rw [List.getElem?_eq_getElem hi, Option.getD_some]

/-! ## 4. Shared M8 Scratch Mask Bit-Set C0 Sub-Expression & FrameCalc Lemma -/

/-- Shared M8 C0 sub-expression setting bit `idx` in scratch mask starting at `base`. -/
@[expose] public def m8SetMaskBitVarExpr {τ : List Ty} (pScr : BitVec 64)
    (base idx : BitVec 32) (k : Expr Val Cont τ) : Expr Val Cont τ :=
  Expr.let_ ⟨OpCode.lshr i32, (Arg.var idx, Arg.imm 5, ())⟩ fun p0 =>
  Expr.let_ ⟨OpCode.add i32, (Arg.var base, Arg.var p0.fst, ())⟩ fun p1 =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p1.fst, ())⟩ fun p2 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p2.fst, Arg.imm 4, ())⟩ fun p3 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p3.fst, ())⟩ fun p4 =>
  Expr.let_ ⟨OpCode.lshr i32, (Arg.var idx, Arg.imm 5, ())⟩ fun q0 =>
  Expr.let_ ⟨OpCode.add i32, (Arg.var base, Arg.var q0.fst, ())⟩ fun q1 =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var q1.fst, ())⟩ fun q2 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var q2.fst, Arg.imm 4, ())⟩ fun q3 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var q3.fst, ())⟩ fun q4 =>
  Expr.load i32 (Arg.var q4.fst) fun ld =>
  Expr.let_ ⟨OpCode.and i32, (Arg.var idx, Arg.imm 31, ())⟩ fun s0 =>
  Expr.let_ ⟨OpCode.shl i32, (Arg.imm 1, Arg.var s0.fst, ())⟩ fun s1 =>
  Expr.let_ ⟨OpCode.or i32, (Arg.var ld, Arg.var s1.fst, ())⟩ fun s2 =>
  Expr.store (Arg.var s2.fst) (Arg.var p4.fst) k

public theorem m8_setMaskBit_var_wp {τ : List Ty} (Γ : Env) (pScr : BitVec 64)
    (scr0 scr : List (BitVec 32)) (R_scr : Mem 64 → Prop) (base idx : BitVec 32)
    (m : Mem 64) (Q : Post τ) (X : XPost) (k : Expr Val Cont τ)
    (hfr0 : ScrFrame scr0 scr 4002 4138) (hsc16 : 16384 ≤ scr0.length)
    (hbase : base = 4002#32 ∨ base = 4066#32) (hidx_lt : idx.toNat < 2001)
    (hm : (array (t := i32) pScr scr ⋆ R_scr) m)
    (hk : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      ScrFrame scr0 scr' 4002 4138 →
      (array (t := i32) pScr scr' ⋆ R_scr) m' →
      wp Γ Q X k m') :
    wp Γ Q X (m8SetMaskBitVarExpr pScr base idx k) m := by
  have hlen : scr.length = scr0.length := hfr0.1
  have hm_idx := m8_mask_idx_lo base idx hbase hidx_lt
  have hz1 : ((base + (idx >>> (5 : Nat))).setWidth 64).toNat = base.toNat + idx.toNat / 32 := by
    grind
  have hz2 : (((base + (idx >>> (5 : Nat))).setWidth 64) * 4#64).toNat / 4 =
      base.toNat + idx.toNat / 32 := by grind
  have hoff_lt : (base + (idx >>> (5 : Nat))).toNat < scr.length := by grind
  unfold m8SetMaskBitVarExpr
  sym => fsteps_nogrp; ftactic =>
  rename_i m' scr' hscr' _ hm'
  refine hk scr' m' (scrFrame_trans hfr0 (by
    rw [hscr']; exact scrFrame_set hm_idx.2.1 (Nat.lt_trans hm_idx.2.2 (by decide)))) hm'

/-! ## 5. Shared BVE Score, Heap, Header, Flags & Arena Helpers -/

/-- Project `OccCountOk` from `BveVarScoreOk` and `WatchStackLayout`. -/
public theorem occCountOk_of_bveVarScoreOk {h : FullHdr} {wvec wstk qs : List (BitVec 32)}
    {sc : List (BitVec 64)} {lit : BitVec 32}
    (hb : BveVarScoreOk h wvec wstk qs sc) (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat wvec wstk) :
    OccCountOk wvec wstk lit := by
  have hmx := hb.max_vars_lt
  have hwc := hb.wcap_lt
  unfold dimacsBound at hmx hwc
  have hcv := hb.cur_vars_le
  have hwl := hb.wlen_le
  have hwv := hb.wvec_len
  have hws := hb.wstk_len
  have hbd := hlay.bounds lit.toNat hlit
  exact ⟨by omega, by omega, by omega, by omega⟩

public theorem gatesBve_toBveHeapPushOk {h : FullHdr} {arrs : List ArrayFieldTag} {vs : ArrVals}
    (hb : GatesBveBounds h) (hlen : ArrLensOk h arrs vs)
    (hwv : .watch_vec ∈ arrs) (hws : .watch_stk ∈ arrs) (hqs : .q_stamp ∈ arrs)
    (hsc : .score ∈ arrs) (hstk1 : .work_stk1 ∈ arrs) (hsig : .sim_sig ∈ arrs) :
    BveHeapPushOk h vs.watch_vec vs.watch_stk vs.q_stamp vs.work_stk1 vs.score vs.sim_sig :=
  ⟨⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le,
    hlen .watch_vec hwv, hlen .watch_stk hws, hlen .q_stamp hqs, hlen .score hsc⟩,
   ⟨hb.max_vars_lt, hb.cur_vars_le, hlen .work_stk1 hstk1, hlen .sim_sig hsig⟩⟩

public theorem gatesBveHdrRel_refl (h : FullHdr) : GatesBveHdrRel h h :=
  ⟨h.arena_garbage, h.num_irred, h.num_redundant, by cases h; rfl⟩

public theorem gatesBveHdrRel_trans {h1 h2 h3 : FullHdr}
    (h12 : GatesBveHdrRel h1 h2) (h23 : GatesBveHdrRel h2 h3) :
    GatesBveHdrRel h1 h3 := by
  rcases h12 with ⟨ag2, ni2, nr2, rfl⟩
  rcases h23 with ⟨ag3, ni3, nr3, rfl⟩
  refine ⟨ag3, ni3, nr3, ?_⟩
  cases h1; rfl

public theorem gatesBveHdrRel_bounds {h h' : FullHdr}
    (hb : GatesBveBounds h) (hr : GatesBveHdrRel h h') : GatesBveBounds h' := by
  rcases hr with ⟨ag', ni', nr', rfl⟩
  exact ⟨hb.max_vars_lt, hb.arena_cap_lt, hb.wcap_lt, hb.scratch_cap_lt,
    hb.cur_vars_le, hb.arena_len_le, hb.wlen_le, hb.scr_min⟩

public theorem bveHeapIdx_eq_of_hdrRel {h h' : FullHdr} (hr : GatesBveHdrRel h h') :
    bveHeapIdx h' = bveHeapIdx h := by
  rcases hr with ⟨ag', ni', nr', rfl⟩
  rfl

public theorem bveFlagsRel_refl (vals : List (BitVec 8)) (fl : List (BitVec 32)) :
    BveFlagsRel vals fl fl :=
  ⟨rfl, fun _ _ => Or.inl rfl⟩

public theorem bveFlagsRel_trans {vals : List (BitVec 8)} {fl0 fl1 fl2 : List (BitVec 32)}
    (h01 : BveFlagsRel vals fl0 fl1) (h12 : BveFlagsRel vals fl1 fl2) :
    BveFlagsRel vals fl0 fl2 := by
  refine ⟨h12.1.trans h01.1, fun v hv => ?_⟩
  rcases h12.2 v (h01.1.symm ▸ hv) with heq12 | ⟨hval0, hset12⟩
  · rw [heq12]; exact h01.2 v hv
  · rcases h01.2 v hv with heq01 | ⟨_, hset01⟩
    · right; exact ⟨hval0, by rw [heq01] at hset12; exact hset12⟩
    · right; refine ⟨hval0, ?_⟩
      rw [hset12, hset01, Option.getD_some, BitVec.or_assoc,
        show (16#32 ||| 16#32) = 16#32 from rfl]

public theorem gateClausesMarkedGarb_refl (P : Nat → Prop) (ar : List (BitVec 32)) :
    GateClausesMarkedGarb P ar ar :=
  ⟨rfl, fun _ _ => Or.inl rfl⟩

public theorem gateClausesMarkedGarb_mono {P Q : Nat → Prop} {ar ar' : List (BitVec 32)}
    (h : GateClausesMarkedGarb P ar ar') (hPQ : ∀ i, P i → Q i) :
    GateClausesMarkedGarb Q ar ar' :=
  ⟨h.1, fun i hi => match h.2 i hi with
    | Or.inl heq => Or.inl heq
    | Or.inr ⟨hP, heq⟩ => Or.inr ⟨hPQ i hP, heq⟩⟩

public theorem gateClausesMarkedGarb_trans {P : Nat → Prop} {ar0 ar1 ar2 : List (BitVec 32)}
    (h01 : GateClausesMarkedGarb P ar0 ar1) (h12 : GateClausesMarkedGarb P ar1 ar2) :
    GateClausesMarkedGarb P ar0 ar2 := by
  refine ⟨h12.1.trans h01.1, fun i hi => ?_⟩
  rcases h12.2 i (h01.1.symm ▸ hi) with heq12 | ⟨hP, hset12⟩
  · rw [heq12]; exact h01.2 i hi
  · rcases h01.2 i hi with heq01 | ⟨_, hset01⟩
    · right; exact ⟨hP, by rw [heq01] at hset12; exact hset12⟩
    · right; refine ⟨hP, ?_⟩
      rw [hset12, hset01, Option.getD_some, BitVec.or_assoc,
        show (0x00080000#32 ||| 0x00080000#32) = 0x00080000#32 from rfl]

public theorem gateEntryOk_to_hdr {ar : List (BitVec 32)} {nv : Nat} {w : BitVec 32}
    (h : GateEntryOk ar nv w) : GateHdrEntryOk ar w := by
  intro hnb
  simp only [GateEntryOk, hnb, ne_eq, not_true_eq_false, ↓reduceIte] at h
  exact Nat.lt_of_lt_of_le (by omega) h.1

public theorem gateHdrEntryOk_garb {P : Nat → Prop} {ar ar' : List (BitVec 32)}
    {w : BitVec 32} (hgarb : GateClausesMarkedGarb P ar ar')
    (h : GateHdrEntryOk ar w) : GateHdrEntryOk ar' w := by
  intro hnb
  rw [hgarb.1]
  exact h hnb

public theorem bveHeapIdx_m8 {h : FullHdr} (hcap : 16384 ≤ h.scratch_cap.toNat) :
    bveHeapIdx h = 4133 := by
  simp only [bveHeapIdx, hcap, ↓reduceIte]

end LeanQbe.T.Examples.Kissat.Proofs.Gates
