/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_analyze
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_solve
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Base
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1FlipHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Solve
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# FrameCalc `Func.wp` Proof for `kitten_solve` (`Proofs.Kitten.kitten_solve`)

Certifies `kitten_solve_full_wp` (`KittenSolveFullPre`/`KittenSolveFullPost`) and
`kitten_solve_wp` (`kittenSolveSpec`) against `Src.Kitten.kitten_solve_body` under
`set_option framecalc.check true` (`0` `Proof.*` imports, `0` `public section`, `<= 100` cols).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Sat Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T LeanQbe.T.C0HeadStep
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. Extracted Pick-Loop WP Lemmas & Branch Helpers -/

private def k2ArgVal {t : Ty} : Arg Val t → Val t
  | .imm v => v
  | .var v => v

private theorem k2_solve_qlist_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {km : KittenState} {h : FullHdr} {hp : BitVec 64}
    {Rtail : Mem 64 → Prop} {nv initC : BitVec 32} {fbArg : Arg Val i32} {m0 : Mem 64}
    {afterBody : Tup Val [i32, i32, i32] → Expr Val Cont [i64]}
    (hE : E.Valid) (hsh_m : km.ShapesOk E) (hnv_m : km.nv.toNat ≤ E.effV) (hnv_eq : km.nv = nv)
    (hfb : k2ArgVal fbArg = 0xFFFFFFFF#32 ∨
      ((k2ArgVal fbArg).toNat < km.nv.toNat ∧ km.vals[2 * (k2ArgVal fbArg).toNat]?.getD 0#8 = 0#8))
    (hm0 : K2SolveMem E kPtr km h hp Rtail m0)
    (hAfter : ∀ (c p s : BitVec 32) (m_v : Mem 64),
      ((p = 0xFFFFFFFF#32 ∨ (p.toNat < km.nv.toNat ∧ km.vals[2 * p.toNat]?.getD 0#8 = 0#8)) ∧
        K2SolveMem E kPtr km h hp Rtail m_v) →
      wp Γ Q X (afterBody (c, p, s, ())) m_v) :
    wp Γ Q X
      (Expr.group (sig := [[i32, i32, i32]]) (fun _ => Blocks.cons afterBody Blocks.nil) fun Js =>
        Expr.group (sig := [[i32, i32]])
          (fun Js_1 => Blocks.cons (fun p =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                args := (Arg.var p.fst, Arg.var nv, ()) } fun p_1 =>
            Expr.jnz (Arg.var p_1.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                  args := (Arg.var p.snd.fst, Arg.var nv, ()) } fun p_2 =>
              Expr.jnz (Arg.var p_2.fst)
                (Expr.let_
                  { sig := [i32, i32], code := OpCode.shl i32,
                    args := (Arg.var p.fst, Arg.imm 1, ()) } fun p_3 =>
                Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.var p_3.fst, ()) } fun p_4 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)),
                      Arg.var p_4.fst, ()) } fun p_5 =>
                Expr.load i8 (Arg.var p_5.fst) fun ld =>
                Expr.let_
                  { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_6 =>
                Expr.let_
                  { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld, ()) } fun p_7 =>
                Expr.let_
                  { sig := [i8], code := OpCode.zext 8 32,
                    args := (Arg.var p_6.fst, ()) } fun p_8 =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                    args := (Arg.var p_7.fst, Arg.var p_8.fst, ()) } fun p_9 =>
                Expr.jnz (Arg.var p_9.fst)
                  (Expr.jump Js.fst (Arg.var p.fst, Arg.var p.fst, Arg.var p.snd.fst, ()))
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var p.fst, ()) } fun p_10 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_10.fst, Arg.imm 4, ()) } fun p_11 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)),
                        Arg.var p_11.fst, ()) } fun p_12 =>
                  Expr.load i32 (Arg.var p_12.fst) fun ld =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var p.snd.fst, Arg.imm 1, ()) } fun p =>
                  Expr.jump Js_1.fst (Arg.var ld, Arg.var p.fst, ())))
                (Expr.jump Js.fst (Arg.var p.fst, fbArg, Arg.var p.snd.fst, ())))
              (Expr.jump Js.fst (Arg.var p.fst, fbArg, Arg.var p.snd.fst, ())))
          Blocks.nil)
          fun Js_1 => Expr.jump Js_1.fst (Arg.var initC, Arg.imm 0, ())) m0 := by
  have hmE2 := (kittenSub_effV_bounds hE).2.1
  let PickInv := fun (p : BitVec 32) (mv : Mem 64) =>
    (p = 0xFFFFFFFF#32 ∨ (p.toNat < km.nv.toNat ∧ km.vals[2 * p.toNat]?.getD 0#8 = 0#8)) ∧
    K2SolveMem E kPtr km h hp Rtail mv
  refine wp_while_break_state (brkTs := [i32, i32, i32]) (lpTs := [i32, i32])
    (β := BitVec 32 × BitVec 32 × BitVec 32) (fun bst => (bst.1, bst.2.1, bst.2.2, ()))
    (fun bst m_v => PickInv bst.2.1 m_v)
    (α := BitVec 32 × BitVec 32) (fun st => (st.1, st.2, ()))
    (fun st => km.nv.toNat - st.2.toNat)
    (fun st m_v => st.2.toNat ≤ km.nv.toNat ∧ K2SolveMem E kPtr km h hp Rtail m_v) ?_ ?_ ?_
  · rintro B ⟨c_, p_, s_⟩ m_v hp_
    rw [Blocks.get_here]
    exact hAfter c_ p_ s_ m_v hp_
  · rintro B L' ⟨c', s'⟩ m_v hB hL ⟨hs_le, hm_v⟩
    try dsimp only at hs_le hm_v
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hc_lt : c'.toNat < km.nv.toNat := by rw [hnv_eq]; exact (by assumption)
          have hs_lt : s'.toNat < km.nv.toNat := by rw [hnv_eq]; exact (by assumption)
          obtain ⟨hc_shl, hc_2e, hc_e⟩ := k2_solve_pick_bounds hmE2 hnv_m hc_lt
          have hshl_v : (c' <<< (1 : BitVec 32)).toNat < km.vals.length := by
            rw [hsh_m.vals_len]; exact hc_2e
          have hqp_l : c'.toNat < km.qprev.length := by rw [hsh_m.qprev_len]; exact hc_e
          have hs_1 : (s' + 1).toNat = s'.toNat + 1 := by bv_omega
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hv0 : km.vals[(c' <<< (1 : BitVec 32)).toNat]'hshl_v = 0#8 :=
                  k1_u8_of_sw32 (by decide) (by assumption)
                have hv0' : km.vals[2 * c'.toNat]?.getD 0#8 = 0#8 := by
                  rw [← hc_shl]
                  change km.vals[(c' <<< (1 : BitVec 32)).toNat]?.getD 0#8 = 0#8
                  rw [List.getElem?_eq_getElem hshl_v, Option.getD_some]; exact hv0
                exact hB (c', c', s') m_v ⟨Or.inr ⟨hc_lt, hv0'⟩, hm_v⟩
            · ftactic =>
                exact hL (km.qprev[c'.toNat]'hqp_l, s' + 1) m_v
                  (by dsimp only; rw [hs_1]; omega) ⟨by dsimp only; rw [hs_1]; omega, hm_v⟩
      · ftactic =>
          cases fbArg with
          | imm v => exact hB (c', v, s') m_v ⟨hfb, hm_v⟩
          | var v => exact hB (c', v, s') m_v ⟨hfb, hm_v⟩
      · ftactic =>
          cases fbArg with
          | imm v => exact hB (c', v, s') m_v ⟨hfb, hm_v⟩
          | var v => exact hB (c', v, s') m_v ⟨hfb, hm_v⟩
  · intro B L' _ hL
    exact wp_jump_state (proj := fun st : BitVec 32 × BitVec 32 => (st.1, st.2, ()))
      (initC, 0#32) rfl (hL _ _ ⟨Nat.zero_le _, hm0⟩)

private theorem k2_solve_linear_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {km : KittenState} {h : FullHdr} {hp : BitVec 64}
    {Rtail : Mem 64 → Prop} {nv pick2 : BitVec 32} {m0 : Mem 64}
    {afterBody : Tup Val [i32, i32] → Expr Val Cont [i64]}
    (hE : E.Valid) (hsh_m : km.ShapesOk E) (hnv_m : km.nv.toNat ≤ E.effV) (hnv_eq : km.nv = nv)
    (hfb : pick2 = 0xFFFFFFFF#32 ∨
      (pick2.toNat < km.nv.toNat ∧ km.vals[2 * pick2.toNat]?.getD 0#8 = 0#8))
    (hm0 : K2SolveMem E kPtr km h hp Rtail m0)
    (hAfter : ∀ (c p : BitVec 32) (m_v : Mem 64),
      ((p = 0xFFFFFFFF#32 ∨ (p.toNat < km.nv.toNat ∧ km.vals[2 * p.toNat]?.getD 0#8 = 0#8)) ∧
        K2SolveMem E kPtr km h hp Rtail m_v) →
      wp Γ Q X (afterBody (c, p, ())) m_v) :
    wp Γ Q X
      (Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons afterBody Blocks.nil) fun Js =>
        Expr.group (sig := [[i32]])
          (fun Js_1 => Blocks.cons (fun p_2 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                args := (Arg.var p_2.fst, Arg.var nv, ()) } fun p_3 =>
            Expr.jnz (Arg.var p_3.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.shl i32,
                  args := (Arg.var p_2.fst, Arg.imm 1, ()) } fun p =>
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)),
                    Arg.var p.fst, ()) } fun p =>
              Expr.load i8 (Arg.var p.fst) fun ld =>
              Expr.let_
                { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p =>
              Expr.let_
                { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld, ()) } fun p_4 =>
              Expr.let_
                { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p.fst, ()) } fun p =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                  args := (Arg.var p_4.fst, Arg.var p.fst, ()) } fun p =>
              Expr.jnz (Arg.var p.fst)
                (Expr.jump Js.fst (Arg.var p_2.fst, Arg.var p_2.fst, ()))
                (Expr.let_
                  { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var p_2.fst, Arg.imm 1, ()) } fun p =>
                Expr.jump Js_1.fst (Arg.var p.fst, ())))
              (Expr.jump Js.fst (Arg.var p_2.fst, Arg.var pick2, ())))
          Blocks.nil)
          fun Js_1 => Expr.jump Js_1.fst (Arg.imm 0, ())) m0 := by
  have hmE2 := (kittenSub_effV_bounds hE).2.1
  let PickInv := fun (p : BitVec 32) (mv : Mem 64) =>
    (p = 0xFFFFFFFF#32 ∨ (p.toNat < km.nv.toNat ∧ km.vals[2 * p.toNat]?.getD 0#8 = 0#8)) ∧
    K2SolveMem E kPtr km h hp Rtail mv
  refine wp_while_break_state (β := BitVec 32 × BitVec 32)
    (fun bst => (bst.1, bst.2, ())) (fun bst m_v => PickInv bst.2 m_v)
    (α := BitVec 32) (fun st => (st, ()))
    (fun st => km.nv.toNat - st.toNat)
    (fun st m_v => st.toNat ≤ km.nv.toNat ∧ K2SolveMem E kPtr km h hp Rtail m_v) ?_ ?_ ?_
  · rintro B3 ⟨c3, p3⟩ m_v3 hp3
    rw [Blocks.get_here]
    exact hAfter c3 p3 m_v3 hp3
  · rintro B3 L3 c3 m_v3 hB3 hL3 ⟨hc3_le, hm_v3⟩
    try dsimp only at hc3_le hm_v3
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hc3_lt : c3.toNat < km.nv.toNat := by rw [hnv_eq]; exact (by assumption)
          obtain ⟨hc3_shl, hc3_2e, _⟩ := k2_solve_pick_bounds hmE2 hnv_m hc3_lt
          have hshl_v : (c3 <<< (1 : BitVec 32)).toNat < km.vals.length := by
            rw [hsh_m.vals_len]; exact hc3_2e
          have hc3_1 : (c3 + 1).toNat = c3.toNat + 1 := by bv_omega
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hv0 : km.vals[(c3 <<< (1 : BitVec 32)).toNat]'hshl_v = 0#8 :=
                  k1_u8_of_sw32 (by decide) (by assumption)
                have hv0' : km.vals[2 * c3.toNat]?.getD 0#8 = 0#8 := by
                  rw [← hc3_shl]
                  change km.vals[(c3 <<< (1 : BitVec 32)).toNat]?.getD 0#8 = 0#8
                  rw [List.getElem?_eq_getElem hshl_v, Option.getD_some]; exact hv0
                exact hB3 (c3, c3) m_v3 ⟨Or.inr ⟨hc3_lt, hv0'⟩, hm_v3⟩
            · ftactic => exact by rw [hc3_1]; omega
            · ftactic => exact ⟨by rw [hc3_1]; omega, hm_v3⟩
      · ftactic => exact hB3 (c3, pick2) m_v3 ⟨hfb, hm_v3⟩
  · intro B3 L3 _ hL3
    exact wp_jump_state (proj := fun st : BitVec 32 => (st, ()))
      0#32 rfl (hL3 0#32 m0 ⟨by simp, hm0⟩)

local macro "k2_solve_confl_lvl0" E:ident P:ident ks0:ident h:ident hfin:ident hno_inc:ident
    confl_m:ident km:ident fuel_m:ident hsi_m:ident hmv_m:ident : tactic =>
  `(tactic| (
    rename_i _ _ hinc_eq' _ _ _ _ hst_eq' _ hm_i
    have hfuel_pos : 0 < ($fuel_m).toNat := by
      have h0 : BitVec.toNat (0 : BitVec 64) < ($fuel_m).toNat := by assumption
      simpa using h0
    have hfuel_sub : ($fuel_m - 1#64).toNat = ($fuel_m).toNat - 1 := by bv_omega
    have hfuel_le1 : ($fuel_m - 1#64).toNat ≤ ($h).fuel.toNat := by omega
    have hconfl_ne : $confl_m ≠ 0xFFFFFFFF#32 := by assumption
    have hlvl0_m : ($km).lvl = 0#32 := by assumption
    let ks_i := { $km with incons := 1#32, status := 20#32 }
    have hhdr_i :
        ((kittenHdrWords $km).set (24 / 4) 1#32).set (72 / 4) 20#32 = kittenHdrWords ks_i := rfl
    rw [hst_eq', hinc_eq', hhdr_i] at hm_i
    obtain ⟨hc_lt, hc_fals⟩ := ($hsi_m).confl_ok hconfl_ne
    have huns := kitten_conflict_unsat_lvl0 ($hsi_m).inv hlvl0_m hc_lt hc_fals
    have hinv_i : KittenInv ($E).cap $P ks_i :=
      kittenSetStatus_preserves_inv (kittenSetIncons_preserves_inv ($hsi_m).inv huns) 20#32
    have hframe_i : K2SolveFrame ($E).cap $ks0 ks_i :=
      K2SolveFrame.trans ($hsi_m).frame ⟨rfl, k2_tailEq_set_hdr _ _ _ _ _, rfl, rfl, rfl⟩
    exact $hfin 20#64 ($fuel_m - 1#64) ks_i _ hinv_i $hmv_m
      (kittenTrailSynced_cast ($hsi_m).sync) hfuel_le1 hframe_i
      (Or.inr (Or.inr rfl)) (fun h0 => absurd h0 $hno_inc)
      (fun _ β hP _ => huns β hP) hm_i))

private theorem k2_solve_confl_analyze_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hAna : Γ.Has "kitten_analyze" kittenAnalyzeSpec)
    (hProp : Γ.Has "kitten_propagate" kittenPropagateSpec)
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 km : KittenState} {kPtr : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {confl_m : BitVec 32}
    {fuel_m : BitVec 64} {m_l : Mem 64} {Jm : Cont [i32, i64]}
    (hE : E.Valid)
    (hfin : ∀ (r fuel' : BitVec 64) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → KittenTrailSynced ks' →
      fuel'.toNat ≤ h.fuel.toNat → K2SolveFrame E.cap ks0 ks' →
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32 → r = 20#64) →
      (r = 20#64 → ∀ β, P β → ¬ (unitsCnf (kittenAssumpLits ks')).Sat β) →
      K2SolveMem E kPtr ks' { h with fuel := fuel' } hp Rtail m' → Q (r, ()) m')
    (hno_inc : ¬ (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32))
    (hconfl_ne : confl_m ≠ 0xFFFFFFFF#32) (hlvl_ne0 : km.lvl ≠ 0#32)
    (hfuel_le1 : (fuel_m - 1#64).toNat ≤ h.fuel.toNat)
    (hfuel_sub : (fuel_m - 1#64).toNat = fuel_m.toNat - 1)
    (hfuel_pos : 0 < fuel_m.toNat)
    (hsi_m : K2SolveLoopInv E.cap P ks0 km confl_m) (hmv_m : km.max_v = E.mv32)
    (hm_l : K2SolveMem E kPtr km h hp Rtail m_l)
    (ih_m : ∀ (st' : BitVec 32 × KittenState × BitVec 64) (m'' : Mem 64),
      st'.2.2.toNat < fuel_m.toNat →
      (st'.2.2.toNat ≤ h.fuel.toNat ∧ K2SolveLoopInv E.cap P ks0 st'.2.1 st'.1 ∧
        K2SolveMem E kPtr st'.2.1 h hp Rtail m'') → Jm (st'.1, st'.2.2, ()) m'') :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := [.bool]) "kitten_analyze"
        (Arg.var kPtr, Arg.var confl_m, ()) fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.call (as := [i64]) (bs := [i32]) "kitten_propagate" (Arg.var kPtr, ()) fun p =>
            Expr.jump Jm (Arg.var p.fst, Arg.var (fuel_m - 1#64), ()))
          (Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var hp, Arg.imm 168, ()) } fun p =>
          Expr.store (t := i64) (Arg.var (fuel_m - 1#64)) (Arg.var p.fst)
            (Expr.let_
              { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 18, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
            Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst)
              (Expr.ret (Arg.imm 0, ()))))) m_l := by
  have hlvl_pos : 0 < km.lvl.toNat := by bv_omega
  obtain ⟨hc_lt, hc_fals⟩ := hsi_m.confl_ok hconfl_ne
  obtain ⟨iw, hiw, hiw_lvl⟩ := hsi_m.lvlne km.lvl.toNat hlvl_pos (Nat.le_refl _)
  c0_hcall hAna
  refine ⟨E, P, km, Eq (h.At hp) ⋆ Rtail,
    ⟨hE, hsi_m.inv, hmv_m, hsi_m.sync, hlvl_pos,
     ⟨iw, hiw, BitVec.eq_of_toNat_eq hiw_lvl⟩, hc_lt, hc_fals⟩,
    by rw [kittenMem_eq_solve]; exact hm_l,
    fun ok_a ks_a m_a hpost_a hm_a => ?_⟩
  have hmv_a : ks_a.max_v = E.mv32 := hpost_a.tail.2.1.trans hmv_m
  have hsh_a : ks_a.ShapesOk E := kittenInv_shapes_at hE hpost_a.inv hmv_a
  have hkh_a : (kittenHdrWords ks_a).length = 32 := kittenHdrWords_length hsh_a.hdrTail_len
  rw [kittenMem_eq_solve] at hm_a
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hok_t : ok_a = true := by assumption
        subst hok_t
        have hsi_a := k2_solveLoopInv_of_analyze hsi_m.inv hsi_m.frame
          hsi_m.lvlne hsi_m.late hpost_a
        c0_hcall hProp
        refine ⟨E, P, ks_a, Eq (h.At hp) ⋆ Rtail,
          ⟨hE, hsi_a.inv, hmv_a, hsi_a.sync⟩,
          by rw [kittenMem_eq_solve]; exact hm_a,
          fun confl_p2 ks_p2 m_p2 hpost_p2 hm_p2 => ?_⟩
        rw [kittenMem_eq_solve] at hm_p2
        sym =>
          fsteps_nogrp
          ftactic =>
            exact ih_m (confl_p2, ks_p2, fuel_m - 1#64) m_p2
              (by dsimp only; rw [hfuel_sub]; omega)
              ⟨hfuel_le1, k2_solveLoopInv_of_propagate hsi_a.frame hsi_a.lvlne
                hsi_a.late hpost_p2, hm_p2⟩
    · ftactic =>
        rename_i _ _ hst_eq' _ hm_a'
        rw [hst_eq', k2_solve_hdr_set_status] at hm_a'
        exact hfin 0#64 (fuel_m - 1#64) { ks_a with status := 0#32 } _
          (kittenSetStatus_preserves_inv hpost_a.inv 0#32) hmv_a
          (kittenTrailSynced_cast hpost_a.sync) hfuel_le1
          (K2SolveFrame.trans hsi_m.frame
            ⟨hpost_a.nv_eq,
             kittenTailEq_trans hpost_a.tail (k2_tailEq_set_hdr _ _ _ _ _),
             hpost_a.nassump_eq, hpost_a.assump_eq, hpost_a.neq_eq⟩)
          (Or.inl rfl) (fun h0 => absurd h0 hno_inc)
          (fun h0 => absurd h0 (by decide)) hm_a'

private theorem k2_solve_assump_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hProp : Γ.Has "kitten_propagate" kittenPropagateSpec)
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 km : KittenState} {kPtr : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {confl_m na : BitVec 32}
    {fuel_m : BitVec 64} {m_l : Mem 64}
    {Jm : Cont [i32, i64]} {J_as : Cont [i32]}
    (hE : E.Valid)
    (hfin : ∀ (r fuel' : BitVec 64) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → KittenTrailSynced ks' →
      fuel'.toNat ≤ h.fuel.toNat → K2SolveFrame E.cap ks0 ks' →
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32 → r = 20#64) →
      (r = 20#64 → ∀ β, P β → ¬ (unitsCnf (kittenAssumpLits ks')).Sat β) →
      K2SolveMem E kPtr ks' { h with fuel := fuel' } hp Rtail m' → Q (r, ()) m')
    (hno_inc : ¬ (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32))
    (hconfl_ff : confl_m = 0xFFFFFFFF#32)
    (hfuel_le1 : (fuel_m - 1#64).toNat ≤ h.fuel.toNat)
    (hfuel_sub : (fuel_m - 1#64).toNat = fuel_m.toNat - 1)
    (hfuel_pos : 0 < fuel_m.toNat)
    (hsi_m : K2SolveLoopInv E.cap P ks0 km confl_m)
    (hmv_m : km.max_v = E.mv32) (hsh_m : km.ShapesOk E) (hcl_m : KittenClausesOk E P km)
    (hna_eq : km.nassump = na) (hm_l : K2SolveMem E kPtr km h hp Rtail m_l)
    (ih_m : ∀ (st' : BitVec 32 × KittenState × BitVec 64) (m'' : Mem 64),
      st'.2.2.toNat < fuel_m.toNat →
      (st'.2.2.toNat ≤ h.fuel.toNat ∧ K2SolveLoopInv E.cap P ks0 st'.2.1 st'.1 ∧
        K2SolveMem E kPtr st'.2.1 h hp Rtail m'') → Jm (st'.1, st'.2.2, ()) m'')
    (hJ_as : ∀ (st : BitVec 32) (m' : Mem 64),
      ((∀ a ∈ kittenAssumpLits km, km.vals[a]? = some 1#8) ∧
        K2SolveMem E kPtr km h hp Rtail m') → J_as (st, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i32, i32, .bool]])
        (fun _ => Blocks.cons (fun p =>
          Expr.jnz (Arg.var p.snd.snd.fst)
            (Expr.jump Jm (Arg.var p.fst, Arg.var (fuel_m - 1#64), ()))
            (Expr.jump J_as (Arg.var p.fst, ()))) Blocks.nil)
        fun Js =>
        Expr.group (sig := [[i32]])
          (fun Js_1 => Blocks.cons (fun p =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                args := (Arg.var p.fst, Arg.var na, ()) } fun p_1 =>
            Expr.jnz (Arg.var p_1.fst)
              (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
                fun p_2 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_2.fst, Arg.imm 4, ()) } fun p_3 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oAssump)),
                    Arg.var p_3.fst, ()) } fun p_4 =>
              Expr.load i32 (Arg.var p_4.fst) fun ld =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) }
                fun p_5 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)),
                    Arg.var p_5.fst, ()) } fun p_6 =>
              Expr.load i8 (Arg.var p_6.fst) fun ld_1 =>
              Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 2, ()) }
                fun p_7 =>
              Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld_1, ()) }
                fun p_8 =>
              Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_7.fst, ()) }
                fun p_9 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                  args := (Arg.var p_8.fst, Arg.var p_9.fst, ()) } fun p_10 =>
              Expr.jnz (Arg.var p_10.fst)
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var hp, Arg.imm 168, ()) } fun p =>
                Expr.store (t := i64) (Arg.var (fuel_m - 1#64)) (Arg.var p.fst)
                  (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 18, ()) }
                    fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
                  Expr.store (t := i32) (Arg.imm 20) (Arg.var p.fst) (Expr.ret (Arg.imm 20, ()))))
                (Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
                  fun p_11 =>
                Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld_1, ()) }
                  fun p_12 =>
                Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_11.fst, ()) }
                  fun p_13 =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                    args := (Arg.var p_12.fst, Arg.var p_13.fst, ()) } fun p_14 =>
                Expr.jnz (Arg.var p_14.fst)
                  (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 2, ()) }
                    fun p_15 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_15.fst, Arg.imm 4, ()) } fun p_16 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var kPtr, Arg.var p_16.fst, ()) } fun p_17 =>
                  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 2, ()) }
                    fun p_18 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_18.fst, Arg.imm 4, ()) } fun p_19 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var kPtr, Arg.var p_19.fst, ()) } fun p_20 =>
                  Expr.load i32 (Arg.var p_20.fst) fun ld_2 =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var ld_2, Arg.imm 1, ()) } fun p_21 =>
                  Expr.store (t := i32) (Arg.var p_21.fst) (Arg.var p_17.fst)
                    (Expr.call (as := [i64, i32, i32]) (bs := []) "kitten_assign"
                      (Arg.var kPtr, Arg.var ld, Arg.imm 4294967295, ()) fun _ =>
                    Expr.call (as := [i64]) (bs := [i32]) "kitten_propagate"
                      (Arg.var kPtr, ()) fun p_22 =>
                    Expr.jump Js.fst (Arg.var p_22.fst, Arg.var p.fst, Arg.imm true, ())))
                  (Expr.let_
                    { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
                  Expr.jump Js_1.fst (Arg.var p.fst, ()))))
              (Expr.jump Js.fst (Arg.var confl_m, Arg.var p.fst, Arg.imm false, ())))
          Blocks.nil)
          fun Js_1 => Expr.jump Js_1.fst (Arg.imm 0, ())) m_l := by
  have hkh_m : (kittenHdrWords km).length = 32 := kittenHdrWords_length hsh_m.hdrTail_len
  refine wp_while_break_state (β := BitVec 32 × BitVec 32 × Bool × KittenState)
    (fun bst => ((bst.1, bst.2.1, bst.2.2.1, ()) : Tup Val [i32, i32, .bool]))
    (fun bst m_b =>
      (bst.2.2.1 = false → bst.1 = 0xFFFFFFFF#32 ∧ bst.2.2.2 = km ∧
        ∀ j < km.nassump.toNat, km.vals[(km.assump[j]?.getD 0#32).toNat]? = some 1#8) ∧
      (bst.2.2.1 = true → K2SolveLoopInv E.cap P ks0 bst.2.2.2 bst.1) ∧
      K2SolveMem E kPtr bst.2.2.2 h hp Rtail m_b)
    (α := BitVec 32) (fun st => ((st, ()) : Tup Val [i32]))
    (fun st => km.nassump.toNat - st.toNat)
    (fun st m_b => st.toNat ≤ km.nassump.toNat ∧
      (∀ j < st.toNat, km.vals[(km.assump[j]?.getD 0#32).toNat]? = some 1#8) ∧
      K2SolveMem E kPtr km h hp Rtail m_b) ?_ ?_ ?_
  · rintro B ⟨confl_b, ad_b, did_b, ks_b⟩ m_b ⟨hf_b, ht_b, hm_b⟩
    try dsimp only at hf_b ht_b hm_b
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hdid_t : did_b = true := by assumption
          exact ih_m (confl_b, ks_b, fuel_m - 1#64) m_b
            (by dsimp only; rw [hfuel_sub]; omega) ⟨hfuel_le1, ht_b hdid_t, hm_b⟩
      · ftactic =>
          have hdid_f : did_b = false := by assumption
          obtain ⟨_, hks_b_eq, hall_ass_j⟩ := hf_b hdid_f; subst ks_b
          have hall_ass_mem : ∀ a ∈ kittenAssumpLits km, km.vals[a]? = some 1#8 := by
            intro a ha
            simp only [kittenAssumpLits, List.mem_map, List.mem_take_iff_getElem] at ha
            obtain ⟨ab, ⟨ia, hia, hab⟩, hae⟩ := ha
            have hlen_a : km.nassump.toNat ≤ km.assump.length := by
              rw [hsh_m.assump_len]; exact hcl_m.nassump_le
            have hget := hall_ass_j ia (by omega)
            rw [List.getElem?_eq_getElem (by omega : ia < km.assump.length),
              Option.getD_some] at hget
            rw [← hae, ← hab]; exact hget
          exact ⟨hall_ass_mem, hm_b⟩
  · rintro B0 L0 ad_a m_a hB0 hL0 ⟨had_le, hall_j, hm_a⟩
    try dsimp only at had_le hall_j hm_a
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have had_lt : ad_a.toNat < km.nassump.toNat := by rw [hna_eq]; exact (by assumption)
          have hna_le := hcl_m.nassump_le; have hnv_m := hcl_m.nv_le
          have had_len : ad_a.toNat < km.assump.length := by rw [hsh_m.assump_len]; omega
          have had_1 : (ad_a + 1).toNat = ad_a.toNat + 1 := by bv_omega
          let alit := km.assump[ad_a.toNat]'had_len
          have halit_eq : km.assump[ad_a.toNat]?.getD 0#32 = alit := by
            rw [List.getElem?_eq_getElem had_len, Option.getD_some]
          have halit_lt : alit.toNat < 2 * km.nv.toNat := by
            rw [← halit_eq]; exact hcl_m.assump_ok ad_a.toNat had_lt
          have halit_vals : alit.toNat < km.vals.length := by rw [hsh_m.vals_len]; omega
          have hlen_a : km.nassump.toNat ≤ km.assump.length := by
            rw [hsh_m.assump_len]; exact hna_le
          have halit_mem : alit.toNat ∈ kittenAssumpLits km := by
            rw [← halit_eq]; exact k2_mem_assumpLits_of_lt hlen_a had_lt
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i _ _ hst_eq' _ hm_a'
                rw [hst_eq', k2_solve_hdr_set_status] at hm_a'
                have hav2 : km.vals[alit.toNat]'halit_vals = 2#8 :=
                  k1_u8_of_sw32 (by decide) (by assumption)
                have hav2' : km.vals[(km.assump[ad_a.toNat]?.getD 0#32).toNat]? = some 2#8 := by
                  rw [halit_eq, List.getElem?_eq_getElem halit_vals, hav2]
                exact hfin 20#64 (fuel_m - 1#64) { km with status := 20#32 } _
                  (kittenSetStatus_preserves_inv hsi_m.inv 20#32) hmv_m
                  (kittenTrailSynced_cast hsi_m.sync) hfuel_le1
                  (K2SolveFrame.trans hsi_m.frame ⟨rfl, k2_tailEq_set_hdr _ _ _ _ _, rfl, rfl, rfl⟩)
                  (Or.inr (Or.inr rfl)) (fun h0 => absurd h0 hno_inc)
                  (fun _ β hP hsat => k2_allDecisionsInAssumps_of_late hsi_m.inv
                    hsi_m.sync hsi_m.late had_lt hav2' β hP hsat) hm_a'
            · ftactic =>
                rename_i _ _ hlvl_eq' _ hm_al
                rw [hlvl_eq', k2_solve_hdr_set_lvl] at hm_al
                have hav0 : km.vals[alit.toNat]'halit_vals = 0#8 :=
                  k1_u8_of_sw32 (by decide) (by assumption)
                have halit_0 : km.vals[alit.toNat]? = some 0#8 := by
                  rw [List.getElem?_eq_getElem halit_vals, hav0]
                have hte_lt := kitten_trl_end_lt_of_unassigned hsh_m hnv_m
                  hsi_m.inv.assign halit_lt (by simp [halit_0])
                let km_l := { km with lvl := km.lvl + 1#32 }
                c0_hcall hAssign
                refine ⟨E, km_l, Eq (h.At hp) ⋆ Rtail, hE, { hsh_m with }, hmv_m,
                  Nat.lt_of_lt_of_le halit_lt (Nat.mul_le_mul_left 2 hnv_m),
                  Nat.lt_of_lt_of_le hte_lt hnv_m,
                  by rw [kittenMem_eq_solve]; exact hm_al, fun mA hmA => ?_⟩
                obtain ⟨hinv_d, hsync_d, hframe_d, hlvlne_d, hlate_d⟩ :=
                  k2_decide_step_preserves hE.1 hsi_m.inv hsi_m.sync
                    hsi_m.frame hsi_m.lvlne hsi_m.late halit_lt halit_0
                    (fun hnot => absurd halit_mem hnot)
                c0_hcall hProp
                refine ⟨E, P, kittenAssignStep km_l alit 0xFFFFFFFF#32,
                  Eq (h.At hp) ⋆ Rtail, ⟨hE, hinv_d, hmv_m, hsync_d⟩, hmA,
                  fun confl_p2 ks_p2 m_p2 hpost_p2 hm_p2 => ?_⟩
                rw [kittenMem_eq_solve] at hm_p2
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hB0 (confl_p2, ad_a, true, ks_p2) m_p2
                      ⟨(fun h0 => by cases h0),
                       fun _ => k2_solveLoopInv_of_propagate hframe_d hlvlne_d hlate_d hpost_p2,
                       hm_p2⟩
            · ftactic => exact by rw [had_1]; omega
            · ftactic =>
                have hne2 : km.vals[alit.toNat]'halit_vals ≠ 2#8 :=
                  k1_u8_ne_of_sw32 (by decide) (by assumption)
                have hne0 : km.vals[alit.toNat]'halit_vals ≠ 0#8 :=
                  k1_u8_ne_of_sw32 (by decide) (by assumption)
                have hav1 : km.vals[alit.toNat]'halit_vals = 1#8 := by
                  have hdom := hsi_m.inv.assign.vals_dom alit.toNat halit_lt
                  rw [List.getElem?_eq_getElem halit_vals, Option.getD_some] at hdom
                  rcases hdom with h0 | h1 | h2
                  · exact absurd h0 hne0
                  · exact h1
                  · exact absurd h2 hne2
                have hav1' : km.vals[(km.assump[ad_a.toNat]?.getD 0#32).toNat]? = some 1#8 := by
                  rw [halit_eq, List.getElem?_eq_getElem halit_vals, hav1]
                exact ⟨by rw [had_1]; exact had_lt, fun j hj => by
                  rw [had_1] at hj; by_cases hja : j = ad_a.toNat
                  · subst hja; exact hav1'
                  · exact hall_j j (by omega), hm_a⟩
      · ftactic =>
          exact hB0 (confl_m, ad_a, false, km) m_a
            ⟨fun _ => ⟨hconfl_ff, rfl, fun j hj => by
              have hge : ¬ (ad_a.toNat < na.toNat) := by assumption
              rw [hna_eq] at had_le hj; exact hall_j j (by omega)⟩,
             (fun h0 => by cases h0), hm_a⟩
  · intro _ L0 _ hL0
    exact wp_jump_state (proj := fun st : BitVec 32 => (st, ())) 0#32 rfl
      (hL0 0#32 m_l ⟨by simp, fun _ hj => by simp at hj, hm_l⟩)

private theorem k2_solve_decide_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hProp : Γ.Has "kitten_propagate" kittenPropagateSpec)
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 km : KittenState} {kPtr : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {confl_m pick3 phase : BitVec 32}
    {fuel_m : BitVec 64} {m_v3 : Mem 64} {Jm : Cont [i32, i64]}
    (hE : E.Valid)
    (hfin : ∀ (r fuel' : BitVec 64) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → KittenTrailSynced ks' →
      fuel'.toNat ≤ h.fuel.toNat → K2SolveFrame E.cap ks0 ks' →
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32 → r = 20#64) →
      (r = 20#64 → ∀ β, P β → ¬ (unitsCnf (kittenAssumpLits ks')).Sat β) →
      K2SolveMem E kPtr ks' { h with fuel := fuel' } hp Rtail m' → Q (r, ()) m')
    (hno_inc : ¬ (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32))
    (hfuel_le1 : (fuel_m - 1#64).toNat ≤ h.fuel.toNat)
    (hfuel_sub : (fuel_m - 1#64).toNat = fuel_m.toNat - 1)
    (hfuel_pos : 0 < fuel_m.toNat)
    (hsi_m : K2SolveLoopInv E.cap P ks0 km confl_m) (hmv_m : km.max_v = E.mv32)
    (hsh_m : km.ShapesOk E) (hnv_m : km.nv.toNat ≤ E.effV)
    (hall_ass_mem : ∀ a ∈ kittenAssumpLits km, km.vals[a]? = some 1#8)
    (hpick3 : pick3 = 0xFFFFFFFF#32 ∨
      (pick3.toNat < km.nv.toNat ∧ km.vals[2 * pick3.toNat]?.getD 0#8 = 0#8))
    (hm_v3 : K2SolveMem E kPtr km h hp Rtail m_v3)
    (ih_m : ∀ (st' : BitVec 32 × KittenState × BitVec 64) (m'' : Mem 64),
      st'.2.2.toNat < fuel_m.toNat →
      (st'.2.2.toNat ≤ h.fuel.toNat ∧ K2SolveLoopInv E.cap P ks0 st'.2.1 st'.1 ∧
        K2SolveMem E kPtr st'.2.1 h hp Rtail m'') → Jm (st'.1, st'.2.2, ()) m'') :
    wp Γ Q X
      (Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
          args := (Arg.var pick3, Arg.imm 4294967295, ()) } fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var hp, Arg.imm 168, ()) } fun p =>
        Expr.store (t := i64) (Arg.var (fuel_m - 1#64)) (Arg.var p.fst)
          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 18, ()) }
            fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
          Expr.store (t := i32) (Arg.imm 10) (Arg.var p.fst) (Expr.ret (Arg.imm 10, ()))))
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 9, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
        Expr.store (t := i32) (Arg.var pick3) (Arg.var p.fst)
          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var pick3, ()) }
            fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)),
                Arg.var p.fst, ()) } fun p =>
          Expr.load i32 (Arg.var p.fst) fun ld =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.xor i32,
              args := (Arg.var ld, Arg.var phase, ()) } fun p =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.and i32,
              args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
          Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 2, ()) }
            fun p_1 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p_1.fst, Arg.imm 4, ()) } fun p_2 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var kPtr, Arg.var p_2.fst, ()) } fun p_3 =>
          Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 2, ()) }
            fun p_4 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p_4.fst, Arg.imm 4, ()) } fun p_5 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var kPtr, Arg.var p_5.fst, ()) } fun p_6 =>
          Expr.load i32 (Arg.var p_6.fst) fun ld =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.add i32,
              args := (Arg.var ld, Arg.imm 1, ()) } fun p_7 =>
          Expr.store (t := i32) (Arg.var p_7.fst) (Arg.var p_3.fst)
            (Expr.let_
              { sig := [i32, i32], code := OpCode.shl i32,
                args := (Arg.var pick3, Arg.imm 1, ()) } fun p_8 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.or i32,
                args := (Arg.var p_8.fst, Arg.var p.fst, ()) } fun p =>
            Expr.call (as := [i64, i32, i32]) (bs := []) "kitten_assign"
              (Arg.var kPtr, Arg.var p.fst, Arg.imm 4294967295, ()) fun _ =>
            Expr.call (as := [i64]) (bs := [i32]) "kitten_propagate"
              (Arg.var kPtr, ()) fun p =>
            Expr.jump Jm (Arg.var p.fst, Arg.var (fuel_m - 1#64), ()))))) m_v3 := by
  have hkh_m : (kittenHdrWords km).length = 32 := kittenHdrWords_length hsh_m.hdrTail_len
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i _ _ hst_eq' _ hm_p3
        rw [hst_eq', k2_solve_hdr_set_status] at hm_p3
        exact hfin 10#64 (fuel_m - 1#64) { km with status := 10#32 } _
          (kittenSetStatus_preserves_inv hsi_m.inv 10#32) hmv_m
          (kittenTrailSynced_cast hsi_m.sync) hfuel_le1
          (K2SolveFrame.trans hsi_m.frame
            ⟨rfl, k2_tailEq_set_hdr _ _ _ _ _, rfl, rfl, rfl⟩)
          (Or.inr (Or.inl rfl)) (fun h0 => absurd h0 hno_inc)
          (fun h0 => absurd h0 (by decide)) hm_p3
    · ftactic =>
        have hpk_ne : pick3 ≠ 0xFFFFFFFF#32 := by assumption
        rcases hpick3 with rfl | ⟨hpk_lt, hpk_val⟩
        · exact absurd rfl hpk_ne
        have hpk_fl : pick3.toNat < km.flags.length := by rw [hsh_m.flags_len]; omega
        let ks_q := { km with qsearch := pick3 }
        let ph : BitVec 32 := ((km.flags[pick3.toNat]'hpk_fl) ^^^ phase) &&& 1#32
        have hph_eq : (ks_q.flags[pick3.toNat]?.getD 0#32 ^^^ phase) &&& 1#32 = ph := by
          dsimp only [ks_q, ph]
          rw [List.getElem?_eq_getElem hpk_fl, Option.getD_some]
        let lit_d := (pick3 <<< (1 : Nat)) ||| ph
        let ks_l := { ks_q with lvl := ks_q.lvl + 1#32 }
        obtain ⟨hlit_mv, hte_lt, hinv_d, hsync_d, hframe_d, hlvlne_d, hlate_d⟩ :=
          k2_solve_decide_prep hE hsi_m.inv hmv_m hsi_m.sync
            hsi_m.frame hsi_m.lvlne hsi_m.late (phase := phase)
            hpk_lt hpk_val hall_ass_mem
        rw [hph_eq] at hlit_mv hinv_d hsync_d hframe_d hlvlne_d hlate_d
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i _ _ hqs_eq' _ _ _ _ hlvl_eq' _ hm_d
            subst hqs_eq'
            have hhdr_d :
                ((kittenHdrWords km).set (36 / 4) pick3).set (8 / 4)
                  (((kittenHdrWords km).set (36 / 4) pick3)[2] + 1#32) =
                  kittenHdrWords ks_l := rfl
            rw [hlvl_eq', hhdr_d] at hm_d
            c0_hcall hAssign
            refine ⟨E, ks_l, Eq (h.At hp) ⋆ Rtail, hE, { hsh_m with }, hmv_m,
              hlit_mv, Nat.lt_of_lt_of_le hte_lt hnv_m,
              by rw [kittenMem_eq_solve]; exact hm_d, fun mA hmA => ?_⟩
            c0_hcall hProp
            refine ⟨E, P, kittenAssignStep ks_l lit_d 0xFFFFFFFF#32,
              Eq (h.At hp) ⋆ Rtail, ⟨hE, hinv_d, hmv_m, hsync_d⟩, hmA,
              fun confl_p2 ks_p2 m_p2 hpost_p2 hm_p2 => ?_⟩
            rw [kittenMem_eq_solve] at hm_p2
            sym =>
              fsteps_nogrp
              ftactic =>
                exact ih_m (confl_p2, ks_p2, fuel_m - 1#64) m_p2
                  (by dsimp only; rw [hfuel_sub]; omega)
                  ⟨hfuel_le1, k2_solveLoopInv_of_propagate hframe_d hlvlne_d
                    hlate_d hpost_p2, hm_p2⟩

local macro "k2_solve_pick_decide" hAssign:ident hProp:ident E:ident
    kPtr:ident h:ident hp:ident Rtail:ident hE:ident hfin:ident hno_inc:ident
    km:ident fuel_m:ident hfuel_le1:ident hfuel_sub:ident hfuel_pos:ident
    hsi_m:ident hmv_m:ident hsh_m:ident hcl_m:ident hnv_eq_p:ident
    PickInv:ident hall_ass_mem:ident hm_b:ident ih_m:ident : tactic =>
  `(tactic| (
    sym =>
      fsteps_nogrp
      · ftactic =>
          rename_i _ _ hst_eq' _ hm_u
          rw [hst_eq', k2_solve_hdr_set_status] at hm_u
          exact $hfin 10#64 ($fuel_m - 1#64) { $km with status := 10#32 } _
            (kittenSetStatus_preserves_inv ($hsi_m).inv 10#32) $hmv_m
            (kittenTrailSynced_cast ($hsi_m).sync) $hfuel_le1
            (K2SolveFrame.trans ($hsi_m).frame
              ⟨rfl, k2_tailEq_set_hdr _ _ _ _ _, rfl, rfl, rfl⟩)
            (Or.inr (Or.inl rfl)) (fun h0 => absurd h0 $hno_inc)
            (fun h0 => absurd h0 (by decide)) hm_u
      · ftactic =>
          have hnv_m := ($hcl_m).nv_le
          refine k2_solve_qlist_loop_wp $hE $hsh_m hnv_m $hnv_eq_p (Or.inl rfl) $hm_b ?_
          intro _c1 pick1 _s1 m_v1 hp1
          refine wp_join_state
            (proj := fun p : BitVec 32 × BitVec 32 × BitVec 32 => (p.1, p.2.1, p.2.2, ()))
            (fun p m_v2 => $PickInv p.2.1 m_v2) ?_ ?_
          · intro J2 ⟨_c2, pick2, _s2⟩ m_v2 hp2
            try dsimp only at hp2
            rw [Blocks.get_here]
            refine wp_join_state
              (proj := fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ()))
              (fun p m_v3 => $PickInv p.2 m_v3) ?_ ?_
            · intro J3 ⟨_c3, pick3⟩ m_v3 ⟨hpick3, hm_v3⟩
              try dsimp only at hpick3 hm_v3
              rw [Blocks.get_here]
              exact k2_solve_decide_step_wp $hAssign $hProp $hE $hfin $hno_inc $hfuel_le1
                $hfuel_sub $hfuel_pos $hsi_m $hmv_m $hsh_m hnv_m $hall_ass_mem hpick3 hm_v3 $ih_m
            · intro J3 hJ3
              have hm_v2 : K2SolveMem $E $kPtr $km $h $hp $Rtail m_v2 := hp2.2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact k2_solve_linear_loop_wp $hE $hsh_m hnv_m $hnv_eq_p hp2.1 hm_v2
                      (fun c3 p3 m_v3 hp3 =>
                        wp_jump_state (proj := fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ()))
                          (c3, p3) rfl (hJ3 (c3, p3) m_v3 hp3))
                · ftactic => first | exact hp2 | exact hJ3 (_c2, pick2) m_v2 hp2
          · intro J2 hJ2
            have hm_v1 : K2SolveMem $E $kPtr $km $h $hp $Rtail m_v1 := hp1.2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact k2_solve_qlist_loop_wp $hE $hsh_m hnv_m $hnv_eq_p hp1.1 hm_v1
                    (fun c2 p2 s2 m_v2 hp2 =>
                      wp_jump_state
                        (proj := fun p : BitVec 32 × BitVec 32 × BitVec 32 =>
                          (p.1, p.2.1, p.2.2, ()))
                        (c2, p2, s2) rfl (hJ2 (c2, p2, s2) m_v2 hp2))
              · ftactic => first | exact hp1 | exact hJ2 (_c1, pick1, _s1) m_v1 hp1))

/-! ## 2. Full-Strength `Func.wp` Proof for `kitten_solve` -/

private theorem k2_solve_prelude_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hBt : Γ.Has "kitten_backtrack" kittenBacktrackSpec)
    (hProp : Γ.Has "kitten_propagate" kittenPropagateSpec)
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 : KittenState} {kPtr tick_lim : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {m : Mem 64}
    {afterProp : Tup Val [i32] → Tup Val [i32] → Expr Val Cont [i64]}
    (hE : E.Valid) (hinv0 : KittenInv E.cap P ks0) (hmv0 : ks0.max_v = E.mv32)
    (hkh0 : (kittenHdrWords ks0).length = 32)
    (hfin : ∀ (r fuel' : BitVec 64) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → KittenTrailSynced ks' →
      fuel'.toNat ≤ h.fuel.toNat → K2SolveFrame E.cap ks0 ks' →
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32 → r = 20#64) →
      (r = 20#64 → ∀ β, P β → ¬ (unitsCnf (kittenAssumpLits ks')).Sat β) →
      K2SolveMem E kPtr ks' { h with fuel := fuel' } hp Rtail m' → Q (r, ()) m')
    (hm0 : K2SolveMem E kPtr ks0 h hp Rtail m)
    (hAfter : ∀ (tlim confl_p : BitVec 32) (ks_p : KittenState) (m_p : Mem 64),
      ¬ (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32) →
      (kittenHdrWords ks_p).length = 32 →
      confl_p = 0xFFFFFFFF#32 →
      K2SolveFrame E.cap ks0 ks_p →
      K2SolveLoopInv E.cap P ks0 ks_p 0xFFFFFFFF#32 →
      K2SolveMem E kPtr ks_p h hp Rtail m_p →
      wp Γ Q X (afterProp (tlim, ()) (confl_p, ())) m_p) :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ =>
          Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 6, ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
          Expr.load i32 (Arg.var p.fst) fun ld =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
              args := (Arg.var ld, Arg.imm 0, ()) } fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 18, ()) }
              fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
            Expr.store (t := i32) (Arg.imm 20) (Arg.var p.fst) (Expr.ret (Arg.imm 20, ())))
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 11, ()) }
              fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
            Expr.load i32 (Arg.var p.fst) fun ld =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) }
              fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.sub i64,
                args := (Arg.imm 4294967295, Arg.var p.fst, ()) } fun p_1 =>
            Expr.group (sig := [[i32]])
              (fun _ => Blocks.cons (fun p =>
                Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 12, ()) }
                  fun p_2 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_2.fst, Arg.imm 4, ()) } fun p_3 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var kPtr, Arg.var p_3.fst, ()) } fun p_4 =>
                Expr.store (t := i32) (Arg.var p.fst) (Arg.var p_4.fst)
                  (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 18, ()) }
                    fun p_5 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_5.fst, Arg.imm 4, ()) } fun p_6 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var kPtr, Arg.var p_6.fst, ()) } fun p_7 =>
                  Expr.store (t := i32) (Arg.imm 0) (Arg.var p_7.fst)
                    (Expr.call (as := [i64]) (bs := [i32]) "kitten_propagate"
                      (Arg.var kPtr, ()) fun p_8 =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                        args := (Arg.var p_8.fst, Arg.imm 4294967295, ()) } fun p_9 =>
                    Expr.jnz (Arg.var p_9.fst)
                      (Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 6, ()) }
                        fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
                      Expr.store (t := i32) (Arg.imm 1) (Arg.var p.fst)
                        (Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 18, ()) }
                          fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
                        Expr.store (t := i32) (Arg.imm 20) (Arg.var p.fst)
                          (Expr.ret (Arg.imm 20, ()))))
                      (afterProp p p_8)))) Blocks.nil)
              fun Js =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                  args := (Arg.var tick_lim, Arg.var p_1.fst, ()) } fun p_2 =>
              Expr.jnz (Arg.var p_2.fst) (Expr.jump Js.fst (Arg.imm 4294967295, ()))
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p.fst, Arg.var tick_lim, ()) } fun p =>
                Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p.fst, ()) }
                  fun p => Expr.jump Js.fst (Arg.var p.fst, ())))) Blocks.nil)
        fun Js =>
        Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 2, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
        Expr.load i32 (Arg.var p.fst) fun ld =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
            args := (Arg.var ld, Arg.imm 0, ()) } fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.call (as := [i64, i32]) (bs := []) "kitten_backtrack"
            (Arg.var kPtr, Arg.imm 0, ()) fun _ => Expr.jump Js.fst ())
          (Expr.jump Js.fst ())) m := by
  refine wp_join_state0 (α := KittenState)
    (fun ks1 m1 => KittenInv E.cap P ks1 ∧ KittenTrailSynced ks1 ∧
      ks1.lvl = 0#32 ∧ (ks0.lvl = 0#32 → ks1.incons = ks0.incons) ∧
      K2SolveFrame E.cap ks0 ks1 ∧ K2SolveMem E kPtr ks1 h hp Rtail m1) ?_ ?_
  · intro _ ks1 m1 ⟨hinv1, hsync1, hlvl1, hinc_eq, hframe1, hm1⟩
    have hmv1 : ks1.max_v = E.mv32 := hframe1.tail.2.1.trans hmv0
    have hsh1 : ks1.ShapesOk E := kittenInv_shapes_at hE hinv1 hmv1
    have hkh1 : (kittenHdrWords ks1).length = 32 := kittenHdrWords_length hsh1.hdrTail_len
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          rename_i _ _ hst_eq _ hm1'
          have hinc1 : ks1.incons ≠ 0#32 := by assumption
          rw [hst_eq, k2_solve_hdr_set_status] at hm1'
          rw [← fullHdr_with_fuel_self h] at hm1'
          exact hfin 20#64 h.fuel { ks1 with status := 20#32 } _
            (kittenSetStatus_preserves_inv hinv1 20#32) hmv1
            (kittenTrailSynced_cast hsync1) (Nat.le_refl _)
            (K2SolveFrame.trans hframe1 ⟨rfl, k2_tailEq_set_hdr _ _ _ _ _, rfl, rfl, rfl⟩)
            (Or.inr (Or.inr rfl)) (fun _ => rfl)
            (fun _ β hP _ => hinv1.clauses.incons_ok hinc1 β hP) hm1'
      · ftactic =>
          have hinc1_0 : ks1.incons = 0#32 := by assumption
          have hno_inc : ¬ (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32) := fun ⟨h0, hi⟩ =>
            hi (by rw [← hinc_eq h0]; exact hinc1_0)
          refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
            (fun tlim => (tlim, ())) (fun _ => True) ?_ (fun _ hJt => by
              sym =>
                fsteps_nogrp
                · ftactic => trivial
                · ftactic => trivial)
          rintro _ tlim _
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i _ _ htlim_eq _ _ _ _ hst_eq _ hm2
              let ks2 : KittenState := { ks1 with tick_lim := tlim, status := 0#32 }
              have hhdr2 :
                  ((kittenHdrWords ks1).set (48 / 4) tlim).set (72 / 4) 0#32 =
                    kittenHdrWords ks2 := rfl
              rw [hst_eq, htlim_eq, hhdr2] at hm2
              have hinv2 : KittenInv E.cap P ks2 :=
                kittenSetStatus_preserves_inv (k2_inv_set_tick_lim hinv1 tlim) 0#32
              have hmv2 : ks2.max_v = E.mv32 := hmv1
              have hsync2 : KittenTrailSynced ks2 := kittenTrailSynced_cast hsync1
              have hframe2 : K2SolveFrame E.cap ks0 ks2 :=
                K2SolveFrame.trans hframe1 ⟨rfl, k2_tailEq_set_hdr _ _ _ _ _, rfl, rfl, rfl⟩
              c0_hcall hProp
              refine ⟨E, P, ks2, Eq (h.At hp) ⋆ Rtail,
                ⟨hE, hinv2, hmv2, hsync2⟩, by rw [kittenMem_eq_solve]; exact hm2,
                fun confl_p ks_p m_p hpost_p hm_p => ?_⟩
              rw [kittenMem_eq_solve] at hm_p
              have hmv_p : ks_p.max_v = E.mv32 := hpost_p.tail.2.1.trans hmv2
              have hsh_p : ks_p.ShapesOk E := kittenInv_shapes_at hE hpost_p.inv hmv_p
              have hkh_p : (kittenHdrWords ks_p).length = 32 :=
                kittenHdrWords_length hsh_p.hdrTail_len
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i _ _ hinc_eq' _ _ _ _ hst_eq' _ hm_p'
                    have hc_ne : confl_p ≠ 0xFFFFFFFF#32 := by assumption
                    let ks_pi := { ks_p with incons := 1#32, status := 20#32 }
                    have hhdr_pi :
                        ((kittenHdrWords ks_p).set (24 / 4) 1#32).set (72 / 4) 20#32 =
                          kittenHdrWords ks_pi := rfl
                    rw [hst_eq', hinc_eq', hhdr_pi] at hm_p'
                    rw [← fullHdr_with_fuel_self h] at hm_p'
                    obtain ⟨hc_lt, hc_fals⟩ := hpost_p.confl_ok hc_ne
                    have huns := kitten_conflict_unsat_lvl0 hpost_p.inv
                      (hpost_p.pres.lvl.trans hlvl1) hc_lt hc_fals
                    have hinv_pi : KittenInv E.cap P ks_pi :=
                      kittenSetStatus_preserves_inv
                        (kittenSetIncons_preserves_inv hpost_p.inv huns) 20#32
                    have hframe_pi : K2SolveFrame E.cap ks0 ks_pi :=
                      K2SolveFrame.trans hframe2
                        ⟨hpost_p.pres.nv,
                         kittenTailEq_trans hpost_p.tail (k2_tailEq_set_hdr _ _ _ _ _),
                         hpost_p.pres.nassump, hpost_p.pres.assump, hpost_p.pres.neq⟩
                    exact hfin 20#64 h.fuel ks_pi _ hinv_pi hmv_p
                      (kittenTrailSynced_cast hpost_p.sync) (Nat.le_refl _) hframe_pi
                      (Or.inr (Or.inr rfl)) (fun h0 => absurd h0 hno_inc)
                      (fun _ β hP _ => huns β hP) hm_p'
                · ftactic =>
                    have hc_ff : confl_p = 0xFFFFFFFF#32 := by assumption
                    have hframe_p : K2SolveFrame E.cap ks0 ks_p :=
                      K2SolveFrame.trans hframe2
                        ⟨hpost_p.pres.nv, hpost_p.tail, hpost_p.pres.nassump,
                         hpost_p.pres.assump, hpost_p.pres.neq⟩
                    have hsi_p := k2_solveLoopInv_of_lvl0 hpost_p.inv hpost_p.sync
                      (hpost_p.pres.lvl.trans hlvl1) hframe_p
                    exact hAfter tlim confl_p ks_p m_p hno_inc hkh_p hc_ff hframe_p hsi_p hm_p
  · intro _ hJbt
    dsimp only [K2SolveMem] at hm0
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hlvl_ne : ks0.lvl ≠ 0#32 := by assumption
          c0_hcall hBt
          refine ⟨E, P, ks0, Eq (h.At hp) ⋆ Rtail,
            ⟨hE, hinv0, hmv0, Or.inl rfl⟩, by rw [kittenMem_eq_solve]; exact hm0,
            fun ks1 m1 hbt1 hm1 => ?_⟩
          rw [kittenMem_eq_solve] at hm1
          exact wp_jump_state (proj := fun _ : KittenState => ()) ks1 rfl
            (hJbt ks1 m1 ⟨hbt1.inv, hbt1.sync, hbt1.lvl_eq,
              fun h0 => absurd h0 hlvl_ne,
              ⟨hbt1.pres.nv, hbt1.tail, hbt1.pres.nassump, hbt1.pres.assump,
               hbt1.pres.neq⟩, hm1⟩)
      · ftactic =>
          have hlvl0 : ks0.lvl = 0#32 := by assumption
          exact hJbt ks0 m ⟨hinv0, kitten_trailSynced_of_lvl0 hinv0 hlvl0, hlvl0,
            fun _ => rfl, ⟨rfl, kittenTailEq_refl E.cap ks0, rfl, rfl, rfl⟩, hm0⟩

/-- Full-strength `FullMem`-free `Func.wp` proof for `kitten_solve`. -/
public theorem kitten_solve_full_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hBt : Γ.Has "kitten_backtrack" kittenBacktrackSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hProp : Γ.Has "kitten_propagate" kittenPropagateSpec)
    (hAna : Γ.Has "kitten_analyze" kittenAnalyzeSpec) :
    ∀ (hp tick_lim : BitVec 64) (P : (Nat → Bool) → Prop) (h : FullHdr)
      (scr : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64]) (X : XPost),
      KittenSolveFullPre P h scr →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m →
      (∀ (r fuel' : BitVec 64) (scr' : List (BitVec 32)) (m' : Mem 64),
        KittenSolveFullPost P h scr scr' r fuel' →
        (Eq ({ h with fuel := fuel' }.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (r, ()) m') →
      Func.wp Γ kitten_solve_body (hp, tick_lim, ()) m Q X := by
  intro hp tick_lim P h scr R m Q X hpre hm hQ
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks0 := kittenStateOfScratch L scr
  let E := kittenSubOf L ks0.max_v.toNat
  have hL : L.Valid := kittenLayoutOfCap_valid hpre.scr_ge hpre.scr_lt
  have hE : E.Valid := kittenSubOf_valid hL ks0.max_v.toNat
  have hEcap : E.cap = L := kittenSubOf_cap L ks0.max_v.toNat
  have hinv0 : KittenInv E.cap P ks0 := by rw [hEcap]; exact hpre.inv
  have hsh0 : ks0.ShapesOk E := hpre.inv.shapes
  have hcl0 : KittenClausesOk E P ks0 := hpre.inv.clauses
  have hmv0 : ks0.max_v = E.mv32 := hcl0.max_v_eq
  let kPtr := L.kPtr h.scratch_buf
  let Rtail := array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R
  have hfin : ∀ (r fuel' : BitVec 64) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → KittenTrailSynced ks' →
      fuel'.toNat ≤ h.fuel.toNat → K2SolveFrame E.cap ks0 ks' →
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32 → r = 20#64) →
      (r = 20#64 → ∀ β, P β → ¬ (unitsCnf (kittenAssumpLits ks')).Sat β) →
      K2SolveMem E kPtr ks' { h with fuel := fuel' } hp Rtail m' →
      Q (r, ()) m' :=
    k2_solve_post_finish hpre hQ
  have hmv_eq :
      (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 = L.mv32 :=
    kittenHdr_mv32_eq hpre.scr_ge
  unfold Func.wp kitten_solve_body
  sym =>
    fsteps_nogrp
    ftactic =>
      c0_hcall hMaxV
      dsimp only [kittenMaxVarsSpec]
      sym =>
        fsteps_nogrp
        · ftactic =>
            exfalso
            have hmv0' :
                BitVec.setWidth 32 (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)) =
                  0#32 := by assumption
            rw [hmv_eq] at hmv0'
            have h0 := congrArg BitVec.toNat hmv0'
            rw [kittenLayout_mv32_toNat hL, show (0#32 : BitVec 32).toNat = 0 from rfl] at h0
            have := hL.1; omega
        · ftactic =>
            rw [hmv_eq]; dsimp only
            rw [k1_flip_kPtr_eq_c0 L hL h.scratch_buf]
            rw [show L.kPtr h.scratch_buf = kPtr from rfl]
            have hm0 : K2SolveMem E kPtr ks0 h hp Rtail m := k2_solve_mem_in hpre hm
            have hkh0 : (kittenHdrWords ks0).length = 32 := kittenHdrWords_length hsh0.hdrTail_len
            clear hm hmv_eq hL hEcap hpre hQ
            revert hm0 hfin hinv0 hsh0 hcl0 hmv0 hE hkh0
            generalize E = _E; generalize ks0 = _ks0
            generalize kPtr = _kPtr; generalize Rtail = _Rtail
            clear Rtail kPtr ks0 E L
            revert _Rtail _kPtr _ks0 _E
            intro E ks0 kPtr Rtail hE hinv0 hsh0 hcl0 hmv0 hfin hm0 hkh0
            sym =>
              fsteps_nogrp
              ftactic =>
                rw [show (kittenHdrWords ks0)[84 / 4] = E.mv32 from hmv0]
                refine k2_solve_prelude_wp hBt hProp hE hinv0 hmv0 hkh0 hfin hm0 ?_
                intro tlim confl_p ks_p m_p hno_inc hkh_p hc_ff hframe_p hsi_p hm_p
                clear hMaxV hBt hinv0 hsh0 hcl0 hm0 hkh0
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rw [k1_ptr_qprev kPtr hE, k1_ptr_flags kPtr hE,
                      k2_ptr_assump kPtr hE, k1_ptr_vals kPtr hE]
                    refine wp_while_state (ts := [i32, i64])
                      (α := BitVec 32 × KittenState × BitVec 64)
                      (fun st => (st.1, st.2.2, ())) (fun st => st.2.2.toNat)
                      (fun st m_l => st.2.2.toNat ≤ h.fuel.toNat ∧
                        K2SolveLoopInv E.cap P ks0 st.2.1 st.1 ∧
                        K2SolveMem E kPtr st.2.1 h hp Rtail m_l) ?_ ?_
                    · intro Jm hJm; rw [hc_ff]
                      exact wp_jump_state
                        (proj := fun st : BitVec 32 × KittenState × BitVec 64 =>
                          (st.1, st.2.2, ()))
                        (0xFFFFFFFF#32, ks_p, h.fuel) rfl
                        (hJm (0xFFFFFFFF#32, ks_p, h.fuel) m_p
                          ⟨Nat.le_refl _, hsi_p, hm_p⟩)
                    · rintro Jm ⟨confl_m, km, fuel_m⟩ m_l
                        ⟨hfuel_m, hsi_m, hm_l⟩ ih_m
                      dsimp only [K2SolveMem] at hfuel_m hsi_m hm_l; rw [Blocks.get_here]
                      have hmv_m : km.max_v = E.mv32 :=
                        hsi_m.frame.tail.2.1.trans hmv0
                      have hsh_m : km.ShapesOk E :=
                        kittenInv_shapes_at hE hsi_m.inv hmv_m
                      have hcl_m : KittenClausesOk E P km :=
                        kittenInv_clauses_at hE hsi_m.inv hmv_m
                      have hkh_m : (kittenHdrWords km).length = 32 :=
                        kittenHdrWords_length hsh_m.hdrTail_len
                      have hnv_eq_p : km.nv = ks_p.nv :=
                        hsi_m.frame.nv.trans hframe_p.nv.symm
                      have hna_eq_p : km.nassump = ks_p.nassump :=
                        hsi_m.frame.nassump.trans hframe_p.nassump.symm
                      refine wp_join0
                        (fun mEx => K2SolveMem E kPtr km h hp Rtail mEx) ?_ ?_
                      · intro _ mEx hmEx; rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i _ _ hst_eq' _ hmEx'
                            rw [hst_eq', k2_solve_hdr_set_status] at hmEx'
                            exact hfin 0#64 fuel_m { km with status := 0#32 } _
                              (kittenSetStatus_preserves_inv hsi_m.inv 0#32)
                              hmv_m (kittenTrailSynced_cast hsi_m.sync) hfuel_m
                              (K2SolveFrame.trans hsi_m.frame
                                ⟨rfl, k2_tailEq_set_hdr _ _ _ _ _, rfl, rfl, rfl⟩)
                              (Or.inl rfl) (fun h0 => absurd h0 hno_inc)
                              (fun h0 => absurd h0 (by decide)) hmEx'
                      · intro Jex hJex
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              k2_solve_confl_lvl0 E P ks0 h hfin hno_inc confl_m
                                km fuel_m hsi_m hmv_m
                          · ftactic =>
                              have hfuel_pos : 0 < fuel_m.toNat := by
                                have h0 :
                                    BitVec.toNat (0 : BitVec 64) < fuel_m.toNat :=
                                  by assumption
                                simpa using h0
                              have hfuel_sub :
                                  (fuel_m - 1#64).toNat = fuel_m.toNat - 1 := by
                                bv_omega
                              have hfuel_le1 :
                                  (fuel_m - 1#64).toNat ≤ h.fuel.toNat := by
                                omega
                              have hconfl_ne : confl_m ≠ 0xFFFFFFFF#32 := by
                                assumption
                              have hlvl_ne0 : km.lvl ≠ 0#32 := by assumption
                              exact k2_solve_confl_analyze_wp hAna hProp hE hfin
                                hno_inc hconfl_ne hlvl_ne0 hfuel_le1 hfuel_sub
                                hfuel_pos hsi_m hmv_m hm_l ih_m
                          · ftactic =>
                              have hfuel_pos : 0 < fuel_m.toNat := by
                                have h0 :
                                    BitVec.toNat (0 : BitVec 64) < fuel_m.toNat :=
                                  by assumption
                                simpa using h0
                              have hfuel_sub :
                                  (fuel_m - 1#64).toNat = fuel_m.toNat - 1 := by
                                bv_omega
                              have hfuel_le1 :
                                  (fuel_m - 1#64).toNat ≤ h.fuel.toNat := by
                                omega
                              have hconfl_ff : confl_m = 0xFFFFFFFF#32 := by
                                assumption
                              let PickInv := fun (p : BitVec 32) (mv : Mem 64) =>
                                (p = 0xFFFFFFFF#32 ∨
                                  (p.toNat < km.nv.toNat ∧
                                    km.vals[2 * p.toNat]?.getD 0#8 = 0#8)) ∧
                                K2SolveMem E kPtr km h hp Rtail mv
                              refine wp_join_state (ts := [i32])
                                (α := BitVec 32) (fun x => (x, ()))
                                (fun _ m_b =>
                                  (∀ a ∈ kittenAssumpLits km,
                                    km.vals[a]? = some 1#8) ∧
                                  K2SolveMem E kPtr km h hp Rtail m_b) ?_ ?_
                              · intro _ _ m_b ⟨hall_ass_mem, hm_b⟩
                                rw [Blocks.get_here]
                                k2_solve_pick_decide hAssign hProp E kPtr
                                  h hp Rtail hE hfin hno_inc km fuel_m
                                  hfuel_le1 hfuel_sub hfuel_pos hsi_m hmv_m hsh_m
                                  hcl_m hnv_eq_p PickInv hall_ass_mem hm_b ih_m
                              · intro J_as hJ_as
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact k2_solve_assump_loop_wp hAssign hProp
                                        hE hfin hno_inc hconfl_ff hfuel_le1
                                        hfuel_sub hfuel_pos hsi_m hmv_m hsh_m
                                        hcl_m hna_eq_p hm_l ih_m hJ_as
                                  · ftactic =>
                                      have hna0 : km.nassump.toNat = 0 := by
                                        have h0 : ¬ (BitVec.toNat (0 : BitVec 32)
                                            < (kittenHdrWords ks_p)[60 / 4].toNat)
                                            := by assumption
                                        change ¬ (0 < ks_p.nassump.toNat) at h0
                                        rw [hna_eq_p]; omega
                                      have hall_nil : ∀ a ∈ kittenAssumpLits km,
                                          km.vals[a]? = some 1#8 := by
                                        intro a ha; unfold kittenAssumpLits at ha
                                        rw [hna0] at ha; simp at ha
                                      exact ⟨hall_nil, hm_l⟩
                          · ftactic => exact hm_l
                          · ftactic => exact hm_l

/-! ## 3. Public `kittenSolveSpec` Wrapper -/

private theorem kitten_solve_workMem_in (h : FullHdr) (hp : BitVec 64) (avail : Nat)
    (gu scr : List (BitVec 32)) (R : Mem 64 → Prop) :
    (Eq (h.At hp) ⋆ kittenWorkMem h hp avail gu scr ⋆ R) =
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆
        (region (hp + 1152#64) (h.glue_used.toNat - (hp.toNat + 1152)) ⋆
          array (t := i32) h.glue_used gu ⋆
          region (h.glue_used + 256#64) (h.scratch_buf.toNat - (h.glue_used.toNat + 256)) ⋆
          region (h.scratch_buf + BitVec.ofNat 64 (4 * h.scratch_cap.toNat))
            ((hp.toNat + avail) - (h.scratch_buf.toNat + 4 * h.scratch_cap.toNat)) ⋆ R)) := by
  unfold kittenWorkMem
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

/-- Public `kittenSolveSpec` `Func.wp` theorem derived directly from `kitten_solve_full_wp`. -/
public theorem kitten_solve_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hBt : Γ.Has "kitten_backtrack" kittenBacktrackSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hProp : Γ.Has "kitten_propagate" kittenPropagateSpec)
    (hAna : Γ.Has "kitten_analyze" kittenAnalyzeSpec) :
    ∀ args m Q X, kittenSolveSpec args m Q X → Func.wp Γ kitten_solve_body args m Q X := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m Q X ⟨h, avail, maxV, nv, P, gu, scr, R, hlive, hm, hQ⟩
  let Rwork :=
    region (hp + 1152#64) (h.glue_used.toNat - (hp.toNat + 1152)) ⋆
    array (t := i32) h.glue_used gu ⋆
    region (h.glue_used + 256#64) (h.scratch_buf.toNat - (h.glue_used.toNat + 256)) ⋆
    region (h.scratch_buf + BitVec.ofNat 64 (4 * h.scratch_cap.toNat))
      ((hp.toNat + avail) - (h.scratch_buf.toNat + 4 * h.scratch_cap.toNat)) ⋆ R
  have hm1 : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ Rwork) m := by
    rwa [kitten_solve_workMem_in] at hm
  refine kitten_solve_full_wp Γ hMaxV hBt hAssign hProp hAna hp tick_lim P h scr Rwork m Q X
    ⟨hlive.hdrOk.scr_ge, hlive.hdrOk.scratch_cap_lt, hlive.scr_len, hlive.inv⟩ hm1 ?_
  intro r fuel' scr' m' hpost hm'
  have hm_out : (Eq ({ h with fuel := fuel' }.At hp) ⋆
      kittenWorkMem { h with fuel := fuel' } hp avail gu scr' ⋆ R) m' := by
    rw [kitten_solve_workMem_in]
    exact hm'
  refine hQ r fuel' scr' m' (kittenHdrOk_with_fuel hlive.hdrOk fuel')
    hpost.scr_len hpost.fuel_le hpost.res_dom ?_ ?_ hm_out
  · intro h20 β hP
    apply hpost.unsat_ok h20 β hP
    have hna0 :
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nassump = 0#32 :=
      hpost.nassump_eq.trans hlive.nassump_zero
    have heq_nil :
        kittenAssumpLits (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') =
          [] := by
      unfold kittenAssumpLits; rw [hna0]; rfl
    rw [heq_nil]
    simp [unitsCnf]
  · intro hinc
    exact hpost.incons_det ⟨hlive.lvl_zero, hinc⟩

/-- Public `kittenSolveFullSpec` `Func.wp` theorem derived directly from `kitten_solve_full_wp`. -/
public theorem kitten_solve_full_wp_spec (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hBt : Γ.Has "kitten_backtrack" kittenBacktrackSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hProp : Γ.Has "kitten_propagate" kittenPropagateSpec)
    (hAna : Γ.Has "kitten_analyze" kittenAnalyzeSpec) :
    ∀ args m Q X, kittenSolveFullSpec args m Q X → Func.wp Γ kitten_solve_body args m Q X := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m Q X ⟨P, h, scr, R, hpre, hm, hQ⟩
  exact kitten_solve_full_wp Γ hMaxV hBt hAssign hProp hAna hp tick_lim P h scr R m Q X hpre hm hQ

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
