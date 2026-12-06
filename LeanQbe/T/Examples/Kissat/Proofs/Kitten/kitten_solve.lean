/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_record_inconsistent_cid
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_analyze
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_compute_failing_cid
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_solve
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Base
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1FlipHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Solve
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2SolvePrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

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
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. Extracted Pick-Loop WP Lemmas & Decision Helpers -/

private def k2ArgVal {t : Ty} : Arg Val t → Val t
  | .imm v => v
  | .var v => v

private theorem k2_assign_lvl_inc_pre {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks) (hup : K2LvlUpper ks) :
    let ks_l := { ks with lvl := ks.lvl + 1#32 }
    KittenInv E.cap P ks_l ∧ KittenTrailSynced ks_l ∧ ks_l.lvl ≠ 0#32 ∧
    (∀ i < ks_l.trl_end.toNat,
      ks_l.lvlArr[(ks_l.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32 ≠ ks_l.lvl) := by
  intro ks_l
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hmE := (kittenSub_effV_bounds hE).2.1
  have hle_te := k2_lvl_le_nassump_add_trl_end hinv hup
  have hnv := hcl.nv_le; have hna := hcl.nassump_le; have hte := hinv.assign.trl_end_le
  have hlvl1 : (ks.lvl + 1#32).toNat = ks.lvl.toNat + 1 := by bv_omega
  have hne0 : ks.lvl + 1#32 ≠ 0#32 := by grind
  have hinv_l := k2_inv_set_lvl hinv (ks.lvl + 1#32) fun w hw => by
    change (ks.lvlArr[w]?.getD 0#32).toNat ≤ (ks.lvl + 1#32).toNat
    rw [hlvl1]; have := hinv.assign.trl_lvl_le w hw; omega
  refine ⟨hinv_l, kittenTrailSynced_cast hsync, hne0, fun i hi heq => ?_⟩
  have hte_l : ks.trl_end.toNat ≤ ks.trl.length := by rw [hsh.trl_len]; omega
  have hli := hinv.assign.trl_lt _ (kitten_mem_trailLits_of_lt hi hte_l)
  have hle := hinv.assign.trl_lvl_le ((ks.trl[i]?.getD 0#32).toNat / 2) (by omega)
  have hcon := congrArg BitVec.toNat heq; dsimp only [ks_l] at hcon; rw [hlvl1] at hcon; omega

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

private theorem k2_solve_confl_lvl0_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRecIncons : Γ.Has "kitten_record_inconsistent_cid" kittenRecordInconsistentCidSpec)
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 km : KittenState} {kPtr : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {confl_m : BitVec 32}
    {fuel_m : BitVec 64} {m_f : Mem 64}
    (hE : E.Valid)
    (hfin : ∀ (r fuel' : BitVec 64) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → KittenTrailSynced ks' →
      fuel'.toNat ≤ h.fuel.toNat → K2SolveFrame E.cap ks0 ks' →
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32 → r = 20#64) →
      (r = 20#64 → ∀ β, P β → ¬ (unitsCnf (kittenAssumpLits ks')).Sat β) →
      K2SolveMem E kPtr ks' { h with fuel := fuel' } hp Rtail m' → Q (r, ()) m')
    (hno_inc : ¬ (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32))
    (hconfl_ne : confl_m ≠ 0xFFFFFFFF#32) (hlvl0_m : km.lvl = 0#32)
    (hfuel_le1 : (fuel_m - 1#64).toNat ≤ h.fuel.toNat)
    (hsi_m : K2SolveLoopInv E.cap P ks0 km confl_m) (hmv_m : km.max_v = E.mv32)
    (hm_f : K2SolveMem E kPtr km { h with fuel := fuel_m - 1#64 } hp Rtail m_f) :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := [i32]) "kitten_record_inconsistent_cid"
        (Arg.var kPtr, Arg.var confl_m, ()) fun p_334 =>
      Expr.store (t := i32) (Arg.var p_334.fst)
        (Arg.var (kPtr + BitVec.ofNat 64 26 * 4, ()).fst)
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 6, ()) }
          fun p_335 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p_335.fst, Arg.imm 4, ()) } fun p_336 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var kPtr, Arg.var p_336.fst, ()) } fun p_337 =>
        Expr.store (t := i32) (Arg.imm 1) (Arg.var p_337.fst)
          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 18, ()) }
            fun p_338 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p_338.fst, Arg.imm 4, ()) } fun p_339 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var kPtr, Arg.var p_339.fst, ()) } fun p_340 =>
          Expr.store (t := i32) (Arg.imm 20) (Arg.var p_340.fst)
            (Expr.ret (Arg.imm 20, ()))))) m_f := by
  obtain ⟨hc_lt, hc_fals⟩ := hsi_m.confl_ok hconfl_ne
  have huns := kitten_conflict_unsat_lvl0 hsi_m.inv hlvl0_m hc_lt hc_fals
  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hRecIncons
  refine ⟨E, P, km, Eq ({ h with fuel := fuel_m - 1#64 }.At hp) ⋆ Rtail,
    hE, hsi_m.inv, hsi_m.sync, hmv_m, hlvl0_m, Or.inr hc_lt, fun _ => hc_fals,
    by rw [kittenMem_eq_solve]; exact hm_f,
    fun fcid ks1 m1 hinv1 hsync1 htail1 hnv1 _ hna1 has1 _ hneq1 hfcid1 hm1 => ?_⟩
  have hmv1 : ks1.max_v = E.mv32 := htail1.2.1.trans hmv_m
  have hsh1 := kittenInv_shapes_at hE hinv1 hmv1
  have hkh1 : (kittenHdrWords ks1).length = 32 := kittenHdrWords_length hsh1.hdrTail_len
  rw [kittenMem_eq_solve] at hm1
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i _ _ hfc_eq _ _ _ _ hinc_eq _ _ _ _ hst_eq _ hm2
      let ks2 : KittenState :=
        { ks1 with hdrTail := ks1.hdrTail.set 1 fcid, incons := 1#32, status := 20#32 }
      have hhdr2 :
          (((kittenHdrWords ks1).set (104 / 4) fcid).set (24 / 4) 1#32).set (72 / 4) 20#32 =
            kittenHdrWords ks2 := rfl
      rw [hst_eq, hinc_eq, hfc_eq, hhdr2] at hm2
      have hinv2 : KittenInv E.cap P ks2 :=
        kittenSetStatus_preserves_inv
          (kittenSetIncons_preserves_inv (k2_inv_set_fail_cid hinv1 hfcid1) huns) 20#32
      have hframe2 : K2SolveFrame E.cap ks0 ks2 :=
        K2SolveFrame.trans hsi_m.frame
          ⟨hnv1, kittenTailEq_trans htail1
            (kittenTailEq_trans (k2_tailEq_set_fail_cid fcid)
              (k2_tailEq_set_hdr _ _ _ _ _)),
           hna1, has1, hneq1⟩
      exact hfin 20#64 (fuel_m - 1#64) ks2 _ hinv2 hmv1 (kittenTrailSynced_cast hsync1) hfuel_le1
        hframe2 (Or.inr (Or.inr rfl)) (fun h0 => absurd h0 hno_inc)
        (fun _ β hP _ => huns β hP) hm2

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
  obtain ⟨iw, hiw, hiw_lvl⟩ := hsi_m.topne hconfl_ne hlvl_pos
  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hAna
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
        obtain ⟨hinv_a, hsync_a, hframe_a, hup_a, htop_a, hab_a, hlate_a⟩ :=
          k2_solveLoopInv_of_analyze hsi_m.inv hsi_m.sync hsi_m.frame
            hsi_m.lvlup hsi_m.assumpBelow hsi_m.late hpost_a
        apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hProp
        refine ⟨E, P, ks_a, Eq (h.At hp) ⋆ Rtail,
          ⟨hE, hinv_a, hmv_a, hsync_a⟩,
          by rw [kittenMem_eq_solve]; exact hm_a,
          fun confl_p2 ks_p2 m_p2 hpost_p2 hm_p2 => ?_⟩
        rw [kittenMem_eq_solve] at hm_p2
        sym =>
          fsteps_nogrp
          ftactic =>
            exact ih_m (confl_p2, ks_p2, fuel_m - 1#64) m_p2
              (by dsimp only; rw [hfuel_sub]; omega)
              ⟨hfuel_le1, k2_solveLoopInv_of_propagate hinv_a hsync_a hframe_a hup_a
                htop_a hab_a hlate_a hpost_p2, hm_p2⟩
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
    (hCompFail : Γ.Has "kitten_compute_failing_cid" kittenComputeFailingCidSpec)
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 km : KittenState} {kPtr : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {na : BitVec 32}
    {fuel_m : BitVec 64} {m_l : Mem 64}
    {afterAssump : Tup Val [i32] → Expr Val Cont [i64]}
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
    (hsi_m : K2SolveLoopInv E.cap P ks0 km 0xFFFFFFFF#32)
    (hmv_m : km.max_v = E.mv32) (hna_eq : km.nassump = na)
    (hm_l : K2SolveMem E kPtr km h hp Rtail m_l)
    (hAfter : ∀ (dec_lit : BitVec 32) (ks_a : KittenState) (m_a : Mem 64),
      K2SolveLoopInv E.cap P ks0 ks_a 0xFFFFFFFF#32 →
      ks_a.max_v = E.mv32 →
      ((dec_lit = 0xFFFFFFFF#32 ∧ ks_a.nassump.toNat ≤ ks_a.lvl.toNat) ∨
       (dec_lit ≠ 0xFFFFFFFF#32 ∧ ks_a.lvl.toNat < ks_a.nassump.toNat ∧
        dec_lit = ks_a.assump[ks_a.lvl.toNat]?.getD 0#32 ∧
        dec_lit.toNat < 2 * ks_a.nv.toNat ∧ ks_a.vals[dec_lit.toNat]? = some 0#8)) →
      K2SolveMem E kPtr ks_a h hp Rtail m_a →
      wp Γ Q X (afterAssump (dec_lit, ())) m_a) :
    wp Γ Q X
      (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons afterAssump Blocks.nil) fun Js_476 =>
        Expr.group (sig := [[]])
          (fun Js_477 => Blocks.cons (fun _ =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 2, ()) }
              fun p_479 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_479.fst, Arg.imm 4, ()) } fun p_480 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var kPtr, Arg.var p_480.fst, ()) } fun p_481 =>
            Expr.load i32 (Arg.var p_481.fst) fun ld_482 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                args := (Arg.var ld_482, Arg.var na, ()) } fun p_483 =>
            Expr.jnz (Arg.var p_483.fst)
              (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 2, ()) }
                fun p_484 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_484.fst, Arg.imm 4, ()) } fun p_485 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var kPtr, Arg.var p_485.fst, ()) } fun p_486 =>
              Expr.load i32 (Arg.var p_486.fst) fun ld_487 =>
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_487, ()) }
                fun p_488 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_488.fst, Arg.imm 4, ()) } fun p_489 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oAssump)),
                    Arg.var p_489.fst, ()) } fun p_490 =>
              Expr.load i32 (Arg.var p_490.fst) fun ld_491 =>
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_491, ()) }
                fun p_492 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)),
                    Arg.var p_492.fst, ()) } fun p_493 =>
              Expr.load i8 (Arg.var p_493.fst) fun ld_494 =>
              Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 2, ()) }
                fun p_495 =>
              Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld_494, ()) }
                fun p_496 =>
              Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_495.fst, ()) }
                fun p_497 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                  args := (Arg.var p_496.fst, Arg.var p_497.fst, ()) } fun p_498 =>
              Expr.jnz (Arg.var p_498.fst)
                (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 26, ()) }
                  fun p_499 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_499.fst, Arg.imm 4, ()) } fun p_500 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var kPtr, Arg.var p_500.fst, ()) } fun p_501 =>
                Expr.call (as := [i64, i32]) (bs := [i32]) "kitten_compute_failing_cid"
                  (Arg.var kPtr, Arg.var ld_491, ()) fun p_502 =>
                Expr.store (t := i32) (Arg.var p_502.fst) (Arg.var p_501.fst)
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var hp, Arg.imm 168, ()) } fun p_503 =>
                  Expr.store (t := i64) (Arg.var (fuel_m - 1#64)) (Arg.var p_503.fst)
                    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 18, ()) }
                      fun p_504 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_504.fst, Arg.imm 4, ()) } fun p_505 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var kPtr, Arg.var p_505.fst, ()) } fun p_506 =>
                    Expr.store (t := i32) (Arg.imm 20) (Arg.var p_506.fst)
                      (Expr.ret (Arg.imm 20, ())))))
                (Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1, ()) }
                  fun p_507 =>
                Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld_494, ()) }
                  fun p_508 =>
                Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_507.fst, ()) }
                  fun p_509 =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                    args := (Arg.var p_508.fst, Arg.var p_509.fst, ()) } fun p_510 =>
                Expr.jnz (Arg.var p_510.fst)
                  (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 2, ()) }
                    fun p_511 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_511.fst, Arg.imm 4, ()) } fun p_512 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var kPtr, Arg.var p_512.fst, ()) } fun p_513 =>
                  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 2, ()) }
                    fun p_514 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_514.fst, Arg.imm 4, ()) } fun p_515 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var kPtr, Arg.var p_515.fst, ()) } fun p_516 =>
                  Expr.load i32 (Arg.var p_516.fst) fun ld_517 =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var ld_517, Arg.imm 1, ()) } fun p_518 =>
                  Expr.store (t := i32) (Arg.var p_518.fst) (Arg.var p_513.fst)
                    (Expr.jump Js_477.fst ()))
                  (Expr.jump Js_476.fst (Arg.var ld_491, ()))))
              (Expr.jump Js_476.fst (Arg.imm 4294967295, ()))) Blocks.nil)
          fun Js_519 => Expr.jump Js_519.fst ()) m_l := by
  refine wp_while_break_state (brkTs := [i32]) (lpTs := [])
    (β := BitVec 32 × KittenState) (fun bst => (bst.1, ()))
    (fun bst m_b =>
      K2SolveLoopInv E.cap P ks0 bst.2 0xFFFFFFFF#32 ∧ bst.2.max_v = E.mv32 ∧
      ((bst.1 = 0xFFFFFFFF#32 ∧ bst.2.nassump.toNat ≤ bst.2.lvl.toNat) ∨
       (bst.1 ≠ 0xFFFFFFFF#32 ∧ bst.2.lvl.toNat < bst.2.nassump.toNat ∧
        bst.1 = bst.2.assump[bst.2.lvl.toNat]?.getD 0#32 ∧
        bst.1.toNat < 2 * bst.2.nv.toNat ∧ bst.2.vals[bst.1.toNat]? = some 0#8)) ∧
      K2SolveMem E kPtr bst.2 h hp Rtail m_b)
    (α := KittenState) (fun _ => ()) (fun st => na.toNat - st.lvl.toNat)
    (fun st m_a =>
      K2SolveLoopInv E.cap P ks0 st 0xFFFFFFFF#32 ∧ st.max_v = E.mv32 ∧
      st.nassump = na ∧ K2SolveMem E kPtr st h hp Rtail m_a) ?_ ?_ ?_
  · rintro _ ⟨dec_lit, ks_a⟩ m_a ⟨hsi_a, hmv_a, hdec, hm_a⟩
    rw [Blocks.get_here]
    exact hAfter dec_lit ks_a m_a hsi_a hmv_a hdec hm_a
  · rintro B L0 ks m_a hB hL ⟨hsi, hmv, hna, hm_a⟩
    rw [Blocks.get_here]; dsimp only at hsi hmv hna hm_a ⊢
    have hsh := kittenInv_shapes_at hE hsi.inv hmv
    have hcl := kittenInv_clauses_at hE hsi.inv hmv
    have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hlvl_lt : ks.lvl.toNat < ks.nassump.toNat := by rw [hna]; exact (by assumption)
          have hna_le := hcl.nassump_le; have hnv_le := hcl.nv_le
          have hmE := (kittenSub_effV_bounds hE).2.1
          have hlvl_as : ks.lvl.toNat < ks.assump.length := by rw [hsh.assump_len]; omega
          have hlvl_as' : ((kittenHdrWords ks)[8 / 4]'(by rw [hkh]; decide)).toNat <
              ks.assump.length := hlvl_as
          let alit := ks.assump[ks.lvl.toNat]'hlvl_as
          have halit_eq : ks.assump[ks.lvl.toNat]?.getD 0#32 = alit := by
            rw [List.getElem?_eq_getElem hlvl_as, Option.getD_some]
          have halit_lt : alit.toNat < 2 * ks.nv.toNat := by
            rw [← halit_eq]; exact hcl.assump_ok ks.lvl.toNat hlvl_lt
          have halit_vl : alit.toNat < ks.vals.length := by rw [hsh.vals_len]; omega
          have halit_vl' :
              (ks.assump[((kittenHdrWords ks)[8 / 4]'(by rw [hkh]; decide)).toNat]'
                hlvl_as').toNat < ks.vals.length := halit_vl
          have hlvl1 : (ks.lvl + 1#32).toNat = ks.lvl.toNat + 1 := by bv_omega
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hav2 : ks.vals[alit.toNat]'halit_vl = 2#8 :=
                  k1_u8_of_sw32 (by decide) (by assumption)
                have hav2_lit : ks.vals[alit.toNat]? = some 2#8 := by
                  rw [List.getElem?_eq_getElem halit_vl, hav2]
                have hav2' : ks.vals[(ks.assump[ks.lvl.toNat]?.getD 0#32).toNat]? = some 2#8 := by
                  rw [halit_eq]; exact hav2_lit
                apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hCompFail
                refine ⟨E, P, ks, Eq (h.At hp) ⋆ Rtail,
                  hE, hsi.inv, hsi.sync, hmv, Or.inr halit_lt, fun _ => hav2_lit,
                  by rw [kittenMem_eq_solve]; exact hm_a,
                  fun fcid ks1 m1 hinv1 hsync1 htail1 hnv1 _ hna1 has1 _ hneq1 hfcid1 hm1 => ?_⟩
                have hmv1 : ks1.max_v = E.mv32 := htail1.2.1.trans hmv
                have hsh1 := kittenInv_shapes_at hE hinv1 hmv1
                have hkh1 : (kittenHdrWords ks1).length = 32 :=
                  kittenHdrWords_length hsh1.hdrTail_len
                rw [kittenMem_eq_solve] at hm1
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i _ _ hfc_eq _ _ _ _ _ _ hst_eq _ hm2
                    let ks2 : KittenState :=
                      { ks1 with hdrTail := ks1.hdrTail.set 1 fcid, status := 20#32 }
                    have hhdr2 :
                        ((kittenHdrWords ks1).set (104 / 4) fcid).set (72 / 4) 20#32 =
                          kittenHdrWords ks2 := rfl
                    rw [hst_eq, hfc_eq, hhdr2] at hm2
                    have hinv2 : KittenInv E.cap P ks2 :=
                      kittenSetStatus_preserves_inv (k2_inv_set_fail_cid hinv1 hfcid1) 20#32
                    have hframe2 : K2SolveFrame E.cap ks0 ks2 :=
                      K2SolveFrame.trans hsi.frame
                        ⟨hnv1, kittenTailEq_trans htail1
                          (kittenTailEq_trans (k2_tailEq_set_fail_cid fcid)
                            (k2_tailEq_set_hdr _ _ _ _ _)),
                         hna1, has1, hneq1⟩
                    have hass_eq : kittenAssumpLits ks2 = kittenAssumpLits ks := by
                      unfold kittenAssumpLits; dsimp only [ks2]; rw [hna1, has1]
                    exact hfin 20#64 (fuel_m - 1#64) ks2 _ hinv2 hmv1
                      (kittenTrailSynced_cast hsync1) hfuel_le1 hframe2 (Or.inr (Or.inr rfl))
                      (fun h0 => absurd h0 hno_inc)
                      (fun _ β hP hsat => by
                        rw [hass_eq] at hsat
                        exact k2_allDecisionsInAssumps_of_late hsi.inv hsi.sync hsi.late
                          hlvl_lt hav2' β hP hsat) hm2
            · ftactic =>
                rename_i _ _ hlvl_eq' _ hm_inc
                rw [hlvl_eq', k2_solve_hdr_set_lvl] at hm_inc
                have hav1 : ks.vals[alit.toNat]'halit_vl = 1#8 :=
                  k1_u8_of_sw32 (by decide) (by assumption)
                have hav1' : ks.vals[(ks.assump[ks.lvl.toNat]?.getD 0#32).toNat]? = some 1#8 := by
                  rw [halit_eq, List.getElem?_eq_getElem halit_vl, hav1]
                have hsi' := k2_inc_lvl_sat_preserves hE.1 hsi.inv hsi.sync hsi.frame
                  hsi.assumpBelow hsi.late hlvl_lt hav1'
                exact hL { ks with lvl := ks.lvl + 1#32 } _
                  (by dsimp only; rw [hlvl1, ← hna]; omega)
                  ⟨hsi', hmv, hna, hm_inc⟩
            · ftactic =>
                have hne2 : ks.vals[alit.toNat]'halit_vl ≠ 2#8 :=
                  k1_u8_ne_of_sw32 (by decide) (by assumption)
                have hne1 : ks.vals[alit.toNat]'halit_vl ≠ 1#8 :=
                  k1_u8_ne_of_sw32 (by decide) (by assumption)
                have hav0 : ks.vals[alit.toNat]? = some 0#8 := by
                  have hdom := hsi.inv.assign.vals_dom alit.toNat halit_lt
                  rw [List.getElem?_eq_getElem halit_vl, Option.getD_some] at hdom
                  rcases hdom with h0 | h1 | h2
                  · rw [List.getElem?_eq_getElem halit_vl, h0]
                  · exact absurd h1 hne1
                  · exact absurd h2 hne2
                have halit_ne : alit ≠ 0xFFFFFFFF#32 := by
                  intro heq; rw [heq] at halit_lt
                  have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
                  omega
                exact hB (alit, ks) m_a
                  ⟨hsi, hmv, Or.inr ⟨halit_ne, hlvl_lt, halit_eq.symm, halit_lt, hav0⟩, hm_a⟩
      · ftactic =>
          have hge : ks.nassump.toNat ≤ ks.lvl.toNat := by
            have hnot : ¬ (ks.lvl.toNat < na.toNat) := by assumption
            rw [← hna] at hnot; omega
          exact hB (0xFFFFFFFF#32, ks) m_a ⟨hsi, hmv, Or.inl ⟨rfl, hge⟩, hm_a⟩
  · intro _ L0 _ hL0
    exact wp_jump_state (proj := fun _ : KittenState => ()) km rfl
      (hL0 km m_l ⟨hsi_m, hmv_m, hna_eq, hm_l⟩)

private theorem k2_solve_decide_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hProp : Γ.Has "kitten_propagate" kittenPropagateSpec)
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 km : KittenState} {kPtr : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {pick3 phase : BitVec 32}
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
    (hsi_m : K2SolveLoopInv E.cap P ks0 km 0xFFFFFFFF#32) (hmv_m : km.max_v = E.mv32)
    (hsh_m : km.ShapesOk E) (hnv_m : km.nv.toNat ≤ E.effV)
    (hge : km.nassump.toNat ≤ km.lvl.toNat)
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
        rename_i _ _ hqs_eq' _ hm_qs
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
        have hph_lt : ph.toNat < 2 := by dsimp only [ph]; grind
        have hmE := (kittenSub_effV_bounds hE).2.1
        have hlit_d := k2_bv32_shl1_or_bit hpk_lt hnv_m hmE hph_lt
        have hlit_0 : ks_l.vals[lit_d.toNat]? = some 0#8 := by
          rcases (by omega : ph.toNat = 0 ∨ ph.toNat = 1) with h0 | h1
          · rw [hlit_d.1, h0, Nat.add_zero]
            exact k2_vals_some hsh_m (by omega) hpk_val
          · have hxor : 2 * pick3.toNat + 1 = (2 * pick3.toNat) ^^^ 1 := by
              rcases k1_nat_xor1_cases (2 * pick3.toNat) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
            rw [hlit_d.1, h1, hxor]
            exact k2_vals_some hsh_m (by omega)
              (kitten_vals_xor1_zero hsi_m.inv (by omega) hpk_val)
        obtain ⟨_h1, hte_lt, hinv_d, hsync_d, hframe_d, hup_d, htop_d, hab_d, hlate_d⟩ :=
          k2_solve_decide_prep hE hsi_m.inv hmv_m hsi_m.sync
            hsi_m.frame hsi_m.lvlup hsi_m.assumpBelow hsi_m.late (phase := phase)
            hpk_lt hpk_val hge
        rw [hph_eq] at hinv_d hsync_d hframe_d hup_d htop_d hab_d hlate_d
        have hinv_q := k2_inv_set_qsearch hsi_m.inv pick3
        obtain ⟨hinv_l, hsync_l, hlvl_ne0, hdec_l⟩ :=
          k2_assign_lvl_inc_pre hE hinv_q hmv_m (kittenTrailSynced_cast hsi_m.sync) hsi_m.lvlup
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i _ _ hlvl_eq' _ hm_d
            subst hqs_eq'
            have hhdr_d :
                ((kittenHdrWords km).set (36 / 4) pick3).set (8 / 4)
                  (((kittenHdrWords km).set (36 / 4) pick3)[2] + 1#32) =
                  kittenHdrWords ks_l := rfl
            rw [hlvl_eq', hhdr_d] at hm_d
            apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hAssign
            refine ⟨E, P, ks_l, Eq (h.At hp) ⋆ Rtail,
              hE, hinv_l, hsync_l, hmv_m, hlit_d.2, hte_lt, hlit_0,
              fun h0 => absurd h0 hlvl_ne0, fun _ _ => hdec_l, Or.inl rfl,
              by rw [kittenMem_eq_solve]; exact hm_d, fun ksA mA hpost_a hmA => ?_⟩
            have hksA : ksA = kittenAssignStep ks_l lit_d 0xFFFFFFFF#32 :=
              hpost_a.step_non_lvl0 (Or.inr rfl)
            subst hksA
            apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hProp
            refine ⟨E, P, kittenAssignStep ks_l lit_d 0xFFFFFFFF#32,
              Eq (h.At hp) ⋆ Rtail, ⟨hE, hinv_d, hmv_m, hsync_d⟩, hmA,
              fun confl_p2 ks_p2 m_p2 hpost_p2 hm_p2 => ?_⟩
            rw [kittenMem_eq_solve] at hm_p2
            sym =>
              fsteps_nogrp
              ftactic =>
                exact ih_m (confl_p2, ks_p2, fuel_m - 1#64) m_p2
                  (by dsimp only; rw [hfuel_sub]; omega)
                  ⟨hfuel_le1, k2_solveLoopInv_of_propagate hinv_d hsync_d hframe_d hup_d
                    htop_d hab_d hlate_d hpost_p2, hm_p2⟩

local macro "k2_solve_pick_decide" hAssign:ident hProp:ident E:ident
    kPtr:ident h:ident hp:ident Rtail:ident hE:ident hfin:ident hno_inc:ident
    km:ident hfuel_le1:ident hfuel_sub:ident hfuel_pos:ident
    hsi_m:ident hmv_m:ident hsh_m:ident hcl_m:ident hnv_eq_p:ident
    PickInv:ident hge:ident hm_b:ident ih_m:ident : tactic =>
  `(tactic| (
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
          $hfuel_sub $hfuel_pos $hsi_m $hmv_m $hsh_m hnv_m $hge hpick3 hm_v3 $ih_m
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

private theorem k2_maxv_spec_elim {cap : BitVec 64} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (h : Q (BitVec.ofNat 64 (kittenMaxVars cap.toNat), ()) m) :
    kittenMaxVarsSpec (cap, ()) m Q X := h

private theorem k2s_ptr_cloff_bv (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64
        ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32 +
          (E.mv32 >>> (1 : Nat)) + (E.mc32 <<< (2 : Nat))) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClOff) :=
  k2s_ptr_cloff kPtr hE

private theorem k2s_ptr_arena_bv (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.ofNat 64 (4 * E.oWTail) +
        BitVec.setWidth 64 ((3 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oArena) :=
  k2s_ptr_arena kPtr hE

/-- Full-strength `FullMem`-free `Func.wp` proof for `kitten_solve`. -/
public theorem kitten_solve_full_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hRecIncons : Γ.Has "kitten_record_inconsistent_cid" kittenRecordInconsistentCidSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hProp : Γ.Has "kitten_propagate" kittenPropagateSpec)
    (hAna : Γ.Has "kitten_analyze" kittenAnalyzeSpec)
    (hCompFail : Γ.Has "kitten_compute_failing_cid" kittenComputeFailingCidSpec) :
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
      apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hMaxV
      refine k2_maxv_spec_elim ?_
      sym =>
        fstep; fstep; fstep
        · fstep
          ftactic =>
            exfalso
            have hmv0' :
                BitVec.setWidth 32 (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)) =
                  0#32 := by assumption
            rw [hmv_eq] at hmv0'
            have h0 := congrArg BitVec.toNat hmv0'
            rw [kittenLayout_mv32_toNat hL, show (0#32 : BitVec 32).toNat = 0 from rfl] at h0
            have := hL.1; omega
        · fstep; fstep; fstep; fstep; fstep; fstep; fstep
          ftactic =>
            rw [hmv_eq]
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
                rw [show (kittenHdrWords ks0)[84 / 4] = E.mv32 from hmv0,
                  show (kittenHdrWords ks0)[92 / 4] = E.mc32 from hcl0.max_cl_eq,
                  show (kittenHdrWords ks0)[0] = ks0.nv from rfl,
                  show (kittenHdrWords ks0)[36 / 4] = ks0.qsearch from rfl,
                  k1_ptr_rsn kPtr hE, k1_ptr_qprev kPtr hE,
                  k1_ptr_qstamp kPtr hE, k1_ptr_trl kPtr hE, k1_ptr_flags kPtr hE,
                  k2_ptr_assump kPtr hE, k1_ptr_vals kPtr hE, k2s_ptr_cloff_bv kPtr hE,
                  k2s_ptr_clsz kPtr hE, k2s_ptr_wtail kPtr hE, k2s_ptr_units kPtr hE,
                  k2s_ptr_arena_bv kPtr hE]
                refine k2_solve_v2_prelude_wp hRecIncons hAssign hProp hE hinv0 hmv0 hfin hm0 ?_
                intro tlim confl_p ks_p m_p hno_inc hkh_p hc_ff hframe_p hsi_p hm_p
                clear hMaxV hinv0 hsh0 hcl0 hm0 hkh0
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_while_break_state (brkTs := [i32, i64]) (lpTs := [i32, i64])
                      (β := BitVec 32 × BitVec 64 × KittenState)
                      (fun bst => (bst.1, bst.2.1, ()))
                      (fun bst mEx => bst.2.1.toNat ≤ h.fuel.toNat ∧
                        K2SolveLoopInv E.cap P ks0 bst.2.2 bst.1 ∧
                        K2SolveMem E kPtr bst.2.2 h hp Rtail mEx)
                      (α := BitVec 32 × KittenState × BitVec 64)
                      (fun st => (st.1, st.2.2, ())) (fun st => st.2.2.toNat)
                      (fun st m_l => st.2.2.toNat ≤ h.fuel.toNat ∧
                        K2SolveLoopInv E.cap P ks0 st.2.1 st.1 ∧
                        K2SolveMem E kPtr st.2.1 h hp Rtail m_l) ?_ ?_ ?_
                    · rintro _ ⟨_, fuel_ex, ks_ex⟩ mEx ⟨hfuel_ex, hsi_ex, hmEx⟩
                      dsimp only [K2SolveMem] at hfuel_ex hsi_ex hmEx; rw [Blocks.get_here]
                      have hmv_ex : ks_ex.max_v = E.mv32 := hsi_ex.frame.tail.2.1.trans hmv0
                      have hsh_ex := kittenInv_shapes_at hE hsi_ex.inv hmv_ex
                      have hkh_ex : (kittenHdrWords ks_ex).length = 32 :=
                        kittenHdrWords_length hsh_ex.hdrTail_len
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i _ _ hst_eq' _ hmEx'
                          rw [hst_eq', k2_solve_hdr_set_status] at hmEx'
                          exact hfin 0#64 fuel_ex { ks_ex with status := 0#32 } _
                            (kittenSetStatus_preserves_inv hsi_ex.inv 0#32)
                            hmv_ex (kittenTrailSynced_cast hsi_ex.sync) hfuel_ex
                            (K2SolveFrame.trans hsi_ex.frame
                              ⟨rfl, k2_tailEq_set_hdr _ _ _ _ _, rfl, rfl, rfl⟩)
                            (Or.inl rfl) (fun h0 => absurd h0 hno_inc)
                            (fun h0 => absurd h0 (by decide)) hmEx'
                    · rintro B Jm ⟨confl_m, km, fuel_m⟩ m_l hB ih_m ⟨hfuel_m, hsi_m, hm_l⟩
                      dsimp only [K2SolveMem] at hfuel_m hsi_m hm_l; rw [Blocks.get_here]
                      have hmv_m : km.max_v = E.mv32 := hsi_m.frame.tail.2.1.trans hmv0
                      have hsh_m := kittenInv_shapes_at hE hsi_m.inv hmv_m
                      have hcl_m := kittenInv_clauses_at hE hsi_m.inv hmv_m
                      have hkh_m : (kittenHdrWords km).length = 32 :=
                        kittenHdrWords_length hsh_m.hdrTail_len
                      have hna_eq_p : km.nassump = ks_p.nassump :=
                        hsi_m.frame.nassump.trans hframe_p.nassump.symm
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hfuel_pos : 0 < fuel_m.toNat := by
                              have h0 : BitVec.toNat (0 : BitVec 64) < fuel_m.toNat := by assumption
                              simpa using h0
                            have hfuel_sub : (fuel_m - 1#64).toNat = fuel_m.toNat - 1 := by bv_omega
                            have hfuel_le1 : (fuel_m - 1#64).toNat ≤ h.fuel.toNat := by omega
                            have hconfl_ne : confl_m ≠ 0xFFFFFFFF#32 := by assumption
                            have hlvl0_m : km.lvl = 0#32 := by assumption
                            exact k2_solve_confl_lvl0_wp hRecIncons hE hfin hno_inc hconfl_ne
                              hlvl0_m hfuel_le1 hsi_m hmv_m (by assumption)
                        · ftactic =>
                            have hfuel_pos : 0 < fuel_m.toNat := by
                              have h0 : BitVec.toNat (0 : BitVec 64) < fuel_m.toNat := by assumption
                              simpa using h0
                            have hfuel_sub : (fuel_m - 1#64).toNat = fuel_m.toNat - 1 := by bv_omega
                            have hfuel_le1 : (fuel_m - 1#64).toNat ≤ h.fuel.toNat := by omega
                            have hconfl_ne : confl_m ≠ 0xFFFFFFFF#32 := by assumption
                            have hlvl_ne0 : km.lvl ≠ 0#32 := by assumption
                            exact k2_solve_confl_analyze_wp hAna hProp hE hfin
                              hno_inc hconfl_ne hlvl_ne0 hfuel_le1 hfuel_sub
                              hfuel_pos hsi_m hmv_m hm_l ih_m
                        · ftactic =>
                            have hfuel_pos : 0 < fuel_m.toNat := by
                              have h0 : BitVec.toNat (0 : BitVec 64) < fuel_m.toNat := by assumption
                              simpa using h0
                            have hfuel_sub : (fuel_m - 1#64).toNat = fuel_m.toNat - 1 := by bv_omega
                            have hfuel_le1 : (fuel_m - 1#64).toNat ≤ h.fuel.toNat := by omega
                            have hconfl_ff : confl_m = 0xFFFFFFFF#32 := by assumption
                            rw [hconfl_ff] at hsi_m
                            refine k2_solve_assump_loop_wp hCompFail hE hfin hno_inc hfuel_le1
                              hsi_m hmv_m hna_eq_p hm_l
                              fun dec_lit ks_a m_a hsi_a hmv_a hdec hm_a => ?_
                            have hsh_a := kittenInv_shapes_at hE hsi_a.inv hmv_a
                            have hcl_a := kittenInv_clauses_at hE hsi_a.inv hmv_a
                            have hkh_a : (kittenHdrWords ks_a).length = 32 :=
                              kittenHdrWords_length hsh_a.hdrTail_len
                            have hnv_eq_a : ks_a.nv = ks0.nv := hsi_a.frame.nv
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rename_i _ _ hst_eq' _ hm_u
                                  rw [hst_eq', k2_solve_hdr_set_status] at hm_u
                                  exact hfin 10#64 (fuel_m - 1#64) { ks_a with status := 10#32 } _
                                    (kittenSetStatus_preserves_inv hsi_a.inv 10#32) hmv_a
                                    (kittenTrailSynced_cast hsi_a.sync) hfuel_le1
                                    (K2SolveFrame.trans hsi_a.frame
                                      ⟨rfl, k2_tailEq_set_hdr _ _ _ _ _, rfl, rfl, rfl⟩)
                                    (Or.inr (Or.inl rfl)) (fun h0 => absurd h0 hno_inc)
                                    (fun h0 => absurd h0 (by decide)) hm_u
                              · ftactic =>
                                  exact hB (confl_m, fuel_m - 1#64, ks_a) m_a
                                    ⟨hfuel_le1, by rw [hconfl_ff]; exact hsi_a, hm_a⟩
                              · ftactic =>
                                  rename_i _ _ hlvl_eq' _ hm_al
                                  rw [hlvl_eq', k2_solve_hdr_set_lvl] at hm_al
                                  have hdec_ne : dec_lit ≠ 0xFFFFFFFF#32 := by assumption
                                  rcases hdec with ⟨hff, _⟩ | ⟨_, hlvl_lt, hdec_eq, hdec_lt, hdec_0⟩
                                  · exact absurd hff hdec_ne
                                  have hte_lt := kitten_trl_end_lt_of_unassigned hsh_a hcl_a.nv_le
                                    hsi_a.inv.assign hdec_lt (by simp [hdec_0])
                                  let ks_l := { ks_a with lvl := ks_a.lvl + 1#32 }
                                  obtain ⟨hinv_l, hsync_l, hlvl_ne0, hdec_l⟩ :=
                                    k2_assign_lvl_inc_pre hE hsi_a.inv hmv_a hsi_a.sync hsi_a.lvlup
                                  obtain
                                      ⟨hinv_d, hsync_d, hframe_d, hup_d, htop_d, hab_d, hlate_d⟩ :=
                                    k2_decide_step_preserves hE.1 hsi_a.inv hsi_a.sync hsi_a.frame
                                      hsi_a.lvlup hsi_a.assumpBelow hsi_a.late hdec_lt hdec_0
                                      (Or.inl ⟨hlvl_lt, hdec_eq⟩)
                                  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]
                                  apply hAssign
                                  refine ⟨E, P, ks_l, Eq (h.At hp) ⋆ Rtail,
                                    hE, hinv_l, hsync_l, hmv_a, hdec_lt, hte_lt, hdec_0,
                                    fun h0 => absurd h0 hlvl_ne0, fun _ _ => hdec_l, Or.inl rfl,
                                    by rw [kittenMem_eq_solve]; exact hm_al,
                                    fun ksA mA hpost_a hmA => ?_⟩
                                  have hksA : ksA = kittenAssignStep ks_l dec_lit 0xFFFFFFFF#32 :=
                                    hpost_a.step_non_lvl0 (Or.inr rfl)
                                  subst hksA
                                  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]
                                  apply hProp
                                  refine ⟨E, P, kittenAssignStep ks_l dec_lit 0xFFFFFFFF#32,
                                    Eq (h.At hp) ⋆ Rtail, ⟨hE, hinv_d, hmv_a, hsync_d⟩, hmA,
                                    fun confl_p2 ks_p2 m_p2 hpost_p2 hm_p2 => ?_⟩
                                  rw [kittenMem_eq_solve] at hm_p2
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      exact ih_m (confl_p2, ks_p2, fuel_m - 1#64) m_p2
                                        (by dsimp only; rw [hfuel_sub]; omega)
                                        ⟨hfuel_le1, k2_solveLoopInv_of_propagate hinv_d hsync_d
                                          hframe_d hup_d htop_d hab_d hlate_d hpost_p2, hm_p2⟩
                              · ftactic =>
                                  have hdec_ff : dec_lit = 0xFFFFFFFF#32 := by assumption
                                  rcases hdec with ⟨_, hge_a⟩ | ⟨hne, _⟩
                                  · let PickInv := fun (p : BitVec 32) (mv : Mem 64) =>
                                      (p = 0xFFFFFFFF#32 ∨
                                        (p.toNat < ks_a.nv.toNat ∧
                                          ks_a.vals[2 * p.toNat]?.getD 0#8 = 0#8)) ∧
                                      K2SolveMem E kPtr ks_a h hp Rtail mv
                                    k2_solve_pick_decide hAssign hProp E kPtr
                                      h hp Rtail hE hfin hno_inc ks_a
                                      hfuel_le1 hfuel_sub hfuel_pos hsi_a hmv_a hsh_a
                                      hcl_a hnv_eq_a PickInv hge_a hm_a ih_m
                                  · exact absurd hdec_ff hne
                        · ftactic =>
                            exact hB (confl_m, fuel_m, km) m_l ⟨hfuel_m, hsi_m, hm_l⟩
                    · intro _ Jm _ hJm; rw [hc_ff]
                      exact wp_jump_state
                        (proj := fun st : BitVec 32 × KittenState × BitVec 64 =>
                          (st.1, st.2.2, ()))
                        (0xFFFFFFFF#32, ks_p, h.fuel) rfl
                        (hJm (0xFFFFFFFF#32, ks_p, h.fuel) m_p ⟨Nat.le_refl _, hsi_p, hm_p⟩)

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
    (hRecIncons : Γ.Has "kitten_record_inconsistent_cid" kittenRecordInconsistentCidSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hProp : Γ.Has "kitten_propagate" kittenPropagateSpec)
    (hAna : Γ.Has "kitten_analyze" kittenAnalyzeSpec)
    (hCompFail : Γ.Has "kitten_compute_failing_cid" kittenComputeFailingCidSpec) :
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
  refine kitten_solve_full_wp Γ hMaxV hRecIncons hAssign hProp hAna hCompFail hp tick_lim P h scr
    Rwork m Q X ⟨hlive.hdrOk.scr_ge, hlive.hdrOk.scratch_cap_lt, hlive.scr_len, hlive.inv⟩ hm1 ?_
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
    (hRecIncons : Γ.Has "kitten_record_inconsistent_cid" kittenRecordInconsistentCidSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hProp : Γ.Has "kitten_propagate" kittenPropagateSpec)
    (hAna : Γ.Has "kitten_analyze" kittenAnalyzeSpec)
    (hCompFail : Γ.Has "kitten_compute_failing_cid" kittenComputeFailingCidSpec) :
    ∀ args m Q X, kittenSolveFullSpec args m Q X → Func.wp Γ kitten_solve_body args m Q X := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m Q X ⟨P, h, scr, R, hpre, hm, hQ⟩
  exact kitten_solve_full_wp Γ hMaxV hRecIncons hAssign hProp hAna hCompFail hp tick_lim P h scr R
    m Q X hpre hm hQ

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
