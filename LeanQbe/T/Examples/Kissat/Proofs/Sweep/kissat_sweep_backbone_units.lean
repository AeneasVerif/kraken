/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.PartHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.DriverHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.ClassesHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalcExt.StateLens

/-! # FrameCalc WP Proof for `kissat_sweep_backbone_units` -/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Internal.Sat LeanQbe.T LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Clause LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep LeanQbe.T.FC LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Common
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

c0_arr_set_lens!

/-! ## 1. Loop State Invariant & `ArrSet` Carve/Merge Lemmas -/

private def UnitsStateInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (h₀ : FullHdr) (hp : BitVec 64) (nv : BitVec 32) (vs₀ : ArrVals)
    (h' : FullHdr) (vs' : ArrVals) (bb_n part_n : BitVec 32) : Prop :=
  SweepDenseFrame h₀ h' ∧ h'.cur_vars = h₀.cur_vars ∧ h'.fuel.toNat ≤ h₀.fuel.toNat ∧
  SweepHdrBounds h' ∧ SweepKittenHdr h' hp ∧ SweepCoreInvW F0 F_cur h' vs' ∧
  ArrLensOk h' sweepUnitsArrs vs' ∧ (∀ a : ArrayFieldTag, a ∉ sweepUnitsArrs → vs' a = vs₀ a) ∧
  vs'.arena = vs₀.arena ∧ vs'.work_stk1 = vs₀.work_stk1 ∧
  (∀ i < 64, i ≠ 2 → i ≠ 3 → vs'.glue_used[i]? = vs₀.glue_used[i]?) ∧
  (∀ i < (kittenLayoutOfCap h₀.scratch_cap.toNat).k6Base,
    vs'.scratch_buf[i]? = vs₀.scratch_buf[i]?) ∧
  SweepConeOk F_cur h' vs' nv.toNat ∧ SweepHwmOk h' vs'.glue_used vs'.scratch_buf ∧
  (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf).max_v =
    (kittenStateOfScratch (kittenLayoutOfCap h₀.scratch_cap.toNat) vs₀.scratch_buf).max_v ∧
  (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf).nv =
    (kittenStateOfScratch (kittenLayoutOfCap h₀.scratch_cap.toNat) vs₀.scratch_buf).nv ∧
  bb_n.toNat ≤ h'.max_vars.toNat ∧
  (∀ idx < bb_n.toNat,
    (vs'.shrink_stk[idx]?.getD 0#32).toNat <
      2 * (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf).nv.toNat)
        ∧
  SweepPartStackOk
    (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf).nv.toNat
    h'.max_vars.toNat part_n.toNat vs'.sim_sig
private theorem UnitsStateInv.fr {F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n}
    (u : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n) : SweepDenseFrame h₀ h' := u.1
private theorem UnitsStateInv.cv {F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n}
    (u : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n) : h'.cur_vars = h₀.cur_vars :=
  u.2.1
private theorem UnitsStateInv.fuel {F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n}
    (u : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n) :
    h'.fuel.toNat ≤ h₀.fuel.toNat := u.2.2.1
private theorem UnitsStateInv.bounds {F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n}
    (u : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n) : SweepHdrBounds h' := u.2.2.2.1
private theorem UnitsStateInv.khdr {F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n}
    (u : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n) : SweepKittenHdr h' hp :=
  u.2.2.2.2.1
private theorem UnitsStateInv.core {F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n}
    (u : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n) :
    SweepCoreInvW F0 F_cur h' vs' := u.2.2.2.2.2.1
private theorem UnitsStateInv.lens {F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n}
    (u : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n) :
    ArrLensOk h' sweepUnitsArrs vs' := u.2.2.2.2.2.2.1
private theorem UnitsStateInv.out {F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n}
    (u : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n) :
    ∀ a : ArrayFieldTag, a ∉ sweepUnitsArrs → vs' a = vs₀ a := u.2.2.2.2.2.2.2.1
private theorem UnitsStateInv.ar {F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n}
    (u : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n) : vs'.arena = vs₀.arena :=
  u.2.2.2.2.2.2.2.2.1
private theorem UnitsStateInv.ws1 {F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n}
    (u : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n) : vs'.work_stk1 = vs₀.work_stk1 :=
  u.2.2.2.2.2.2.2.2.2.1
private theorem UnitsStateInv.gu_other {F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n}
    (u : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n) :
    ∀ i < 64, i ≠ 2 → i ≠ 3 → vs'.glue_used[i]? = vs₀.glue_used[i]? := u.2.2.2.2.2.2.2.2.2.2.1
private theorem UnitsStateInv.scr_pre {F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n}
    (u : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n) :
    ∀ i < (kittenLayoutOfCap h₀.scratch_cap.toNat).k6Base,
      vs'.scratch_buf[i]? = vs₀.scratch_buf[i]? := u.2.2.2.2.2.2.2.2.2.2.2.1
private theorem UnitsStateInv.cone {F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n}
    (u : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n) :
    SweepConeOk F_cur h' vs' nv.toNat := u.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem UnitsStateInv.hwm {F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n}
    (u : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n) :
    SweepHwmOk h' vs'.glue_used vs'.scratch_buf := u.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem UnitsStateInv.mv_eq {F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n}
    (u : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n) :
    (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf).max_v =
      (kittenStateOfScratch (kittenLayoutOfCap h₀.scratch_cap.toNat) vs₀.scratch_buf).max_v :=
  u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem UnitsStateInv.nv_eq {F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n}
    (u : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n) :
    (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf).nv =
      (kittenStateOfScratch (kittenLayoutOfCap h₀.scratch_cap.toNat) vs₀.scratch_buf).nv :=
  u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem UnitsStateInv.bb_n_le {F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n}
    (u : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n) :
    bb_n.toNat ≤ h'.max_vars.toNat := u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem UnitsStateInv.bb_ok {F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n}
    (u : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n) :
    ∀ idx < bb_n.toNat, (vs'.shrink_stk[idx]?.getD 0#32).toNat <
      2 * (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf).nv.toNat
        :=
  u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem UnitsStateInv.part_ok {F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n}
    (u : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n) :
    SweepPartStackOk
      (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) vs'.scratch_buf).nv.toNat
      h'.max_vars.toNat part_n.toNat vs'.sim_sig := u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem uk_k6_le_scr {cap len : Nat}
    (hk6 : 1280 + 2 * (kittenLayoutOfCap cap).maxV + 32 ≤ len) :
    (kittenLayoutOfCap cap).k6Base ≤ len :=
  Nat.le_trans (Nat.le_add_right _ 32) hk6
private theorem uk_k6_ext_lt {cap l : Nat} {nv mv : Nat}
    (hl : l < 2 * nv) (hnv : nv ≤ mv) (hmv : mv ≤ (kittenLayoutOfCap cap).maxV) :
    l / 2 < (kittenLayoutOfCap cap).maxV ∧
    1280 + (kittenLayoutOfCap cap).maxV + l / 2 < (kittenLayoutOfCap cap).k6Base :=
  have hd : l / 2 < (kittenLayoutOfCap cap).maxV :=
    Nat.lt_of_lt_of_le (sweep_div2_lt hl) (Nat.le_trans hnv hmv)
  ⟨hd, sweep_k6_sub_add_lt hd (Nat.le_refl _)⟩
private theorem uk_gl_lt_2cv {gv blit : BitVec 32} {cv mv : Nat}
    (hgv : gv.toNat < cv) (hcv : cv ≤ mv) (hmv : mv < 2 ^ 30) :
    ((gv <<< 1#32) ||| (blit &&& 1#32)).toNat < 2 * cv := by
  have hbit : (blit &&& 1#32).toNat = blit.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hgv30 : gv.toNat < 2 ^ 30 := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hgv hcv) (Nat.le_of_lt
    hmv)
  rw [bv32_shl1_or_bit _ _ hgv30 (hbit ▸ Nat.mod_lt _ Nat.zero_lt_two), hbit]
  exact sweep_2mul_lt_of_lt hgv _ (Nat.mod_lt _ Nat.zero_lt_two)
private theorem uk_bv32_add1_mv {x : BitVec 32} {n mv : Nat}
    (hx : x.toNat < n) (hn : n ≤ mv) (hmv : mv < 2 ^ 30) : (x + 1#32).toNat = x.toNat + 1 :=
  sweep_bv32_add1_db hx (Nat.le_trans hn (Nat.le_mul_of_pos_left _ Nat.zero_lt_two)) hmv
private theorem uk_bv32_add1_k {x : BitVec 32} {n : Nat}
    (hx : x.toNat ≤ n) (hn : n ≤ 8192) : (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hx hn) 1) (by
    decide))
private theorem uk_pred_lt {x : BitVec 32} (hpos : 0 < x.toNat) : (x - 1#32).toNat < x.toNat := by
  rw [Proofs.Common.bv32_sub1_toNat hpos]; exact Nat.sub_lt hpos Nat.zero_lt_one
private def sweepKvalsRest (E : KittenSub) (kp : BitVec 64) (ks : KittenState) : Mem 64 → Prop :=
  let off := fun k => kp + BitVec.ofNat 64 (4 * k)
  array (t := i32) kp (kittenHdrWords ks) ⋆ array (t := i32) (off E.oLvl) ks.lvlArr ⋆
  array (t := i32) (off E.oRsn) ks.rsn ⋆ array (t := i32) (off E.oQPrev) ks.qprev ⋆
  array (t := i32) (off E.oQNext) ks.qnext ⋆ array (t := i32) (off E.oQStamp) ks.qstampArr ⋆
  array (t := i32) (off E.oTrl) ks.trl ⋆ array (t := i32) (off E.oFlags) ks.flags ⋆
  array (t := i32) (off E.oAna) ks.ana ⋆ array (t := i32) (off E.oKl) ks.kl ⋆
  array (t := i32) (off E.oAssump) ks.assump ⋆ array (t := i32) (off E.oWHead) ks.whead ⋆
  array (t := i32) (off E.oWLink) (kittenInterleave ks.wnext ks.wblit) ⋆
  array (t := i32) (off E.oClOff) ks.clOff ⋆ array (t := i32) (off E.oClSz) ks.clSz ⋆
  array (t := i32) (off E.oWTail) ks.wtail ⋆ array (t := i32) (off E.oUnits) ks.units ⋆
  array (t := i32) (off E.oArena) ks.arena
private def sweepKvalsLvlRest (E : KittenSub) (kp : BitVec 64) (ks : KittenState) :
    Mem 64 → Prop :=
  let off := fun k => kp + BitVec.ofNat 64 (4 * k)
  array (t := i32) kp (kittenHdrWords ks) ⋆
  array (t := i32) (off E.oRsn) ks.rsn ⋆ array (t := i32) (off E.oQPrev) ks.qprev ⋆
  array (t := i32) (off E.oQNext) ks.qnext ⋆ array (t := i32) (off E.oQStamp) ks.qstampArr ⋆
  array (t := i32) (off E.oTrl) ks.trl ⋆ array (t := i32) (off E.oFlags) ks.flags ⋆
  array (t := i32) (off E.oAna) ks.ana ⋆ array (t := i32) (off E.oKl) ks.kl ⋆
  array (t := i32) (off E.oAssump) ks.assump ⋆ array (t := i32) (off E.oWHead) ks.whead ⋆
  array (t := i32) (off E.oWLink) (kittenInterleave ks.wnext ks.wblit) ⋆
  array (t := i32) (off E.oClOff) ks.clOff ⋆ array (t := i32) (off E.oClSz) ks.clSz ⋆
  array (t := i32) (off E.oWTail) ks.wtail ⋆ array (t := i32) (off E.oUnits) ks.units ⋆
  array (t := i32) (off E.oArena) ks.arena
private theorem sweep_expose_kvals_op {L : KittenLayout} {P : (Nat → Bool) → Prop} {p : BitVec 64}
    {scr : List (BitVec 32)} (hL : L.Valid) (hlen : scr.length = L.scrLen)
    (hinv : KittenInv L P (kittenStateOfScratch L scr)) :
    let ks := kittenStateOfScratch L scr; let E := kittenSubOf L ks.max_v.toNat
    array (t := i32) p scr = (array (t := i32) p (scr.take L.k6Base) ⋆
      array (t := i8) (L.kPtr p + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
      sweepKvalsRest E (L.kPtr p) ks) :=
  sweep_expose_kvals hL hlen hinv
private theorem sweep_expose_kvals_lvl_op {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {p : BitVec 64} {scr : List (BitVec 32)} (hL : L.Valid) (hlen : scr.length = L.scrLen)
    (hinv : KittenInv L P (kittenStateOfScratch L scr)) :
    let ks := kittenStateOfScratch L scr; let E := kittenSubOf L ks.max_v.toNat
    array (t := i32) p scr = (array (t := i32) p (scr.take L.k6Base) ⋆
      array (t := i32) (L.kPtr p + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
      array (t := i8) (L.kPtr p + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
      sweepKvalsLvlRest E (L.kPtr p) ks) :=
  sweep_expose_kvals_lvl hL hlen hinv

attribute [irreducible] sweepKvalsRest sweepKvalsLvlRest

/-! ## 2. Pure State-Update & Init-Loop Helpers -/

private abbrev UnitsPost (F0 : CNF Nat) (F_cur : List (List Nat)) (h₀ : FullHdr)
    (hp : BitVec 64) (nv : BitVec 32) (vs₀ : ArrVals) (R : Mem 64 → Prop)
    (Q : BitVec 64 × PUnit → Mem 64 → Prop) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    let L := kittenLayoutOfCap h'.scratch_cap.toNat
    let ks' := kittenStateOfScratch L vs'.scratch_buf
    SweepDenseFrame h₀ h' → h'.cur_vars = h₀.cur_vars → h'.fuel.toNat ≤ h₀.fuel.toNat →
    SweepHdrBounds h' → SweepCoreInvW F0 F_cur h' vs' → ArrLensOk h' sweepUnitsArrs vs' →
    (∀ a : ArrayFieldTag, a ∉ sweepUnitsArrs → vs' a = vs₀ a) →
    vs'.arena = vs₀.arena → vs'.work_stk1 = vs₀.work_stk1 →
    (∀ i < 64, i ≠ 2 → i ≠ 3 → vs'.glue_used[i]? = vs₀.glue_used[i]?) →
    (∀ i < L.k6Base, vs'.scratch_buf[i]? = vs₀.scratch_buf[i]?) →
    SweepConeOk F_cur h' vs' nv.toNat →
    SweepHwmOk h' vs'.glue_used vs'.scratch_buf →
    (r = 0xFFFFFFFFFFFFFFFF#64 → F0.Unsat) →
    (r ≠ 0xFFFFFFFFFFFFFFFF#64 →
      r.toNat ≤ 2 * h'.max_vars.toNat ∧
      SweepPartStackOk ks'.nv.toNat h'.max_vars.toNat r.toNat vs'.sim_sig) →
    (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m' → Q (r, ()) m'
private theorem units_ret_unsat {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv bb_n part_n : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : BitVec 64 × PUnit → Mem 64 → Prop} (hQ : UnitsPost F0 F_cur h₀ hp nv vs₀ R Q)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n) (huns : F0.Unsat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m) :
    Q (0xFFFFFFFFFFFFFFFF#64, ()) m :=
  have hsc : h.scratch_cap = h₀.scratch_cap := congrArg FullHdrCfg.scratch_cap hu.fr.hdr.cfg
  hQ 0xFFFFFFFFFFFFFFFF#64 h vs m hu.fr hu.cv hu.fuel hu.bounds hu.core hu.lens hu.out hu.ar hu.ws1
    hu.gu_other (by rw [hsc]; exact hu.scr_pre)
    hu.cone hu.hwm (fun _ => huns) (fun hne => absurd rfl hne) hm
private theorem units_ret_part {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv bb_n part_n : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : BitVec 64 × PUnit → Mem 64 → Prop} (hQ : UnitsPost F0 F_cur h₀ hp nv vs₀ R Q)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m) :
    Q (BitVec.setWidth 64 part_n, ()) m := by
  have hsc : h.scratch_cap = h₀.scratch_cap := congrArg FullHdrCfg.scratch_cap hu.fr.hdr.cfg
  have hsw : (BitVec.setWidth 64 part_n).toNat = part_n.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans part_n.isLt (by decide))]
  have hne : BitVec.setWidth 64 part_n ≠ 0xFFFFFFFFFFFFFFFF#64 := fun he => by
    have h1 := congrArg BitVec.toNat he; rw [hsw] at h1
    exact absurd (h1 ▸ part_n.isLt) (by decide)
  exact hQ (BitVec.setWidth 64 part_n) h vs m hu.fr hu.cv hu.fuel hu.bounds hu.core hu.lens hu.out
    hu.ar hu.ws1 hu.gu_other (by rw [hsc]; exact hu.scr_pre)
    hu.cone hu.hwm (fun he => absurd he hne)
    (fun _ => by rw [hsw]; exact ⟨hu.part_ok.1, hu.part_ok⟩) hm
private theorem unitsInv_scr_upd {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h₀ h h' : FullHdr} {hp : BitVec 64} {nv bb_n part_n : BitVec 32} {vs₀ vs : ArrVals}
    {gu' scr' : List (BitVec 32)} (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hcfg : h.CfgEq h') (hfr' : SweepDenseFrame h h') (hcv' : h'.cur_vars = h.cur_vars)
    (hwl' : h'.wlen = h.wlen) (hte' : h'.trail_end = h.trail_end)
    (hfuel' : h'.fuel.toNat ≤ h.fuel.toNat) (hb' : SweepHdrBounds h') (hk' : SweepKittenHdr h' hp)
    (hinc' : h'.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat) (hgu_len : gu'.length = 64)
    (hgu_other : ∀ i < 64, i ≠ 2 → i ≠ 3 → gu'[i]? = vs.glue_used[i]?)
    (hlen' : scr'.length = h'.scratch_cap.toNat)
    (hpre' : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base,
      scr'[i]? = vs.scratch_buf[i]?)
    (hinv' : KittenInv (kittenLayoutOfCap h'.scratch_cap.toNat)
      (ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat)
      (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) scr'))
    (hnv' : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) scr').nv =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv)
    (hmv' : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) scr').max_v =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).max_v)
    (hhwm' : SweepHwmOk h' gu' scr') :
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h'
      ((vs.set .glue_used gu').set .scratch_buf scr') bb_n part_n := by
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hsc0 : h.scratch_cap = h₀.scratch_cap := congrArg FullHdrCfg.scratch_cap hu.fr.hdr.cfg
  have hmv0 : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  let vs' := (vs.set .glue_used gu').set .scratch_buf scr'
  have hlens' : ArrLensOk h' sweepUnitsArrs vs' :=
    arrLensOk_set (arrLensOk_set (arrLensOk_congr_hdr hcfg hu.lens) .glue_used gu' hgu_len)
      .scratch_buf scr' hlen'
  have hne_out : ∀ a : ArrayFieldTag, a ∉ sweepUnitsArrs → vs' a = vs a := fun a ha =>
    (arrVals_get_set_ne_of_not_mem (b := .scratch_buf) ha (by decide) scr').trans
      (arrVals_get_set_ne_of_not_mem (b := .glue_used) ha (by decide) gu')
  exact
    ⟨hu.fr.trans hfr', hcv'.trans hu.cv, Nat.le_trans hfuel' hu.fuel, hb', hk',
      sweepCoreInvW_congr hu.core hcv' hfr'.arena_len hwl' hfr'.dense_mode
        hfr'.cur_level_zero hte' hinc' rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      hlens', fun a ha => (hne_out a ha).trans (hu.out a ha), hu.ar, hu.ws1,
      fun i hi h2 h3 => (hgu_other i hi h2 h3).trans (hu.gu_other i hi h2 h3),
      fun i hi => (hpre' i (hsc0 ▸ hi)).trans (hu.scr_pre i hi),
      sweepConeOk_congr hu.cone hsc hcv' rfl hpre' (hsc ▸ hinv') (hsc ▸ hnv'),
      hhwm', hmv'.trans hu.mv_eq, hnv'.trans hu.nv_eq, hmv0 ▸ hu.bb_n_le,
      fun idx hi => by
        change (vs.shrink_stk[idx]?.getD 0#32).toNat <
          2 * (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) scr').nv.toNat
        rw [hnv']; exact hu.bb_ok idx hi,
      by
        change SweepPartStackOk
          (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat) scr').nv.toNat
          h'.max_vars.toNat part_n.toNat vs.sim_sig
        rw [hnv', hmv0]; exact hu.part_ok⟩
private theorem unitsInv_scr_only_upd {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h₀ h : FullHdr} {hp : BitVec 64} {nv bb_n part_n : BitVec 32} {vs₀ vs : ArrVals}
    {scr' : List (BitVec 32)} (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hlen' : scr'.length = h.scratch_cap.toNat)
    (hpre' : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base,
      scr'[i]? = vs.scratch_buf[i]?)
    (hinv' : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat)
      (ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr'))
    (hnv' : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv)
    (hmv' : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').max_v =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).max_v)
    (hhwm' : SweepHwmOk h vs.glue_used scr') :
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h (vs.set .scratch_buf scr') bb_n part_n := by
  have hgu_len : vs.glue_used.length = 64 := hu.lens .glue_used (by decide)
  have hupd := unitsInv_scr_upd hu rfl (SweepDenseFrame.refl hu.core.cur_level_zero) rfl rfl rfl
    (Nat.le_refl _) hu.bounds hu.khdr hu.core.witness.inconsistent_sound hgu_len
    (fun _ _ _ _ => rfl) hlen' hpre' hinv' hnv' hmv' hhwm'
  have hset_id : vs.set .glue_used vs.glue_used = vs := sweep_arrVals_set_self vs .glue_used
  rwa [hset_id] at hupd
private theorem unitsInv_set_bb {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv bb_n bb_n' part_n : BitVec 32} {vs₀ vs : ArrVals} {bb' : List (BitVec 32)}
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hlen : bb'.length = h.max_vars.toNat) (hle : bb_n'.toNat ≤ h.max_vars.toNat)
    (hok : ∀ idx < bb_n'.toNat,
      (bb'[idx]?.getD 0#32).toNat <
        2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
          vs.scratch_buf).nv.toNat) :
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h (vs.set .shrink_stk bb') bb_n' part_n :=
  ⟨hu.fr, hu.cv, hu.fuel, hu.bounds, hu.khdr,
    sweepCoreInvW_congr hu.core rfl rfl rfl rfl hu.core.cur_level_zero rfl
      hu.core.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    arrLensOk_set hu.lens .shrink_stk bb' hlen,
    fun a ha =>
      (arrVals_get_set_ne_of_not_mem (b := .shrink_stk) ha (by decide) bb').trans (hu.out a ha),
    hu.ar, hu.ws1, hu.gu_other, hu.scr_pre,
    sweepConeOk_congr hu.cone rfl rfl rfl (fun _ _ => rfl) hu.cone.inv rfl,
    hu.hwm, hu.mv_eq, hu.nv_eq, hle, hok, hu.part_ok⟩
private theorem unitsInv_refine_upd {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv bb_n part_n part_n' : BitVec 32} {vs₀ vs : ArrVals}
    {wsrt' : List (BitVec 32)} {sig' : List (BitVec 64)}
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hwsrt : wsrt'.length = 2 * h.max_vars.toNat) (hsig : sig'.length = h.max_vars.toNat)
    (hpart' : SweepPartStackOk
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat
      h.max_vars.toNat part_n'.toNat sig') :
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h
      ((vs.set .wsort wsrt').set .sim_sig sig') bb_n part_n' :=
  ⟨hu.fr, hu.cv, hu.fuel, hu.bounds, hu.khdr,
    sweepCoreInvW_congr hu.core rfl rfl rfl rfl hu.core.cur_level_zero rfl
      hu.core.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    arrLensOk_set (arrLensOk_set hu.lens .wsort wsrt' hwsrt) .sim_sig sig' hsig,
    fun a ha =>
      (arrVals_get_set_ne_of_not_mem (b := .sim_sig) ha (by decide) sig').trans
        ((arrVals_get_set_ne_of_not_mem (b := .wsort) ha (by decide) wsrt').trans (hu.out a ha)),
    hu.ar, hu.ws1, hu.gu_other, hu.scr_pre,
    sweepConeOk_congr hu.cone rfl rfl rfl (fun _ _ => rfl) hu.cone.inv rfl,
    hu.hwm, hu.mv_eq, hu.nv_eq, hu.bb_n_le, hu.bb_ok, hpart'⟩
private theorem unitsInv_applyCore_upd {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h₀ h h' : FullHdr} {hp : BitVec 64} {nv bb_n part_n : BitVec 32} {vs₀ vs vs' : ArrVals}
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hfr1 : SweepDenseFrame h h') (hcv1 : h'.cur_vars = h.cur_vars)
    (hfuel1 : h'.fuel = h.fuel) (hb1 : SweepHdrBounds h')
    (hcore1 : SweepCoreInvW F0 F_cur h' vs') (hlens1 : ArrLensOk h' sweepApplyCoreArrs vs')
    (hout1 : ∀ a : ArrayFieldTag, a ∉ sweepApplyCoreArrs → vs' a = vs a)
    (hscr1 : vs'.scratch_buf = vs.scratch_buf) :
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n := by
  have hcfg : h.CfgEq h' := hfr1.hdr.cfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hws1 : vs'.work_stk1 = vs.work_stk1 := hout1 .work_stk1 (by decide)
  have hgu : vs'.glue_used = vs.glue_used := hout1 .glue_used (by decide)
  have hbb : vs'.shrink_stk = vs.shrink_stk := hout1 .shrink_stk (by decide)
  have hsig : vs'.sim_sig = vs.sim_sig := hout1 .sim_sig (by decide)
  exact
    ⟨hu.fr.trans hfr1, hcv1.trans hu.cv, hfuel1 ▸ hu.fuel, hb1, ⟨hb1, hsc ▸ hu.khdr.2⟩, hcore1,
      arrLensOk_merge hcfg hu.lens hlens1 hout1,
      fun a ha => by
        rw [hout1 a (fun hm => ha (sweepApplyCoreArrs_sub_sweepUnits hm))]; exact hu.out a ha,
      (hout1 .arena (by decide)).trans hu.ar, hws1.trans hu.ws1,
      hgu ▸ hu.gu_other, hscr1 ▸ hu.scr_pre,
      sweepConeOk_congr hu.cone hsc hcv1 hws1 (by rw [hscr1]; exact fun _ _ => rfl)
        (by rw [hscr1]; exact hu.cone.inv) (by rw [hscr1]),
      by dsimp only [SweepHwmOk]; rw [hsc, hgu, hscr1]; exact hu.hwm,
      by rw [hsc, hscr1]; exact hu.mv_eq, by rw [hsc, hscr1]; exact hu.nv_eq, hmv ▸ hu.bb_n_le,
      by rw [hbb, hsc, hscr1]; exact hu.bb_ok,
      by rw [hsc, hscr1, hmv, hsig]; exact hu.part_ok⟩
private theorem unitsInv_assign_upd {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h₀ h h1 : FullHdr} {hp : BitVec 64} {nv bb_n part_n lit : BitVec 32} {vs₀ vs vs1 : ArrVals}
    {ok : Bool} (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n) (hcfg : h.CfgEq h1)
    (hfr1 : SweepDenseFrame h h1) (hcv1 : h1.cur_vars = h.cur_vars) (hwl1 : h1.wlen = h.wlen)
    (hfuel1 : h1.fuel = h.fuel) (hb1 : SweepHdrBounds h1)
    (hau : AssignUnitPost F0 F_cur h h1 vs vs1 lit ok)
    (h1_out : ∀ a, a ∉ assignUnitArrs → vs1 a = vs a) :
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h1 vs1 bb_n part_n := by
  have hsc : h1.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hmv : h1.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hws1 : vs1.work_stk1 = vs.work_stk1 := h1_out .work_stk1 (by decide)
  have hgu : vs1.glue_used = vs.glue_used := h1_out .glue_used (by decide)
  have hscr : vs1.scratch_buf = vs.scratch_buf := h1_out .scratch_buf (by decide)
  have hbb : vs1.shrink_stk = vs.shrink_stk := h1_out .shrink_stk (by decide)
  have hsig : vs1.sim_sig = vs.sim_sig := h1_out .sim_sig (by decide)
  exact
    ⟨hu.fr.trans hfr1, hcv1.trans hu.cv, hfuel1 ▸ hu.fuel, hb1, ⟨hb1, hsc ▸ hu.khdr.2⟩,
      sweepCoreInvW_of_assignUnit hu.core ok hfr1 hcv1 hwl1 hau
        (h1_out .arena (by decide)) (h1_out .watch_vec (by decide)) (h1_out .watch_stk (by decide)),
      arrLensOk_merge hcfg hu.lens hau.ok_post.arr_lens h1_out,
      fun a ha => by
        rw [h1_out a (fun hm => ha (assignUnitArrs_sub_sweepUnits hm))]; exact hu.out a ha,
      (h1_out .arena (by decide)).trans hu.ar, hws1.trans hu.ws1,
      hgu ▸ hu.gu_other, hscr ▸ hu.scr_pre,
      sweepConeOk_congr hu.cone hsc hcv1 hws1 (by rw [hscr]; exact fun _ _ => rfl)
        (by rw [hscr]; exact hu.cone.inv) (by rw [hscr]),
      by dsimp only [SweepHwmOk]; rw [hsc, hgu, hscr]; exact hu.hwm,
      by rw [hsc, hscr]; exact hu.mv_eq, by rw [hsc, hscr]; exact hu.nv_eq, hmv ▸ hu.bb_n_le,
      by rw [hbb, hsc, hscr]; exact hu.bb_ok,
      by rw [hsc, hscr, hmv, hsig]; exact hu.part_ok⟩
private theorem unitsInv_sweepCnt_upd {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr}
    {hp : BitVec 64} {nv bb_n part_n : BitVec 32} {vs₀ vs : ArrVals}
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n) :
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ (h.set_sweep_cnt (h.sweep_cnt + 1#64)) vs bb_n part_n :=
  ⟨hu.fr.trans (sweepDenseFrame_set_sweep_cnt hu.core.cur_level_zero _),
    hu.cv, hu.fuel, sweepHdrBounds_set_sweep_cnt hu.bounds _,
    sweepKittenHdr_set_sweep_cnt hu.khdr _,
    sweepCoreInvW_congr hu.core rfl rfl rfl rfl hu.core.cur_level_zero rfl
      hu.core.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    arrLensOk_congr_hdr rfl hu.lens, hu.out, hu.ar, hu.ws1, hu.gu_other, hu.scr_pre,
    sweepConeOk_congr hu.cone rfl rfl rfl (fun _ _ => rfl) hu.cone.inv rfl,
    hu.hwm, hu.mv_eq, hu.nv_eq, hu.bb_n_le, hu.bb_ok, hu.part_ok⟩
private theorem units_kimp_ne {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {nv j i : Nat} (hc : SweepConeOk F_cur h vs nv) (hj : j < nv) (hi : i < nv) (hne : j ≠ i)
    (hj_ne : vs.scratch_buf[1280 + j]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hi_ne : vs.scratch_buf[1280 + i]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) :
    (vs.scratch_buf[1280 + j]?.getD 0xFFFFFFFF#32).toNat ≠
      (vs.scratch_buf[1280 + i]?.getD 0xFFFFFFFF#32).toNat := by
  intro heq
  rcases hc.kimp_ok j hj with hff | ⟨_, hkj⟩
  · exact hj_ne hff
  · rcases hc.kimp_ok i hi with hff | ⟨_, hki⟩
    · exact hi_ne hff
    · exact hc.cone_nodup j hj i hi hne (hkj.symm.trans (by rw [heq]; exact hki))
private theorem units_init_to_part_ok {ks_nv max_vars part_n : Nat} {part : List (BitVec 32)}
    (hpos : 1 ≤ max_vars) (hle : part_n ≤ max_vars) (hlen : part.length = 2 * max_vars)
    (hlt : ∀ idx < part_n, (part[idx]?.getD 0#32).toNat < 2 * ks_nv ∧
      part[idx]?.getD 0#32 ≠ 0xFFFFFFFF#32)
    (hnd : ∀ a < part_n, ∀ b < part_n, a ≠ b →
      (part[a]?.getD 0#32).toNat / 2 ≠ (part[b]?.getD 0#32).toNat / 2) :
    let part1 := part.set part_n 0xFFFFFFFF#32
    SweepPartStackOk ks_nv max_vars (part_n + 1) (swpPackU32List part1) := by
  intro part1
  have hpn_lt_2mv : part_n < 2 * max_vars :=
    Nat.lt_of_le_of_lt hle (by rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right hpos)
  have hbd : part_n < part.length := hlen.symm ▸ hpn_lt_2mv
  have hev : part1.length % 2 = 0 := by simp [part1, hlen]
  refine sweepPartStackOk_of_u32 hev ⟨hpn_lt_2mv, fun idx hidx => ?_, fun _ => ?_,
    fun hgt idx hidx hff => ?_, fun a ha b hb hne hna hnb => ?_⟩
  · by_cases hEq : idx = part_n
    · subst hEq; left; rw [List.getElem?_set_self hbd, Option.getD_some]
    · right; rw [List.getElem?_set_ne (Ne.symm hEq)]
      exact (hlt idx (sweep_lt_of_lt_succ_ne hidx hEq)).1
  · rw [Nat.add_sub_cancel, List.getElem?_set_self hbd, Option.getD_some]
  · by_cases hEq : idx = part_n
    · subst hEq
      have hge2 : 2 ≤ idx := Nat.le_of_lt_succ hgt
      have hpos1 : 0 < idx := Nat.lt_of_lt_of_le (by decide : 0 < 2) hge2
      have hm1 : idx - 1 < idx := Nat.sub_lt hpos1 Nat.zero_lt_one
      have hm2 : idx - 2 < idx := Nat.sub_lt hpos1 Nat.zero_lt_two
      exact ⟨hge2,
        by rw [List.getElem?_set_ne (Nat.ne_of_gt hm1)]; exact (hlt (idx - 1) hm1).2,
        by rw [List.getElem?_set_ne (Nat.ne_of_gt hm2)]; exact (hlt (idx - 2) hm2).2⟩
    · rw [List.getElem?_set_ne (Ne.symm hEq)] at hff
      exact absurd hff (hlt idx (sweep_lt_of_lt_succ_ne hidx hEq)).2
  · have ha_ne : a ≠ part_n := fun h => by
      subst h; rw [List.getElem?_set_self hbd, Option.getD_some] at hna; exact hna rfl
    have hb_ne : b ≠ part_n := fun h => by
      subst h; rw [List.getElem?_set_self hbd, Option.getD_some] at hnb; exact hnb rfl
    rw [List.getElem?_set_ne (Ne.symm ha_ne), List.getElem?_set_ne (Ne.symm hb_ne)]
    exact hnd a (sweep_lt_of_lt_succ_ne ha ha_ne) b (sweep_lt_of_lt_succ_ne hb hb_ne) hne
private theorem units_d20_entails {F_cur : List (List Nat)} {h : FullHdr} {scr : List (BitVec 32)}
    {blit gv gl : BitVec 32} (hge : kittenMinScr ≤ h.scratch_cap.toNat)
    (hlt_nv : blit.toNat < 2 * (kittenStateOfScratch
      (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv.toNat)
    (hks_le : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv.toNat ≤
      kittenMaxVars h.scratch_cap.toNat)
    (hgv_eq : scr[1280 + kittenMaxVars h.scratch_cap.toNat + blit.toNat / 2]?.getD 0#32 = gv)
    (hgv_lt : gv.toNat < 2 ^ 30) (hgl_eq : gl = (gv <<< 1#32) ||| (blit &&& 1#32))
    (huns : ∀ β, ConeModelSet F_cur
      (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) scr)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv.toNat β →
      ¬ (unitsCnf [(blit ^^^ 1#32).toNat]).Sat β) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [gl.toNat]) := by
  have _ := hge; have hent := (coneModelSet_unsat_unit huns).2
  have hxor : (blit ^^^ 1#32).toNat ^^^ 1 = blit.toNat := by
    rw [bv32_lit_xor1, Nat.xor_assoc, show (1 : Nat) ^^^ 1 = 0 by decide, Nat.xor_zero]
  have hki_lt : blit.toNat / 2 < (kittenLayoutOfCap h.scratch_cap.toNat).maxV :=
    Nat.lt_of_lt_of_le (sweep_div2_lt hlt_nv) hks_le
  have hext : (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) scr)[blit.toNat / 2]?.getD 0#32 =
      gv := by
    rw [sweepKExt_getElem? hki_lt]; exact hgv_eq
  have hbit : (blit &&& 1#32).toNat = blit.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hgl_nat : gl.toNat = 2 * gv.toNat + blit.toNat % 2 := by
    rw [hgl_eq, bv32_shl1_or_bit gv (blit &&& 1#32) hgv_lt
      (hbit ▸ Nat.mod_lt _ Nat.zero_lt_two), hbit]
  rwa [hxor, hext, ← hgl_nat] at hent
private theorem units_prep_solve1_inv {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h₀ h : FullHdr} {hp : BitVec 64} {nv bb_n part_n blit : BitVec 32} {vs₀ vs : ArrVals}
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hblit : blit.toNat <
      2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let E := kittenSubOf L (kittenStateOfScratch L vs.scratch_buf).max_v.toNat
    let scr2 := (vs.scratch_buf.set (L.k6Base + 15) 1#32).set (L.k6Base + E.oAssump) (blit ^^^ 1#32)
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h (vs.set .scratch_buf scr2) bb_n part_n ∧
    kittenAssumpLits (kittenStateOfScratch L scr2) = [(blit ^^^ 1#32).toNat] := by
  intro L E scr2
  have hlen : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have ha0 : (blit ^^^ 1#32).toNat < 2 * (kittenStateOfScratch L vs.scratch_buf).nv.toNat :=
    Proofs.Common.bv32_xor1_lt hblit
  obtain ⟨hlen2, hpre2, hinv2, hnv2, hmv2, _, hass2, hhwm2⟩ :=
    sweep_prep_solve1 hu.cone.scr_ge hu.bounds.scratch_cap_lt hlen hu.cone.inv hu.hwm ha0
  exact ⟨unitsInv_scr_only_upd hu hlen2 hpre2 hinv2 hnv2 hmv2 hhwm2, hass2⟩
private theorem units_init_push_inv {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {nv i bb_n part_n : Nat} {bb part : List (BitVec 32)} {cand : BitVec 32}
    (hc : SweepConeOk F_cur h vs nv) (hi_lt : i < nv) (hbb_le : bb_n ≤ i) (hpt_le : part_n ≤ i)
    (hbb_len : bb.length = h.max_vars.toNat) (hpt_len : part.length = 2 * h.max_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hbb_ok : ∀ idx < bb_n, (bb[idx]?.getD 0#32).toNat <
      2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat)
    (hpt_ok : ∀ idx < part_n,
      (part[idx]?.getD 0#32).toNat <
        2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat ∧
      part[idx]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
      ∃ j < i, vs.scratch_buf[1280 + j]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
        (part[idx]?.getD 0#32).toNat / 2 = (vs.scratch_buf[1280 + j]?.getD 0xFFFFFFFF#32).toNat)
    (hpt_nd : ∀ a < part_n, ∀ b < part_n, a ≠ b →
      (part[a]?.getD 0#32).toNat / 2 ≠ (part[b]?.getD 0#32).toNat / 2)
    (hki_ne : vs.scratch_buf[1280 + i]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hcand_lt : cand.toNat <
      2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat)
    (hcand_div : cand.toNat / 2 = (vs.scratch_buf[1280 + i]?.getD 0xFFFFFFFF#32).toNat) :
    (∀ idx < bb_n + 1, ((bb.set bb_n cand)[idx]?.getD 0#32).toNat <
      2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat) ∧
    (∀ idx < part_n + 1,
      ((part.set part_n cand)[idx]?.getD 0#32).toNat <
        2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat ∧
      (part.set part_n cand)[idx]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
      ∃ j < i + 1, vs.scratch_buf[1280 + j]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
        ((part.set part_n cand)[idx]?.getD 0#32).toNat / 2 =
          (vs.scratch_buf[1280 + j]?.getD 0xFFFFFFFF#32).toNat) ∧
    (∀ a < part_n + 1, ∀ b < part_n + 1, a ≠ b →
      ((part.set part_n cand)[a]?.getD 0#32).toNat / 2 ≠
        ((part.set part_n cand)[b]?.getD 0#32).toNat / 2) := by
  have hnv_cv := hc.nv_le_cv
  have hi_mv : i < h.max_vars.toNat := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi_lt hnv_cv) hcv_le
  have hbb_bd : bb_n < bb.length := hbb_len.symm ▸ Nat.lt_of_le_of_lt hbb_le hi_mv
  have hpt_bd : part_n < part.length :=
    hpt_len.symm ▸ sweep_lt_2mul (Nat.lt_of_le_of_lt hpt_le hi_mv)
  have hks_le := (sweep_ks_nv_le_kmv hc).1; have hkmv_le := (sweep_ks_nv_le_kmv hc).2.2.1
  have hcand_ne : cand ≠ 0xFFFFFFFF#32 := fun he => by
    subst he
    exact absurd (Nat.lt_of_lt_of_le hcand_lt
      (Nat.mul_le_mul_left 2 (Nat.le_trans hks_le hkmv_le))) (by decide)
  refine ⟨fun idx hidx => ?_, fun idx hidx => ?_, fun a ha b hb hne => ?_⟩
  · by_cases he : idx = bb_n
    · subst he; rw [List.getElem?_set_self hbb_bd, Option.getD_some]; exact hcand_lt
    · rw [List.getElem?_set_ne (Ne.symm he)]; exact hbb_ok idx (sweep_lt_of_lt_succ_ne hidx he)
  · by_cases he : idx = part_n
    · subst he; rw [List.getElem?_set_self hpt_bd, Option.getD_some]
      exact ⟨hcand_lt, hcand_ne, i, Nat.lt_succ_self i, hki_ne, hcand_div⟩
    · rw [List.getElem?_set_ne (Ne.symm he)]
      obtain ⟨h1, h2, j, hj, h3, h4⟩ := hpt_ok idx (sweep_lt_of_lt_succ_ne hidx he)
      exact ⟨h1, h2, j, Nat.lt_succ_of_lt hj, h3, h4⟩
  · by_cases ha_eq : a = part_n
    · subst a
      have hb_lt : b < part_n := sweep_lt_of_lt_succ_ne hb (Ne.symm hne)
      rw [List.getElem?_set_self hpt_bd, Option.getD_some, List.getElem?_set_ne hne]
      obtain ⟨_, _, j, hj, hj_ne, hj_eq⟩ := hpt_ok b hb_lt
      rw [hcand_div, hj_eq]
      exact (units_kimp_ne hc (Nat.lt_trans hj hi_lt) hi_lt (Nat.ne_of_lt hj) hj_ne hki_ne).symm
    · by_cases hb_eq : b = part_n
      · subst b
        have ha_lt : a < part_n := sweep_lt_of_lt_succ_ne ha ha_eq
        rw [List.getElem?_set_ne (Ne.symm ha_eq), List.getElem?_set_self hpt_bd, Option.getD_some]
        obtain ⟨_, _, j, hj, hj_ne, hj_eq⟩ := hpt_ok a ha_lt
        rw [hcand_div, hj_eq]
        exact units_kimp_ne hc (Nat.lt_trans hj hi_lt) hi_lt (Nat.ne_of_lt hj) hj_ne hki_ne
      · rw [List.getElem?_set_ne (Ne.symm ha_eq), List.getElem?_set_ne (Ne.symm hb_eq)]
        exact hpt_nd a (sweep_lt_of_lt_succ_ne ha ha_eq) b (sweep_lt_of_lt_succ_ne hb hb_eq) hne

/-! ## 3. Small-Footprint Callee Call Wrappers -/

private theorem units_flip_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv bb_n part_n bl : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hlit : bl.toNat <
      2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m)
    (k : Tup Val [.bool] → Expr Val Cont rs)
    (hk : ∀ (ok : Bool) vs' m', UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs' bb_n part_n →
      (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs' ⋆ R) m' → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [.bool]) "kitten_flip_literal"
      (Arg.var hp, Arg.var bl, ()) k) m := by
  rw [arrSet_eq_wsAt _ _ sweepUnitsArrs_nodup] at hm
  focus_slice [.scratch_buf] at hm
  try (dsimp only [ArrVals.get, id] at hm)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hFlip
  refine ⟨ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat,
    h, vs.scratch_buf, _,
    ⟨hu.cone.scr_ge, hu.bounds.scratch_cap_lt, hu.lens .scratch_buf (by decide), hu.cone.inv, hlit⟩,
    by framecalc, fun ok scr' m' hpost hm' => ?_⟩
  (try (fold_pk at hm'); try (fold_pk at hm'); try (fold_pk at hm')
   try (fold_pk at hm'); try (fold_pk at hm')
   unfocus_slice at hm'; try (rw [wsAt_eq_arrSet] at hm')
   try (dsimp only [SetLens.set, arrSetLens, id] at hm'))
  exact hk ok (vs.set .scratch_buf scr') m'
    (unitsInv_scr_only_upd hu hpost.scr_len hpost.prefix_eq hpost.inv hpost.nv_eq
      hpost.tail_eq.2.1 (sweepHwmOk_of_tailEq hu.hwm rfl hpost.tail_eq hpost.nv_eq))
    (by framecalc)
private theorem units_solve_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp rem : BitVec 64}
    {nv bb_n part_n test_lit : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hass : kittenAssumpLits
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf) =
      [test_lit.toNat])
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m) (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ (d fuel' : BitVec 64) (gu' scr' : List (BitVec 32)) m',
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ (h.set_fuel fuel')
        ((vs.set .glue_used gu').set .scratch_buf scr') bb_n part_n →
      (d = 0#64 ∨ d = 10#64 ∨ d = 20#64) →
      (d = 20#64 → ∀ β, ConeModelSet F_cur
        (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat β →
        ¬ (unitsCnf [test_lit.toNat]).Sat β) →
      (Eq ((h.set_fuel fuel').At hp) ⋆ ArrSet (h.set_fuel fuel') sweepUnitsArrs
        ((vs.set .glue_used gu').set .scratch_buf scr') ⋆ R) m' → wp Γ Q X (k (d, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i64]) (bs := [i64]) "kissat_sweep_solve"
      (Arg.var hp, Arg.var nv, Arg.var rem, ()) k) m := by
  rw [arrSet_eq_wsAt _ _ sweepUnitsArrs_nodup] at hm
  focus_slice [.glue_used, .scratch_buf] at hm
  try (dsimp only [ArrVals.get, id] at hm)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSolve
  refine ⟨h, vs.glue_used, vs.scratch_buf,
    ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat,
    _, hu.bounds.scratch_cap_lt, hu.lens .glue_used (by decide), hu.lens .scratch_buf (by decide),
    hu.cone.inv, hu.cone.nv_le_maxV, by framecalc,
    fun d fuel' gu' scr' m' hgu' hscr' hfuel' hgu_eq hscr_pre hinv' _ hnv' htl' _ hass' _
      hd h20 hm' => ?_⟩
  have hhwm' : SweepHwmOk (h.set_fuel fuel') gu' scr' := by
    have h1 := sweepHwmOk_of_tailEq (h' := h.set_fuel fuel') hu.hwm rfl htl' hnv'
    have h33 : gu'[swpGuHwm]? = vs.glue_used[swpGuHwm]? :=
      hgu_eq 33 (by decide) (by decide) (by decide)
    dsimp only [SweepHwmOk] at h1 ⊢; rwa [h33]
  have hcfg : h.CfgEq (h.set_fuel fuel') := rfl
  have hu' := unitsInv_scr_upd hu hcfg (sweepDenseFrame_set_fuel hu.core.cur_level_zero fuel')
    rfl rfl rfl hfuel' (sweepHdrBounds_set_fuel hu.bounds fuel')
    (sweepKittenHdr_set_fuel hu.khdr fuel') hu.core.witness.inconsistent_sound
    hgu' hgu_eq hscr' hscr_pre hinv' hnv' htl'.2.1 hhwm'
  (try (fold_pk at hm'); try (fold_pk at hm'); try (fold_pk at hm')
   try (fold_pk at hm'); try (fold_pk at hm')
   unfocus_slice at hm'; try (rw [wsAt_eq_arrSet] at hm')
   try (dsimp only [SetLens.set, arrSetLens, id] at hm'))
  exact hk d fuel' gu' scr' m' hu' hd
    (fun h20_eq => by have hu20 := h20 h20_eq; rwa [hass', hass] at hu20) (by framecalc)
private theorem units_refine_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv bb_n part_n : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hRefine : Γ.Has "kissat_sweep_refine_partition_stack" sweepRefinePartStackSpec)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m) (k : Tup Val [i32] → Expr Val Cont rs)
    (hk : ∀ (out_n : BitVec 32) vs' m', UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs' bb_n out_n →
      (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs' ⋆ R) m' → wp Γ Q X (k (out_n, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [i32]) "kissat_sweep_refine_partition_stack"
      (Arg.var hp, Arg.var nv, Arg.var part_n, ()) k) m := by
  have hks := sweep_ks_nv_le_kmv hu.cone
  have hks_mv : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat)
      vs.scratch_buf).nv.toNat ≤ h.max_vars.toNat :=
    Nat.le_trans hu.cone.ks_nv_le_cv hu.bounds.dense.cur_vars_le
  fcarve for sweepRefinePartStackArrs at hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRefine
  refine ⟨h, vs, _, hu.khdr, arrLensOk_subset sweepRefinePartStackArrs_sub_sweepUnits hu.lens,
    hu.cone.nv_le_maxV, hks.2.2.2, hks.1, hks_mv, hu.cone.kext_lt, hu.part_ok,
    by framecalc, fun out_n wsrt' sig' m' hwsrt' hsig' hpart' hm' =>
      hk out_n ((vs.set .wsort wsrt').set .sim_sig sig') m'
        (unitsInv_refine_upd hu hwsrt' hsig' hpart') (by
          fcarve for sweepRefinePartStackArrs
          rw [ArrSet.set_of_not_mem (as := sweepUnitsArrs.filter (· ∉ sweepRefinePartStackArrs))
              (a := .sim_sig) (by decide) sig',
            ArrSet.set_of_not_mem (as := sweepUnitsArrs.filter (· ∉ sweepRefinePartStackArrs))
              (a := .wsort) (by decide) wsrt']
          framecalc)⟩
private theorem units_saveCore_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv bb_n part_n acap : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hSave : Γ.Has "kitten_save_core_to_top" kittenSaveCoreToTopSpec)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hacap : acap.toNat ≤
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).acap.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m) (k : Tup Val [i32] → Expr Val Cont rs)
    (hk : ∀ (c_cnt : BitVec 32) (scr' : List (BitVec 32)) m',
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h (vs.set .scratch_buf scr') bb_n part_n →
      c_cnt.toNat ≤ acap.toNat →
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').acap =
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).acap →
      (0 < c_cnt.toNat →
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').alen.toNat ≤
          acap.toNat - c_cnt.toNat) →
      (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs (vs.set .scratch_buf scr') ⋆ R) m' →
      wp Γ Q X (k (c_cnt, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [i32]) "kitten_save_core_to_top"
      (Arg.var hp, Arg.var acap, ()) k) m := by
  rw [arrSet_eq_wsAt _ _ sweepUnitsArrs_nodup] at hm
  focus_slice [.scratch_buf] at hm
  try (dsimp only [ArrVals.get, id] at hm)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSave
  refine ⟨ConeModelSet F_cur (sweepKExt (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat,
    h, vs.scratch_buf, _,
    ⟨hu.cone.scr_ge, hu.bounds.scratch_cap_lt, hu.lens .scratch_buf (by decide), hu.cone.inv,
      hacap⟩,
    by framecalc, fun c_cnt scr' m' hpost hm' => ?_⟩
  (try (fold_pk at hm'); try (fold_pk at hm'); try (fold_pk at hm')
   try (fold_pk at hm'); try (fold_pk at hm')
   unfocus_slice at hm'; try (rw [wsAt_eq_arrSet] at hm')
   try (dsimp only [SetLens.set, arrSetLens, id] at hm'))
  exact hk c_cnt scr' m'
    (unitsInv_scr_only_upd hu hpost.scr_len hpost.prefix_eq hpost.inv hpost.nv_eq
      hpost.max_v_eq (sweepHwmOk_of_tailEq hu.hwm rfl hpost.tail_eq hpost.nv_eq))
    hpost.core_le hpost.acap_eq
    (fun hpos => by rw [hpost.alen_eq]; exact hpost.alen_le_off hpos) (by framecalc)
private theorem units_applyCore_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv bb_n part_n off cnt : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hApply : Γ.Has "kissat_sweep_apply_core" sweepApplyCoreSpec)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hbd : off.toNat + cnt.toNat ≤
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).acap.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m)
    (k : Tup Val [.bool] → Expr Val Cont rs)
    (hk : ∀ (ok : Bool) h' vs' m',
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n →
      (ok = false → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m' → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_sweep_apply_core"
      (Arg.var hp, Arg.var off, Arg.var cnt, ()) k) m := by
  fcarve for sweepApplyCoreArrs at hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hApply
  refine ⟨h, F0, F_cur, vs, _, hu.khdr, hu.core,
    arrLensOk_subset sweepApplyCoreArrs_sub_sweepUnits hu.lens, hu.cone.inv, hu.cone.kext_lt, hbd,
    by framecalc,
    fun ok h' vs_sub m' hfr1 hcv1 hfuel1 hb1 hcore1 hlens1 hout1 hscr1 hfail _ hm' =>
      hk ok h' vs_sub m'
        (unitsInv_applyCore_upd hu hfr1 hcv1 hfuel1 hb1 hcore1 hlens1 hout1 hscr1)
        (fun hf => (hfail hf).1) (by
          fcarve for sweepApplyCoreArrs
          rw [arrSet_congr_hdr_vals (as := sweepUnitsArrs.filter (· ∉ sweepApplyCoreArrs))
            hfr1.hdr.cfg fun a ha => hout1 a (by simpa using (List.mem_filter.mp ha).2)]
          framecalc)⟩
private theorem units_assign_unit_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv bb_n part_n gl : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hgl_lt : gl.toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [gl.toNat]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m)
    (k : Tup Val [.bool] → Expr Val Cont rs)
    (hk : ∀ (ok : Bool) h' vs' m',
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n →
      (ok = false → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m' → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit"
      (Arg.var hp, Arg.var gl, ()) k) m := by
  let w := hu.core.witness
  have hau_ok : AssignUnitOk F0 F_cur h vs :=
    { max_vars_lt := hu.bounds.dense.max_vars_lt
      cur_vars_le := hu.bounds.dense.cur_vars_le
      trail_end_le := hu.bounds.dense.trail_end_le
      propagated_le := hu.bounds.dense.propagated_le
      cur_level_lt := h.cur_level.isLt
      arr_lens := arrLensOk_subset assignUnitArrs_sub_sweepUnits hu.lens
      trail_ok :=
        { ext_sound := w.ext_sound, cur_level_le := w.cur_level_le
          inconsistent_sound := w.inconsistent_sound, trail_lits_lt := w.trail_lits_lt
          trail_vars_nodup := w.trail_vars_nodup, vals_domain := w.vals_domain
          vals_neg_iff := w.vals_neg_iff, trail_vals_true := w.trail_vals_true
          vals_pos_on_trail := w.vals_pos_on_trail, vals_lvl_le := w.vals_lvl_le
          dec_earliest := w.dec_earliest, levels_inhabited := w.levels_inhabited
          vals_level0_sound := w.vals_level0_sound, trail_pos_inv := w.trail_pos_inv
          vals_level0_rsn_none := w.vals_level0_rsn_none, frame_trail_lt := w.frame_trail_lt
          frame_trail_mono := w.frame_trail_mono
          frame_trail_before_lt := w.frame_trail_before_lt } }
  fcarve for assignUnitArrs at hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hUnit
  refine ⟨F0, F_cur, h, vs, _, hau_ok, fun _ => hent, by framecalc,
    fun ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs_sub m' hau hm' => ?_⟩
  let h1 := assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
  have hfr1 := sweepDenseFrame_of_assignUnitHdr (h := h) te' prop' cl' unass' unfl' inc' ta' ba'
    hl' qsi' qss' qf' ql' hau.cur_level_zero
  have hb1 := sweepHdrBounds_of_assignUnitHdr hu.bounds te' prop' cl' unass' unfl' inc' ta' ba'
    hl' qsi' qss' qf' ql' hau.ok_post.trail_end_le hau.ok_post.propagated_le
  have hcfg : h.CfgEq h1 := hfr1.hdr.cfg; have huo := hau.unowned_eq
  exact hk ok h1 vs_sub m'
    (unitsInv_assign_upd hu hcfg hfr1 rfl rfl rfl hb1 hau huo)
    (fun hf => (hau.on_false_lt hgl_lt hf).1) (by
      fcarve for assignUnitArrs
      rw [arrSet_congr_hdr_vals (as := sweepUnitsArrs.filter (· ∉ assignUnitArrs))
        hcfg fun a ha => huo a (by simpa using (List.mem_filter.mp ha).2)]
      framecalc)
private theorem unitsInv_shrink_bb_n {F0 F_cur h₀ hp nv vs₀ h vs bb_n bb_n' part_n}
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n) (hle : bb_n'.toNat ≤ bb_n.toNat) :
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n' part_n :=
  ⟨hu.fr, hu.cv, hu.fuel, hu.bounds, hu.khdr, hu.core, hu.lens, hu.out, hu.ar, hu.ws1,
    hu.gu_other, hu.scr_pre, hu.cone, hu.hwm, hu.mv_eq, hu.nv_eq,
    Nat.le_trans hle hu.bb_n_le, fun idx hi => hu.bb_ok idx (Nat.lt_of_lt_of_le hi hle),
    hu.part_ok⟩

/-! ## 4. Modular C0 AST Shorthands -/

private c0_subexpr_slice! swUnitsTopSlice from kissat_sweep_backbone_units_body at []
  cut [k_init at [to_jnz 2, jnzF, to_group]]
private c0_subexpr_slice! swUnitsInitLoopSub from kissat_sweep_backbone_units_body at [to_jnz 2,
  jnzF, to_group]
  cut [cont at [body 0, to_jnz, jnzF, to_group]]
private c0_subexpr! swUnitsOuterSub from kissat_sweep_backbone_units_body at [to_jnz 2, jnzF,
  to_group, body 0, to_jnz, jnzF, to_group]
private c0_subexpr_slice! swUnitsOuterSlice from swUnitsOuterSub at []
  cut [k_af at [entry, body 0, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, body 0],
       k_fl at [entry, body 0, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, entry]]
private c0_subexpr! swUnitsFlipSub from swUnitsOuterSub at [entry, body 0, to_jnz, jnzT, to_jnz,
  jnzT, to_jnz, jnzT, to_jnz, jnzT, entry]
private c0_subexpr! swUnitsAfterFlipSub from swUnitsOuterSub at [entry, body 0, to_jnz, jnzT,
  to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, body 0]
private c0_subexpr_slice! swUnitsAfterFlipSlice from swUnitsAfterFlipSub at []
  cut [k_fr at [to_jnz 3, jnzF, body 0]]
private c0_subexpr! swUnitsFlipRemSub from swUnitsAfterFlipSub at [to_jnz 3, jnzF, body 0]
private c0_subexpr_slice! swUnitsFlipRemSlice from swUnitsFlipRemSub at []
  cut [k_sd at [body 0, body 0]]
private c0_subexpr! swUnitsSolveDispatchSub from swUnitsFlipRemSub at [body 0, body 0]
private c0_subexpr_slice! swUnitsSolveDispatchSlice from swUnitsSolveDispatchSub at []
  cut [k_flt at [to_group, entry, to_jnz, jnzT], k_d20 at [to_group, entry, to_jnz, jnzF]]
private c0_subexpr! swUnitsFilterSub from swUnitsSolveDispatchSub at [to_group, entry, to_jnz, jnzT]
private c0_subexpr! swUnitsD20Sub from swUnitsSolveDispatchSub at [to_group, entry, to_jnz, jnzF]

set_option maxRecDepth 8192 in
private theorem swUnitsSolveDispatch_decomp (hp k assump kvals k_ext vals bb rem : Val i64)
    (nv b1 part_n blit gl : Val i32) (J_lp : Tup Cont [[i32, i32]]) :
    swUnitsSolveDispatchSub hp nv k assump kvals k_ext vals bb J_lp part_n b1 blit gl rem =
      swUnitsSolveDispatchSlice hp nv k assump J_lp blit rem
        (fun Ja => swUnitsFilterSub hp nv kvals k_ext vals bb part_n b1 Ja)
        (fun d Ja => swUnitsD20Sub hp k k_ext vals part_n b1 gl d Ja) := rfl

set_option maxRecDepth 8192 in
private theorem swUnitsFlipRem_decomp (hp tlim k assump kvals k_ext vals bb : Val i64)
    (nv b1 part_n blit gl : Val i32) (J_lp : Tup Cont [[i32, i32]]) :
    swUnitsFlipRemSub hp nv tlim k assump kvals k_ext vals bb J_lp part_n b1 blit gl =
      swUnitsFlipRemSlice hp tlim k J_lp part_n b1 blit (fun rem =>
        swUnitsSolveDispatchSub hp nv k assump kvals k_ext vals bb J_lp part_n b1 blit gl rem) :=
  rfl

set_option maxRecDepth 8192 in
private theorem swUnitsAfterFlip_decomp (hp tlim k lvl assump kvals k_ext vals fl bb : Val i64)
    (nv bb_n part_n : Val i32) (J_out J_lp : Tup Cont [[i32, i32]]) :
    swUnitsAfterFlipSub hp nv tlim k lvl assump kvals k_ext vals fl bb J_out J_lp part_n bb_n =
      swUnitsAfterFlipSlice lvl kvals k_ext vals fl bb J_out J_lp part_n bb_n (fun b1 blit gl =>
        swUnitsFlipRemSub hp nv tlim k assump kvals k_ext vals bb J_lp part_n b1 blit gl) := rfl

set_option maxRecDepth 8192 in
private theorem swUnitsOuter_decomp (hp tlim k lvl assump kvals k_ext vals fl bb : Val i64)
    (nv bb_n part_n : Val i32) :
    swUnitsOuterSub hp nv tlim k lvl assump kvals k_ext vals fl bb bb_n part_n =
      swUnitsOuterSlice hp tlim k bb_n part_n
        (fun J_out J_lp part_n' bb_n' =>
          swUnitsAfterFlipSub hp nv tlim k lvl assump kvals k_ext vals fl bb J_out J_lp
            part_n' bb_n')
        (fun J_out bb_n' part_n' J_after =>
          swUnitsFlipSub hp tlim k bb J_out bb_n' part_n' J_after) := rfl

set_option maxRecDepth 8192 in
private theorem swUnitsTop_eq (hp tlim : Val i64) (nv rbit_in : Val i32) :
    kissat_sweep_backbone_units_body Val Cont (hp, nv, rbit_in, tlim, ()) =
      swUnitsTopSlice hp nv (fun k lvl assump kvals k_imp k_ext cone_v vals fl bb part ce =>
        swUnitsInitLoopSub nv kvals k_imp cone_v vals fl bb part ce (fun bb_n part_n =>
          swUnitsOuterSub hp nv tlim k lvl assump kvals k_ext vals fl bb bb_n part_n)) := rfl

set_option allowUnsafeReducibility true in
attribute [irreducible] swUnitsInitLoopSub swUnitsFlipSub swUnitsFilterSub swUnitsD20Sub
  swUnitsSolveDispatchSub swUnitsFlipRemSub swUnitsAfterFlipSub swUnitsOuterSub

/-! ## 5. Modular Sub-WP Proofs -/

private theorem units_init_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ : FullHdr} {hp : BitVec 64}
    {nv : BitVec 32} {vs₀ : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hkhdr₀ : SweepKittenHdr h₀ hp) (hcore₀ : SweepCoreInvW F0 F_cur h₀ vs₀)
    (hlens₀ : ArrLensOk h₀ sweepUnitsArrs vs₀) (hcone₀ : SweepConeOk F_cur h₀ vs₀ nv.toNat)
    (hhwm₀ : SweepHwmOk h₀ vs₀.glue_used vs₀.scratch_buf)
    (hm₀ : (Eq (h₀.At hp) ⋆ ArrSet h₀ sweepUnitsArrs vs₀ ⋆ R) m)
    (cont : Val i32 → Val i32 → Expr Val Cont [i64])
    (hCont : ∀ (bb_n part_n : BitVec 32) (vs₁ : ArrVals) (m₁ : Mem 64),
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h₀ vs₁ bb_n part_n →
      (Eq (h₀.At hp) ⋆ ArrSet h₀ sweepUnitsArrs vs₁ ⋆ R) m₁ →
      wp Γ Q X (cont bb_n part_n) m₁) :
    let L := kittenLayoutOfCap h₀.scratch_cap.toNat
    let ks₀ := kittenStateOfScratch L vs₀.scratch_buf
    let E₀ := kittenSubOf L ks₀.max_v.toNat
    wp Γ Q X (swUnitsInitLoopSub nv (L.kPtr h₀.scratch_buf + BitVec.ofNat 64 (4 * E₀.oVals))
      (h₀.scratch_buf + 5120#64) h₀.work_stk1 h₀.values h₀.flags h₀.shrink_stk h₀.sim_sig
      h₀.min_clr cont) m := by
  intro L ks₀ E₀
  have hscr_ge := hcone₀.scr_ge; have hscr_lt := hkhdr₀.1.scratch_cap_lt
  have hL_valid := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hscr_len₀ : vs₀.scratch_buf.length = h₀.scratch_cap.toNat := hlens₀ .scratch_buf (by decide)
  have hscr_L₀ : vs₀.scratch_buf.length = L.scrLen := hscr_len₀.trans hL_scr.symm
  have hks₀_bds := sweep_ks_nv_le_kmv hcone₀
  have hk6_le₀ := (classes_k6_scr_le h₀ vs₀.scratch_buf.length nv.toNat hscr_ge hscr_lt
    hscr_len₀).1
  have hcv_le₀ := hkhdr₀.1.dense.cur_vars_le; have hmv_lt₀ := hkhdr₀.1.dense.max_vars_lt
  have hsig_len₀ : vs₀.sim_sig.length = h₀.max_vars.toNat := hlens₀ .sim_sig (by decide)
  have hmc_len₀ : vs₀.min_clr.length = h₀.max_vars.toNat := hlens₀ .min_clr (by decide)
  have hbb_len₀ : vs₀.shrink_stk.length = h₀.max_vars.toNat := hlens₀ .shrink_stk (by decide)
  have hws1_len₀ : vs₀.work_stk1.length = 2 * h₀.max_vars.toNat := hlens₀ .work_stk1 (by decide)
  have hfl_len₀ : vs₀.flags.length = h₀.max_vars.toNat := hlens₀ .flags (by decide)
  have hval_len₀ : vs₀.values.length = 2 * h₀.max_vars.toNat := hlens₀ .values (by decide)
  have hmv_30 : h₀.max_vars.toNat < 2 ^ 30 := sweep_lt30_of_db hmv_lt₀
  have hnv_cv₀ := hcone₀.nv_le_cv; have hnv_pos₀ := hcone₀.nv_pos
  have hmv_pos₀ : 1 ≤ h₀.max_vars.toNat := Nat.le_trans hnv_pos₀ (Nat.le_trans hnv_cv₀ hcv_le₀)
  have hpart_init_len : (swpUnpackU64List vs₀.sim_sig).length = 2 * h₀.max_vars.toNat := by
    rw [swpUnpackU64List_length, hsig_len₀]
  have hk6_le_scr₀ : L.k6Base ≤ vs₀.scratch_buf.length := uk_k6_le_scr hk6_le₀
  have htake_len : (vs₀.scratch_buf.take L.k6Base).length = L.k6Base :=
    List.length_take_of_le hk6_le_scr₀
  have hkvals_len : ks₀.vals.length = 2 * E₀.effV := hcone₀.inv.shapes.vals_len
  have heff₀ : E₀.effV = ks₀.max_v.toNat := Proofs.Kitten.kittenSubOf_effV hcone₀.inv.heff
  rw [arrSet_eq_wsAt _ _ sweepUnitsArrs_nodup] at hm₀
  focus_slice [.min_clr, .shrink_stk, .sim_sig, .work_stk1, .flags, .values, .scratch_buf] at hm₀
  try (dsimp only [ArrVals.get, id] at hm₀)
  rw [array64_eq_array, swp_array_i64_eq_i32_unpack h₀.sim_sig vs₀.sim_sig
      (Nat.le_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left
        (hsig_len₀ ▸ hmv_30) (by decide)) (by decide))),
    sweep_expose_kvals_op hL_valid hscr_L₀ hcone₀.inv] at hm₀
  let rest₀ := sweepKvalsRest E₀ (L.kPtr h₀.scratch_buf) ks₀ ⋆
    Ws.Rest (arrSetLens h₀ sweepUnitsArrs sweepUnitsArrs_nodup).toStateLens vs₀
      [.min_clr, .shrink_stk, .sim_sig, .work_stk1, .flags, .values, .scratch_buf] ⋆ R
  let InitSt := BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 32) ×
    List (BitVec 32) × List (BitVec 32)
  let InitInv : InitSt → Mem 64 → Prop := fun (bn, pn, ii, ce, bb, part) ml =>
    ii.toNat ≤ nv.toNat ∧ bn.toNat ≤ ii.toNat ∧ pn.toNat ≤ ii.toNat ∧
    ce.length = h₀.max_vars.toNat ∧ bb.length = h₀.max_vars.toNat ∧
    part.length = 2 * h₀.max_vars.toNat ∧
    (∀ idx < bn.toNat, (bb[idx]?.getD 0#32).toNat < 2 * ks₀.nv.toNat) ∧
    (∀ idx < pn.toNat,
      (part[idx]?.getD 0#32).toNat < 2 * ks₀.nv.toNat ∧
      part[idx]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
      ∃ j < ii.toNat, vs₀.scratch_buf[1280 + j]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
        (part[idx]?.getD 0#32).toNat / 2 =
          (vs₀.scratch_buf[1280 + j]?.getD 0xFFFFFFFF#32).toNat) ∧
    (∀ a < pn.toNat, ∀ b < pn.toNat, a ≠ b →
      (part[a]?.getD 0#32).toNat / 2 ≠ (part[b]?.getD 0#32).toNat / 2) ∧
    (Eq (h₀.At hp) ⋆ array (t := i32) h₀.min_clr ce ⋆ array (t := i32) h₀.shrink_stk bb ⋆
      array (t := i32) h₀.sim_sig part ⋆ array (t := i32) h₀.work_stk1 vs₀.work_stk1 ⋆
      array (t := i32) h₀.flags vs₀.flags ⋆ array (t := i8) h₀.values vs₀.values ⋆
      array (t := i32) h₀.scratch_buf (vs₀.scratch_buf.take L.k6Base) ⋆
      array (t := i8) (L.kPtr h₀.scratch_buf + BitVec.ofNat 64 (4 * E₀.oVals)) ks₀.vals ⋆
      rest₀) ml
  unfold swUnitsInitLoopSub
  refine wp_while_record_mem (ts := [i32, i32, i32])
    (fun st : InitSt => (st.1, st.2.1, st.2.2.1, ()))
    (fun st => nv.toNat - st.2.2.1.toNat) InitInv ?_ ?_
  · intro _ hLp
    sym => fsteps_nogrp; ftactic =>
        exact hLp (0#32, 0#32, 0#32, vs₀.min_clr, vs₀.shrink_stk, swpUnpackU64List vs₀.sim_sig) m
          ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hmc_len₀, hbb_len₀, hpart_init_len,
           fun _ h => absurd h (Nat.not_lt_zero _),
           fun _ h => absurd h (Nat.not_lt_zero _),
           fun _ h => absurd h (Nat.not_lt_zero _),
           by fperm [rest₀, L, ks₀, E₀] hm₀⟩
  · rintro _ ⟨bn, pn, ii, ce, bb, part⟩ ml
      ⟨hii_le, hbn_le, hpn_le, hce_len, hbb_len, hpt_len, hbb_ok, hpt_ok, hpt_nd, hml⟩ hLp
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hii_lt : ii.toNat < nv.toNat := by assumption
          have hii_mv : ii.toNat < h₀.max_vars.toNat :=
            Nat.lt_of_lt_of_le hii_lt (Nat.le_trans hnv_cv₀ hcv_le₀)
          have hii_k6 : 1280 + ii.toNat < L.k6Base :=
            Nat.add_lt_add_left (sweep_lt_2mul (Nat.lt_of_lt_of_le hii_lt hcone₀.nv_le_maxV)) 1280
          have htake_i : 1280 + ii.toNat < (vs₀.scratch_buf.take L.k6Base).length :=
            htake_len.symm ▸ hii_k6
          have hii_ws1 : ii.toNat < vs₀.work_stk1.length := hws1_len₀.symm ▸ sweep_lt_2mul hii_mv
          have hii_ce : ii.toNat < ce.length := hce_len.symm ▸ hii_mv
          sym => fsteps_nogrp; ftactic =>
              rename_i m_ce pk_ce hpk_ce _ hm_ce
              rw [hpk_ce] at hm_ce; clear hml
              let IfSt := BitVec 32 × BitVec 32 × List (BitVec 32) × List (BitVec 32)
              let IfInv : IfSt → Mem 64 → Prop := fun (bn', pn', bb', part') m1 =>
                bn'.toNat ≤ ii.toNat + 1 ∧ pn'.toNat ≤ ii.toNat + 1 ∧
                bb'.length = h₀.max_vars.toNat ∧ part'.length = 2 * h₀.max_vars.toNat ∧
                (∀ idx < bn'.toNat, (bb'[idx]?.getD 0#32).toNat < 2 * ks₀.nv.toNat) ∧
                (∀ idx < pn'.toNat,
                  (part'[idx]?.getD 0#32).toNat < 2 * ks₀.nv.toNat ∧
                  part'[idx]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
                  ∃ j < ii.toNat + 1,
                    vs₀.scratch_buf[1280 + j]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
                    (part'[idx]?.getD 0#32).toNat / 2 =
                      (vs₀.scratch_buf[1280 + j]?.getD 0xFFFFFFFF#32).toNat) ∧
                (∀ a < pn'.toNat, ∀ b < pn'.toNat, a ≠ b →
                  (part'[a]?.getD 0#32).toNat / 2 ≠ (part'[b]?.getD 0#32).toNat / 2) ∧
                (Eq (h₀.At hp) ⋆ array (t := i32) h₀.min_clr (ce.set ii.toNat 0#32) ⋆
                  array (t := i32) h₀.shrink_stk bb' ⋆ array (t := i32) h₀.sim_sig part' ⋆
                  array (t := i32) h₀.work_stk1 vs₀.work_stk1 ⋆
                  array (t := i32) h₀.flags vs₀.flags ⋆ array (t := i8) h₀.values vs₀.values ⋆
                  array (t := i32) h₀.scratch_buf (vs₀.scratch_buf.take L.k6Base) ⋆
                  array (t := i8) (L.kPtr h₀.scratch_buf + BitVec.ofNat 64 (4 * E₀.oVals))
                    ks₀.vals ⋆ rest₀) m1
              refine wp_join_state (ts := [i32, i32]) (fun st : IfSt => (st.1, st.2.1, ()))
                IfInv ?_ ?_
              · rintro _ ⟨bn', pn', bb', part'⟩ m1 ⟨h1, h2, h3, h4, h5, h6, h7, hm1⟩
                rw [Blocks.get_here]; dsimp only
                have hii1 : (ii + 1#32).toNat = ii.toNat + 1 := sweep_bv32_add1_of_lt hii_lt
                sym => fsteps_nogrp; ftactic =>
                    exact hLp (bn', pn', ii + 1#32, ce.set ii.toNat 0#32, bb', part') m1
                      (by dsimp only; rw [hii1]; exact sweep_sub_lt_sub (Nat.lt_succ_self _) hii_lt)
                      ⟨by rw [hii1]; exact hii_lt, by rw [hii1]; exact h1, by rw [hii1]; exact h2,
                       by rw [List.length_set, hce_len], h3, h4, h5, by rw [hii1]; exact h6, h7,
                       hm1⟩
              · intro J_if hJ_if
                have hskip : J_if (bn, pn, ()) m_ce :=
                  hJ_if (bn, pn, bb, part) m_ce ⟨Nat.le_succ_of_le hbn_le,
                    Nat.le_succ_of_le hpn_le, hbb_len, hpt_len, hbb_ok,
                    fun idx hidx => by
                      obtain ⟨a1, a2, j, hj, a3, a4⟩ := hpt_ok idx hidx
                      exact ⟨a1, a2, j, Nat.lt_succ_of_lt hj, a3, a4⟩, hpt_nd,
                    by dsimp only [FullHdr.At, rest₀, L, ks₀, E₀] at hm_ce ⊢; framecalc⟩
                have hgv_lt : (vs₀.work_stk1[ii.toNat]'hii_ws1).toNat < h₀.cur_vars.toNat := by
                  have h1 := hcone₀.cone_lt ii.toNat hii_lt
                  rwa [List.getElem?_eq_getElem hii_ws1, Option.getD_some] at h1
                have hgv_mv : (vs₀.work_stk1[ii.toNat]'hii_ws1).toNat < h₀.max_vars.toNat :=
                  Nat.lt_of_lt_of_le hgv_lt hcv_le₀
                have hgv_fl : (vs₀.work_stk1[ii.toNat]'hii_ws1).toNat < vs₀.flags.length :=
                  hfl_len₀.symm ▸ hgv_mv
                have hgv_val : 2 * (vs₀.work_stk1[ii.toNat]'hii_ws1).toNat < vs₀.values.length :=
                  hval_len₀.symm ▸ Nat.mul_lt_mul_of_pos_left hgv_mv Nat.zero_lt_two
                have hcomm : ii.toNat + 1280 = 1280 + ii.toNat := Nat.add_comm _ _
                have htake_i' : ii.toNat + 1280 < (vs₀.scratch_buf.take L.k6Base).length :=
                  hcomm.symm ▸ htake_i
                have hki_eq : (vs₀.scratch_buf.take L.k6Base)[ii.toNat + 1280]'htake_i' =
                    vs₀.scratch_buf[1280 + ii.toNat]?.getD 0xFFFFFFFF#32 := by
                  have hscr_i : 1280 + ii.toNat < vs₀.scratch_buf.length :=
                    Nat.lt_of_lt_of_le hii_k6 hk6_le_scr₀
                  simp only [hcomm, List.getElem_take, List.getElem?_eq_getElem hscr_i,
                    Option.getD_some]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hki_ne_take :
                          (vs₀.scratch_buf.take L.k6Base)[ii.toNat + 1280]'htake_i' ≠
                            0xFFFFFFFF#32 := by assumption
                      have hki_ne : vs₀.scratch_buf[1280 + ii.toNat]?.getD 0xFFFFFFFF#32 ≠
                          0xFFFFFFFF#32 := hki_eq ▸ hki_ne_take
                      have hki_lt : (vs₀.scratch_buf[1280 + ii.toNat]?.getD 0xFFFFFFFF#32).toNat <
                          ks₀.nv.toNat := by
                        rcases hcone₀.kimp_ok ii.toNat hii_lt with hff | ⟨hlt, _⟩
                        · exact absurd hff hki_ne
                        · exact hlt
                      have hknv_le_kmv₀ : ks₀.nv.toNat ≤ ks₀.max_v.toNat := hks₀_bds.1
                      have hkmv_le8₀ : ks₀.max_v.toNat ≤ 8192 := hks₀_bds.2.2.1
                      let ki_v := (vs₀.scratch_buf.take L.k6Base)[ii.toNat + 1280]'htake_i'
                      have hl0_lt : 2 * ki_v.toNat < ks₀.vals.length := by
                        dsimp only [ki_v]; rw [hki_eq, hkvals_len, heff₀]
                        exact Nat.mul_lt_mul_of_pos_left
                          (Nat.lt_of_lt_of_le hki_lt hknv_le_kmv₀) Nat.zero_lt_two
                      refine wp_join_state1 (t := i32) (α := BitVec 32) (fun c => c)
                        (fun c m1 => m1 = m_ce ∧ c.toNat < 2 * ks₀.nv.toNat ∧
                          c.toNat / 2 =
                            (vs₀.scratch_buf[1280 + ii.toNat]?.getD 0xFFFFFFFF#32).toNat) ?_ ?_
                      · rintro _ cand m1 ⟨rfl, hcand_lt, hcand_div⟩
                        rw [Blocks.get_here]; dsimp only
                        have hbn_bd : bn.toNat < bb.length :=
                          hbb_len.symm ▸ Nat.lt_of_le_of_lt hbn_le hii_mv
                        have hpn_bd : pn.toNat < part.length :=
                          hpt_len.symm ▸ sweep_lt_2mul (Nat.lt_of_le_of_lt hpn_le hii_mv)
                        sym => fsteps_nogrp; ftactic =>
                            fold_pk at hm_ce; fold_pk at hm_ce
                            have hbn1 : (bn + 1#32).toNat = bn.toNat + 1 :=
                              uk_bv32_add1_mv (Nat.lt_of_le_of_lt hbn_le hii_mv) (Nat.le_refl _)
                                hmv_30
                            have hpn1 : (pn + 1#32).toNat = pn.toNat + 1 :=
                              uk_bv32_add1_mv (Nat.lt_of_le_of_lt hpn_le hii_mv) (Nat.le_refl _)
                                hmv_30
                            obtain ⟨hb', hp', hnd'⟩ := units_init_push_inv hcone₀ hii_lt hbn_le
                              hpn_le hbb_len hpt_len hcv_le₀ hbb_ok hpt_ok hpt_nd hki_ne
                              hcand_lt hcand_div
                            exact hJ_if (bn + 1#32, pn + 1#32, bb.set bn.toNat cand,
                              part.set pn.toNat cand) _
                              ⟨hbn1 ▸ Nat.add_le_add_right hbn_le 1,
                               hpn1 ▸ Nat.add_le_add_right hpn_le 1,
                               by rw [List.length_set, hbb_len], by rw [List.length_set, hpt_len],
                               by rw [hbn1]; exact hb', by rw [hpn1]; exact hp',
                               by rw [hpn1]; exact hnd', by framecalc⟩
                      · intro J_c hJ_c
                        have hki_30 : ki_v.toNat < 2 ^ 30 := by
                          dsimp only [ki_v]; rw [hki_eq]
                          exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hki_lt hknv_le_kmv₀)
                            (Nat.le_trans hkmv_le8₀ (by decide))
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hsh1 := bv32_shl1_or_bit ki_v 1#32 hki_30 (by decide)
                              refine ⟨rfl, ?_, ?_⟩
                              · change ((ki_v <<< 1#32) ||| 1#32).toNat < _
                                rw [hsh1]; dsimp only [ki_v]; rw [hki_eq]
                                exact sweep_2mul_lt_of_lt hki_lt _ (by decide)
                              · change ((ki_v <<< 1#32) ||| 1#32).toNat / 2 = _
                                rw [hsh1]; dsimp only [ki_v]; rw [hki_eq]
                                rw [Nat.mul_add_div Nat.zero_lt_two, show (1#32).toNat / 2 = 0 from
                                  rfl,
                                  Nat.add_zero]
                          · ftactic =>
                              have hsh0 := bv32_shl1_0 hki_30
                              refine ⟨rfl, ?_, ?_⟩
                              · change (ki_v <<< 1).toNat < _
                                rw [hsh0]; dsimp only [ki_v]; rw [hki_eq]
                                exact Nat.mul_lt_mul_of_pos_left hki_lt Nat.zero_lt_two
                              · change (ki_v <<< 1).toNat / 2 = _
                                rw [hsh0]; dsimp only [ki_v]; rw [hki_eq]
                                exact Nat.mul_div_right _ Nat.zero_lt_two
                  · ftactic => exact hskip
                  · ftactic => exact hskip
                  · ftactic => exact hskip
      · ftactic =>
          have hpn_mv : pn.toNat ≤ h₀.max_vars.toNat :=
            Nat.le_trans hpn_le (Nat.le_trans hii_le (Nat.le_trans hnv_cv₀ hcv_le₀))
          have hpn_bd : pn.toNat < part.length := hpt_len.symm ▸ Nat.lt_of_le_of_lt hpn_mv
              (by rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right hmv_pos₀)
          sym => fsteps_nogrp; ftactic =>
              rename_i m1 pk_pt hpk_pt _ hm1
              rw [hpk_pt] at hm1; clear hml
              let part1 := part.set pn.toNat 0xFFFFFFFF#32
              let sig1 := swpPackU32List part1
              let vs₁ := ((vs₀.set .min_clr ce).set .shrink_stk bb).set .sim_sig sig1
              have hpt1_len : part1.length = 2 * h₀.max_vars.toNat := by simp [part1, hpt_len]
              have hpt1_ev : part1.length % 2 = 0 := by rw [hpt1_len]; exact Nat.mul_mod_right 2 _
              have hsig1_len : sig1.length = h₀.max_vars.toNat := by
                rw [swpPackU32List_length, hpt1_len]; exact Nat.mul_div_right _ Nat.zero_lt_two
              have hpn1 : (pn + 1#32).toNat = pn.toNat + 1 :=
                uk_bv32_add1_k (Nat.le_trans hpn_le (Nat.le_trans hii_le hcone₀.nv_le_maxV))
                  (sweep_maxV_bounds hscr_ge).2.1
              have hpart_ok := units_init_to_part_ok hmv_pos₀ hpn_mv hpt_len
                (fun idx hi => ⟨(hpt_ok idx hi).1, (hpt_ok idx hi).2.1⟩) hpt_nd
              have hhm1 : (Eq (h₀.At hp) ⋆ ArrSet h₀ sweepUnitsArrs vs₁ ⋆ R) m1 := by
                have hm1' : (Eq (h₀.At hp) ⋆ (array (t := i32) h₀.min_clr ce ⋆
                    array (t := i32) h₀.shrink_stk bb ⋆ array64 h₀.sim_sig sig1 ⋆
                    array (t := i32) h₀.work_stk1 vs₀.work_stk1 ⋆
                    array (t := i32) h₀.flags vs₀.flags ⋆ array (t := i8) h₀.values vs₀.values ⋆
                    array (t := i32) h₀.scratch_buf vs₀.scratch_buf ⋆
                    (Ws.Rest (arrSetLens h₀ sweepUnitsArrs sweepUnitsArrs_nodup).toStateLens vs₀
                      [.min_clr, .shrink_stk, .sim_sig, .work_stk1, .flags, .values, .scratch_buf] ⋆
                      R))) m1 := by
                  rw [array64_eq_array, swp_array_i64_pack_eq_i32 h₀.sim_sig part1 hpt1_ev
                    (by rw [hpt1_len, ← Nat.mul_assoc]
                        exact Nat.le_of_lt (Nat.lt_trans
                          (Nat.mul_lt_mul_of_pos_left hmv_30 (by decide)) (by decide))),
                    sweep_expose_kvals_op hL_valid hscr_L₀ hcone₀.inv]
                  dsimp only [part1, FullHdr.At, rest₀, L, ks₀, E₀] at hm1 ⊢
                  framecalc
                (try (fold_pk at hm1'); try (fold_pk at hm1'); try (fold_pk at hm1')
                 try (fold_pk at hm1'); try (fold_pk at hm1')
                 unfocus_slice at hm1'; try (rw [wsAt_eq_arrSet] at hm1')
                 try (dsimp only [SetLens.set, arrSetLens, id] at hm1'))
                framecalc
              have hu₁ : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h₀ vs₁ bn (pn + 1#32) :=
                ⟨SweepDenseFrame.refl hcore₀.cur_level_zero, rfl, Nat.le_refl _, hkhdr₀.1, hkhdr₀,
                  sweepCoreInvW_congr hcore₀ rfl rfl rfl rfl hcore₀.cur_level_zero rfl
                    hcore₀.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl,
                  arrLensOk_set (arrLensOk_set (arrLensOk_set hlens₀ .min_clr ce hce_len)
                    .shrink_stk bb hbb_len) .sim_sig sig1 hsig1_len,
                  fun a ha =>
                    (arrVals_get_set_ne_of_not_mem (b := .sim_sig) ha (by decide) sig1).trans
                      ((arrVals_get_set_ne_of_not_mem (b := .shrink_stk) ha (by decide) bb).trans
                        (arrVals_get_set_ne_of_not_mem (b := .min_clr) ha (by decide) ce)),
                  rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
                  sweepConeOk_congr hcone₀ rfl rfl rfl (fun _ _ => rfl) hcone₀.inv rfl,
                  hhwm₀, rfl, rfl,
                  Nat.le_trans hbn_le (Nat.le_trans hii_le (Nat.le_trans hnv_cv₀ hcv_le₀)),
                  hbb_ok, by rw [hpn1]; exact hpart_ok⟩
              exact hCont bn (pn + 1#32) vs₁ m1 hu₁ hhm1
private theorem units_flip_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim : BitVec 64}
    {nv bb_n part_n : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m)
    (J_out : Cont [i32, i32]) (J_after : Cont [i32])
    (hJ_out : ∀ (bn' : BitVec 32) (vs' : ArrVals) (m' : Mem 64),
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs' bn' part_n →
      (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs' ⋆ R) m' →
      J_out (bn', part_n, ()) m')
    (hJ_after : ∀ (bn' : BitVec 32) (vs' : ArrVals) (m' : Mem 64),
      bn'.toNat ≤ bb_n.toNat →
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs' bn' part_n →
      (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs' ⋆ R) m' →
      J_after (bn', ()) m') :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swUnitsFlipSub hp tlim (L.kPtr h.scratch_buf) h.shrink_stk (J_out, ()) bb_n part_n
      (J_after, ())) m := by
  intro L
  have hscr_ge := hu.cone.scr_ge; have hscr_lt := hu.bounds.scratch_cap_lt
  have hL_valid := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have hscr_L : vs.scratch_buf.length = L.scrLen := hscr_len.trans hL_scr.symm
  have hkrd := sweep_scr_k6_read hL_valid hscr_L hu.cone.inv
  have h18_lt : L.k6Base + 18 < vs.scratch_buf.length := hkrd.1 18 (by decide)
  have hkptr_eq : L.kPtr h.scratch_buf = h.scratch_buf + BitVec.ofNat 64 (4 * L.k6Base) := rfl
  have hmv_lt := hu.bounds.dense.max_vars_lt; have hbb_le := hu.bb_n_le
  have hm_s := hm; fbox_ctx hb_m := [hm]
  rw [arrSet_eq_wsAt _ _ sweepUnitsArrs_nodup] at hm_s
  focus_slice [.scratch_buf] at hm_s
  try (dsimp only [ArrVals.get, id] at hm_s)
  unfold swUnitsFlipSub; rw [hkptr_eq]
  sym =>
    fsteps_nogrp
    · ftactic =>
        let FlSt := BitVec 32 × BitVec 32 × ArrVals
        let FlInv : FlSt → Mem 64 → Prop := fun (bq, bp, vs_l) ml =>
          bq.toNat ≤ bp.toNat ∧ bp.toNat ≤ bb_n.toNat ∧
          UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs_l bb_n part_n ∧
          (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs_l ⋆ R) ml
        refine wp_while_record_mem (ts := [i32, i32]) (fun st : FlSt => (st.1, st.2.1, ()))
          (fun st => bb_n.toNat - st.2.1.toNat) FlInv ?_ ?_
        · intro _ hLp
          sym => (fsteps_nogrp; ftactic =>
            exact hLp (0#32, 0#32, vs) m ⟨Nat.zero_le _, Nat.zero_le _, hu, hb_m.elim⟩)
        · rintro _ ⟨bq, bp, vs_l⟩ ml ⟨hbq_le, hbp_le, hu_l, hml⟩ hLp
          rw [Blocks.get_here]; dsimp only
          have hbb_l_len : vs_l.shrink_stk.length = h.max_vars.toNat :=
            hu_l.lens .shrink_stk (by decide)
          have hscr_l_len : vs_l.scratch_buf.length = h.scratch_cap.toNat :=
            hu_l.lens .scratch_buf (by decide)
          have hscr_l_L : vs_l.scratch_buf.length = L.scrLen := hscr_l_len.trans hL_scr.symm
          have hkrd_l := sweep_scr_k6_read hL_valid hscr_l_L hu_l.cone.inv
          have h11_l : L.k6Base + 11 < vs_l.scratch_buf.length := hkrd_l.1 11 (by decide)
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hbp_lt : bp.toNat < bb_n.toNat := by assumption
                have hbp_bd : bp.toNat < vs_l.shrink_stk.length :=
                  hbb_l_len.symm ▸ Nat.lt_of_lt_of_le hbp_lt hbb_le
                have hml_s := hml; fbox_ctx hb_ml := [hml]
                rw [arrSet_eq_wsAt _ _ sweepUnitsArrs_nodup] at hml_s
                focus_slice [.shrink_stk] at hml_s
                try (dsimp only [ArrVals.get, id] at hml_s)
                sym => fsteps_nogrp; ftactic =>
                    have hbp1 : (bp + 1#32).toNat = bp.toNat + 1 := sweep_bv32_add1_of_lt hbp_lt
                    let bl := vs_l.shrink_stk[bp.toNat]'hbp_bd
                    have hbl_lt : bl.toNat < 2 * (kittenStateOfScratch L
                        vs_l.scratch_buf).nv.toNat := by
                      have h1 := hu_l.bb_ok bp.toNat hbp_lt
                      rwa [List.getElem?_eq_getElem hbp_bd, Option.getD_some] at h1
                    let JfSt := BitVec 32 × ArrVals
                    let JfInv : JfSt → Mem 64 → Prop := fun (bq', vs_f) mf =>
                      bq'.toNat ≤ bp.toNat + 1 ∧
                      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs_f bb_n part_n ∧
                      (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs_f ⋆ R) mf
                    refine wp_join_state (ts := [i32]) (fun st : JfSt => (st.1, ())) JfInv ?_ ?_
                    · rintro _ ⟨bq', vs_f⟩ mf ⟨hbq', hu_f, hmf⟩
                      rw [Blocks.get_here]; dsimp only
                      sym => (fsteps_nogrp; ftactic =>
                        exact hLp (bq', bp + 1#32, vs_f) mf
                          (by dsimp only; rw [hbp1]
                              exact sweep_sub_lt_sub (Nat.lt_succ_self _) hbp_lt)
                          ⟨by rw [hbp1]; exact hbq', by rw [hbp1]; exact hbp_lt, hu_f, hmf⟩)
                    · intro J_f hJ_f
                      refine units_flip_wp hFlip hu_l hbl_lt hb_ml.elim _
                        fun ok vs_f mf hu_f hmf => ?_
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact hJ_f (bq, vs_f) mf ⟨Nat.le_succ_of_le hbq_le, hu_f, hmf⟩
                        · ftactic =>
                            have hbb_f_len : vs_f.shrink_stk.length = h.max_vars.toNat :=
                              hu_f.lens .shrink_stk (by decide)
                            have hbq_lt_bb : bq.toNat < bb_n.toNat := Nat.lt_of_le_of_lt hbq_le
                              hbp_lt
                            have hbq_bd : bq.toNat < vs_f.shrink_stk.length :=
                              hbb_f_len.symm ▸ Nat.lt_of_lt_of_le hbq_lt_bb hbb_le
                            rw [arrSet_eq_wsAt _ _ sweepUnitsArrs_nodup] at hmf
                            focus_slice [.shrink_stk] at hmf
                            try (dsimp only [ArrVals.get, id] at hmf)
                            sym => fsteps_nogrp; ftactic =>
                                rename_i mf2 _ _ _ hmf2
                                (try (fold_pk at hmf2); try (fold_pk at hmf2))
                                (try (fold_pk at hmf2); try (fold_pk at hmf2))
                                (try (fold_pk at hmf2); unfocus_slice at hmf2)
                                (try (rw [wsAt_eq_arrSet] at hmf2))
                                try (dsimp only [SetLens.set, arrSetLens, id] at hmf2)
                                have hbq1 : (bq + 1#32).toNat = bq.toNat + 1 :=
                                  sweep_bv32_add1_of_lt hbq_lt_bb
                                have hnv_f : (kittenStateOfScratch L vs_f.scratch_buf).nv =
                                    (kittenStateOfScratch L vs_l.scratch_buf).nv :=
                                  hu_f.nv_eq.trans hu_l.nv_eq.symm
                                have hbl_f : bl.toNat < 2 * (kittenStateOfScratch L
                                    vs_f.scratch_buf).nv.toNat := by rw [hnv_f]; exact hbl_lt
                                have hok_f : ∀ idx < bb_n.toNat,
                                    ((vs_f.shrink_stk.set bq.toNat bl)[idx]?.getD 0#32).toNat <
                                      2 * (kittenStateOfScratch L vs_f.scratch_buf).nv.toNat := by
                                  intro idx hidx
                                  by_cases he : idx = bq.toNat
                                  · subst he; rw [List.getElem?_set_self hbq_bd, Option.getD_some]
                                    exact hbl_f
                                  · rw [List.getElem?_set_ne (Ne.symm he)]
                                    exact hu_f.bb_ok idx hidx
                                exact hJ_f (bq + 1#32, vs_f.set .shrink_stk
                                    (vs_f.shrink_stk.set bq.toNat bl)) mf2
                                  ⟨hbq1 ▸ Nat.add_le_add_right hbq_le 1,
                                   unitsInv_set_bb hu_f (by rw [List.length_set, hbb_f_len])
                                     hu_f.bb_n_le hok_f,
                                   by framecalc⟩
            · ftactic =>
                have hbq_bb : bq.toNat ≤ bb_n.toNat := Nat.le_trans hbq_le hbp_le
                have hu_bq : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs_l bq part_n :=
                  unitsInv_shrink_bb_n hu_l hbq_bb
                have hml_s := hml; fbox_ctx hb_ml := [hml]
                rw [arrSet_eq_wsAt _ _ sweepUnitsArrs_nodup] at hml_s
                focus_slice [.scratch_buf] at hml_s
                try (dsimp only [ArrVals.get, id] at hml_s)
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hJ_out bq vs_l ml hu_bq hb_ml.elim
                  · ftactic => exact hJ_out bq vs_l ml hu_bq hb_ml.elim
                  · ftactic => exact hJ_after bq vs_l ml hbq_bb hu_bq hb_ml.elim
    · ftactic => exact hJ_after bb_n vs m (Nat.le_refl _) hu hb_m.elim
private theorem units_filter_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp : BitVec 64}
    {nv bb_n part_n : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hRefine : Γ.Has "kissat_sweep_refine_partition_stack" sweepRefinePartStackSpec)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m) (J_after : Cont [i32, i32])
    (hJ_after : ∀ (bn' pn' : BitVec 32) (vs' : ArrVals) (m' : Mem 64),
      bn'.toNat ≤ bb_n.toNat →
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs' bn' pn' →
      (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs' ⋆ R) m' →
      J_after (bn', pn', ()) m') :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let ks := kittenStateOfScratch L vs.scratch_buf
    let E := kittenSubOf L ks.max_v.toNat
    wp Γ Q X (swUnitsFilterSub hp nv (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals))
      (h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV))) h.values h.shrink_stk
      part_n bb_n (J_after, ())) m := by
  intro L ks E
  have hscr_ge := hu.cone.scr_ge; have hscr_lt := hu.bounds.scratch_cap_lt
  have hL_valid := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have hscr_L : vs.scratch_buf.length = L.scrLen := hscr_len.trans hL_scr.symm
  have hbb_len : vs.shrink_stk.length = h.max_vars.toNat := hu.lens .shrink_stk (by decide)
  have hval_len : vs.values.length = 2 * h.max_vars.toNat := hu.lens .values (by decide)
  have hks_bds := sweep_ks_nv_le_kmv hu.cone
  have hknv_le_kmv : ks.nv.toNat ≤ ks.max_v.toNat := hks_bds.1
  have hkmv_le_mv : ks.max_v.toNat ≤ L.maxV := hks_bds.2.1
  have hk6_le := (classes_k6_scr_le h vs.scratch_buf.length nv.toNat hscr_ge hscr_lt hscr_len).1
  have hk6_le_scr : L.k6Base ≤ vs.scratch_buf.length := uk_k6_le_scr hk6_le
  have htake_len : (vs.scratch_buf.take L.k6Base).length = L.k6Base :=
    List.length_take_of_le hk6_le_scr
  have hkvals_len : ks.vals.length = 2 * E.effV := hu.cone.inv.shapes.vals_len
  have heff : E.effV = ks.max_v.toNat := Proofs.Kitten.kittenSubOf_effV hu.cone.inv.heff
  have hcv_le := hu.bounds.dense.cur_vars_le; have hmv_lt := hu.bounds.dense.max_vars_lt
  have hmv_30 : h.max_vars.toNat < 2 ^ 30 := sweep_lt30_of_db hmv_lt; have hbb_le := hu.bb_n_le
  rw [arrSet_eq_wsAt _ _ sweepUnitsArrs_nodup] at hm
  focus_slice [.shrink_stk, .flags, .values, .scratch_buf] at hm
  try (dsimp only [ArrVals.get, id] at hm)
  rw [sweep_expose_kvals_op hL_valid hscr_L hu.cone.inv] at hm
  let rest := sweepKvalsRest E (L.kPtr h.scratch_buf) ks ⋆
    Ws.Rest (arrSetLens h sweepUnitsArrs sweepUnitsArrs_nodup).toStateLens vs
      [.shrink_stk, .flags, .values, .scratch_buf] ⋆ R
  let FltSt := BitVec 32 × BitVec 32 × List (BitVec 32)
  let FltInv : FltSt → Mem 64 → Prop := fun (bq, bp, bb) ml =>
    bq.toNat ≤ bp.toNat ∧ bp.toNat ≤ bb_n.toNat ∧ bb.length = h.max_vars.toNat ∧
    (∀ idx < bb_n.toNat, (bb[idx]?.getD 0#32).toNat < 2 * ks.nv.toNat) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.shrink_stk bb ⋆ array (t := i32) h.flags vs.flags ⋆
      array (t := i8) h.values vs.values ⋆
      array (t := i32) h.scratch_buf (vs.scratch_buf.take L.k6Base) ⋆
      array (t := i8) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆ rest) ml
  unfold swUnitsFilterSub
  refine wp_while_record_mem (ts := [i32, i32]) (fun st : FltSt => (st.1, st.2.1, ()))
    (fun st => bb_n.toNat - st.2.1.toNat) FltInv ?_ ?_
  · intro _ hLp
    sym => (fsteps_nogrp; ftactic =>
      exact hLp (0#32, 0#32, vs.shrink_stk) m ⟨Nat.zero_le _, Nat.zero_le _, hbb_len, hu.bb_ok,
        by fperm [rest, L, ks, E] hm⟩)
  · rintro _ ⟨bq, bp, bb⟩ ml ⟨hbq_le, hbp_le, hblen, hbok, hml⟩ hLp
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hbp_lt : bp.toNat < bb_n.toNat := by assumption
          have hbp_bd : bp.toNat < bb.length := hblen.symm ▸ Nat.lt_of_lt_of_le hbp_lt hbb_le
          have hbp1 : (bp + 1#32).toNat = bp.toNat + 1 := sweep_bv32_add1_of_lt hbp_lt
          have hb2_lt : (bb[bp.toNat]'hbp_bd).toNat < 2 * ks.nv.toNat := by
            have h1 := hbok bp.toNat hbp_lt
            rwa [List.getElem?_eq_getElem hbp_bd, Option.getD_some] at h1
          obtain ⟨hb2_div_mv, hb2_k6⟩ := uk_k6_ext_lt hb2_lt hknv_le_kmv hkmv_le_mv
          have hb2_take_bd : 1280 + L.maxV + (bb[bp.toNat]'hbp_bd).toNat / 2 <
              (vs.scratch_buf.take L.k6Base).length := htake_len.symm ▸ hb2_k6
          have hb2_take : (vs.scratch_buf.take L.k6Base)[1280 + L.maxV +
              (bb[bp.toNat]'hbp_bd).toNat / 2]'hb2_take_bd =
              vs.scratch_buf[1280 + L.maxV + (bb[bp.toNat]'hbp_bd).toNat / 2]?.getD 0#32 := by
            have hscr_bd : 1280 + L.maxV + (bb[bp.toNat]'hbp_bd).toNat / 2 <
                vs.scratch_buf.length := Nat.lt_of_lt_of_le hb2_k6 hk6_le_scr
            rw [List.getElem_take, List.getElem?_eq_getElem hscr_bd, Option.getD_some]
          have hg2v_lt : ((vs.scratch_buf.take L.k6Base)[1280 + L.maxV +
              (bb[bp.toNat]'hbp_bd).toNat / 2]'hb2_take_bd).toNat < h.cur_vars.toNat := by
            rw [hb2_take]; exact hu.cone.kext_lt _ (sweep_div2_lt hb2_lt)
          have hg2_lt : (((vs.scratch_buf.take L.k6Base)[1280 + L.maxV +
              (bb[bp.toNat]'hbp_bd).toNat / 2]'hb2_take_bd <<< 1#32) |||
              ((bb[bp.toNat]'hbp_bd) &&& 1#32)).toNat < vs.values.length :=
            hval_len.symm ▸ Nat.lt_of_lt_of_le
              (uk_gl_lt_2cv hg2v_lt hcv_le hmv_30) (Nat.mul_le_mul_left 2 hcv_le)
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hLp (bq, bp + 1#32, bb) ml
                  (by dsimp only; rw [hbp1]; exact sweep_sub_lt_sub (Nat.lt_succ_self _) hbp_lt)
                  ⟨hbp1 ▸ Nat.le_succ_of_le hbq_le, by rw [hbp1]; exact hbp_lt, hblen, hbok, hml⟩
            · ftactic =>
                let JkSt := BitVec 32 × List (BitVec 32)
                let JkInv : JkSt → Mem 64 → Prop := fun (bq', bb') m1 =>
                  bq'.toNat ≤ bp.toNat + 1 ∧ bb'.length = h.max_vars.toNat ∧
                  (∀ idx < bb_n.toNat, (bb'[idx]?.getD 0#32).toNat < 2 * ks.nv.toNat) ∧
                  (Eq (h.At hp) ⋆ array (t := i32) h.shrink_stk bb' ⋆
                    array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.values vs.values ⋆
                    array (t := i32) h.scratch_buf (vs.scratch_buf.take L.k6Base) ⋆
                    array (t := i8) (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals))
                      ks.vals ⋆ rest) m1
                refine wp_join_state (ts := [i32]) (fun st : JkSt => (st.1, ())) JkInv ?_ ?_
                · rintro _ ⟨bq', bb'⟩ m1 ⟨hbq', hbl', hbo', hm1⟩
                  rw [Blocks.get_here]; dsimp only
                  sym => (fsteps_nogrp; ftactic =>
                    exact hLp (bq', bp + 1#32, bb') m1
                      (by dsimp only; rw [hbp1]; exact sweep_sub_lt_sub (Nat.lt_succ_self _) hbp_lt)
                      ⟨by rw [hbp1]; exact hbq', by rw [hbp1]; exact hbp_lt, hbl', hbo', hm1⟩)
                · intro J_k hJ_k
                  have hb2_kv : (bb[bp.toNat]'hbp_bd).toNat < ks.vals.length := by
                    rw [hkvals_len, heff]
                    exact Nat.lt_of_lt_of_le hb2_lt (Nat.mul_le_mul_left 2 hknv_le_kmv)
                  have hbq_lt_bb : bq.toNat < bb_n.toNat := Nat.lt_of_le_of_lt hbq_le hbp_lt
                  have hbq_bd : bq.toNat < bb.length :=
                    hblen.symm ▸ Nat.lt_of_lt_of_le hbq_lt_bb hbb_le
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i m_s _ _ _ hm_s
                        fold_pk at hm_s
                        have hbq1 : (bq + 1#32).toNat = bq.toNat + 1 :=
                          sweep_bv32_add1_of_lt hbq_lt_bb
                        refine hJ_k (bq + 1#32, bb.set bq.toNat (bb[bp.toNat]'hbp_bd)) m_s
                          ⟨hbq1 ▸ Nat.add_le_add_right hbq_le 1, by rw [List.length_set, hblen],
                           fun idx hidx => by
                             by_cases he : idx = bq.toNat
                             · subst he; rw [List.getElem?_set_self hbq_bd, Option.getD_some]
                               exact hb2_lt
                             · rw [List.getElem?_set_ne (Ne.symm he)]; exact hbok idx hidx,
                           by framecalc⟩
                    · ftactic => exact hJ_k (bq, bb) ml ⟨Nat.le_succ_of_le hbq_le, hblen, hbok, hml⟩
      · ftactic =>
          let vs_b := vs.set .shrink_stk bb
          have hml_full : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs_b ⋆ R) ml := by
            have hml' : (Eq (h.At hp) ⋆ (array (t := i32) h.shrink_stk bb ⋆
                array (t := i32) h.flags vs.flags ⋆ array (t := i8) h.values vs.values ⋆
                array (t := i32) h.scratch_buf vs.scratch_buf ⋆
                (Ws.Rest (arrSetLens h sweepUnitsArrs sweepUnitsArrs_nodup).toStateLens vs
                  [.shrink_stk, .flags, .values, .scratch_buf] ⋆ R))) ml := by
              rw [sweep_expose_kvals_op hL_valid hscr_L hu.cone.inv]
              dsimp only [FullHdr.At, rest, L, ks, E] at hml ⊢
              framecalc
            (try (fold_pk at hml'); try (fold_pk at hml'); try (fold_pk at hml')
             try (fold_pk at hml'); try (fold_pk at hml')
             unfocus_slice at hml'; try (rw [wsAt_eq_arrSet] at hml')
             try (dsimp only [SetLens.set, arrSetLens, id] at hml'))
            framecalc
          have hbq_bb : bq.toNat ≤ bb_n.toNat := Nat.le_trans hbq_le hbp_le
          have hu_b := unitsInv_set_bb hu hblen (Nat.le_trans hbq_bb hbb_le)
            (fun idx hi => hbok idx (Nat.lt_of_lt_of_le hi hbq_bb))
          refine units_refine_wp hRefine hu_b hml_full _ fun pn' vs' m' hu' hm' => ?_
          sym => (fsteps_nogrp; ftactic => exact hJ_after bq pn' vs' m' hbq_bb hu' hm')
private theorem units_d20_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp d : BitVec 64}
    {nv bb_n part_n gl : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hSaveCore : Γ.Has "kitten_save_core_to_top" kittenSaveCoreToTopSpec)
    (hApplyCore : Γ.Has "kissat_sweep_apply_core" sweepApplyCoreSpec)
    (hUnit : Γ.Has "kissat_assign_unit" assignUnitSpec) (hQ : UnitsPost F0 F_cur h₀ hp nv vs₀ R Q)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hgl_lt : gl.toNat < 2 * h.cur_vars.toNat)
    (hent : d = 20#64 → (cnfOfClauses F_cur).EntailsClause (cnfClause [gl.toNat]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m) (J_after : Cont [i32, i32])
    (hJ_after : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m' →
      J_after (bb_n, part_n, ()) m') :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    wp Γ Q X (swUnitsD20Sub hp (L.kPtr h.scratch_buf)
      (h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV))) h.values part_n bb_n gl d
      (J_after, ())) m := by
  intro L
  have hscr_ge := hu.cone.scr_ge; have hscr_lt := hu.bounds.scratch_cap_lt
  have hL_valid := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have hscr_L : vs.scratch_buf.length = L.scrLen := hscr_len.trans hL_scr.symm
  have hkrd := sweep_scr_k6_read hL_valid hscr_L hu.cone.inv
  have h14_lt : L.k6Base + 14 < vs.scratch_buf.length := hkrd.1 14 (by decide)
  have hkptr_eq : L.kPtr h.scratch_buf = h.scratch_buf + BitVec.ofNat 64 (4 * L.k6Base) := rfl
  unfold swUnitsD20Sub
  let J20St := FullHdr × ArrVals
  let J20Inv : J20St → Mem 64 → Prop := fun (h', vs') m' =>
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bb_n part_n ∧
    (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m'
  refine wp_join_state (ts := []) (fun _ : J20St => ()) J20Inv ?_ ?_
  · rintro _ ⟨h', vs'⟩ m' ⟨hu', hm'⟩
    rw [Blocks.get_here]
    sym => (fsteps_nogrp; ftactic => exact hJ_after h' vs' m' hu' hm')
  · intro J20 hJ20
    have hm_s := hm; fbox_ctx hb_m := [hm]
    rw [arrSet_eq_wsAt _ _ sweepUnitsArrs_nodup] at hm_s
    focus_slice [.scratch_buf] at hm_s
    try (dsimp only [ArrVals.get, id] at hm_s)
    rw [hkptr_eq]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hd20 : d = 20#64 := by assumption
          have hacap_eq : vs.scratch_buf[L.k6Base + 14]'h14_lt =
              (kittenStateOfScratch L vs.scratch_buf).acap := by
            have h1 := hkrd.2.2.2.2.1
            rwa [List.getElem?_eq_getElem h14_lt, Option.getD_some] at h1
          refine units_saveCore_wp hSaveCore hu (by rw [hacap_eq]; exact Nat.le_refl _) hb_m.elim _
            fun c_cnt scr1 m1 hu1 hcle hacap1 halen1 hm1 => ?_
          sym => fsteps_nogrp; ftactic =>
              let c_off := vs.scratch_buf[L.k6Base + 14]'h14_lt - c_cnt
              have hcoff_nat : c_off.toNat =
                  (vs.scratch_buf[L.k6Base + 14]'h14_lt).toNat - c_cnt.toNat :=
                BitVec.toNat_sub_of_le (BitVec.le_def.mpr hcle)
              have hsub_bd : c_off.toNat + c_cnt.toNat ≤
                  (kittenStateOfScratch L scr1).acap.toNat := by
                rw [hacap1, ← hacap_eq, hcoff_nat]; exact Nat.le_of_eq (Nat.sub_add_cancel hcle)
              refine wp_join_state (ts := []) (α := List (BitVec 32)) (fun _ => ())
                (fun scrF mF =>
                  UnitsStateInv F0 F_cur h₀ hp nv vs₀ h (vs.set .scratch_buf scrF) bb_n part_n ∧
                  c_off.toNat + c_cnt.toNat ≤ (kittenStateOfScratch L scrF).acap.toNat ∧
                  (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs (vs.set .scratch_buf scrF) ⋆ R) mF) ?_ ?_
              · rintro _ scrF mF ⟨huF, hsubF, hmF⟩
                rw [Blocks.get_here]
                refine units_applyCore_wp hApplyCore huF hsubF hmF _
                  fun ok1 h2 vs2 m2 hu2 hfail1 hm2 => ?_
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_join_state (ts := []) (fun _ : J20St => ()) J20Inv ?_ ?_
                      · rintro _ ⟨h', vs'⟩ m' ⟨hu', hm'⟩
                        rw [Blocks.get_here]
                        sym => (fsteps_nogrp; ftactic => exact hJ20 (h', vs') m' ⟨hu', hm'⟩)
                      · intro Ju hJu
                        have hval2_len : vs2.values.length = 2 * h2.max_vars.toNat :=
                          hu2.lens .values (by decide)
                        have hgl2_lt : gl.toNat < 2 * h2.cur_vars.toNat := by
                          rw [hu2.cv, ← hu.cv]; exact hgl_lt
                        have hgl2_bd : gl.toNat < vs2.values.length :=
                          hval2_len.symm ▸ Nat.lt_of_lt_of_le hgl2_lt
                            (Nat.mul_le_mul_left 2 hu2.bounds.dense.cur_vars_le)
                        have hval2_ptr : h2.values = h.values :=
                          congrArg FullHdrCfg.values (hu2.fr.hdr.cfg.symm.trans hu.fr.hdr.cfg).symm
                        have hm2_s := hm2; fbox_ctx hb_m2 := [hm2]
                        rw [arrSet_eq_wsAt _ _ sweepUnitsArrs_nodup] at hm2_s
                        focus_slice [.values] at hm2_s
                        try (dsimp only [ArrVals.get, id] at hm2_s)
                        rw [hval2_ptr] at hm2_s
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine units_assign_unit_wp hUnit hu2 hgl2_lt (hent hd20) hb_m2.elim _
                                fun ok2 h3 vs3 m3 hu3 hfail2 hm3 => ?_
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    rename_i m4 hm4
                                    have : h3.CfgEq (h3.set_sweep_cnt (h3.sweep_cnt + 1#64)) := rfl
                                    exact hJu (h3.set_sweep_cnt (h3.sweep_cnt + 1#64), vs3) m4
                                      ⟨unitsInv_sweepCnt_upd hu3, by framecalc⟩
                                · ftactic =>
                                    exact units_ret_unsat hQ hu3 (hfail2 (by assumption)) hm3
                          · ftactic => exact hJu (h2, vs2) m2 ⟨hu2, hb_m2.elim⟩
                  · ftactic =>
                      exact units_ret_unsat hQ hu2 (hfail1 (by assumption)) hm2
              · intro Jflt hJflt
                have hm1_c := hm1
                rw [arrSet_eq_wsAt _ _ sweepUnitsArrs_nodup] at hm1_c
                focus_slice [.scratch_buf, .values] at hm1_c
                try (dsimp only [ArrVals.get, id] at hm1_c)
                have hscr1_len : scr1.length = h.scratch_cap.toNat := by
                  simpa [arrset_simp] using hu1.lens .scratch_buf (by decide)
                have hval1_len : vs.values.length = 2 * h.max_vars.toNat := by
                  simpa [arrset_simp] using hu1.lens .values (by decide)
                have hinv1 := hu1.cone.inv
                simp only [arrset_simp] at hinv1
                have hkext1 := hu1.cone.kext_lt
                simp only [arrset_simp] at hkext1
                have hflt_wp := sweep_filter_core_wp (Γ := Γ) (Q := Q) (X := X) (hp := hp)
                  (m := m1) (c_off := c_off) (c_cnt := c_cnt) (Jdone := (Jflt, ())) hu1.cone.scr_ge
                  hu1.bounds.scratch_cap_lt hu1.bounds.dense.max_vars_lt
                  hu1.bounds.dense.cur_vars_le hscr1_len hval1_len hinv1 hkext1 hsub_bd
                  (fun hpos => by rw [hcoff_nat]; exact halen1 hpos)
                  (by framecalc)
                  (fun scrF mF hlenF hpreF hinvF hnvF hmvF hacF _ htlF hmF => by
                    have hvsF_eq : (vs.set .scratch_buf scr1).set .scratch_buf scrF =
                        vs.set .scratch_buf scrF := sweep_arrVals_set_set vs .scratch_buf scr1 scrF
                    (try (fold_pk at hmF); try (fold_pk at hmF); try (fold_pk at hmF))
                    (try (fold_pk at hmF))
                    (try (fold_pk at hmF); unfocus_slice at hmF; try (rw [wsAt_eq_arrSet] at hmF))
                    try (dsimp only [SetLens.set, arrSetLens, id] at hmF)
                    have hmF' : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs
                        (vs.set .scratch_buf scrF) ⋆ R) mF := by
                      rw [hvsF_eq] at hmF; framecalc
                    have huF := unitsInv_scr_only_upd hu1 hlenF hpreF hinvF hnvF hmvF
                      (sweepHwmOk_of_tailEq hu1.hwm rfl htlF hnvF)
                    rw [hvsF_eq] at huF
                    exact hJflt scrF mF ⟨huF, by rw [hacF]; exact hsub_bd, hmF'⟩)
                dsimp only [L] at hflt_wp ⊢; exact hflt_wp
      · ftactic => exact hJ20 (h, vs) m ⟨hu, hb_m.elim⟩
private theorem units_solve_dispatch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp rem : BitVec 64}
    {nv bb_n part_n blit gv gl : BitVec 32} {vs₀ vs2 : ArrVals} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec)
    (hRefine : Γ.Has "kissat_sweep_refine_partition_stack" sweepRefinePartStackSpec)
    (hSaveCore : Γ.Has "kitten_save_core_to_top" kittenSaveCoreToTopSpec)
    (hApplyCore : Γ.Has "kissat_sweep_apply_core" sweepApplyCoreSpec)
    (hUnit : Γ.Has "kissat_assign_unit" assignUnitSpec) (hQ : UnitsPost F0 F_cur h₀ hp nv vs₀ R Q)
    (hu2 : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs2 (bb_n - 1#32) part_n)
    (hbb_pos : 0 < bb_n.toNat)
    (hblit_lt : blit.toNat <
      2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs2.scratch_buf).nv.toNat)
    (hgv_eq : vs2.scratch_buf[1280 + kittenMaxVars h.scratch_cap.toNat +
      blit.toNat / 2]?.getD 0#32 = gv)
    (hgv_lt : gv.toNat < h.cur_vars.toNat) (hgl_def : gl = (gv <<< 1#32) ||| (blit &&& 1#32))
    (hgl_lt : gl.toNat < 2 * h.cur_vars.toNat)
    (hm2 : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs2 ⋆ R) m2) (J_lp : Cont [i32, i32])
    (hJ_lp : ∀ (bn' pn' : BitVec 32) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      bn'.toNat < bb_n.toNat →
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bn' pn' →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m' →
      J_lp (bn', pn', ()) m') :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let ks2 := kittenStateOfScratch L vs2.scratch_buf
    let E2 := kittenSubOf L ks2.max_v.toNat
    wp Γ Q X (swUnitsSolveDispatchSub hp nv (L.kPtr h.scratch_buf)
      (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E2.oAssump))
      (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E2.oVals))
      (h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV)))
      h.values h.shrink_stk (J_lp, ()) part_n (bb_n - 1#32) blit gl rem) m2 := by
  intro L ks2 E2
  have hscr_ge := hu2.cone.scr_ge; have hscr_lt := hu2.bounds.scratch_cap_lt
  have hL_valid := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hscr2_len : vs2.scratch_buf.length = h.scratch_cap.toNat := hu2.lens .scratch_buf (by decide)
  have hscr2_L : vs2.scratch_buf.length = L.scrLen := hscr2_len.trans hL_scr.symm
  have hkrd2 := sweep_scr_k6_read hL_valid hscr2_L hu2.cone.inv
  have hks2_bds := sweep_ks_nv_le_kmv hu2.cone
  have h15_2 : L.k6Base + 15 < vs2.scratch_buf.length := hkrd2.1 15 (by decide)
  have heff2 : E2.effV = ks2.max_v.toNat := Proofs.Kitten.kittenSubOf_effV hu2.cone.inv.heff
  have hass0_2 : L.k6Base + E2.oAssump < vs2.scratch_buf.length := by
    have hmv_pos : 0 < L.maxV := Nat.lt_of_lt_of_le (by decide : 0 < 512) (sweep_maxV_bounds
      hscr_ge).1
    have h9 : 9 * E2.effV < 40 * L.maxV :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 9 (heff2 ▸ hks2_bds.2.1))
        (Nat.mul_lt_mul_of_pos_right (by decide : 9 < 40) hmv_pos)
    have hass_lt : E2.oAssump < 32 + 40 * L.maxV := Nat.add_lt_add_left h9 32
    rw [hscr2_L]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hass_lt L.k6Base) (Nat.le_add_right _ L.acap)
  have hb1_nat : (bb_n - 1#32).toNat = bb_n.toNat - 1 := by
    have hle : (1#32 : BitVec 32).toNat ≤ bb_n.toNat := Nat.succ_le_of_lt hbb_pos
    simpa using BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)
  have hkptr_eq : L.kPtr h.scratch_buf = h.scratch_buf + BitVec.ofNat 64 (4 * L.k6Base) := rfl
  have hass_ptr : L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E2.oAssump) =
      h.scratch_buf + BitVec.ofNat 64 (4 * (L.k6Base + E2.oAssump)) := by
    rw [hkptr_eq, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add]
  rw [swUnitsSolveDispatch_decomp]; rw [arrSet_eq_wsAt _ _ sweepUnitsArrs_nodup] at hm2
  focus_slice [.scratch_buf] at hm2
  try (dsimp only [ArrVals.get, id] at hm2)
  rw [hass_ptr, hkptr_eq]
  sym => fsteps_nogrp; ftactic =>
      rename_i m4 _ _ _ hm4
      (try (fold_pk at hm4); try (fold_pk at hm4); try (fold_pk at hm4); try (fold_pk at hm4))
      (try (fold_pk at hm4); unfocus_slice at hm4; try (rw [wsAt_eq_arrSet] at hm4))
      try (dsimp only [SetLens.set, arrSetLens, id] at hm4)
      obtain ⟨hu_p, hass_p⟩ := units_prep_solve1_inv hu2 hblit_lt
      let scr_p := (vs2.scratch_buf.set (L.k6Base + 15) 1#32).set
        (L.k6Base + E2.oAssump) (blit ^^^ 1#32)
      refine units_solve_wp hSolve hu_p hass_p (by framecalc) _
        fun d fuel' gu' scr' m5 hu5 hd h20 hm5 => ?_
      let h5 := h.set_fuel fuel'
      let vs5 := ((vs2.set .scratch_buf scr_p).set .glue_used gu').set .scratch_buf scr'
      have hmv5_eq : (kittenStateOfScratch (kittenLayoutOfCap h5.scratch_cap.toNat)
          vs5.scratch_buf).max_v = ks2.max_v := hu5.mv_eq.trans hu2.mv_eq.symm
      let JaSt := BitVec 32 × BitVec 32 × FullHdr × ArrVals
      let JaInv : JaSt → Mem 64 → Prop := fun (bn', pn', h', vs') m' =>
        bn'.toNat < bb_n.toNat ∧
        UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bn' pn' ∧
        (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m'
      refine wp_join_state (ts := [i32, i32]) (fun st : JaSt => (st.1, st.2.1, ())) JaInv ?_ ?_
      · rintro _ ⟨bn', pn', h', vs'⟩ m' ⟨hlt, hu', hm'⟩
        rw [Blocks.get_here]; dsimp only
        sym => (fsteps_nogrp; ftactic => exact hJ_lp bn' pn' h' vs' m' hlt hu' hm')
      · intro Ja hJa
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hflt := units_filter_loop_wp (Q := Q) (X := X) hRefine hu5 hm5 Ja
                (fun bn' pn' vs' m' hle' hu' hm' =>
                  hJa (bn', pn', h5, vs') m' ⟨Nat.lt_of_le_of_lt hle' (uk_pred_lt hbb_pos), hu',
                    hm'⟩)
              dsimp only at hflt
              change (kittenStateOfScratch L vs5.scratch_buf).max_v = ks2.max_v at hmv5_eq
              dsimp only [E2]; rw [← hkptr_eq, ← hmv5_eq]; exact hflt
          · ftactic =>
              have hent20 : d = 20#64 →
                  (cnfOfClauses F_cur).EntailsClause (cnfClause [gl.toNat]) := by
                intro hd20
                have hsc : h₀.scratch_cap = h.scratch_cap :=
                  (congrArg FullHdrCfg.scratch_cap hu2.fr.hdr.cfg).symm
                have hidx : 1280 + kittenMaxVars h.scratch_cap.toNat + blit.toNat / 2 <
                    (kittenLayoutOfCap h₀.scratch_cap.toNat).k6Base := by
                  rw [hsc]; exact (uk_k6_ext_lt hblit_lt hks2_bds.1 hks2_bds.2.1).2
                have hgv_p : scr_p[1280 + kittenMaxVars h.scratch_cap.toNat +
                    blit.toNat / 2]?.getD 0#32 = gv := by
                  have hpre := (hu_p.scr_pre _ hidx).trans (hu2.scr_pre _ hidx).symm
                  simp only [arrset_simp] at hpre
                  dsimp only [scr_p, L, E2, ks2] at hpre ⊢; rw [hpre]; exact hgv_eq
                have hnv_p : (kittenStateOfScratch L scr_p).nv = ks2.nv :=
                  hu_p.nv_eq.trans hu2.nv_eq.symm
                have hgv_30 : gv.toNat < 2 ^ 30 :=
                  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hgv_lt hu2.bounds.dense.cur_vars_le)
                    (Nat.le_of_lt (sweep_lt30_of_db hu2.bounds.dense.max_vars_lt))
                exact units_d20_entails hscr_ge (by rw [hnv_p]; exact hblit_lt)
                  (by rw [hnv_p]; exact Nat.le_trans hks2_bds.1 hks2_bds.2.1)
                  hgv_p hgv_30 hgl_def (h20 hd20)
              have hd20_wp := units_d20_wp (X := X) hSaveCore hApplyCore hUnit hQ hu5
                hgl_lt hent20 hm5 Ja
                (fun h' vs' m' hu' hm' =>
                  hJa (bb_n - 1#32, part_n, h', vs') m' ⟨uk_pred_lt hbb_pos, hu', hm'⟩)
              have h5_cap : h5.scratch_cap = h.scratch_cap := rfl
              have h5_scr : h5.scratch_buf = h.scratch_buf := rfl
              have h5_val : h5.values = h.values := rfl
              dsimp only [L] at hd20_wp hkptr_eq ⊢
              rw [h5_cap, h5_scr, h5_val, hkptr_eq] at hd20_wp; exact hd20_wp
private theorem units_flip_rem_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim : BitVec 64}
    {nv bb_n part_n blit gv gl : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec)
    (hRefine : Γ.Has "kissat_sweep_refine_partition_stack" sweepRefinePartStackSpec)
    (hSaveCore : Γ.Has "kitten_save_core_to_top" kittenSaveCoreToTopSpec)
    (hApplyCore : Γ.Has "kissat_sweep_apply_core" sweepApplyCoreSpec)
    (hUnit : Γ.Has "kissat_assign_unit" assignUnitSpec) (hQ : UnitsPost F0 F_cur h₀ hp nv vs₀ R Q)
    (hu_b1 : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs (bb_n - 1#32) part_n)
    (hbb_pos : 0 < bb_n.toNat)
    (hblit_lt : blit.toNat <
      2 * (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).nv.toNat)
    (hgv_eq : vs.scratch_buf[1280 + kittenMaxVars h.scratch_cap.toNat +
      blit.toNat / 2]?.getD 0#32 = gv)
    (hgv_lt : gv.toNat < h.cur_vars.toNat) (hgl_def : gl = (gv <<< 1#32) ||| (blit &&& 1#32))
    (hgl_lt : gl.toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m) (J_lp : Cont [i32, i32])
    (hJ_lp : ∀ (bn' pn' : BitVec 32) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      bn'.toNat < bb_n.toNat →
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bn' pn' →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m' →
      J_lp (bn', pn', ()) m') :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let ks := kittenStateOfScratch L vs.scratch_buf
    let E := kittenSubOf L ks.max_v.toNat
    wp Γ Q X (swUnitsFlipRemSub hp nv tlim (L.kPtr h.scratch_buf)
      (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oAssump))
      (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals))
      (h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV)))
      h.values h.shrink_stk (J_lp, ()) part_n (bb_n - 1#32) blit gl) m := by
  intro L ks E
  have hscr_ge := hu_b1.cone.scr_ge; have hscr_lt := hu_b1.bounds.scratch_cap_lt
  have hL_valid := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hu_b1.lens .scratch_buf (by decide)
  have hscr_L : vs.scratch_buf.length = L.scrLen := hscr_len.trans hL_scr.symm
  have hks_bds := sweep_ks_nv_le_kmv hu_b1.cone
  have hb1_nat : (bb_n - 1#32).toNat = bb_n.toNat - 1 := by
    have hle : (1#32 : BitVec 32).toNat ≤ bb_n.toNat := Nat.succ_le_of_lt hbb_pos
    simpa using BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)
  rw [swUnitsFlipRem_decomp]
  let Jf2St := ArrVals
  let Jf2Inv : Jf2St → Mem 64 → Prop := fun vs2 m2 =>
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs2 (bb_n - 1#32) part_n ∧
    (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs2 ⋆ R) m2
  refine wp_join_state (ts := []) (fun _ : Jf2St => ()) Jf2Inv ?_ ?_
  · rintro _ vs2 m2 ⟨hu2, hm2⟩; rw [Blocks.get_here]
    have hscr2_len : vs2.scratch_buf.length = h.scratch_cap.toNat :=
      hu2.lens .scratch_buf (by decide)
    have hscr2_L : vs2.scratch_buf.length = L.scrLen := hscr2_len.trans hL_scr.symm
    have hkrd2 := sweep_scr_k6_read hL_valid hscr2_L hu2.cone.inv
    have h11_2 : L.k6Base + 11 < vs2.scratch_buf.length := hkrd2.1 11 (by decide)
    have hmv2_eq : (kittenStateOfScratch L vs2.scratch_buf).max_v = ks.max_v :=
      hu2.mv_eq.trans hu_b1.mv_eq.symm
    have hnv2_eq : (kittenStateOfScratch L vs2.scratch_buf).nv = ks.nv :=
      hu2.nv_eq.trans hu_b1.nv_eq.symm
    refine wp_join_state1 (t := i64) (α := BitVec 64) (fun r => r)
      (fun _ m3 => m2 = m3) ?_ ?_
    · rintro _ rem _ rfl; rw [Blocks.get_here]; dsimp only
      have hgv2 : vs2.scratch_buf[1280 + kittenMaxVars h.scratch_cap.toNat +
          blit.toNat / 2]?.getD 0#32 = gv := by
        have hsc : h₀.scratch_cap = h.scratch_cap :=
          (congrArg FullHdrCfg.scratch_cap hu_b1.fr.hdr.cfg).symm
        have hidx : 1280 + kittenMaxVars h.scratch_cap.toNat + blit.toNat / 2 <
            (kittenLayoutOfCap h₀.scratch_cap.toNat).k6Base := by
          rw [hsc]; exact (uk_k6_ext_lt hblit_lt hks_bds.1 hks_bds.2.1).2
        rw [(hu2.scr_pre _ hidx).trans (hu_b1.scr_pre _ hidx).symm]; exact hgv_eq
      have hsd := units_solve_dispatch_wp (X := X) (rem := rem)
        hSolve hRefine hSaveCore hApplyCore hUnit hQ hu2 hbb_pos
        (by rw [hnv2_eq]; exact hblit_lt) hgv2 hgv_lt hgl_def hgl_lt hm2 J_lp hJ_lp
      dsimp only [E, ks, L] at hsd hmv2_eq ⊢; rwa [hmv2_eq] at hsd
    · intro Jrem hJrem
      have hm2_s := hm2; fbox_ctx hb_m2 := [hm2]
      rw [arrSet_eq_wsAt _ _ sweepUnitsArrs_nodup] at hm2_s
      focus_slice [.scratch_buf] at hm2_s
      try (dsimp only [ArrVals.get, id] at hm2_s)
      have hkptr_eq : L.kPtr h.scratch_buf = h.scratch_buf + BitVec.ofNat 64 (4 * L.k6Base) := rfl
      rw [hkptr_eq]
      sym =>
        fsteps_nogrp
        · ftactic => exact rfl
        · ftactic => exact rfl
  · intro Jf2 hJf2
    have hkrd := sweep_scr_k6_read hL_valid hscr_L hu_b1.cone.inv
    have h18 : L.k6Base + 18 < vs.scratch_buf.length := hkrd.1 18 (by decide)
    have hkptr_eq : L.kPtr h.scratch_buf = h.scratch_buf + BitVec.ofNat 64 (4 * L.k6Base) := rfl
    have hm_s := hm; fbox_ctx hb_m := [hm]
    rw [arrSet_eq_wsAt _ _ sweepUnitsArrs_nodup] at hm_s
    focus_slice [.scratch_buf] at hm_s
    try (dsimp only [ArrVals.get, id] at hm_s)
    rw [hkptr_eq]
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine units_flip_wp hFlip hu_b1 hblit_lt hb_m.elim _ fun ok vs2 m2 hu2 hm2 => ?_
          sym =>
            fsteps_nogrp
            · ftactic => exact hJ_lp (bb_n - 1#32) part_n h vs2 m2 (uk_pred_lt hbb_pos) hu2 hm2
            · ftactic => exact hJf2 vs2 m2 ⟨hu2, hm2⟩
      · ftactic => exact hJf2 vs m ⟨hu_b1, hb_m.elim⟩
private theorem units_after_flip_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ h : FullHdr} {hp tlim : BitVec 64}
    {nv bb_n part_n : BitVec 32} {vs₀ vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec)
    (hRefine : Γ.Has "kissat_sweep_refine_partition_stack" sweepRefinePartStackSpec)
    (hSaveCore : Γ.Has "kitten_save_core_to_top" kittenSaveCoreToTopSpec)
    (hApplyCore : Γ.Has "kissat_sweep_apply_core" sweepApplyCoreSpec)
    (hUnit : Γ.Has "kissat_assign_unit" assignUnitSpec) (hQ : UnitsPost F0 F_cur h₀ hp nv vs₀ R Q)
    (hu : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h vs bb_n part_n)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepUnitsArrs vs ⋆ R) m) (J_out J_lp : Cont [i32, i32])
    (hJ_out : ∀ (bn' : BitVec 32) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bn' part_n →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m' →
      J_out (bn', part_n, ()) m')
    (hJ_lp : ∀ (bn' pn' : BitVec 32) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      bn'.toNat < bb_n.toNat →
      UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bn' pn' →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m' →
      J_lp (bn', pn', ()) m') :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let ks := kittenStateOfScratch L vs.scratch_buf
    let E := kittenSubOf L ks.max_v.toNat
    wp Γ Q X (swUnitsAfterFlipSub hp nv tlim (L.kPtr h.scratch_buf)
      (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oLvl))
      (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oAssump))
      (L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals))
      (h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV)))
      h.values h.flags h.shrink_stk (J_out, ()) (J_lp, ()) part_n bb_n) m := by
  intro L ks E
  have hscr_ge := hu.cone.scr_ge; have hscr_lt := hu.bounds.scratch_cap_lt
  have hL_valid := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hu.lens .scratch_buf (by decide)
  have hscr_L : vs.scratch_buf.length = L.scrLen := hscr_len.trans hL_scr.symm
  have hbb_len : vs.shrink_stk.length = h.max_vars.toNat := hu.lens .shrink_stk (by decide)
  have hfl_len : vs.flags.length = h.max_vars.toNat := hu.lens .flags (by decide)
  have hval_len : vs.values.length = 2 * h.max_vars.toNat := hu.lens .values (by decide)
  have hks_bds := sweep_ks_nv_le_kmv hu.cone
  have hknv_le_kmv : ks.nv.toNat ≤ ks.max_v.toNat := hks_bds.1
  have hkmv_le_mv : ks.max_v.toNat ≤ L.maxV := hks_bds.2.1
  have hk6_le := (classes_k6_scr_le h vs.scratch_buf.length nv.toNat hscr_ge hscr_lt hscr_len).1
  have hcv_le := hu.bounds.dense.cur_vars_le; have hmv_lt := hu.bounds.dense.max_vars_lt
  have hmv_30 : h.max_vars.toNat < 2 ^ 30 := sweep_lt30_of_db hmv_lt; have hbb_le := hu.bb_n_le
  rw [swUnitsAfterFlip_decomp]
  sym =>
    fsteps_nogrp
    · ftactic => exact hJ_out bb_n h vs m hu hm
    · ftactic =>
        have hbb_ne0 : bb_n ≠ 0#32 := by assumption
        have hbb_pos : 0 < bb_n.toNat :=
          Nat.pos_of_ne_zero fun h0 => hbb_ne0 (BitVec.eq_of_toNat_eq (by simp [h0]))
        have hb1_nat : (bb_n - 1#32).toNat = bb_n.toNat - 1 := by
          have hle : (1#32 : BitVec 32).toNat ≤ bb_n.toNat := Nat.succ_le_of_lt hbb_pos
          simpa using BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)
        have hpred_lt : bb_n.toNat - 1 < bb_n.toNat := Nat.sub_lt hbb_pos Nat.zero_lt_one
        have hb1_bd : bb_n.toNat - 1 < vs.shrink_stk.length :=
          hbb_len.symm ▸ Nat.lt_of_lt_of_le hpred_lt hbb_le
        have hu_b1 := unitsInv_shrink_bb_n hu (Nat.le_of_lt (uk_pred_lt hbb_pos))
        let blit := vs.shrink_stk[bb_n.toNat - 1]'hb1_bd
        have hblit_lt : blit.toNat < 2 * ks.nv.toNat := by
          have h1 := hu.bb_ok (bb_n.toNat - 1) hpred_lt
          rwa [List.getElem?_eq_getElem hb1_bd, Option.getD_some] at h1
        have hblit_k6 : 1280 + L.maxV + blit.toNat / 2 < vs.scratch_buf.length :=
          Nat.lt_of_lt_of_le (uk_k6_ext_lt hblit_lt hknv_le_kmv hkmv_le_mv).2 (uk_k6_le_scr hk6_le)
        have hidx_eq : 1280 + kittenMaxVars h.scratch_cap.toNat + blit.toNat / 2 =
            L.maxV + blit.toNat / 2 + 1280 := sweep_comm_1280 L.maxV (blit.toNat / 2)
        have hblit_k6' : L.maxV + blit.toNat / 2 + 1280 < vs.scratch_buf.length :=
          hidx_eq ▸ hblit_k6
        let gv := vs.scratch_buf[L.maxV + blit.toNat / 2 + 1280]'hblit_k6'
        have hgv_eq : vs.scratch_buf[1280 + kittenMaxVars h.scratch_cap.toNat +
            blit.toNat / 2]?.getD 0#32 = gv := by
          simp only [gv, hidx_eq, List.getElem?_eq_getElem hblit_k6', Option.getD_some]
        have hgv_lt : gv.toNat < h.cur_vars.toNat := by
          have h1 := hu.cone.kext_lt (blit.toNat / 2) (sweep_div2_lt hblit_lt)
          rwa [hgv_eq] at h1
        have hgv_fl : gv.toNat < vs.flags.length := hfl_len.symm ▸ Nat.lt_of_lt_of_le hgv_lt hcv_le
        let gl := (gv <<< (1 : Nat)) ||| (blit &&& (1 : BitVec 32))
        have hgl_def : gl = (gv <<< 1#32) ||| (blit &&& 1#32) := rfl
        have hgl_lt : gl.toNat < 2 * h.cur_vars.toNat := hgl_def ▸ uk_gl_lt_2cv hgv_lt hcv_le hmv_30
        have hgl_val : gl.toNat < vs.values.length :=
          hval_len.symm ▸ Nat.lt_of_lt_of_le hgl_lt (Nat.mul_le_mul_left 2 hcv_le)
        have hm_s := hm; fbox_ctx hb_m := [hm]
        rw [arrSet_eq_wsAt _ _ sweepUnitsArrs_nodup] at hm_s
        focus_slice [.shrink_stk, .flags, .values, .scratch_buf] at hm_s
        try (dsimp only [ArrVals.get, id] at hm_s)
        sym =>
          fsteps_nogrp
          · ftactic => exact hJ_lp (bb_n - 1#32) part_n h vs m (uk_pred_lt hbb_pos) hu_b1 hb_m.elim
          · ftactic => exact hJ_lp (bb_n - 1#32) part_n h vs m (uk_pred_lt hbb_pos) hu_b1 hb_m.elim
          · ftactic =>
              refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ m1 => m = m1) ?_ ?_
              · rintro _ _ _ rfl; rw [Blocks.get_here]
                have hfr := units_flip_rem_wp (X := X) (tlim := tlim) hFlip hSolve hRefine
                  hSaveCore hApplyCore hUnit hQ hu_b1 hbb_pos hblit_lt hgv_eq hgv_lt hgl_def
                  hgl_lt hb_m.elim J_lp hJ_lp
                dsimp only [L, ks, E, blit, gv, gl] at hfr ⊢; exact hfr
              · intro Jl0 hJl0
                have hlvl_len : ks.lvlArr.length = E.effV := hu.cone.inv.shapes.lvlArr_len
                have hkvals_len : ks.vals.length = 2 * E.effV := hu.cone.inv.shapes.vals_len
                have heff : E.effV = ks.max_v.toNat :=
                  Proofs.Kitten.kittenSubOf_effV hu.cone.inv.heff
                have hbv_lt : blit.toNat / 2 < ks.lvlArr.length := by
                  rw [hlvl_len, heff]; exact Nat.lt_of_lt_of_le (sweep_div2_lt hblit_lt) hknv_le_kmv
                have hbl_kv : blit.toNat < ks.vals.length := by
                  rw [hkvals_len, heff]
                  exact Nat.lt_of_lt_of_le hblit_lt (Nat.mul_le_mul_left 2 hknv_le_kmv)
                have hm_k := hb_m.elim
                rw [arrSet_eq_wsAt _ _ sweepUnitsArrs_nodup] at hm_k
                focus_slice [.scratch_buf] at hm_k
                try (dsimp only [ArrVals.get, id] at hm_k)
                rw [sweep_expose_kvals_lvl_op hL_valid hscr_L hu.cone.inv] at hm_k
                dsimp only [blit] at hbv_lt hbl_kv
                generalize L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oLvl) = p_lvl at hm_k ⊢
                generalize L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals) = p_kv at hm_k ⊢
                generalize ks.lvlArr = lv_arr at hm_k hbv_lt
                generalize ks.vals = kv_arr at hm_k hbl_kv
                generalize vs.shrink_stk[bb_n.toNat - 1]'hb1_bd = bl_v at hbv_lt hbl_kv ⊢
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact hJ_lp (bb_n - 1#32) part_n h vs m (uk_pred_lt hbb_pos) hu_b1 hb_m.elim
                  · ftactic => exact hJl0 () m rfl
                  · ftactic => exact hJl0 () m rfl
private theorem units_outer_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h₀ : FullHdr} {hp tlim : BitVec 64}
    {nv bb_n part_n : BitVec 32} {vs₀ vs₁ : ArrVals} {R : Mem 64 → Prop} {m₁ : Mem 64}
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec)
    (hRefine : Γ.Has "kissat_sweep_refine_partition_stack" sweepRefinePartStackSpec)
    (hSaveCore : Γ.Has "kitten_save_core_to_top" kittenSaveCoreToTopSpec)
    (hApplyCore : Γ.Has "kissat_sweep_apply_core" sweepApplyCoreSpec)
    (hUnit : Γ.Has "kissat_assign_unit" assignUnitSpec) (hQ : UnitsPost F0 F_cur h₀ hp nv vs₀ R Q)
    (hu₁ : UnitsStateInv F0 F_cur h₀ hp nv vs₀ h₀ vs₁ bb_n part_n)
    (hm₁ : (Eq (h₀.At hp) ⋆ ArrSet h₀ sweepUnitsArrs vs₁ ⋆ R) m₁) :
    let L := kittenLayoutOfCap h₀.scratch_cap.toNat
    let ks₀ := kittenStateOfScratch L vs₀.scratch_buf
    let E₀ := kittenSubOf L ks₀.max_v.toNat
    wp Γ Q X (swUnitsOuterSub hp nv tlim (L.kPtr h₀.scratch_buf)
      (L.kPtr h₀.scratch_buf + BitVec.ofNat 64 (4 * E₀.oLvl))
      (L.kPtr h₀.scratch_buf + BitVec.ofNat 64 (4 * E₀.oAssump))
      (L.kPtr h₀.scratch_buf + BitVec.ofNat 64 (4 * E₀.oVals))
      (h₀.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV)))
      h₀.values h₀.flags h₀.shrink_stk bb_n part_n) m₁ := by
  intro L ks₀ E₀
  rw [swUnitsOuter_decomp]
  let OutSt := BitVec 32 × BitVec 32 × FullHdr × ArrVals
  let OutInv : OutSt → Mem 64 → Prop := fun (bn, pn, h', vs') m' =>
    UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs' bn pn ∧
    (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs' ⋆ R) m'
  refine wp_join_state (ts := [i32, i32]) (fun st : OutSt => (st.1, st.2.1, ())) OutInv ?_ ?_
  · rintro _ ⟨bn, pn, h', vs'⟩ m' ⟨hu', hm'⟩
    rw [Blocks.get_here]; dsimp only
    refine wp_join_state1 (t := i64) (α := BitVec 64) (fun r => r)
      (fun r m2 => m2 = m' ∧ ((r = 0xFFFFFFFFFFFFFFFF#64 ∧ F0.Unsat) ∨
        r = BitVec.setWidth 64 pn)) ?_ ?_
    · rintro _ r m2 ⟨rfl, hr⟩
      rw [Blocks.get_here]; dsimp only
      sym => fsteps_nogrp; ftactic =>
          rcases hr with ⟨rfl, huns⟩ | rfl
          · exact units_ret_unsat hQ hu' huns hm'
          · exact units_ret_part hQ hu' hm'
    · intro Jr hJr
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hinc : h'.inconsistent ≠ 0#64 := by assumption
            exact ⟨rfl, Or.inl ⟨rfl, sweepCoreInvW_unsat_of_inconsistent hu'.core hinc⟩⟩
        · ftactic => exact ⟨rfl, Or.inr rfl⟩
  · intro J_out hJ_out
    refine wp_while_record_mem (ts := [i32, i32]) (fun st : OutSt => (st.1, st.2.1, ()))
      (fun st => st.1.toNat) OutInv ?_ ?_
    · intro _ hLp
      sym => (fsteps_nogrp; ftactic => exact hLp (bb_n, part_n, h₀, vs₁) m₁ ⟨hu₁, hm₁⟩)
    · rintro J_lp ⟨bn, pn, h', vs'⟩ ml ⟨hu', hml⟩ hLp
      rw [Blocks.get_here]; dsimp only
      have hcfg : h₀.CfgEq h' := hu'.fr.hdr.cfg
      have hsc_eq : h'.scratch_cap = h₀.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
      have hscr_ptr : h'.scratch_buf = h₀.scratch_buf := congrArg FullHdrCfg.scratch_buf hcfg
      have hval_ptr : h'.values = h₀.values := congrArg FullHdrCfg.values hcfg
      have hfl_ptr : h'.flags = h₀.flags := congrArg FullHdrCfg.flags hcfg
      have hbb_ptr : h'.shrink_stk = h₀.shrink_stk := congrArg FullHdrCfg.shrink_stk hcfg
      have hmv_eq : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat)
          vs'.scratch_buf).max_v = ks₀.max_v := hu'.mv_eq
      have hscr_ge := hu'.cone.scr_ge; have hscr_lt := hu'.bounds.scratch_cap_lt
      have hL_valid := sweep_layout_valid hscr_ge hscr_lt
      have hL_scr := sweep_layout_scrLen hscr_ge
      have hscr_len : vs'.scratch_buf.length = h'.scratch_cap.toNat :=
        hu'.lens .scratch_buf (by decide)
      have hscr_L : vs'.scratch_buf.length = (kittenLayoutOfCap h'.scratch_cap.toNat).scrLen :=
        hscr_len.trans hL_scr.symm
      have hkrd := sweep_scr_k6_read hL_valid hscr_L hu'.cone.inv
      have h11_lt : L.k6Base + 11 < vs'.scratch_buf.length := by
        have := hkrd.1 11 (by decide); simpa only [L, ← hsc_eq] using this
      have hml_s := hml; fbox_ctx hb_ml := [hml]
      rw [arrSet_eq_wsAt _ _ sweepUnitsArrs_nodup] at hml_s
      focus_slice [.scratch_buf] at hml_s
      try (dsimp only [ArrVals.get, id] at hml_s)
      rw [hscr_ptr] at hml_s
      have hkptr_eq : L.kPtr h₀.scratch_buf = h₀.scratch_buf + BitVec.ofNat 64 (4 * L.k6Base) := rfl
      rw [hkptr_eq]
      sym =>
        fsteps_nogrp
        · ftactic =>
            let AfSt := BitVec 32 × ArrVals
            let AfInv : AfSt → Mem 64 → Prop := fun (bn_a, vs_a) ma =>
              bn_a.toNat ≤ bn.toNat ∧
              UnitsStateInv F0 F_cur h₀ hp nv vs₀ h' vs_a bn_a pn ∧
              (Eq (h'.At hp) ⋆ ArrSet h' sweepUnitsArrs vs_a ⋆ R) ma
            refine wp_join_state (ts := [i32]) (fun st : AfSt => (st.1, ())) AfInv ?_ ?_
            · rintro _ ⟨bn_a, vs_a⟩ ma ⟨hle_a, hu_a, hma⟩
              rw [Blocks.get_here]; dsimp only
              have hmv_a : (kittenStateOfScratch (kittenLayoutOfCap h'.scratch_cap.toNat)
                  vs_a.scratch_buf).max_v = ks₀.max_v := hu_a.mv_eq
              have hwp := units_after_flip_wp (X := X) (tlim := tlim) hFlip hSolve hRefine
                hSaveCore hApplyCore hUnit hQ hu_a hma J_out J_lp
                (fun bn' h2 vs2 m2 hu2 hm2 => hJ_out (bn', pn, h2, vs2) m2 ⟨hu2, hm2⟩)
                (fun bn' pn' h2 vs2 m2 hlt2 hu2 hm2 =>
                  hLp (bn', pn', h2, vs2) m2 (Nat.lt_of_lt_of_le hlt2 hle_a) ⟨hu2, hm2⟩)
              dsimp only [L, ks₀, E₀] at hwp hmv_a hkptr_eq ⊢
              rw [hmv_a, hsc_eq, hscr_ptr, hval_ptr, hfl_ptr, hbb_ptr, hkptr_eq] at hwp; exact hwp
            · intro J_after hJ_after
              have hwp := units_flip_loop_wp (Q := Q) (X := X) (tlim := tlim) hFlip hu' hb_ml.elim
                J_out J_after
                (fun bn' vs' m' hu2 hm2 => hJ_out (bn', pn, h', vs') m' ⟨hu2, hm2⟩)
                (fun bn' vs' m' hle' hu2 hm2 => hJ_after (bn', vs') m' ⟨hle', hu2, hm2⟩)
              dsimp only [L] at hwp hkptr_eq ⊢; rw [hsc_eq, hscr_ptr, hbb_ptr, hkptr_eq] at hwp
              exact hwp
        · ftactic => exact hJ_out (bn, pn, h', vs') ml ⟨hu', hb_ml.elim⟩
        · ftactic => exact hJ_out (bn, pn, h', vs') ml ⟨hu', hb_ml.elim⟩
        · ftactic => exact hJ_out (bn, pn, h', vs') ml ⟨hu', hb_ml.elim⟩
        · ftactic => exact hJ_out (bn, pn, h', vs') ml ⟨hu', hb_ml.elim⟩

/-! ## 6. Main WP Theorem (`kissat_sweep_backbone_units_wp`) -/

/-- FrameCalc WP proof for `kissat_sweep_backbone_units`: tests cone variable backbones,
installs level-0 units while preserving `SweepCoreInvW`, and builds the initial
`SweepPartStackOk` equivalence partition in `sim_sig`. -/
public theorem kissat_sweep_backbone_units_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec)
    (hSolve : Γ.Has "kissat_sweep_solve" sweepSolveSpec)
    (hRefine : Γ.Has "kissat_sweep_refine_partition_stack" sweepRefinePartStackSpec)
    (hSaveCore : Γ.Has "kitten_save_core_to_top" kittenSaveCoreToTopSpec)
    (hApplyCore : Γ.Has "kissat_sweep_apply_core" sweepApplyCoreSpec)
    (hUnit : Γ.Has "kissat_assign_unit" assignUnitSpec) :
    ∀ args m Q X, sweepUnitsSpec args m Q X →
      Func.wp Γ kissat_sweep_backbone_units_body args m Q X := by
  rintro ⟨hp, nv, rbit_in, tlim, ⟨⟩⟩ m Q X
    ⟨h₀, F0, F_cur, vs₀, R, hkhdr₀, hcore₀, hlens₀, hcone₀, hhwm₀, hm₀, hQ⟩
  unfold Func.wp; rw [swUnitsTop_eq]
  let L := kittenLayoutOfCap h₀.scratch_cap.toNat
  let ks₀ := kittenStateOfScratch L vs₀.scratch_buf
  let E₀ := kittenSubOf L ks₀.max_v.toNat
  have hscr_ge := hcone₀.scr_ge; have hscr_lt := hkhdr₀.1.scratch_cap_lt
  have hL_valid := sweep_layout_valid hscr_ge hscr_lt; have hL_scr := sweep_layout_scrLen hscr_ge
  have hmv_bds := sweep_maxV_bounds hscr_ge; have hmv_le : L.maxV ≤ 8192 := hmv_bds.2.1
  have hmv_pos : 0 < L.maxV := Nat.lt_of_lt_of_le (by decide : 0 < 512) hmv_bds.1
  have hmv_toNat : L.mv32.toNat = L.maxV := Proofs.Kitten.kittenLayout_mv32_toNat hL_valid
  have hscr_len₀ : vs₀.scratch_buf.length = h₀.scratch_cap.toNat := hlens₀ .scratch_buf (by decide)
  have hscr_L₀ : vs₀.scratch_buf.length = L.scrLen := hscr_len₀.trans hL_scr.symm
  have hkrd₀ := sweep_scr_k6_read hL_valid hscr_L₀ hcone₀.inv
  have hks₀_bds := sweep_ks_nv_le_kmv hcone₀
  have hkb_toNat := classes_k6_base_toNat L hL_valid hmv_le
  have hk6_le₀ := (classes_k6_scr_le h₀ vs₀.scratch_buf.length nv.toNat hscr_ge hscr_lt
    hscr_len₀).1
  have heff₀ : E₀.effV = ks₀.max_v.toNat := Proofs.Kitten.kittenSubOf_effV hcone₀.inv.heff
  sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hMaxV
      dsimp only [kittenMaxVarsSpec]
      have hmv32 : (BitVec.ofNat 64 (kittenMaxVars h₀.scratch_cap.toNat)).setWidth 32 = L.mv32 := by
        have hmax : kittenMaxVars h₀.scratch_cap.toNat = L.maxV := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hmv_toNat, hmax,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hmv_le (by decide)),
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hmv_le (by decide))]
      have hmv_ne0 : (BitVec.ofNat 64 (kittenMaxVars h₀.scratch_cap.toNat)).setWidth 32 ≠ 0#32 := by
        rw [hmv32]; exact fun he => by
          have h0 : L.mv32.toNat = 0 := congrArg BitVec.toNat he; rw [hmv_toNat] at h0
          exact absurd (h0 ▸ hmv_pos) (Nat.lt_irrefl 0)
      have hnv_le32 :
          ¬ (BitVec.ofNat 64 (kittenMaxVars h₀.scratch_cap.toNat)).setWidth 32 < nv := by
        rw [hmv32]; exact fun hlt => by
          have h1 : L.mv32.toNat < nv.toNat := hlt; rw [hmv_toNat] at h1
          exact absurd (Nat.lt_of_lt_of_le h1 hcone₀.nv_le_maxV) (Nat.lt_irrefl _)
      sym => fsteps_nogrp; ftactic =>
          have hkmv_rd : vs₀.scratch_buf[L.k6Base + 21]'(hkrd₀.1 21 (by decide)) = ks₀.max_v := by
            have h1 := hkrd₀.2.2.2.2.2.2.1
            rwa [List.getElem?_eq_getElem (hkrd₀.1 21 (by decide)), Option.getD_some] at h1
          have hkmv_le8 : ks₀.max_v.toNat ≤ 8192 := hks₀_bds.2.2.1
          have hkptr_ofnat : h₀.scratch_buf +
              BitVec.setWidth 64 ((1280 : BitVec 32) + L.mv32 <<< (1 : Nat)) *
                (4 : BitVec 64) =
              L.kPtr h₀.scratch_buf := by
            dsimp only [L, KittenLayout.kPtr, KittenLayout.k6Base] at hmv_toNat hmv_le ⊢
            c0_grind
          have hkptr_def : L.kPtr h₀.scratch_buf =
              h₀.scratch_buf + BitVec.ofNat 64 (4 * L.k6Base) := rfl
          rw [hmv32, hkptr_ofnat, hkptr_def]
          have hm₀_s := hm₀; fbox_ctx hb_m0 := [hm₀]
          rw [arrSet_eq_wsAt _ _ sweepUnitsArrs_nodup] at hm₀_s
          focus_slice [.scratch_buf] at hm₀_s
          try (dsimp only [ArrVals.get, id] at hm₀_s)
          sym => fsteps_nogrp; ftactic =>
              have hlvl_ptr : L.kPtr h₀.scratch_buf + BitVec.ofNat 64 32 * (4 : BitVec 64) =
                  L.kPtr h₀.scratch_buf + BitVec.ofNat 64 (4 * E₀.oLvl) := rfl
              have hass_ptr : L.kPtr h₀.scratch_buf +
                  BitVec.setWidth 64 ((32 : BitVec 32) + (9 : BitVec 32) * ks₀.max_v) *
                    (4 : BitVec 64) =
                  L.kPtr h₀.scratch_buf + BitVec.ofNat 64 (4 * E₀.oAssump) := by
                dsimp only [KittenSub.oAssump]; c0_grind
              have hkvals_ptr : L.kPtr h₀.scratch_buf +
                  BitVec.setWidth 64 ((32 : BitVec 32) + (10 : BitVec 32) * ks₀.max_v) *
                    (4 : BitVec 64) =
                  L.kPtr h₀.scratch_buf + BitVec.ofNat 64 (4 * E₀.oVals) := by
                dsimp only [KittenSub.oVals]; c0_grind
              have hkimp_ptr : h₀.scratch_buf + BitVec.ofNat 64 1280 * (4 : BitVec 64) =
                  h₀.scratch_buf + 5120#64 := rfl
              have hkext_ptr : h₀.scratch_buf + 5120#64 +
                  BitVec.setWidth 64 L.mv32 * (4 : BitVec 64) =
                  h₀.scratch_buf + BitVec.ofNat 64 (4 * (1280 + L.maxV)) := by
                dsimp only [L] at hmv_toNat hmv_le ⊢; c0_grind
              rw [hkmv_rd, ← hkptr_def, hlvl_ptr, hass_ptr, hkvals_ptr, hkimp_ptr, hkext_ptr]
              exact units_init_loop_wp (X := X) hkhdr₀ hcore₀ hlens₀ hcone₀ hhwm₀ hb_m0.elim _
                fun bb_n part_n vs₁ m₁ hu₁ hm₁ =>
                  units_outer_wp (X := X) (tlim := tlim) hFlip hSolve hRefine hSaveCore hApplyCore
                    hUnit hQ hu₁ hm₁

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
