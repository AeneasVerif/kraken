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
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.RefLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPreludeSyntax

/-!
# WP Soundness Proof for `kissat_sweep_substitute_literal`
(`Proofs.Sweep.kissat_sweep_substitute_literal`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Proofs.Lib LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. Pure Watch-Slice, Deferred-Buffer & Carving Helpers -/

private theorem lit_bv64_add {a : BitVec 64} {k n cap : Nat} (h1 : a.toNat + k ≤ n)
    (h2 : n ≤ cap) (hcap : cap < 2 * 2 ^ 28) : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  have hlt : a.toNat + k < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) (Nat.lt_trans hcap (by decide))
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left k a.toNat) hlt), Nat.mod_eq_of_lt hlt]
private theorem lit_bv64_add2 {a b : BitVec 64} {n cap : Nat} (h1 : a.toNat + b.toNat ≤ n)
    (h2 : n ≤ cap) (hcap : cap < 2 * 2 ^ 28) : (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) (Nat.lt_trans hcap (by decide)))
private theorem lit_bv64_add_1280 {a : BitVec 64} {k : Nat} (ha : a.toNat ≤ 1280) (hk : k ≤ 2) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  have hk64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt hk (by decide)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add ha hk) (by decide))
private theorem lit_lt61_cap {x cap : Nat} (hx : x < cap) (hcap : cap < 2 * 2 ^ 28) : x < 2 ^ 61 :=
  Nat.lt_trans hx (Nat.lt_trans hcap (by decide))
private theorem lit_lt61_mv {x mv : Nat} (hx : x < 4 * mv) (hmv : mv < 2 * dimacsBound) :
    x < 2 ^ 61 :=
  Nat.lt_trans hx (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmv (by decide)) (by decide))
private theorem lit_2l1_lt {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) :
    2 * l + 1 < 4 * mv := by
  have h1 : 2 * l + 2 = 2 * (l + 1) := (Nat.mul_add 2 l 1).symm
  have h2 : 2 * (l + 1) ≤ 4 * mv := by
    rw [show (4 : Nat) = 2 * 2 from rfl, Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv))
  exact Nat.lt_of_lt_of_le (h1 ▸ Nat.add_lt_add_left (by decide : 1 < 2) _) h2
private theorem lit_rl30 {x cv mv : Nat} (hx : x < 2 * cv) (hcv : cv ≤ mv)
    (hmv : mv < 2 * dimacsBound) : x < 2 ^ 30 :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hx (Nat.mul_le_mul_left 2 hcv))
    (Nat.le_trans (Nat.le_of_lt (Nat.mul_lt_mul_of_pos_left hmv Nat.zero_lt_two)) (by decide))
private theorem lit_sub_lt_sub {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : c - b < c - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le h1 h2) h1
private theorem lit_sw64_toNat (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem lit_even_lt_even {a b : Nat} (ha : a % 2 = 0) (hb : b % 2 = 0) (hlt : a < b) :
    a + 2 ≤ b := by
  have hda : a = 2 * (a / 2) := by
    have := (Nat.div_add_mod a 2).symm; rwa [ha, Nat.add_zero] at this
  have hdb : b = 2 * (b / 2) := by
    have := (Nat.div_add_mod b 2).symm; rwa [hb, Nat.add_zero] at this
  have hlt' : a / 2 < b / 2 := Nat.lt_of_mul_lt_mul_left (hda ▸ hdb ▸ hlt)
  rw [hda, hdb, show 2 * (a / 2) + 2 = 2 * (a / 2 + 1) from (Nat.mul_add 2 _ 1).symm]
  exact Nat.mul_le_mul_left 2 hlt'
private theorem lit_2j_lt_of_ne {j dn : Nat} (hev : dn % 2 = 0) (hj : 2 * j + 1 < dn + 2)
    (hne : 2 * j ≠ dn) : 2 * j + 1 < dn := by
  have hle : 2 * j ≤ dn := by
    have h1 : 2 * j + 1 ≤ dn + 1 := Nat.le_of_lt_succ hj; exact Nat.le_of_add_le_add_right h1
  have hlt : 2 * j < dn := Nat.lt_of_le_of_ne hle hne
  exact Nat.lt_of_succ_le (lit_even_lt_even (Nat.mul_mod_right 2 j) hev hlt)
private theorem lit_ne_out1 {idx off q : Nat} (h : idx < off + q ∨ off + (q + 1) ≤ idx) :
    off + q ≠ idx :=
  h.elim Nat.ne_of_gt (fun h2 => Nat.ne_of_lt (Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (Nat.lt_succ_self q) off) h2))
private theorem lit_lt_of_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem lit_ne_of_div2_ne {a b : Nat} (h : a / 2 ≠ b / 2) : b ≠ a :=
  fun heq => h (heq ▸ rfl)
private theorem denseWatchSliceOk_cast {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {l off1 off2 sz1 sz2 : Nat} (hoff : off1 = off2) (hsz : sz1 = sz2)
    (h : DenseWatchSliceOk F_cur cv al ar wstk l off1 sz1) :
    DenseWatchSliceOk F_cur cv al ar wstk l off2 sz2 := hoff ▸ hsz ▸ h
private theorem denseWatchSliceOk_no_sentinel {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {l off sz : Nat}
    (h : DenseWatchSliceOk F_cur cv al ar wstk l off sz) :
    ∀ k < sz, wstk[off + k]? ≠ some 0xFFFFFFFF#32 := by
  induction h with
  | empty => intro _ hk; cases hk
  | @bin off rem w0 hget _ hne _ _ _ ih =>
    intro k hk
    cases k with
    | zero => rw [Nat.add_zero, hget]; intro heq; exact hne (Option.some.inj heq)
    | succ k' =>
      rw [Nat.add_comm k' 1, ← Nat.add_assoc]; exact ih k' (Nat.lt_of_succ_lt_succ hk)
  | @occ off rem w0 cref hget0 hget1 hnb _ hcr_lt _ _ ih =>
    intro k hk
    cases k with
    | zero =>
      rw [Nat.add_zero, hget0]; intro heq; have hw : w0 = 0xFFFFFFFF#32 := Option.some.inj heq
      rw [hw] at hnb; cases hnb
    | succ k' =>
      cases k' with
      | zero =>
        rw [hget1]; intro heq; have hc : cref = 0xFFFFFFFF#32 := Option.some.inj heq
        rw [hc] at hcr_lt; exact absurd hcr_lt (by decide)
      | succ k'' =>
        rw [Nat.add_comm k'' 2, ← Nat.add_assoc]
        exact ih k'' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk))
private theorem bv32_ne_sent_of_and_hi_zero {w : BitVec 32} (h : (w &&& 0x80000000#32) = 0#32) :
    w ≠ 0xFFFFFFFF#32 := by
  intro heq; rw [heq] at h; cases h
private theorem bv32_ne_sent_of_lt {x : BitVec 32} (hx : x.toNat < 0x80000000) :
    x ≠ 0xFFFFFFFF#32 := by
  intro heq; rw [heq] at hx; exact absurd hx (by decide)
private theorem bv32_and_7fffffff_of_lt_31 {x : BitVec 32} (hx : x.toNat < 0x80000000) :
    (x &&& 0x7FFFFFFF#32) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]; change (x.toNat &&& (2 ^ 31 - 1)) = x.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
private structure ElsDefBufOk (F_cur : List (List Nat)) (cv al : Nat)
    (ar scr : List (BitVec 32)) (rl : BitVec 32) (dcap dn : Nat) : Prop where
  even : dn % 2 = 0
  dn_le : dn ≤ dcap
  dcap_le : dcap ≤ 1280
  dcap_scr : dcap ≤ scr.length
  entries : ∀ j, 2 * j + 1 < dn →
    let d0 := scr[2 * j]?.getD 0#32; let d1 := scr[2 * j + 1]?.getD 0#32
    ((d0 &&& 0x80000000#32) ≠ 0#32 ∧ d0 ≠ 0xFFFFFFFF#32 ∧ (d0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
     (cnfOfClauses F_cur).EntailsClause (cnfClause [rl.toNat, (d0 &&& 0x7FFFFFFF#32).toNat])) ∨
    ((d0 &&& 0x80000000#32) = 0#32 ∧ d0 ≠ 0xFFFFFFFF#32 ∧ 3 ≤ d0.toNat ∧
     d1.toNat < 0x80000000 ∧ d1 ≠ 0xFFFFFFFF#32 ∧ d1.toNat ∈ arenaClauseRefs ar al)
private theorem elsDefBufOk_init {F_cur : List (List Nat)} {cv al : Nat}
    {ar scr : List (BitVec 32)} {rl : BitVec 32} {dcap : Nat}
    (hle : dcap ≤ 1280) (hscr : dcap ≤ scr.length) : ElsDefBufOk F_cur cv al ar scr rl dcap 0 :=
  ⟨rfl, Nat.zero_le _, hle, hscr, fun _ h => absurd h (Nat.not_lt_zero _)⟩
private theorem elsDefBufOk_with_refs {F_cur : List (List Nat)} {cv al al' : Nat}
    {ar ar' scr : List (BitVec 32)} {rl : BitVec 32} {dcap dn : Nat}
    (h : ElsDefBufOk F_cur cv al ar scr rl dcap dn)
    (href : arenaClauseRefs ar' al' = arenaClauseRefs ar al) :
    ElsDefBufOk F_cur cv al' ar' scr rl dcap dn :=
  ⟨h.even, h.dn_le, h.dcap_le, h.dcap_scr, fun j hj =>
    (h.entries j hj).imp_right fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, href ▸ h6⟩⟩
private theorem elsDefBufOk_push_aux {F_cur : List (List Nat)} {cv al : Nat}
    {ar scr scr0 : List (BitVec 32)} {rl w0 w1 : BitVec 32} {dcap dn : Nat}
    (h : ElsDefBufOk F_cur cv al ar scr rl dcap dn) (hcap : dn + 2 ≤ dcap)
    (htail : ∀ idx, 1280 ≤ idx → scr[idx]? = scr0[idx]?)
    (hnew : ((w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [rl.toNat, (w0 &&& 0x7FFFFFFF#32).toNat])) ∨
      ((w0 &&& 0x80000000#32) = 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧ 3 ≤ w0.toNat ∧
      w1.toNat < 0x80000000 ∧ w1 ≠ 0xFFFFFFFF#32 ∧ w1.toNat ∈ arenaClauseRefs ar al)) :
    let scr' := (scr.set dn w0).set (dn + 1) w1
    ElsDefBufOk F_cur cv al ar scr' rl dcap (dn + 2) ∧
    (∀ idx, 1280 ≤ idx → scr'[idx]? = scr0[idx]?) := by
  intro scr'
  have hdn1_len : dn + 1 < scr.length := Nat.lt_of_succ_le (Nat.le_trans hcap h.dcap_scr)
  have hdn1_1280 : dn + 1 < 1280 := Nat.lt_of_succ_le (Nat.le_trans hcap h.dcap_le)
  refine ⟨⟨by rw [Nat.add_mod_right]; exact h.even, hcap, h.dcap_le,
      by simp [scr', h.dcap_scr], fun j hj => ?_⟩, fun idx hidx => ?_⟩
  · by_cases hje : 2 * j = dn
    · have h0 : scr'[2 * j]?.getD 0#32 = w0 := by
        dsimp only [scr']; rw [hje, List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self dn)),
          List.getElem?_set_self (Nat.lt_of_succ_lt hdn1_len), Option.getD_some]
      have h1 : scr'[2 * j + 1]?.getD 0#32 = w1 := by
        dsimp only [scr']
        rw [hje, List.getElem?_set_self (by rw [List.length_set]; exact hdn1_len), Option.getD_some]
      simpa only [h0, h1] using hnew
    · have hj_lt : 2 * j + 1 < dn := lit_2j_lt_of_ne h.even hj hje
      have h0 : scr'[2 * j]?.getD 0#32 = scr[2 * j]?.getD 0#32 := by
        dsimp only [scr']; rw [List.getElem?_set_ne
          (Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hj_lt))),
          List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_succ_lt hj_lt))]
      have h1 : scr'[2 * j + 1]?.getD 0#32 = scr[2 * j + 1]?.getD 0#32 := by
        dsimp only [scr']; rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_of_lt hj_lt)),
          List.getElem?_set_ne (Nat.ne_of_gt hj_lt)]
      simpa only [h0, h1] using h.entries j hj_lt
  · dsimp only [scr']
    rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hdn1_1280 hidx)),
      List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hdn1_1280) hidx))]
    exact htail idx hidx
private theorem elsDefBufOk_push_bin {F_cur : List (List Nat)} {cv al : Nat}
    {ar scr scr0 : List (BitVec 32)} {rl w0 : BitVec 32} {dcap dn : Nat}
    (h : ElsDefBufOk F_cur cv al ar scr rl dcap dn) (hcap : dn + 2 ≤ dcap)
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hpay_lt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv) (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [rl.toNat, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (htail : ∀ idx, 1280 ≤ idx → scr[idx]? = scr0[idx]?) :
    let scr' := (scr.set dn w0).set (dn + 1) 0#32
    ElsDefBufOk F_cur cv al ar scr' rl dcap (dn + 2) ∧
    (∀ idx, 1280 ≤ idx → scr'[idx]? = scr0[idx]?) :=
  elsDefBufOk_push_aux h hcap htail (Or.inl ⟨hbin, hne, hpay_lt, hent⟩)
private theorem elsDefBufOk_push_occ {F_cur : List (List Nat)} {cv al : Nat}
    {ar scr scr0 : List (BitVec 32)} {rl w0 cr : BitVec 32} {dcap dn : Nat}
    (h : ElsDefBufOk F_cur cv al ar scr rl dcap dn) (hcap : dn + 2 ≤ dcap)
    (hnb : (w0 &&& 0x80000000#32) = 0#32) (hne : w0 ≠ 0xFFFFFFFF#32) (h3 : 3 ≤ w0.toNat)
    (hcr_lt : cr.toNat < 0x80000000) (hcr_ne : cr ≠ 0xFFFFFFFF#32)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs ar al)
    (htail : ∀ idx, 1280 ≤ idx → scr[idx]? = scr0[idx]?) :
    let scr' := (scr.set dn w0).set (dn + 1) cr
    ElsDefBufOk F_cur cv al ar scr' rl dcap (dn + 2) ∧
    (∀ idx, 1280 ≤ idx → scr'[idx]? = scr0[idx]?) :=
  elsDefBufOk_push_aux h hcap htail (Or.inr ⟨hnb, hne, h3, hcr_lt, hcr_ne, hcr_ref⟩)
private theorem elsLit_finish_compact {F0 : CNF Nat} {F_cur : List (List Nat)} {l : BitVec 32}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} (st : ElsState F0 F_cur l.toNat h0 vs0 hL vsL)
    (hl_lt : l.toNat < 2 * hL.cur_vars.toNat) {qi' : Nat}
    (hqi_le : qi' ≤ watchSize vsL.watch_vec l.toNat) {wstkF : List (BitVec 32)}
    (hws_len : wstkF.length = hL.wcap.toNat) (hout : ∀ idx, idx < watchOff vsL.watch_vec l.toNat ∨
      watchOff vsL.watch_vec l.toNat + watchSize vsL.watch_vec l.toNat ≤ idx →
      wstkF[idx]? = vsL.watch_stk[idx]?)
    (hslF : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena wstkF l.toNat
      (watchOff vsL.watch_vec l.toNat) qi') (wu' : BitVec 64) :
    let wvecF := vsL.watch_vec.set (2 * l.toNat + 1) (BitVec.ofNat 32 qi')
    let hF := hL.set_wusable wu'; let vsF := { vsL with watch_vec := wvecF, watch_stk := wstkF }
    ElsState F0 F_cur (2 * h0.cur_vars.toNat) h0 vs0 hF vsF := by
  intro wvecF hF vsF; have hcv_le := st.bounds.dense.cur_vars_le
  have hwcap := st.bounds.dense.wcap_lt; unfold dimacsBound at hwcap
  have hwl_le := st.bounds.dense.wlen_le
  have hwv_len : vsL.watch_vec.length = 4 * hL.max_vars.toNat := st.lens .watch_vec (by decide)
  have hbd_l := st.inv.watches.layout.bounds l.toNat hl_lt
  have hqi_lt32 : qi' < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_trans hqi_le
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans hbd_l hwl_le)))
      (Nat.lt_trans hwcap (by decide))
  have hoff_eq : ∀ j, watchOff wvecF j = watchOff vsL.watch_vec j := fun j => by
    unfold watchOff; dsimp only [wvecF]
    have hne : 2 * l.toNat + 1 ≠ 2 * j := fun heq => by
      have hm := congrArg (· % 2) heq
      rw [Nat.mul_add_mod, Nat.mul_mod_right] at hm; exact absurd hm (by decide)
    rw [List.getElem?_set_ne hne]
  have hsz_self : watchSize wvecF l.toNat = qi' := by
    unfold watchSize; dsimp only [wvecF]
    rw [List.getElem?_set_self (hwv_len.symm ▸ lit_2l1_lt hl_lt hcv_le),
      Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqi_lt32]
  have hsz_other : ∀ j, j ≠ l.toNat → watchSize wvecF j = watchSize vsL.watch_vec j :=
    fun j hne => by
      unfold watchSize; dsimp only [wvecF]
      have hne' : 2 * l.toNat + 1 ≠ 2 * j + 1 := fun h =>
        hne (Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two (Nat.add_right_cancel h)).symm
      rw [List.getElem?_set_ne hne']
  have hout_other : ∀ j, j < 2 * hL.cur_vars.toNat → j ≠ l.toNat → ∀ k < watchSize vsL.watch_vec j,
        wstkF[watchOff vsL.watch_vec j + k]? = vsL.watch_stk[watchOff vsL.watch_vec j + k]? :=
    fun j hj hne k hk => by
      by_cases hsz0 : watchSize vsL.watch_vec l.toNat = 0
      · exact hout _ (by rw [hsz0, Nat.add_zero]; exact Nat.lt_or_ge _ _)
      · have hdisj := st.inv.watches.layout.disjoint j l.toNat hj hl_lt hne
          (Nat.lt_of_le_of_lt (Nat.zero_le k) hk) (Nat.pos_of_ne_zero hsz0)
        exact hout _ (hdisj.imp (fun h => Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h)
          (fun h => Nat.le_trans h (Nat.le_add_right _ k)))
  have hlayF : WatchStackLayout hF.cur_vars.toNat hF.wlen.toNat wvecF wstkF := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj; rw [hoff_eq]
      by_cases hjl : j = l.toNat
      · subst hjl; rw [hsz_self]; exact Nat.le_trans (Nat.add_le_add_left hqi_le _) hbd_l
      · rw [hsz_other j hjl]; exact st.inv.watches.layout.bounds j hj
    · intro j hj hszp; rw [hoff_eq]
      by_cases hjl : j = l.toNat
      · subst hjl; rw [hsz_self] at hszp
        exact st.inv.watches.layout.pos_off l.toNat hl_lt (Nat.lt_of_lt_of_le hszp hqi_le)
      · rw [hsz_other j hjl] at hszp; exact st.inv.watches.layout.pos_off j hj hszp
    · intro i j hi hj hne hszi hszj; rw [hoff_eq, hoff_eq]
      by_cases hil : i = l.toNat
      · subst hil; rw [hsz_self] at hszi ⊢; rw [hsz_other j (Ne.symm hne)] at hszj ⊢
        have hdisj := st.inv.watches.layout.disjoint l.toNat j hl_lt hj hne
          (Nat.lt_of_lt_of_le hszi hqi_le) hszj
        exact hdisj.imp_left (fun h => Nat.le_trans (Nat.add_le_add_left hqi_le _) h)
      · by_cases hjl : j = l.toNat
        · subst hjl; rw [hsz_other i hil] at hszi ⊢; rw [hsz_self] at hszj ⊢
          have hdisj := st.inv.watches.layout.disjoint i l.toNat hi hl_lt hne hszi
            (Nat.lt_of_lt_of_le hszj hqi_le)
          exact hdisj.imp_right (fun h => Nat.le_trans (Nat.add_le_add_left hqi_le _) h)
        · rw [hsz_other i hil] at hszi; rw [hsz_other j hjl] at hszj
          rw [hsz_other i hil, hsz_other j hjl]
          exact st.inv.watches.layout.disjoint i j hi hj hne hszi hszj
    · intro j hj k hk; rw [hoff_eq]
      by_cases hjl : j = l.toNat
      · subst hjl; rw [hsz_self] at hk; exact denseWatchSliceOk_no_sentinel hslF k hk
      · rw [hsz_other j hjl] at hk
        rw [hout_other j hj hjl k hk]; exact st.inv.watches.layout.no_sentinel j hj k hk
  have hinv_el : SweepDenseInvExceptL F0 F_cur hF vsF l.toNat :=
    { trail_ok := clauseTrailOk_congr st.inv.trail_ok rfl rfl rfl
        st.inv.trail_ok.inconsistent_sound rfl rfl rfl rfl rfl rfl
      cur_level_zero := st.inv.cur_level_zero, arena := st.inv.arena
      watches := ⟨hlayF, fun j hj hne => by
        dsimp only [vsF]; rw [hoff_eq, hsz_other j hne]
        exact denseWatchSliceOk_relocate (hout_other j hj hne) (st.inv.watches.slices j hj hne)⟩
      srch_ok := st.inv.srch_ok
      lit_marks_clear := st.inv.lit_marks_clear
      arena_nodup := st.inv.arena_nodup
      dense_nz := st.inv.dense_nz }
  have hinvW : SweepDenseInvW F0 F_cur hF vsF :=
    sweepDenseInvExceptL_to_denseInvW hinv_el fun _ => by
      dsimp only [vsF]; rw [hoff_eq, hsz_self]; exact hslF
  exact
    { frame := st.frame.trans (sweepDenseFrame_set_wusable st.inv.cur_level_zero wu')
      cur_vars := st.cur_vars
      fuel := st.fuel
      bounds := sweepHdrBounds_set_wusable st.bounds wu'
      inv := sweepDenseInvW_to_exceptL hinvW (2 * h0.cur_vars.toNat)
      lens := by
        change ArrLensOk hF sweepElsArArrs ((vsL.set .watch_vec wvecF).set .watch_stk wstkF)
        exact arrLensOk_set (arrLensOk_set (arrLensOk_congr_hdr rfl st.lens) .watch_vec wvecF
            (by change wvecF.length = 4 * hL.max_vars.toNat; simp [wvecF, hwv_len]))
          .watch_stk wstkF hws_len
      unowned := fun a ha => by
        change ((vsL.set .watch_vec wvecF).set .watch_stk wstkF) a = vs0 a
        exact (arrVals_get_set_ne_of_not_mem (b := .watch_stk) ha (by decide) wstkF).trans
          ((arrVals_get_set_ne_of_not_mem (b := .watch_vec) ha (by decide) wvecF).trans
            (st.unowned a ha))
      repr_eq := st.repr_eq
      lm_eq := st.lm_eq
      gu_other := st.gu_other
      refs := st.refs }
private abbrev ElsLitPostQ (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    SweepDenseFrame h0 h' → h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel →
    SweepHdrBounds h' → SweepDenseInvW F0 F_cur h' vs' → ArrLensOk h' sweepElsArArrs vs' →
    (∀ a : ArrayFieldTag, a ∉ sweepElsArArrs → vs' a = vs0 a) →
    vs'.repr = vs0.repr → vs'.lit_mark = vs0.lit_mark →
    (∀ idx, 1280 ≤ idx → vs'.scratch_buf[idx]? = vs0.scratch_buf[idx]?) →
    (∀ i < 64, i ≠ 24 → i ≠ 25 → vs'.glue_used[i]? = vs0.glue_used[i]?) →
    arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
    (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
    (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs' ⋆ R) m' → Q (ok, ()) m'
private theorem elsLit_ret {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 hR : FullHdr} {vs0 vsR : ArrVals} {R : Mem 64 → Prop} {mR : Mem 64}
    {Q : Post [.bool]} {ok : Bool} (st : ElsState F0 F_cur (2 * h0.cur_vars.toNat) h0 vs0 hR vsR)
    (hscr : ∀ idx, 1280 ≤ idx → vsR.scratch_buf[idx]? = vs0.scratch_buf[idx]?)
    (hf : ok = false → F0.Unsat ∧ hR.inconsistent ≠ 0#64)
    (hmR : (Eq (hR.At hp) ⋆ ArrSet hR sweepElsArArrs vsR ⋆ R) mR)
    (hQ : ElsLitPostQ F0 F_cur hp h0 vs0 R Q) : Q (ok, ()) mR :=
  hQ ok hR vsR mR st.frame st.cur_vars st.fuel st.bounds
    (sweepDenseInvExceptL_to_denseInvW st.inv (fun h => absurd (st.cur_vars ▸ h) (Nat.lt_irrefl _)))
    st.lens st.unowned st.repr_eq st.lm_eq hscr st.gu_other st.refs hf hmR
private theorem els_carve1 (tag : ArrayFieldTag) (hmem : tag ∈ sweepElsArArrs)
    (h : FullHdr) (vs : ArrVals) : ArrSet h sweepElsArArrs vs =
      (arrAtom h tag vs ⋆ ArrSet h (sweepElsArArrs.filter (· ≠ tag)) vs) := by
  simpa only [ArrSet.cons, ArrSet.nil, sep_emp, List.mem_singleton] using
    ArrSet.carve (h := h) (as := sweepElsArArrs) (vs := vs) [tag]
      (by simp [hmem]) sweepElsArArrs_nodup (by simp)
private theorem els_addr_u64 (p i : BitVec 64) {idx : Nat} (hi : i.toNat = idx) :
    p + i * 4#64 = p + BitVec.ofNat 64 (4 * idx) := by
  rw [← hi, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, c0_mul_ofNat]
private theorem els_addr_u64_eq {p q i : BitVec 64} {idx : Nat} (hp : p = q) (hi : i.toNat = idx) :
    p + i * 4#64 = q + BitVec.ofNat 64 (4 * idx) := by
  rw [hp]; exact els_addr_u64 q i hi
private theorem wp_ld_hdr64_e {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop} {off : Nat} {val : BitVec 64}
    {k : Val i64 → Expr Val Cont [.bool]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.load i64 (.var (hp + BitVec.ofNat 64 off)) k) m := by
  have hblen := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hblen.symm ▸ hoff) (hblen.symm ▸ (by decide))
  rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ (ArrSet h sweepElsArArrs vs ⋆ R)) m := by
    fperm [FullHdr.At, bytes] hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_of (loadVal_cell64 hm1) hk
private theorem wp_st_hdr64_e {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {h h' : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop} {off : Nat}
    {v : Arg Val i64} {k : Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152) (hcfg : h.CfgEq h')
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) v (.var (hp + BitVec.ofNat 64 off)) k) m := by
  have hblen := FullHdr.toBytes_length h
  have hlen : off + 8 ≤ h.toBytes.length := hblen.symm ▸ hoff
  have hm1 : (bytes hp h.toBytes ⋆ (ArrSet h sweepElsArArrs vs ⋆ R)) m := by
    fperm [FullHdr.At, bytes] hm
  rw [bytes_slice hp h.toBytes off 8 hlen (hblen.symm ▸ (by decide)), sep_assoc] at hm1
  have hsliceLen : ((h.toBytes.drop off).take 8).length = 8 :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hlen)
  refine FC.C0Stepper.wp_store_bits_of Γ Q X 64 8 v (.var (hp + BitVec.ofNat 64 off)) k m rfl
    (FC.C0Stepper.storeOk_of_sep hm1 hsliceLen (by decide)) (hk _ ?_)
  have hpost : (bytes hp h'.toBytes ⋆ (ArrSet h sweepElsArArrs vs ⋆ R))
      (m.storeInt (hp + BitVec.ofNat 64 off) 8 v.val.toInt) := by
    rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
      (Int.toBytes_length _ _) (hblen.symm ▸ (by decide)), sep_assoc]
    exact Mem.storeInt_sep (hp + BitVec.ofNat 64 off) 8 ((h.toBytes.drop off).take 8) _ m
      ⟨hm1, hsliceLen⟩ v.val.toInt
  rw [ArrSet.congr_hdr hcfg] at hpost
  change (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs ⋆ R)
    (m.storeInt (hp + BitVec.ofNat 64 off) 8 v.val.toInt)
  fperm [FullHdr.At, bytes] hpost
private theorem wp_ld8_e {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {hp p i : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop} {idx : Nat}
    {k : Val i8 → Expr Val Cont [.bool]} (hp_eq : p = h.values)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m)
    (hidx : i.toNat = idx) (hi : idx < vs.values.length) (hk : wp Γ Q X (k (vs.values[idx]'hi)) m) :
    wp Γ Q X (.load i8 (.var (p + i)) k) m := by
  rw [hp_eq]; rw [els_carve1 .values (by decide)] at hm
  have hm1 : (array (t := i8) h.values vs.values ⋆
      (Eq (h.At hp) ⋆ ArrSet h (sweepElsArArrs.filter (· ≠ .values)) vs ⋆ R)) m := by
    fperm [arrAtom] hm
  have hi' : i.toNat < vs.values.length := hidx ▸ hi; have hld := c0_load_array8 hm1 hi'
  have hget : vs.values[i.toNat]'hi' = vs.values[idx]'hi := by congr 1
  rw [hget] at hld; exact wp_load_of hld hk
private theorem wp_ld32_e {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {hp addr p : BitVec 64} {vs : ArrVals} {xs : List (BitVec 32)}
    {R : Mem 64 → Prop} {idx : Nat} {k : Val i32 → Expr Val Cont [.bool]}
    (tag : ArrayFieldTag) (hmem : tag ∈ sweepElsArArrs)
    (hatom : arrAtom h tag vs = array (t := i32) p xs)
    (haddr : addr = p + BitVec.ofNat 64 (4 * idx))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m) (hi : idx < xs.length)
    (hidx61 : idx < 2 ^ 61) (hk : wp Γ Q X (k (xs[idx]'hi)) m) :
    wp Γ Q X (.load i32 (.var addr) k) m := by
  rw [els_carve1 tag hmem, hatom] at hm
  have hm1 : (array (t := i32) p xs ⋆
      (Eq (h.At hp) ⋆ ArrSet h (sweepElsArArrs.filter (· ≠ tag)) vs ⋆ R)) m := by fperm hm
  have hidx_eq : (BitVec.ofNat 64 idx).toNat = idx := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hidx61 (by decide))]
  have hi' : (BitVec.ofNat 64 idx).toNat < xs.length := by rw [hidx_eq]; exact hi
  have hld := c0_load_array (t := i32) hm1 hi' rfl (by decide)
  have hget : xs[(BitVec.ofNat 64 idx).toNat]'hi' = xs[idx]'hi := by congr 1
  have hmul : BitVec.ofNat 64 idx * BitVec.ofNat 64 i32.bytes = BitVec.ofNat 64 (4 * idx) := by
    rw [show i32.bytes = 4 from rfl, c0_mul_ofNat, hidx_eq]
  rw [hget, hmul, ← haddr] at hld; exact wp_load_of hld hk
private theorem wp_st32_e {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {hp addr p : BitVec 64} {v : Arg Val i32} {vs vs' : ArrVals}
    {xs : List (BitVec 32)} {R : Mem 64 → Prop} {idx : Nat} {k : Expr Val Cont [.bool]}
    (tag : ArrayFieldTag) (hmem : tag ∈ sweepElsArArrs)
    (hatom : arrAtom h tag vs = array (t := i32) p xs)
    (hatom' : arrAtom h tag vs' = array (t := i32) p (xs.set idx v.val))
    (hother : ∀ a, a ≠ tag → vs'.get a = vs.get a)
    (haddr : addr = p + BitVec.ofNat 64 (4 * idx))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m) (hi : idx < xs.length)
    (hidx61 : idx < 2 ^ 61)
    (hk : ∀ m', (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var addr) k) m := by
  rw [els_carve1 tag hmem, hatom] at hm
  have hm1 : (array (t := i32) p xs ⋆
      (Eq (h.At hp) ⋆ ArrSet h (sweepElsArArrs.filter (· ≠ tag)) vs ⋆ R)) m := by fperm hm
  have hidx_eq : (BitVec.ofNat 64 idx).toNat = idx := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hidx61 (by decide))]
  have hi' : (BitVec.ofNat 64 idx).toNat < xs.length := by rw [hidx_eq]; exact hi
  have ⟨hok, hm'⟩ := c0_store_array (t := i32) v.val hm1 hi' rfl (by decide)
  have hmul : BitVec.ofNat 64 idx * BitVec.ofNat 64 i32.bytes = BitVec.ofNat 64 (4 * idx) := by
    rw [show i32.bytes = 4 from rfl, c0_mul_ofNat, hidx_eq]
  rw [hmul, ← haddr] at hok hm'; rw [hidx_eq] at hm'
  refine ⟨hok, hk _ ?_⟩; rw [els_carve1 tag hmem, hatom']
  have hrest : ArrSet h (sweepElsArArrs.filter (· ≠ tag)) vs' =
      ArrSet h (sweepElsArArrs.filter (· ≠ tag)) vs :=
    ArrSet.congr_vals fun a ha => hother a (of_decide_eq_true (List.mem_filter.mp ha).2)
  rw [hrest]
  change (Eq (h.At hp) ⋆ (array (t := i32) p (xs.set idx v.val) ⋆
      ArrSet h (sweepElsArArrs.filter (· ≠ tag)) vs) ⋆ R) (storeMem m i32 addr v.val)
  fperm hm'
private theorem wp_st_ws_e {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {hp addr : BitVec 64} {v : Arg Val i32} {vs : ArrVals}
    {R : Mem 64 → Prop} {idx : Nat} {k : Expr Val Cont [.bool]}
    (haddr : addr = h.watch_stk + BitVec.ofNat 64 (4 * idx))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m) (hi : idx < vs.watch_stk.length)
    (hidx61 : idx < 2 ^ 61) (hk : ∀ m', (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs
      { vs with watch_stk := vs.watch_stk.set idx v.val } ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var addr) k) m :=
  wp_st32_e (vs' := vs.set .watch_stk (vs.watch_stk.set idx v.val)) .watch_stk (by decide) rfl rfl
    (fun _ hne => ArrVals.get_set_ne vs hne _) haddr hm hi hidx61 hk
private theorem wp_st_scr_e {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {hp addr : BitVec 64} {v : Arg Val i32} {vs : ArrVals}
    {R : Mem 64 → Prop} {idx : Nat} {k : Expr Val Cont [.bool]}
    (haddr : addr = h.scratch_buf + BitVec.ofNat 64 (4 * idx))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m) (hi : idx < vs.scratch_buf.length)
    (hidx61 : idx < 2 ^ 61) (hk : ∀ m', (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs
      { vs with scratch_buf := vs.scratch_buf.set idx v.val } ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var addr) k) m :=
  wp_st32_e (vs' := vs.set .scratch_buf (vs.scratch_buf.set idx v.val)) .scratch_buf (by decide)
    rfl rfl (fun _ hne => ArrVals.get_set_ne vs hne _) haddr hm hi hidx61 hk
private theorem els_bv64_shl1_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< BitVec.signExtend 64 1#32).toNat = 2 * x.toNat := by
  rw [show BitVec.setWidth 64 x <<< BitVec.signExtend 64 1#32 = BitVec.setWidth 64 x <<< (1 : Nat)
      from rfl, BitVec.toNat_shiftLeft, Proofs.Common.bv32_setWidth64_toNat, Nat.shiftLeft_eq,
    Nat.mul_comm, Nat.mod_eq_of_lt
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left x.isLt Nat.zero_lt_two) (by decide))]
private theorem els_bv64_shl1_add1_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< BitVec.signExtend 64 1#32 + 1#64).toNat = 2 * x.toNat + 1 := by
  rw [BitVec.toNat_add, els_bv64_shl1_toNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right
    (Nat.mul_lt_mul_of_pos_left x.isLt Nat.zero_lt_two) 1) (by decide))

/-! ## 2. Factored Tail-Compaction & Deferred-Flush Sub-Proof (`elsLit_tail_flush_wp`) -/

private theorem elsLit_call_push_watch_def {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {rl d0 d1 cnt : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (st : ElsState F0 F_cur (2 * h0.cur_vars.toNat) h0 vs0 h vs)
    (hrl_lt : rl.toNat < 2 * h0.cur_vars.toNat)
    (hdef : (cnt = 1#32 ∧ (d0 &&& 0x80000000#32) ≠ 0#32 ∧ d0 ≠ 0xFFFFFFFF#32 ∧
        (d0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat ∧ (cnfOfClauses F_cur).EntailsClause
          (cnfClause [rl.toNat, (d0 &&& 0x7FFFFFFF#32).toNat])) ∨
      (cnt = 2#32 ∧ (d0 &&& 0x80000000#32) = 0#32 ∧ d0 ≠ 0xFFFFFFFF#32 ∧ 3 ≤ d0.toNat ∧
        d1.toNat < 0x80000000 ∧ d1 ≠ 0xFFFFFFFF#32 ∧
        d1.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m)
    (hk : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElsState F0 F_cur (2 * h0.cur_vars.toNat) h0 vs0 h' vs' →
      vs'.arena = vs.arena → vs'.scratch_buf = vs.scratch_buf →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs' ⋆ R) m' → wp Γ Q X (k (ok, ())) m') : wp Γ Q X
      (Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
        (Arg.var hp, Arg.var rl, Arg.var d0, Arg.var d1, Arg.var cnt, ()) k) m := by
  have hsub : [.watch_vec, .watch_stk, .wsort] ⊆ sweepElsArArrs := by decide
  have hcarve := ArrSet.carve (h := h) (as := sweepElsArArrs) (vs := vs)
    [.watch_vec, .watch_stk, .wsort] hsub sweepElsArArrs_nodup (by decide)
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hcarve; rw [hcarve] at hm
  have hne_skip : rl.toNat ≠ 2 * h0.cur_vars.toNat := Nat.ne_of_lt hrl_lt
  refine wp_call_of_spec _ k (hPush (hp, rl, d0, d1, cnt, ()) m _ X ?_)
  refine ⟨h, vs.watch_vec, vs.watch_stk, vs.wsort,
    ArrSet h (sweepElsArArrs.filter (· ∉ [.watch_vec, .watch_stk, .wsort])) vs ⋆ R,
    st.bounds.dense.max_vars_lt, st.bounds.dense.wcap_lt, st.bounds.dense.cur_vars_le,
    st.bounds.dense.wlen_le, st.lens .watch_vec (by decide), st.lens .watch_stk (by decide),
    st.lens .wsort (by decide), st.inv.watches.layout,
    (fun h1 => by
      rcases hdef with ⟨_, _, hne, _, _⟩ | ⟨hc2, _⟩
      · exact hne
      · rw [hc2] at h1; cases h1),
    (fun h2 => by
      rcases hdef with ⟨hc1, _⟩ | ⟨_, _, hne, _, _, hne1, _⟩
      · rw [hc1] at h2; cases h2
      · exact ⟨hne, hne1⟩),
    by fperm hm, ?_⟩
  intro ok wlen' wusable' wvec' wstk' wsort' m'; dsimp only; intro hpost hm'
  let h' := (h.set_wlen wlen').set_wusable wusable'
  let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  obtain ⟨hwl', hwv_l', hws_l', hwsrt_l', hlay', hoth, hok_t, hok_f⟩ := hpost
  have hdw' : DenseWatchesExceptL F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat
      vs.arena wvec' wstk' (2 * h0.cur_vars.toNat) := by
    rcases hdef with ⟨rfl, hbin, hne, hpay, hent⟩ | ⟨rfl, hnb, hne, h3, hlt1, _, href1⟩
    · exact denseWatchesExceptL_of_push_bin st.inv.watches hne_skip hlay' hoth
        (fun ht => by
          obtain ⟨h1, _, h2, h3, h4, _⟩ := hok_t ht; exact ⟨h1, by rw [h2]; rfl, h3, h4⟩)
        hok_f hbin hne hpay hent
    · exact denseWatchesExceptL_of_push_occ st.inv.watches hne_skip hlay' hoth
        (fun ht => by
          obtain ⟨h1, _, h2, h3, h4, h5⟩ := hok_t ht; exact ⟨h1, by rw [h2]; rfl, h3, h4, h5 rfl⟩)
        hok_f hnb h3 hlt1 href1
  have st' : ElsState F0 F_cur (2 * h0.cur_vars.toNat) h0 vs0 h' vs' :=
    { frame := (st.frame.trans (sweepDenseFrame_set_wlen st.inv.cur_level_zero wlen')).trans
        (sweepDenseFrame_set_wusable (h := h.set_wlen wlen') st.inv.cur_level_zero wusable')
      cur_vars := st.cur_vars, fuel := st.fuel
      bounds := sweepHdrBounds_set_wusable (sweepHdrBounds_set_wlen st.bounds wlen' hwl') wusable'
      inv :=
        { trail_ok := clauseTrailOk_congr st.inv.trail_ok rfl rfl rfl
            st.inv.trail_ok.inconsistent_sound rfl rfl rfl rfl rfl rfl,
          cur_level_zero := st.inv.cur_level_zero, arena := st.inv.arena, watches := hdw',
          srch_ok := st.inv.srch_ok, lit_marks_clear := st.inv.lit_marks_clear,
          arena_nodup := st.inv.arena_nodup, dense_nz := st.inv.dense_nz }
      lens := by
        change ArrLensOk h' sweepElsArArrs
          (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort')
        exact arrLensOk_set (arrLensOk_set
            (arrLensOk_set (arrLensOk_congr_hdr rfl st.lens) .watch_vec wvec' hwv_l')
            .watch_stk wstk' hws_l') .wsort wsort' hwsrt_l'
      unowned := fun a ha => by
        change (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') a = vs0 a
        exact (arrVals_get_set_ne_of_not_mem (b := .wsort) ha (by decide) wsort').trans
          ((arrVals_get_set_ne_of_not_mem (b := .watch_stk) ha (by decide) wstk').trans
            ((arrVals_get_set_ne_of_not_mem (b := .watch_vec) ha (by decide) wvec').trans
              (st.unowned a ha)))
      repr_eq := st.repr_eq, lm_eq := st.lm_eq, gu_other := st.gu_other, refs := st.refs }
  have hcarve' := ArrSet.carve (h := h') (as := sweepElsArArrs) (vs := vs')
    [.watch_vec, .watch_stk, .wsort] hsub sweepElsArArrs_nodup (by decide)
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hcarve'
  have hrest_eq : ArrSet h' (sweepElsArArrs.filter (· ∉ [.watch_vec, .watch_stk, .wsort])) vs' =
      ArrSet h (sweepElsArArrs.filter (· ∉ [.watch_vec, .watch_stk, .wsort])) vs := by
    rw [ArrSet.congr_hdr (h' := h) rfl]; arr_congr
  refine hk ok h' vs' m' st' rfl rfl ?_
  rw [hcarve', hrest_eq]; fperm hm'
private c0_subexpr_slice! elsLitTopSub from kissat_sweep_substitute_literal_body at []
  cut [cont at [to_group, entry, to_jnz 5, jnzF, to_group, body 0, to_group]]
private c0_subexpr! elsLitRoot from kissat_sweep_substitute_literal_body at
  [to_group, entry, to_jnz 5, jnzF, to_group, body 0, to_group]
private c0_subexpr! elsLitTailFlushSub from elsLitRoot at [body 0]
private c0_subexpr_slice! elsLitTailFlushPreSlice from elsLitTailFlushSub at []
  cut [k_core at [to_group]]
private c0_subexpr! elsLitTailFlushCoreSub from elsLitTailFlushSub at [to_group]
private c0_subexpr_slice! elsLitTailCopySlice from elsLitTailFlushCoreSub at []
  cut [k_fill at [body 0, to_jnz, jnzF]]
private c0_subexpr! elsLitTailFillFlushSub from elsLitTailFlushCoreSub at [body 0, to_jnz, jnzF]
private c0_subexpr_slice! elsLitTailFillSlice from elsLitTailFillFlushSub at []
  cut [k_flush at [body 0, to_jnz, jnzF]]
private c0_subexpr! elsLitTailFlushLoopSub from elsLitTailFillFlushSub at [body 0, to_jnz, jnzF]
private c0_subexpr! elsLitLoopRoot from elsLitRoot at
  [entry, body 0, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_group, entry]
private c0_subexpr_slice! elsLitRootSlice from elsLitRoot at []
  cut [kTail at [body 0],
       kStep at [entry, body 0, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_group]]
private c0_subexpr! elsLitStepJoinSub from elsLitRoot at
  [entry, body 0, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_group]
private c0_subexpr_slice! elsLitStepJoinSlice from elsLitStepJoinSub at []
  cut [kBin at [entry, to_jnz, jnzT, to_group],
       kOcc at [entry, to_jnz 2, jnzF, to_call "kissat_sweep_substitute_arena"]]
private c0_subexpr! elsLitBinBranchSub from elsLitLoopRoot at [to_jnz, jnzT, to_group]
private c0_subexpr_slice! elsLitBinBranchSlice from elsLitBinBranchSub at []
  cut [kOpScan at [entry, to_jnz 5, jnzF, to_group]]
private c0_subexpr! elsLitOpScanPushSub from elsLitBinBranchSub at [entry, to_jnz 5, jnzF, to_group]
private c0_subexpr_slice! elsLitOpScanSlice from elsLitOpScanPushSub at []
  cut [kDeferBin at [body 0, entry]]
private c0_subexpr! elsLitDeferPushBinSub from elsLitOpScanPushSub at [body 0, entry]
private c0_subexpr! elsLitOccBranchSub from elsLitLoopRoot at
  [to_jnz 2, jnzF, to_call "kissat_sweep_substitute_arena"]
private c0_subexpr_slice! elsLitOccBranchSlice from elsLitOccBranchSub at []
  cut [kDefBin at [to_jnz 2, jnzF, entry, to_jnz, jnzT, entry],
       kDefOcc at [to_jnz 2, jnzF, entry, to_jnz, jnzF, entry, to_jnz, jnzT, entry]]
private c0_subexpr! elsLitDeferPushOccSub from elsLitOccBranchSub at
  [to_jnz 2, jnzF, entry, to_jnz, jnzF, entry, to_jnz, jnzT, entry]
private theorem elsLitTailFillFlushSub_decomp (hp : Val i64) (l rl : Val i32)
    (pWvec pScr sz wstkP dn off qiC : Val i64) :
    elsLitTailFillFlushSub hp l rl pWvec pScr sz wstkP dn off qiC =
      elsLitTailFillSlice sz wstkP off qiC
        (elsLitTailFlushLoopSub hp l rl pWvec pScr sz dn qiC) := rfl
private theorem elsLitTailFlushCoreSub_decomp (hp : Val i64) (l rl : Val i32)
    (pWvec pScr sz wstkP dn pi qi off : Val i64) :
    elsLitTailFlushCoreSub hp l rl pWvec pScr sz wstkP dn pi qi off =
      elsLitTailCopySlice sz wstkP pi qi off
        (fun qiC => elsLitTailFillFlushSub hp l rl pWvec pScr sz wstkP dn off qiC) := rfl
private theorem elsLitTailFlushSub_decomp (hp : Val i64) (l rl : Val i32)
    (pWvec pScr sz wstkP dn pi qi : Val i64) :
    elsLitTailFlushSub hp l rl pWvec pScr sz wstkP dn pi qi = elsLitTailFlushPreSlice l pWvec
        (fun off => elsLitTailFlushCoreSub hp l rl pWvec pScr sz wstkP dn pi qi off) := rfl
private theorem elsLitOpScanPushSub_decomp (hp : Val i64) (l rl : Val i32)
    (pWvec pScr dcap : Val i64) (Jout : Tup Cont [[i64, i64, i64, i64, i64]])
    (wstkP dn off qi pi1 : Val i64) (Jstep : Tup Cont [[i64, i64, i64, i64, i64]])
    (ot : Val i32) (ooff osz : Val i64) :
    elsLitOpScanPushSub hp l rl pWvec pScr dcap Jout wstkP dn off qi pi1 Jstep ot ooff osz =
      elsLitOpScanSlice l rl wstkP qi pi1 Jstep ooff osz (fun Jcont =>
          elsLitDeferPushBinSub hp l rl pWvec pScr dcap Jout wstkP dn off qi pi1 ot Jcont) := rfl
private theorem elsLitBinBranchSub_decomp (hp : Val i64) (l rl : Val i32)
    (nlits pVals pWvec pScr dcap : Val i64) (Jout Jloop : Tup Cont [[i64, i64, i64, i64, i64]])
    (wstkP dn off qi : Val i64) (w0 : Val i32) (pi1 : Val i64)
    (Jstep : Tup Cont [[i64, i64, i64, i64, i64]]) (ot : Val i32) :
    elsLitBinBranchSub hp l rl nlits pVals pWvec pScr dcap Jout Jloop wstkP dn off qi w0 pi1
        Jstep ot =
      elsLitBinBranchSlice hp l rl nlits pVals pWvec Jout Jloop wstkP dn off qi w0 pi1 ot
        (fun ooff osz =>
          elsLitOpScanPushSub hp l rl pWvec pScr dcap Jout wstkP dn off qi pi1 Jstep ot ooff osz) :=
  rfl
private theorem elsLitOccBranchSub_decomp (hp : Val i64) (l rl : Val i32)
    (pWvec pScr dcap : Val i64) (Jout Jloop : Tup Cont [[i64, i64, i64, i64, i64]])
    (dn qi : Val i64) (w0 : Val i32) (Jstep : Tup Cont [[i64, i64, i64, i64, i64]])
    (cr : Val i32) (pi2 : Val i64) :
    elsLitOccBranchSub hp l rl pWvec pScr dcap Jout Jloop dn qi w0 Jstep cr pi2 =
      elsLitOccBranchSlice hp l rl pWvec Jout Jloop dn qi w0 Jstep cr pi2
        (fun pay wstkCur offA Jc2 =>
          elsLitDeferPushBinSub hp l rl pWvec pScr dcap Jout wstkCur dn offA qi pi2 pay Jc2)
        (fun pay wstkCur offA Jc3 =>
          elsLitDeferPushOccSub hp l rl pWvec pScr dcap Jout dn qi cr pi2 pay wstkCur offA Jc3) :=
  rfl
private theorem elsLitStepJoinSub_decomp (hp : Val i64) (l rl : Val i32)
    (nlits pVals pWvec pScr dcap sz : Val i64) (Jout Jloop : Tup Cont [[i64, i64, i64, i64, i64]])
    (wstkP dn off qi : Val i64) (w0 : Val i32) (pi1 : Val i64) :
    elsLitStepJoinSub hp l rl nlits pVals pWvec pScr dcap sz Jout Jloop wstkP dn off qi w0 pi1 =
      elsLitStepJoinSlice sz Jout Jloop wstkP dn off qi w0 pi1 (fun Jstep ot =>
          elsLitBinBranchSub hp l rl nlits pVals pWvec pScr dcap Jout Jloop wstkP dn off qi w0
            pi1 Jstep ot) (fun Jstep cr pi2 =>
          elsLitOccBranchSub hp l rl pWvec pScr dcap Jout Jloop dn qi w0 Jstep cr pi2) := rfl
private theorem elsLit_root_eq (hp : Val i64) (l rl : Val i32) (a1 a2 a3 a4 a5 a6 a7 a8 : Val i64) :
    elsLitRoot hp l rl a1 a2 a3 a4 a5 a6 a7 a8 = elsLitRootSlice hp a4 a7 a8
        (fun t1 t2 t3 t4 => elsLitTailFlushSub hp l rl a3 a5 a8 t1 t2 t3 t4)
        (fun Jout Jloop wstkP dn off qi w0 pi1 =>
          elsLitStepJoinSub hp l rl a1 a2 a3 a5 a6 a8 Jout Jloop wstkP dn off qi w0 pi1) := rfl
private theorem elsLit_body_eq (hp : Val i64) (l rl : Val i32) :
    kissat_sweep_substitute_literal_body Val Cont (hp, l, rl, ()) =
      elsLitTopSub hp l rl (fun a1 a2 a3 a4 a5 a6 a7 a8 =>
        elsLitRoot hp l rl a1 a2 a3 a4 a5 a6 a7 a8) := rfl
set_option allowUnsafeReducibility true in
attribute [irreducible] elsLitTailFillFlushSub elsLitTailFlushCoreSub elsLitTailFlushSub
  elsLitOpScanPushSub elsLitBinBranchSub elsLitOccBranchSub elsLitStepJoinSub elsLitRoot
private theorem elsLit_tail_copy_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {h0 hL : FullHdr} {vsL : ArrVals} {sz off pi qi : BitVec 64}
    {R : Mem 64 → Prop} {mE : Mem 64} {k_fill : Val i64 → Expr Val Cont [.bool]}
    (hptr_ws : h0.watch_stk = hL.watch_stk)
    (hwcap : hL.wcap.toNat < 2 * 2 ^ 28) (hwl_le : hL.wlen.toNat ≤ hL.wcap.toNat)
    (hws_len : vsL.watch_stk.length = hL.wcap.toNat) (hbd_l : off.toNat + sz.toNat ≤ hL.wlen.toNat)
    (hqi_pi : qi.toNat ≤ pi.toNat) (hpi_sz : pi.toNat ≤ sz.toNat)
    (hmE : (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs vsL ⋆ R) mE)
    (hFill : ∀ (qiC : BitVec 64) (wstkC : List (BitVec 32)) (mC : Mem 64),
      qiC.toNat = qi.toNat + (sz.toNat - pi.toNat) → wstkC.length = hL.wcap.toNat →
      (∀ idx, idx < off.toNat + qi.toNat ∨ off.toNat + qiC.toNat ≤ idx →
        wstkC[idx]? = vsL.watch_stk[idx]?) → (∀ j < sz.toNat - pi.toNat,
        wstkC[off.toNat + qi.toNat + j]? = vsL.watch_stk[off.toNat + pi.toNat + j]?) →
      (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs { vsL with watch_stk := wstkC } ⋆ R) mC →
      wp Γ Q X (k_fill qiC) mC) :
    wp Γ Q X (elsLitTailCopySlice sz h0.watch_stk pi qi off k_fill) mE := by
  have hFB : True ∧ _ := ⟨trivial, hFill⟩; clear hFill; unfold elsLitTailCopySlice
  refine wp_while_state (ts := [i64, i64])
    (proj := fun s : BitVec 64 × BitVec 64 × List (BitVec 32) => (s.1, s.2.1, ()))
    (fun s => sz.toNat - s.1.toNat)
    (fun (piC, qiC, wstkC) mC =>
      pi.toNat ≤ piC.toNat ∧ piC.toNat ≤ sz.toNat ∧
      qiC.toNat = qi.toNat + (piC.toNat - pi.toNat) ∧ wstkC.length = hL.wcap.toNat ∧
      (∀ idx, idx < off.toNat + qi.toNat ∨ off.toNat + qiC.toNat ≤ idx →
        wstkC[idx]? = vsL.watch_stk[idx]?) ∧ (∀ j < piC.toNat - pi.toNat,
        wstkC[off.toNat + qi.toNat + j]? = vsL.watch_stk[off.toNat + pi.toNat + j]?) ∧
      (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs { vsL with watch_stk := wstkC } ⋆ R) mC) ?_ ?_
  · intro _ hJcp; c0_hfast_nogrp_nobound
    exact hJcp (pi, qi, vsL.watch_stk) mE
      ⟨Nat.le_refl _, hpi_sz, by rw [Nat.sub_self, Nat.add_zero], hws_len,
       (fun _ _ => rfl), (fun _ h => by rw [Nat.sub_self] at h; cases h), hmE⟩
  · rintro _ ⟨piC, qiC, wstkC⟩ mC ⟨hpi_lo, hpi_hi, hqi_eq, hwsC_len, houtC, hcpC, hmC⟩ hJcp
    rw [Blocks.get_here]; dsimp only; c0_hfast_nogrp_nobound
    · have hpi_lt : piC.toNat < sz.toNat := by assumption
      have hqi_le_pi : qiC.toNat ≤ piC.toNat := by
        rw [hqi_eq]
        exact Nat.le_trans (Nat.add_le_add_right hqi_pi _) (Nat.le_of_eq (Nat.add_sub_of_le hpi_lo))
      have hqi_lt : qiC.toNat < sz.toNat := Nat.lt_of_le_of_lt hqi_le_pi hpi_lt
      have hsz_cap : sz.toNat ≤ hL.wcap.toNat :=
        Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans hbd_l hwl_le)
      have hbd_cap : off.toNat + sz.toNat ≤ hL.wcap.toNat := Nat.le_trans hbd_l hwl_le
      have hpi1 : (piC + 1).toNat = piC.toNat + 1 := lit_bv64_add hpi_lt hsz_cap hwcap
      have hqi1 : (qiC + 1).toNat = qiC.toNat + 1 := lit_bv64_add hqi_lt hsz_cap hwcap
      have hopi : (off + piC).toNat = off.toNat + piC.toNat :=
        lit_bv64_add2 (Nat.add_le_add_left (Nat.le_of_lt hpi_lt) _) hbd_cap hwcap
      have hoqi : (off + qiC).toNat = off.toNat + qiC.toNat :=
        lit_bv64_add2 (Nat.add_le_add_left (Nat.le_of_lt hqi_lt) _) hbd_cap hwcap
      have hpi_bd : off.toNat + piC.toNat < wstkC.length :=
        hwsC_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpi_lt _) hbd_cap
      have hqi_bd : off.toNat + qiC.toNat < wstkC.length :=
        hwsC_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hqi_lt _) hbd_cap
      have hpi_bd0 : off.toNat + piC.toNat < vsL.watch_stk.length :=
        hws_len.symm ▸ hwsC_len ▸ hpi_bd
      refine wp_ld32_e .watch_stk (by decide) rfl (els_addr_u64_eq hptr_ws hopi) hmC
        hpi_bd (lit_lt61_cap (hwsC_len ▸ hpi_bd) hwcap) ?_; fsteps_straight
      refine wp_st_ws_e (els_addr_u64_eq hptr_ws hoqi) hmC
        hqi_bd (lit_lt61_cap (hwsC_len ▸ hqi_bd) hwcap) fun mS hmS => ?_; c0_hfast_nogrp_nobound
      let wstkS := wstkC.set (off.toNat + qiC.toNat) (wstkC[off.toNat + piC.toNat]'hpi_bd)
      have hv_eq : wstkC[off.toNat + piC.toNat]'hpi_bd =
          vsL.watch_stk[off.toNat + piC.toNat]'hpi_bd0 := by
        have hq := houtC (off.toNat + piC.toNat) (Or.inr (Nat.add_le_add_left hqi_le_pi _))
        rw [List.getElem?_eq_getElem hpi_bd, List.getElem?_eq_getElem hpi_bd0] at hq
        exact Option.some.inj hq
      have hqi_eq' : (qiC + 1).toNat = qi.toNat + ((piC + 1).toNat - pi.toNat) := by
        rw [hqi1, hpi1, hqi_eq, Nat.sub_add_comm hpi_lo, Nat.add_assoc]
      refine hJcp (piC + 1, qiC + 1, wstkS) mS
        (by dsimp only; rw [hpi1]; exact lit_sub_lt_sub (Nat.lt_succ_self _) hpi_lt)
        ⟨hpi1 ▸ Nat.le_succ_of_le hpi_lo, hpi1 ▸ hpi_lt, hqi_eq',
         by simp [wstkS, hwsC_len], ?_, ?_, hmS⟩
      · intro idx hidx; rw [hqi1] at hidx; dsimp only [wstkS]
        have hne : off.toNat + qiC.toNat ≠ idx :=
          hidx.elim (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h
            (Nat.add_le_add_left (hqi_eq ▸ Nat.le_add_right _ _) _))) (fun h => Nat.ne_of_lt
              (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_self _) _) h))
        rw [List.getElem?_set_ne hne]
        exact houtC idx
          (hidx.imp_right fun h => Nat.le_trans (Nat.add_le_add_left (Nat.le_succ _) _) h)
      · intro j hj; rw [hpi1, Nat.sub_add_comm hpi_lo] at hj
        by_cases hje : j = piC.toNat - pi.toNat
        · subst hje; dsimp only [wstkS]
          rw [Nat.add_assoc off.toNat qi.toNat, ← hqi_eq, List.getElem?_set_self hqi_bd,
            Nat.add_assoc off.toNat pi.toNat, Nat.add_sub_of_le hpi_lo,
            List.getElem?_eq_getElem hpi_bd0, hv_eq]
        · have hj' : j < piC.toNat - pi.toNat := lit_lt_of_lt_succ_ne hj hje
          have hne : off.toNat + qiC.toNat ≠ off.toNat + qi.toNat + j := by
            rw [Nat.add_assoc off.toNat qi.toNat, hqi_eq]
            exact Nat.ne_of_gt (Nat.add_lt_add_left (Nat.add_lt_add_left hj' qi.toNat) off.toNat)
          dsimp only [wstkS]; rw [List.getElem?_set_ne hne]; exact hcpC j hj'
    · have hpi_eq : piC.toNat = sz.toNat :=
        Nat.le_antisymm hpi_hi (Nat.not_lt.mp ‹¬ piC.toNat < sz.toNat›)
      rw [hpi_eq] at hqi_eq hcpC; exact hFB.2 qiC wstkC mC hqi_eq hwsC_len houtC hcpC hmC
private theorem elsLit_tail_fill_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {hp : BitVec 64} {h0 hL : FullHdr} {vsL : ArrVals} {sz off qiC : BitVec 64}
    {wstkC : List (BitVec 32)} {R : Mem 64 → Prop} {mC : Mem 64} {k_flush : Expr Val Cont [.bool]}
    (hptr_ws : h0.watch_stk = hL.watch_stk)
    (hwcap : hL.wcap.toNat < 2 * 2 ^ 28) (hwl_le : hL.wlen.toNat ≤ hL.wcap.toNat)
    (hwsC_len : wstkC.length = hL.wcap.toNat) (hbd_l : off.toNat + sz.toNat ≤ hL.wlen.toNat)
    (hqiC_le : qiC.toNat ≤ sz.toNat)
    (hmC : (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs { vsL with watch_stk := wstkC } ⋆ R) mC)
    (hFlush : ∀ (wstkF : List (BitVec 32)) (mF : Mem 64),
      wstkF.length = hL.wcap.toNat →
      (∀ idx, idx < off.toNat + qiC.toNat ∨ off.toNat + sz.toNat ≤ idx →
        wstkF[idx]? = wstkC[idx]?) →
      (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs { vsL with watch_stk := wstkF } ⋆ R) mF →
      wp Γ Q X k_flush mF) :
    wp Γ Q X (elsLitTailFillSlice sz h0.watch_stk off qiC k_flush) mC := by
  have hFB : True ∧ _ := ⟨trivial, hFlush⟩; clear hFlush; unfold elsLitTailFillSlice
  refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
    (fun s => s.1) (fun s => sz.toNat - s.1.toNat)
    (fun (kF, wstkF) mF => qiC.toNat ≤ kF.toNat ∧ kF.toNat ≤ sz.toNat ∧
      wstkF.length = hL.wcap.toNat ∧
      (∀ idx, idx < off.toNat + qiC.toNat ∨ off.toNat + kF.toNat ≤ idx →
        wstkF[idx]? = wstkC[idx]?) ∧
      (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs { vsL with watch_stk := wstkF } ⋆ R) mF) ?_ ?_
  · intro _ hJf; c0_hfast_nogrp_nobound
    exact hJf (qiC, wstkC) mC ⟨Nat.le_refl _, hqiC_le, hwsC_len, (fun _ _ => rfl), hmC⟩
  · rintro _ ⟨kF, wstkF⟩ mF ⟨hk_lo, hk_hi, hwsF_len, houtF, hmF⟩ hJf
    rw [Blocks.get_here]; dsimp only; c0_hfast_nogrp_nobound
    · have hk_lt : kF.toNat < sz.toNat := by assumption
      have hbd_cap : off.toNat + sz.toNat ≤ hL.wcap.toNat := Nat.le_trans hbd_l hwl_le
      have hsz_cap : sz.toNat ≤ hL.wcap.toNat := Nat.le_trans (Nat.le_add_left _ _) hbd_cap
      have hk1 : (kF + 1).toNat = kF.toNat + 1 := lit_bv64_add hk_lt hsz_cap hwcap
      have hokf : (off + kF).toNat = off.toNat + kF.toNat :=
        lit_bv64_add2 (Nat.add_le_add_left (Nat.le_of_lt hk_lt) _) hbd_cap hwcap
      have hkf_bd : off.toNat + kF.toNat < wstkF.length :=
        hwsF_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt _) hbd_cap
      refine wp_st_ws_e (els_addr_u64_eq hptr_ws hokf) hmF hkf_bd
        (lit_lt61_cap (hwsF_len ▸ hkf_bd) hwcap) fun mS hmS => ?_; c0_hfast_nogrp_nobound
      refine hJf (kF + 1, wstkF.set (off.toNat + kF.toNat) 0xFFFFFFFF#32) mS
        (by dsimp only; rw [hk1]; exact lit_sub_lt_sub (Nat.lt_succ_self _) hk_lt)
        ⟨hk1 ▸ Nat.le_succ_of_le hk_lo, hk1 ▸ hk_lt, by rw [List.length_set, hwsF_len], ?_, hmS⟩
      intro idx hidx; rw [hk1] at hidx
      have hne : off.toNat + kF.toNat ≠ idx :=
        hidx.elim (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h (Nat.add_le_add_left hk_lo _)))
          (fun h => Nat.ne_of_lt
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_self _) _) h))
      rw [List.getElem?_set_ne hne]
      exact houtF idx
        (hidx.imp_right fun h => Nat.le_trans (Nat.add_le_add_left (Nat.le_succ _) _) h)
    · have hk_eq : kF.toNat = sz.toNat :=
        Nat.le_antisymm hk_hi (Nat.not_lt.mp ‹¬ kF.toNat < sz.toNat›)
      rw [hk_eq] at houtF; exact hFB.2 wstkF mF hwsF_len houtF hmF
private theorem elsLit_tail_flush_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hL : FullHdr}
    {vs0 vsL : ArrVals} {l rl : BitVec 32} {dcap sz dn qiC : BitVec 64}
    {wstkF : List (BitVec 32)} {R : Mem 64 → Prop} {mF : Mem 64}
    (st : ElsState F0 F_cur l.toNat h0 vs0 hL vsL)
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat) (hrl_lt : rl.toNat < 2 * h0.cur_vars.toNat)
    (hqiC_sz : qiC.toNat ≤ watchSize vsL.watch_vec l.toNat)
    (hwsF_len : wstkF.length = hL.wcap.toNat)
    (hout_all : ∀ idx, idx < watchOff vsL.watch_vec l.toNat ∨
      watchOff vsL.watch_vec l.toNat + watchSize vsL.watch_vec l.toNat ≤ idx →
      wstkF[idx]? = vsL.watch_stk[idx]?)
    (hsl_all : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat
      vsL.arena wstkF l.toNat (watchOff vsL.watch_vec l.toNat) qiC.toNat)
    (hdef : ElsDefBufOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.scratch_buf rl
      dcap.toNat dn.toNat)
    (hscr_tail : ∀ idx, 1280 ≤ idx → vsL.scratch_buf[idx]? = vs0.scratch_buf[idx]?)
    (hmF : (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs { vsL with watch_stk := wstkF } ⋆ R) mF)
    (hQ : ElsLitPostQ F0 F_cur hp h0 vs0 R Q) :
    wp Γ Q X (elsLitTailFlushLoopSub hp l rl h0.watch_vec h0.scratch_buf sz dn qiC) mF := by
  have hcv_le := st.bounds.dense.cur_vars_le
  have hwcap := st.bounds.dense.wcap_lt; unfold dimacsBound at hwcap
  have hwl_le := st.bounds.dense.wlen_le
  have hwv_len : vsL.watch_vec.length = 4 * hL.max_vars.toNat := st.lens .watch_vec (by decide)
  have hscr_len : vsL.scratch_buf.length = hL.scratch_cap.toNat := st.lens .scratch_buf (by decide)
  have hl_ltL : l.toNat < 2 * hL.cur_vars.toNat := by rw [st.cur_vars]; exact hl_lt
  have hbd_l := st.inv.watches.layout.bounds l.toNat hl_ltL
  have hcfg0 : h0.CfgEq hL := st.frame.hdr.cfg
  have hptr_wv : h0.watch_vec = hL.watch_vec := (congrArg FullHdrCfg.watch_vec hcfg0).symm
  have hl21_nat := els_bv64_shl1_add1_toNat l
  have hl21_bd : 2 * l.toNat + 1 < vsL.watch_vec.length := hwv_len.symm ▸ lit_2l1_lt hl_ltL hcv_le
  unfold elsLitTailFlushLoopSub; c0_hfast_nogrp_nobound
  let wvecF := vsL.watch_vec.set (2 * l.toNat + 1) (BitVec.setWidth 32 qiC)
  let vsU := { vsL with watch_vec := wvecF, watch_stk := wstkF }
  refine wp_st32_e (vs := { vsL with watch_stk := wstkF }) (vs' := vsU) .watch_vec (by decide)
    rfl rfl (fun _ hne => ArrVals.get_set_ne { vsL with watch_stk := wstkF } hne _)
    (els_addr_u64_eq hptr_wv hl21_nat) hmF
    hl21_bd (lit_lt61_mv (hwv_len ▸ hl21_bd) st.bounds.dense.max_vars_lt) fun m1 hm1 => ?_
  c0_hfast_nogrp_nobound
  refine wp_ld_hdr64_e (off := 464) (by decide) (FullHdr.slice_wusable hL) hm1 ?_
  c0_hfast_nogrp_nobound
  let hU := hL.set_wusable (hL.wusable + (sz - qiC))
  refine wp_st_hdr64_e (off := 464) (h' := hL.set_wusable _) (by decide) (by cases hL; rfl)
    (FullHdr.set_wusable_toBytes hL _) hm1 fun mU hmU => ?_
  have hwvecF_eq' : wvecF = vsL.watch_vec.set (2 * l.toNat + 1) (BitVec.ofNat 32 qiC.toNat) := rfl
  have stU : ElsState F0 F_cur (2 * h0.cur_vars.toNat) h0 vs0 hU vsU := by
    dsimp only [vsU]; rw [hwvecF_eq']
    exact elsLit_finish_compact st hl_ltL hqiC_sz hwsF_len hout_all hsl_all
      (hL.wusable + (sz - qiC))
  refine wp_join_state1 (t := i64) (fun s : BitVec 64 × FullHdr × ArrVals => s.1)
    (fun (_, hD, vsD) mD =>
      ElsState F0 F_cur (2 * h0.cur_vars.toNat) h0 vs0 hD vsD ∧
      (∀ idx, 1280 ≤ idx → vsD.scratch_buf[idx]? = vs0.scratch_buf[idx]?) ∧
      (Eq (hD.At hp) ⋆ ArrSet hD sweepElsArArrs vsD ⋆ R) mD) ?_ ?_
  · rintro _ ⟨_, hD, vsD⟩ mD ⟨stD, hscrD, hmD⟩
    rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    refine wp_ld_hdr64_e (off := 1024) (by decide) (FullHdr.slice_inconsistent hD) hmD ?_
    c0_hfast_nogrp_nobound
    refine elsLit_ret stD hscrD (fun hf => ?_) hmD hQ
    have hne : hD.inconsistent ≠ 0#64 := fun h0i => by rw [h0i] at hf; simp at hf
    exact ⟨sweepDenseInvExceptL_unsat_of_inconsistent stD.inv hne, hne⟩
  · intro _ hJdone
    refine wp_while_state1 (t := i64) (α := BitVec 64 × FullHdr × ArrVals)
      (fun s => s.1) (fun s => dn.toNat - s.1.toNat)
      (fun (di, hD, vsD) mD => di.toNat % 2 = 0 ∧ di.toNat ≤ dn.toNat ∧
        ElsState F0 F_cur (2 * h0.cur_vars.toNat) h0 vs0 hD vsD ∧
        vsD.arena = vsL.arena ∧ vsD.scratch_buf = vsL.scratch_buf ∧
        (Eq (hD.At hp) ⋆ ArrSet hD sweepElsArArrs vsD ⋆ R) mD) ?_ ?_
    · intro _ hJdi; c0_hfast_nogrp_nobound
      exact hJdi (0#64, hU, vsU) mU ⟨by decide, Nat.zero_le _, stU, rfl, rfl, hmU⟩
    · rintro _ ⟨di, hD, vsD⟩ mD ⟨hdi_ev, hdi_le, stD, harD, hscrD, hmD⟩ hJdi
      rw [Blocks.get_here]; dsimp only
      have hscrD_len : vsD.scratch_buf.length = hL.scratch_cap.toNat := by rw [hscrD, hscr_len]
      have hptrD_sc : h0.scratch_buf = hD.scratch_buf :=
        (congrArg FullHdrCfg.scratch_buf stD.frame.hdr.cfg).symm
      have hdn_le := hdef.dn_le; have hdcap_scr := hdef.dcap_scr
      have hdn_ev := hdef.even; have hdcap_le := hdef.dcap_le; c0_hfast_nogrp_nobound
      · have hdi_lt : di.toNat < dn.toNat := by assumption
        have hdi2_le : di.toNat + 2 ≤ dn.toNat := lit_even_lt_even hdi_ev hdn_ev hdi_lt
        have hdi_1280 : di.toNat ≤ 1280 := Nat.le_trans hdi_le (Nat.le_trans hdn_le hdcap_le)
        have hdi1_1280 : di.toNat + 1 < 1280 :=
          Nat.lt_of_succ_le (Nat.le_trans hdi2_le (Nat.le_trans hdn_le hdcap_le))
        refine wp_ld_hdr64_e (off := 760) (by decide) (FullHdr.slice_oom hD) hmD ?_
        c0_hfast_nogrp_nobound
        · have hdi1_lt : di.toNat + 1 < vsD.scratch_buf.length :=
            hscrD.symm ▸ Nat.lt_of_succ_le (Nat.le_trans hdi2_le (Nat.le_trans hdn_le hdcap_scr))
          have hdi0_lt : di.toNat < vsD.scratch_buf.length := Nat.lt_of_succ_lt hdi1_lt
          have hdi1_nat : (di + 1#64).toNat = di.toNat + 1 := lit_bv64_add_1280 hdi_1280 (by decide)
          have hdi2_nat : (di + 2).toNat = di.toNat + 2 := lit_bv64_add_1280 hdi_1280 (by decide)
          refine wp_ld32_e .scratch_buf (by decide) rfl (els_addr_u64_eq hptrD_sc rfl) hmD
            hdi0_lt (Nat.lt_trans (Nat.lt_of_succ_lt hdi1_1280) (by decide)) ?_
          c0_hfast_nogrp_nobound
          refine wp_ld32_e .scratch_buf (by decide) rfl (els_addr_u64_eq hptrD_sc hdi1_nat) hmD
            hdi1_lt (Nat.lt_trans hdi1_1280 (by decide)) ?_; c0_hfast_nogrp_nobound
          let d0 := vsD.scratch_buf[di.toNat]'hdi0_lt
          let d1 := vsD.scratch_buf[di.toNat + 1]'hdi1_lt
          have h2div : 2 * (di.toNat / 2) = di.toNat := by
            have := Nat.div_add_mod di.toNat 2; rwa [hdi_ev, Nat.add_zero] at this
          have hent_d := hdef.entries (di.toNat / 2) (h2div.symm ▸ Nat.lt_of_succ_le hdi2_le)
          have hd0_eq : vsL.scratch_buf[2 * (di.toNat / 2)]?.getD 0#32 = d0 := by
            rw [h2div, ← hscrD, List.getElem?_eq_getElem hdi0_lt, Option.getD_some]
          have hd1_eq : vsL.scratch_buf[2 * (di.toNat / 2) + 1]?.getD 0#32 = d1 := by
            rw [h2div, ← hscrD, List.getElem?_eq_getElem hdi1_lt, Option.getD_some]
          rw [hd0_eq, hd1_eq] at hent_d
          refine wp_join_state1 (t := i32) (fun cnt : BitVec 32 => cnt) (fun cnt mJ => mJ = mD ∧
              ((cnt = 1#32 ∧ (d0 &&& 0x80000000#32) ≠ 0#32 ∧ d0 ≠ 0xFFFFFFFF#32 ∧
                (d0 &&& 0x7FFFFFFF#32).toNat < 2 * hD.cur_vars.toNat ∧
                (cnfOfClauses F_cur).EntailsClause
                  (cnfClause [rl.toNat, (d0 &&& 0x7FFFFFFF#32).toNat])) ∨
               (cnt = 2#32 ∧ (d0 &&& 0x80000000#32) = 0#32 ∧ d0 ≠ 0xFFFFFFFF#32 ∧
                3 ≤ d0.toNat ∧ d1.toNat < 0x80000000 ∧ d1 ≠ 0xFFFFFFFF#32 ∧
                d1.toNat ∈ arenaClauseRefs vsD.arena hD.arena_len.toNat))) ?_ ?_
          · rintro _ cnt mJ ⟨hmJ, hcnt_ok⟩; subst mJ; rw [Blocks.get_here]; dsimp only
            refine elsLit_call_push_watch_def hPush stD hrl_lt hcnt_ok hmD ?_
            intro ok hP vsP mP stP harP hscrP hmP; c0_hfast_nogrp_nobound
            · exact hJdi (di + 2, hP, vsP) mP (by
                  dsimp only; rw [hdi2_nat]
                  exact lit_sub_lt_sub (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) hdi2_le)
                ⟨by rw [hdi2_nat, Nat.add_mod_right]; exact hdi_ev,
                 hdi2_nat ▸ hdi2_le, stP, harP.trans harD, hscrP.trans hscrD, hmP⟩
            · refine wp_st_hdr64_e (off := 760) (h' := hP.set_oom _) (by decide) (by cases hP; rfl)
                (FullHdr.set_oom_toBytes hP _) hmP fun mO hmO => ?_; c0_hfast_nogrp_nobound
              exact hJdone (di + 2, hP.set_oom 1#64, vsP) mO ⟨elsState_set_oom stP 1#64,
                 fun idx hidx => by rw [hscrP, hscrD]; exact hscr_tail idx hidx, hmO⟩
          · intro _ hJcnt; c0_hfast_nogrp_nobound
            · have hbin_d0 : (d0 &&& 0x80000000#32) ≠ 0#32 := by assumption
              refine hJcnt 1#32 mD ⟨rfl, Or.inl ?_⟩
              rcases hent_d with ⟨h1, h2, h3, h4⟩ | ⟨hnb, _⟩
              · exact ⟨rfl, h1, h2, by rw [stD.cur_vars, ← st.cur_vars]; exact h3, h4⟩
              · exact absurd hnb hbin_d0
            · have hnb_d0 : (d0 &&& 0x80000000#32) = 0#32 := by assumption
              refine hJcnt 2#32 mD ⟨rfl, Or.inr ?_⟩
              rcases hent_d with ⟨hb, _⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
              · exact absurd hnb_d0 hb
              · refine ⟨rfl, h1, h2, h3, h4, h5, ?_⟩
                rw [harD, stD.frame.arena_len, ← st.frame.arena_len]; exact h6
        · exact hJdone (di, hD, vsD) mD
            ⟨stD, fun idx hidx => by rw [hscrD]; exact hscr_tail idx hidx, hmD⟩
      · exact hJdone (di, hD, vsD) mD
          ⟨stD, fun idx hidx => by rw [hscrD]; exact hscr_tail idx hidx, hmD⟩
set_option allowUnsafeReducibility true in
attribute [irreducible] elsLitTailFlushLoopSub
private theorem elsLit_tail_flush_core_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hL : FullHdr}
    {vs0 vsL : ArrVals} {l rl : BitVec 32} {dcap sz dn off pi qi : BitVec 64}
    {R : Mem 64 → Prop} {mE : Mem 64} (st : ElsState F0 F_cur l.toNat h0 vs0 hL vsL)
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat) (hrl_lt : rl.toNat < 2 * h0.cur_vars.toNat)
    (hoff_eq : off.toNat = watchOff vsL.watch_vec l.toNat)
    (hsz_eq : sz.toNat = watchSize vsL.watch_vec l.toNat)
    (hqi_pi : qi.toNat ≤ pi.toNat) (hpi_sz : pi.toNat ≤ sz.toNat)
    (hsl_pre : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat off.toNat qi.toNat)
    (hsl_suf : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat (off.toNat + pi.toNat) (sz.toNat - pi.toNat))
    (hdef : ElsDefBufOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.scratch_buf rl
      dcap.toNat dn.toNat)
    (hscr_tail : ∀ idx, 1280 ≤ idx → vsL.scratch_buf[idx]? = vs0.scratch_buf[idx]?)
    (hmE : (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs vsL ⋆ R) mE)
    (hQ : ElsLitPostQ F0 F_cur hp h0 vs0 R Q) :
    wp Γ Q X (elsLitTailFlushCoreSub hp l rl h0.watch_vec h0.scratch_buf sz h0.watch_stk dn pi qi
      off) mE := by
  rw [elsLitTailFlushCoreSub_decomp]
  have hwcap := st.bounds.dense.wcap_lt; unfold dimacsBound at hwcap
  have hwl_le := st.bounds.dense.wlen_le
  have hws_len : vsL.watch_stk.length = hL.wcap.toNat := st.lens .watch_stk (by decide)
  have hl_ltL : l.toNat < 2 * hL.cur_vars.toNat := by rw [st.cur_vars]; exact hl_lt
  have hbd_l : off.toNat + sz.toNat ≤ hL.wlen.toNat := by
    rw [hoff_eq, hsz_eq]; exact st.inv.watches.layout.bounds l.toNat hl_ltL
  have hptr_ws : h0.watch_stk = hL.watch_stk :=
    (congrArg FullHdrCfg.watch_stk st.frame.hdr.cfg).symm
  refine elsLit_tail_copy_wp hptr_ws hwcap hwl_le hws_len hbd_l hqi_pi hpi_sz hmE
    fun qiC wstkC mC hqi_eq hwsC_len houtC hcpC hmC => ?_
  rw [elsLitTailFillFlushSub_decomp]
  have hqiC_le : qiC.toNat ≤ sz.toNat := by
    rw [hqi_eq]
    exact Nat.le_trans (Nat.add_le_add_right hqi_pi _) (Nat.le_of_eq (Nat.add_sub_of_le hpi_sz))
  refine elsLit_tail_fill_wp hptr_ws hwcap hwl_le hwsC_len hbd_l hqiC_le hmC
    fun wstkF mF hwsF_len houtF hmF => ?_
  have hout_all : ∀ idx, idx < watchOff vsL.watch_vec l.toNat ∨
      watchOff vsL.watch_vec l.toNat + watchSize vsL.watch_vec l.toNat ≤ idx →
      wstkF[idx]? = vsL.watch_stk[idx]? := fun idx hidx => by
    rw [← hoff_eq, ← hsz_eq] at hidx
    exact (houtF idx (hidx.imp_left fun h => Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))).trans
      (houtC idx (hidx.imp (fun h => Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
        (fun h => Nat.le_trans (Nat.add_le_add_left hqiC_le _) h)))
  have hsl_preF : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat
      vsL.arena wstkF l.toNat off.toNat qi.toNat :=
    denseWatchSliceOk_relocate (fun j hj =>
      (houtF (off.toNat + j) (Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
        (Nat.add_le_add_left (hqi_eq ▸ Nat.le_add_right _ _) _)))).trans
        (houtC (off.toNat + j) (Or.inl (Nat.add_lt_add_left hj _)))) hsl_pre
  have hsl_sufF : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat
      vsL.arena wstkF l.toNat (off.toNat + qi.toNat) (sz.toNat - pi.toNat) :=
    denseWatchSliceOk_relocate (fun j hj =>
      (houtF (off.toNat + qi.toNat + j) (Or.inl (by
        rw [hqi_eq, Nat.add_assoc]; exact Nat.add_lt_add_left (Nat.add_lt_add_left hj _) _))).trans
        (hcpC j hj)) hsl_suf
  have hsl_all : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat
      vsL.arena wstkF l.toNat (watchOff vsL.watch_vec l.toNat) qiC.toNat := by
    rw [← hoff_eq, hqi_eq]; exact denseWatchSliceOk_append hsl_preF hsl_sufF
  exact elsLit_tail_flush_loop_wp hPush st hl_lt hrl_lt (hsz_eq ▸ hqiC_le) hwsF_len hout_all hsl_all
    hdef hscr_tail hmF hQ
private theorem elsLit_tail_flush_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hL : FullHdr}
    {vs0 vsL : ArrVals} {l rl : BitVec 32} {dcap sz dn pi qi : BitVec 64}
    {R : Mem 64 → Prop} {mE : Mem 64} (st : ElsState F0 F_cur l.toNat h0 vs0 hL vsL)
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat) (hrl_lt : rl.toNat < 2 * h0.cur_vars.toNat)
    (hsz_eq : sz.toNat = watchSize vsL.watch_vec l.toNat)
    (hqi_pi : qi.toNat ≤ pi.toNat) (hpi_sz : pi.toNat ≤ sz.toNat)
    (hsl_pre : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat (watchOff vsL.watch_vec l.toNat) qi.toNat)
    (hsl_suf : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat (watchOff vsL.watch_vec l.toNat + pi.toNat) (sz.toNat - pi.toNat))
    (hdef : ElsDefBufOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.scratch_buf rl
      dcap.toNat dn.toNat)
    (hscr_tail : ∀ idx, 1280 ≤ idx → vsL.scratch_buf[idx]? = vs0.scratch_buf[idx]?)
    (hmE : (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs vsL ⋆ R) mE)
    (hQ : ElsLitPostQ F0 F_cur hp h0 vs0 R Q) :
    wp Γ Q X (elsLitTailFlushSub hp l rl h0.watch_vec h0.scratch_buf sz h0.watch_stk dn pi qi)
      mE := by
  rw [elsLitTailFlushSub_decomp]
  have hptr_wv : h0.watch_vec = hL.watch_vec :=
    (congrArg FullHdrCfg.watch_vec st.frame.hdr.cfg).symm
  have hwv_len : vsL.watch_vec.length = 4 * hL.max_vars.toNat := st.lens .watch_vec (by decide)
  have hcv_le := st.bounds.dense.cur_vars_le
  have hl_ltL : l.toNat < 2 * hL.cur_vars.toNat := by rw [st.cur_vars]; exact hl_lt
  have hl2 : 2 * l.toNat < vsL.watch_vec.length :=
    hwv_len.symm ▸ Nat.lt_of_succ_lt (lit_2l1_lt hl_ltL hcv_le)
  unfold elsLitTailFlushPreSlice; c0_hfast_nogrp_nobound
  refine wp_ld32_e .watch_vec (by decide) rfl (els_addr_u64_eq hptr_wv (els_bv64_shl1_toNat l)) hmE
    hl2 (lit_lt61_mv (hwv_len ▸ hl2) st.bounds.dense.max_vars_lt) ?_; c0_hfast_nogrp_nobound
  let off := BitVec.setWidth 64 (vsL.watch_vec[2 * l.toNat]'hl2)
  have hoff_eq : off.toNat = watchOff vsL.watch_vec l.toNat := by
    simp only [off, watchOff, lit_sw64_toNat, List.getElem?_eq_getElem hl2, Option.getD_some]
  exact elsLit_tail_flush_core_wp hPush st hl_lt hrl_lt hoff_eq hsz_eq hqi_pi hpi_sz
    (hoff_eq.symm ▸ hsl_pre) (hoff_eq.symm ▸ hsl_suf) hdef hscr_tail hmE hQ
private theorem denseWatchSliceOk_refs {F_cur : List (List Nat)} {cv al al' : Nat}
    {ar ar' wstk : List (BitVec 32)} {l off sz : Nat}
    (href : ∀ r, r ∈ arenaClauseRefs ar al → r ∈ arenaClauseRefs ar' al')
    (h : DenseWatchSliceOk F_cur cv al ar wstk l off sz) :
    DenseWatchSliceOk F_cur cv al' ar' wstk l off sz := by
  induction h with
  | empty => exact .empty
  | bin hg hb hn hp he _ ih => exact .bin hg hb hn hp he ih
  | occ hg0 hg1 hnb h3 hlt hr _ ih => exact .occ hg0 hg1 hnb h3 hlt (href _ hr) ih
private structure ElsLitExitInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals) (l rl : BitVec 32)
    (dcap sz : BitVec 64) (R : Mem 64 → Prop)
    (wstkP dn pi qi : BitVec 64) (hL : FullHdr) (vsL : ArrVals) (mE : Mem 64) : Prop where
  wstk_eq : wstkP = h0.watch_stk
  st : ElsState F0 F_cur l.toNat h0 vs0 hL vsL
  sz_eq : sz.toNat = watchSize vsL.watch_vec l.toNat
  qi_le : qi.toNat ≤ pi.toNat
  pi_le : pi.toNat ≤ sz.toNat
  pre : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
    vsL.watch_stk l.toNat (watchOff vsL.watch_vec l.toNat) qi.toNat
  suf : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
    vsL.watch_stk l.toNat (watchOff vsL.watch_vec l.toNat + pi.toNat) (sz.toNat - pi.toNat)
  def_ok : ElsDefBufOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
    vsL.scratch_buf rl dcap.toNat dn.toNat
  scr_tail : ∀ idx, 1280 ≤ idx → vsL.scratch_buf[idx]? = vs0.scratch_buf[idx]?
  mem : (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs vsL ⋆ R) mE

/-! ## 3. Main Loop Pure Helpers -/
private structure ElsLitLoopInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals) (l rl : BitVec 32)
    (dcap sz : BitVec 64) (R : Mem 64 → Prop)
    (wstkP dn off pi qi : BitVec 64) (hL : FullHdr) (vsL : ArrVals) (mE : Mem 64) : Prop where
  wstk_eq : wstkP = h0.watch_stk
  st : ElsState F0 F_cur l.toNat h0 vs0 hL vsL
  off_eq : off.toNat = watchOff vsL.watch_vec l.toNat
  sz_eq : sz.toNat = watchSize vsL.watch_vec l.toNat
  qi_le : qi.toNat ≤ pi.toNat
  pi_le : pi.toNat ≤ sz.toNat
  pre : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
    vsL.watch_stk l.toNat off.toNat qi.toNat
  suf : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
    vsL.watch_stk l.toNat (off.toNat + pi.toNat) (sz.toNat - pi.toNat)
  def_ok : ElsDefBufOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
    vsL.scratch_buf rl dcap.toNat dn.toNat
  scr_tail : ∀ idx, 1280 ≤ idx → vsL.scratch_buf[idx]? = vs0.scratch_buf[idx]?
  mem : (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs vsL ⋆ R) mE
private theorem ElsLitLoopInv.toExit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 hL : FullHdr} {vs0 vsL : ArrVals} {l rl : BitVec 32}
    {dcap sz wstkP dn off pi qi : BitVec 64} {R : Mem 64 → Prop} {mE : Mem 64}
    (h : ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wstkP dn off pi qi hL vsL mE) :
    ElsLitExitInv F0 F_cur hp h0 vs0 l rl dcap sz R wstkP dn pi qi hL vsL mE :=
  ⟨h.wstk_eq, h.st, h.sz_eq, h.qi_le, h.pi_le, h.off_eq ▸ h.pre, h.off_eq ▸ h.suf,
   h.def_ok, h.scr_tail, h.mem⟩
private theorem elsLit_copy1 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 hL : FullHdr} {vs0 vsL : ArrVals} {l rl w0 : BitVec 32}
    {dcap sz dn off pi qi : BitVec 64} {R : Mem 64 → Prop} {mS : Mem 64} {wstkS : List (BitVec 32)}
    (st : ElsState F0 F_cur l.toNat h0 vs0 hL vsL) (hl_lt : l.toNat < 2 * h0.cur_vars.toNat)
    (hoff : off.toNat = watchOff vsL.watch_vec l.toNat)
    (hsz : sz.toNat = watchSize vsL.watch_vec l.toNat)
    (hqi_pi : qi.toNat ≤ pi.toNat) (hpi_lt : pi.toNat < sz.toNat)
    (hpre : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat off.toNat qi.toNat)
    (hrest : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat (off.toNat + pi.toNat + 1) (sz.toNat - pi.toNat - 1))
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) (hne_s : w0 ≠ 0xFFFFFFFF#32)
    (hpay : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * hL.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l.toNat, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hdef : ElsDefBufOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.scratch_buf
      rl dcap.toNat dn.toNat)
    (hscrT : ∀ idx, 1280 ≤ idx → vsL.scratch_buf[idx]? = vs0.scratch_buf[idx]?)
    (hwS_eq : wstkS = vsL.watch_stk.set (off.toNat + qi.toNat) w0)
    (hmS : (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs { vsL with watch_stk := wstkS } ⋆ R) mS) :
    ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R h0.watch_stk dn off (pi + 1) (qi + 1)
      hL { vsL with watch_stk := wstkS } mS := by
  have hws_len : vsL.watch_stk.length = hL.wcap.toNat := st.lens .watch_stk (by decide)
  have hwl_le := st.bounds.dense.wlen_le
  have hwcap := st.bounds.dense.wcap_lt; unfold dimacsBound at hwcap
  have hl_ltL : l.toNat < 2 * hL.cur_vars.toNat := by rw [st.cur_vars]; exact hl_lt
  have hbd := st.inv.watches.layout.bounds l.toNat hl_ltL
  have hbd_cap : off.toNat + sz.toNat ≤ hL.wcap.toNat :=
    Nat.le_trans (hoff.symm ▸ hsz.symm ▸ hbd) hwl_le
  have hsz_cap : sz.toNat ≤ hL.wcap.toNat := Nat.le_trans (Nat.le_add_left _ _) hbd_cap
  have hqi_lt : qi.toNat < sz.toNat := Nat.lt_of_le_of_lt hqi_pi hpi_lt
  have hpi1 : (pi + 1).toNat = pi.toNat + 1 := lit_bv64_add hpi_lt hsz_cap hwcap
  have hqi1 : (qi + 1).toNat = qi.toNat + 1 := lit_bv64_add hqi_lt hsz_cap hwcap
  have hqi_bd : off.toNat + qi.toNat < vsL.watch_stk.length :=
    hws_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hqi_lt _) hbd_cap
  have hwS_len : wstkS.length = hL.wcap.toNat := by rw [hwS_eq, List.length_set, hws_len]
  have st' : ElsState F0 F_cur l.toNat h0 vs0 hL { vsL with watch_stk := wstkS } :=
    elsState_watchMutate_skipL st hl_ltL hwS_len
      (fun idx hidx => by
        rw [← hoff, ← hsz] at hidx
        have hne : off.toNat + qi.toNat ≠ idx :=
          hidx.elim (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)))
            (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hqi_lt _) h))
        rw [hwS_eq, List.getElem?_set_ne hne])
      (fun k hk => by
        by_cases hkq : k = qi.toNat
        · subst hkq; rw [hwS_eq, ← hoff, List.getElem?_set_self hqi_bd]; simp [hne_s]
        · rw [hwS_eq, ← hoff,
            List.getElem?_set_ne (fun h => hkq (Nat.add_left_cancel h).symm), hoff]
          exact st.inv.watches.layout.no_sentinel l.toNat hl_ltL k hk)
  have hpre' : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena wstkS
      l.toNat off.toNat (qi + 1).toNat := by
    rw [hqi1]
    exact denseWatchSliceOk_append_bin
      (fun j hj => by rw [hwS_eq, List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left hj _))])
      hpre (by rw [hwS_eq, List.getElem?_set_self hqi_bd]) hbin hne_s hpay hent
  have hsuf' : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena wstkS
      l.toNat (off.toNat + (pi + 1).toNat) (sz.toNat - (pi + 1).toNat) := by
    have hrel : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena wstkS
        l.toNat (off.toNat + pi.toNat + 1) (sz.toNat - pi.toNat - 1) :=
      denseWatchSliceOk_relocate (fun j hj => by
        have hlt : off.toNat + qi.toNat < off.toNat + pi.toNat + 1 + j :=
          Nat.lt_of_le_of_lt (Nat.add_le_add_left hqi_pi _)
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ j))
        rw [hwS_eq, List.getElem?_set_ne (Nat.ne_of_lt hlt)]) hrest
    exact denseWatchSliceOk_cast (by rw [hpi1, Nat.add_assoc]) (by rw [hpi1, Nat.sub_sub]) hrel
  exact ⟨rfl, st', hoff, hsz, hqi1 ▸ hpi1 ▸ Nat.add_le_add_right hqi_pi 1, hpi1 ▸ hpi_lt,
    hpre', hsuf', hdef, hscrT, hmS⟩
private theorem elsLit_copy2 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 hL : FullHdr} {vs0 vsL : ArrVals} {l rl w0 cr : BitVec 32}
    {dcap sz dn off pi qi : BitVec 64} {R : Mem 64 → Prop} {mS : Mem 64} {wstkS : List (BitVec 32)}
    (st : ElsState F0 F_cur l.toNat h0 vs0 hL vsL) (hl_lt : l.toNat < 2 * h0.cur_vars.toNat)
    (hoff : off.toNat = watchOff vsL.watch_vec l.toNat)
    (hsz : sz.toNat = watchSize vsL.watch_vec l.toNat)
    (hqi_pi : qi.toNat ≤ pi.toNat) (hpi2_le : pi.toNat + 2 ≤ sz.toNat)
    (hpre : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat off.toNat qi.toNat)
    (hrest : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat (off.toNat + pi.toNat + 2) (sz.toNat - pi.toNat - 2))
    (hnb : (w0 &&& 0x80000000#32) = 0#32) (hsz3 : 3 ≤ w0.toNat) (hcr_lt : cr.toNat < 0x80000000)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hdef : ElsDefBufOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.scratch_buf
      rl dcap.toNat dn.toNat)
    (hscrT : ∀ idx, 1280 ≤ idx → vsL.scratch_buf[idx]? = vs0.scratch_buf[idx]?)
    (hwS_eq : wstkS = (vsL.watch_stk.set (off.toNat + qi.toNat) w0).set
      (off.toNat + qi.toNat + 1) cr)
    (hmS : (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs { vsL with watch_stk := wstkS } ⋆ R) mS) :
    ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R h0.watch_stk dn off (pi + 1 + 1) (qi + 2)
      hL { vsL with watch_stk := wstkS } mS := by
  have hws_len : vsL.watch_stk.length = hL.wcap.toNat := st.lens .watch_stk (by decide)
  have hwl_le := st.bounds.dense.wlen_le
  have hwcap := st.bounds.dense.wcap_lt; unfold dimacsBound at hwcap
  have hl_ltL : l.toNat < 2 * hL.cur_vars.toNat := by rw [st.cur_vars]; exact hl_lt
  have hbd := st.inv.watches.layout.bounds l.toNat hl_ltL
  have hbd_cap : off.toNat + sz.toNat ≤ hL.wcap.toNat :=
    Nat.le_trans (hoff.symm ▸ hsz.symm ▸ hbd) hwl_le
  have hsz_cap : sz.toNat ≤ hL.wcap.toNat := Nat.le_trans (Nat.le_add_left _ _) hbd_cap
  have hpi1_lt : pi.toNat + 1 < sz.toNat := Nat.lt_of_succ_le hpi2_le
  have hqi2_le : qi.toNat + 2 ≤ sz.toNat := Nat.le_trans (Nat.add_le_add_right hqi_pi 2) hpi2_le
  have hqi1_lt : qi.toNat + 1 < sz.toNat := Nat.lt_of_succ_le hqi2_le
  have hqi_lt : qi.toNat < sz.toNat := Nat.lt_of_succ_lt hqi1_lt
  have hpi1 : (pi + 1).toNat = pi.toNat + 1 :=
    lit_bv64_add (Nat.lt_of_succ_lt hpi1_lt) hsz_cap hwcap
  have hpi2 : (pi + 1 + 1).toNat = pi.toNat + 2 := by
    have h1 : (pi + 1).toNat + 1 ≤ sz.toNat := hpi1.symm ▸ hpi1_lt
    have h := lit_bv64_add (k := 1) h1 hsz_cap hwcap; rwa [hpi1] at h
  have hqi2 : (qi + 2).toNat = qi.toNat + 2 := lit_bv64_add hqi2_le hsz_cap hwcap
  have hqi1_bd : off.toNat + qi.toNat + 1 < vsL.watch_stk.length := by
    rw [hws_len, Nat.add_assoc]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hqi1_lt _) hbd_cap
  have hqi_bd : off.toNat + qi.toNat < vsL.watch_stk.length := Nat.lt_of_succ_lt hqi1_bd
  have hwS_len : wstkS.length = hL.wcap.toNat := by
    rw [hwS_eq, List.length_set, List.length_set, hws_len]
  have hw0_ne : w0 ≠ 0xFFFFFFFF#32 := bv32_ne_sent_of_and_hi_zero hnb
  have hcr_ne : cr ≠ 0xFFFFFFFF#32 := bv32_ne_sent_of_lt hcr_lt
  have st' : ElsState F0 F_cur l.toNat h0 vs0 hL { vsL with watch_stk := wstkS } :=
    elsState_watchMutate_skipL st hl_ltL hwS_len
      (fun idx hidx => by
        rw [← hoff, ← hsz] at hidx
        have hne1 : off.toNat + qi.toNat + 1 ≠ idx :=
          hidx.elim (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))))
            (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le (by
              rw [Nat.add_assoc]; exact Nat.add_lt_add_left hqi1_lt _) h))
        have hne0 : off.toNat + qi.toNat ≠ idx :=
          hidx.elim (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)))
            (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hqi_lt _) h))
        rw [hwS_eq, List.getElem?_set_ne hne1, List.getElem?_set_ne hne0])
      (fun k hk => by
        rw [← hoff]
        by_cases hk1 : k = qi.toNat + 1
        · subst hk1
          rw [hwS_eq, ← Nat.add_assoc,
            List.getElem?_set_self (by rw [List.length_set]; exact hqi1_bd)]
          simp [hcr_ne]
        · by_cases hk0 : k = qi.toNat
          · subst hk0
            rw [hwS_eq, List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self _)),
              List.getElem?_set_self hqi_bd]
            simp [hw0_ne]
          · have hne1 : off.toNat + qi.toNat + 1 ≠ off.toNat + k := by
              rw [Nat.add_assoc]; exact fun h => hk1 (Nat.add_left_cancel h).symm
            have hne0 : off.toNat + qi.toNat ≠ off.toNat + k :=
              fun h => hk0 (Nat.add_left_cancel h).symm
            rw [hwS_eq, List.getElem?_set_ne hne1, List.getElem?_set_ne hne0, hoff]
            exact st.inv.watches.layout.no_sentinel l.toNat hl_ltL k hk)
  have hpre' : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena wstkS
      l.toNat off.toNat (qi + 2).toNat := by
    rw [hqi2]
    exact denseWatchSliceOk_append_occ
      (fun j hj => by
        have hne1 : off.toNat + qi.toNat + 1 ≠ off.toNat + j :=
          Nat.ne_of_gt (Nat.lt_succ_of_lt (Nat.add_lt_add_left hj _))
        have hne0 : off.toNat + qi.toNat ≠ off.toNat + j := Nat.ne_of_gt (Nat.add_lt_add_left hj _)
        rw [hwS_eq, List.getElem?_set_ne hne1, List.getElem?_set_ne hne0]) hpre
      (by rw [hwS_eq, List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self _)),
        List.getElem?_set_self hqi_bd])
      (by rw [hwS_eq, List.getElem?_set_self (by rw [List.length_set]; exact hqi1_bd)])
      hnb hsz3 hcr_lt hcr_ref
  have hsuf' : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena wstkS
      l.toNat (off.toNat + (pi + 1 + 1).toNat) (sz.toNat - (pi + 1 + 1).toNat) := by
    have hrel : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena wstkS
        l.toNat (off.toNat + pi.toNat + 2) (sz.toNat - pi.toNat - 2) :=
      denseWatchSliceOk_relocate (fun j hj => by
        have hlt1 : off.toNat + qi.toNat + 1 < off.toNat + pi.toNat + 2 + j :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _)
            (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hqi_pi _) 2)
              (Nat.le_add_right _ j))
        rw [hwS_eq, List.getElem?_set_ne (Nat.ne_of_lt hlt1),
          List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_succ_lt hlt1))]) hrest
    exact denseWatchSliceOk_cast (by rw [hpi2, Nat.add_assoc]) (by rw [hpi2, Nat.sub_sub]) hrel
  exact ⟨rfl, st', hoff, hsz, hqi2 ▸ hpi2 ▸ Nat.add_le_add_right hqi_pi 2, hpi2 ▸ hpi2_le,
    hpre', hsuf', hdef, hscrT, hmS⟩
private theorem elsLit_defer_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 hL : FullHdr} {vs0 vsL : ArrVals} {l rl w0 w1 : BitVec 32}
    {dcap sz dn off pi' qi : BitVec 64} {R : Mem 64 → Prop} {mS : Mem 64} {scrS : List (BitVec 32)}
    (st : ElsState F0 F_cur l.toNat h0 vs0 hL vsL)
    (hoff : off.toNat = watchOff vsL.watch_vec l.toNat)
    (hsz : sz.toNat = watchSize vsL.watch_vec l.toNat)
    (hqi_pi : qi.toNat ≤ pi'.toNat) (hpi_sz : pi'.toNat ≤ sz.toNat)
    (hpre : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat off.toNat qi.toNat)
    (hsuf : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat (off.toNat + pi'.toNat) (sz.toNat - pi'.toNat))
    (hdef : ElsDefBufOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.scratch_buf
      rl dcap.toNat dn.toNat)
    (hscrS_eq : scrS = (vsL.scratch_buf.set dn.toNat w0).set (dn.toNat + 1) w1)
    (hpush : ElsDefBufOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena scrS rl
      dcap.toNat (dn.toNat + 2) ∧ (∀ idx, 1280 ≤ idx → scrS[idx]? = vs0.scratch_buf[idx]?))
    (hmS : (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs { vsL with scratch_buf := scrS } ⋆ R) mS) :
    ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R h0.watch_stk (dn + 2) off pi' qi
      hL { vsL with scratch_buf := scrS } mS := by
  have hscr_len : vsL.scratch_buf.length = hL.scratch_cap.toNat := st.lens .scratch_buf (by decide)
  have hdn2_bv : (dn + 2).toNat = dn.toNat + 2 :=
    lit_bv64_add_1280 (Nat.le_trans hdef.dn_le hdef.dcap_le) (by decide)
  exact ⟨rfl, elsState_set_scr st (scr' := scrS)
    (by rw [hscrS_eq, List.length_set, List.length_set, hscr_len]),
    hoff, hsz, hqi_pi, hpi_sz, hpre, hsuf, hdn2_bv.symm ▸ hpush.1, hpush.2, hmS⟩
private theorem elsLit_reloc_slices {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL hP : FullHdr} {vs0 vsL vsP : ArrVals} {l : BitVec 32} {sz off pi' qi : BitVec 64}
    (stL : ElsState F0 F_cur l.toNat h0 vs0 hL vsL) (stP : ElsState F0 F_cur l.toNat h0 vs0 hP vsP)
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat) (hoffL : off.toNat = watchOff vsL.watch_vec l.toNat)
    (hszL : sz.toNat = watchSize vsL.watch_vec l.toNat)
    (hqi_pi : qi.toNat ≤ pi'.toNat) (hpi_sz : pi'.toNat ≤ sz.toNat)
    (hszP : watchSize vsP.watch_vec l.toNat = watchSize vsL.watch_vec l.toNat)
    (hcpy : ∀ j < watchSize vsL.watch_vec l.toNat,
      vsP.watch_stk[watchOff vsP.watch_vec l.toNat + j]? =
        vsL.watch_stk[watchOff vsL.watch_vec l.toNat + j]?)
    (hpre : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat off.toNat qi.toNat)
    (hsuf : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat (off.toNat + pi'.toNat) (sz.toNat - pi'.toNat)) :
    let hwvP_len : 2 * l.toNat < vsP.watch_vec.length := by
      have hwv : vsP.watch_vec.length = 4 * hP.max_vars.toNat := stP.lens .watch_vec (by decide)
      exact hwv.symm ▸ Nat.lt_of_succ_lt
        (lit_2l1_lt (stP.cur_vars.symm ▸ hl_lt) stP.bounds.dense.cur_vars_le)
    let offP := BitVec.setWidth 64 (vsP.watch_vec[2 * l.toNat]'hwvP_len)
    offP.toNat = watchOff vsP.watch_vec l.toNat ∧
    sz.toNat = watchSize vsP.watch_vec l.toNat ∧
    DenseWatchSliceOk F_cur hP.cur_vars.toNat hP.arena_len.toNat vsP.arena vsP.watch_stk
      l.toNat offP.toNat qi.toNat ∧
    DenseWatchSliceOk F_cur hP.cur_vars.toNat hP.arena_len.toNat vsP.arena vsP.watch_stk
      l.toNat (offP.toNat + pi'.toNat) (sz.toNat - pi'.toNat) := by
  intro hwvP_len offP
  have hoffP : offP.toNat = watchOff vsP.watch_vec l.toNat := by
    simp only [offP, watchOff, lit_sw64_toNat, List.getElem?_eq_getElem hwvP_len, Option.getD_some]
  have hcv : hP.cur_vars.toNat = hL.cur_vars.toNat := by rw [stP.cur_vars, stL.cur_vars]
  have hrefs : arenaClauseRefs vsP.arena hP.arena_len.toNat =
      arenaClauseRefs vsL.arena hL.arena_len.toNat := stP.refs.trans stL.refs.symm
  refine ⟨hoffP, hszL.trans hszP.symm, ?_, ?_⟩
  · have h1 := denseWatchSliceOk_refs (fun r hr => hrefs ▸ hr) hpre
    rw [← hcv] at h1
    exact denseWatchSliceOk_relocate (fun j hj => by
      rw [hoffP, hoffL]
      exact hcpy j (hszL ▸ Nat.lt_of_lt_of_le hj (Nat.le_trans hqi_pi hpi_sz))) h1
  · have h2 := denseWatchSliceOk_refs (fun r hr => hrefs ▸ hr) hsuf
    rw [← hcv] at h2
    exact denseWatchSliceOk_relocate (fun j hj => by
      rw [hoffP, hoffL, Nat.add_assoc, Nat.add_assoc]
      exact hcpy (pi'.toNat + j) (hszL ▸ Nat.add_lt_of_lt_sub' hj)) h2
private theorem elsLit_st_eq {r : BitVec 64} {k : Nat}
    (hc : r >>> 32 = 0#64 ∨ r >>> 32 = 1#64 ∨ r >>> 32 = 2#64 ∨ r >>> 32 = 3#64 ∨ r >>> 32 = 4#64)
    (heq : BitVec.setWidth 32 (r >>> 32) = BitVec.ofNat 32 k) (hk : k ≤ 4) :
    r >>> 32 = BitVec.ofNat 64 k := by
  have hk32 : k < 2 ^ 32 := Nat.lt_of_le_of_lt hk (by decide)
  rcases hc with h | h | h | h | h <;> rw [h] at heq ⊢ <;>
    (have hk' := congrArg BitVec.toNat heq; simp at hk'; rw [Nat.mod_eq_of_lt hk32] at hk';
     subst hk'; rfl)
private theorem elsLit_pay_toNat (r : BitVec 64) :
    (BitVec.setWidth 32 (r &&& 0xFFFFFFFF#64)).toNat = (r &&& 0xFFFFFFFF#64).toNat := by
  have hlt : (r &&& 0xFFFFFFFF#64).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]

/-! ## 4. Factored Main-Loop Branch Sub-Proofs -/

private theorem elsLit_post_push_facts {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL hP : FullHdr} {vs0 vsL vsP : ArrVals} {l rl : BitVec 32}
    {dcap sz dn off pi' qi : BitVec 64}
    (stL : ElsState F0 F_cur l.toNat h0 vs0 hL vsL) (stP : ElsState F0 F_cur l.toNat h0 vs0 hP vsP)
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat) (hoffL : off.toNat = watchOff vsL.watch_vec l.toNat)
    (hszL : sz.toNat = watchSize vsL.watch_vec l.toNat)
    (hqp : qi.toNat ≤ pi'.toNat) (hps : pi'.toNat ≤ sz.toNat)
    (hpre : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat off.toNat qi.toNat)
    (hsuf : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat (off.toNat + pi'.toNat) (sz.toNat - pi'.toNat))
    (hdef : ElsDefBufOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.scratch_buf
      rl dcap.toNat dn.toNat)
    (hscrT : ∀ idx, 1280 ≤ idx → vsL.scratch_buf[idx]? = vs0.scratch_buf[idx]?)
    (harP : vsP.arena = vsL.arena) (hscrP : vsP.scratch_buf = vsL.scratch_buf)
    (hpres : l.toNat < 2 * hL.cur_vars.toNat →
      watchSize vsP.watch_vec l.toNat = watchSize vsL.watch_vec l.toNat ∧
      ∀ j < watchSize vsL.watch_vec l.toNat,
        vsP.watch_stk[watchOff vsP.watch_vec l.toNat + j]? =
          vsL.watch_stk[watchOff vsL.watch_vec l.toNat + j]?) :
    ∃ (hl2P : 2 * l.toNat < vsP.watch_vec.length),
      let offP := BitVec.setWidth 64 (vsP.watch_vec[2 * l.toNat]'hl2P)
      hP.watch_stk = h0.watch_stk ∧ h0.watch_vec = hP.watch_vec ∧ 2 * l.toNat < 2 ^ 61 ∧
      offP.toNat = watchOff vsP.watch_vec l.toNat ∧ sz.toNat = watchSize vsP.watch_vec l.toNat ∧
      DenseWatchSliceOk F_cur hP.cur_vars.toNat hP.arena_len.toNat vsP.arena vsP.watch_stk
        l.toNat offP.toNat qi.toNat ∧
      DenseWatchSliceOk F_cur hP.cur_vars.toNat hP.arena_len.toNat vsP.arena vsP.watch_stk
        l.toNat (offP.toNat + pi'.toNat) (sz.toNat - pi'.toNat) ∧
      ElsDefBufOk F_cur hP.cur_vars.toNat hP.arena_len.toNat vsP.arena vsP.scratch_buf
        rl dcap.toNat dn.toNat ∧
      (∀ idx, 1280 ≤ idx → vsP.scratch_buf[idx]? = vs0.scratch_buf[idx]?) := by
  have hcfgP := stP.frame.hdr.cfg
  obtain ⟨hszP, hcpyP⟩ := hpres (stL.cur_vars.symm ▸ hl_lt)
  obtain ⟨hoffP, hszP', hpreP, hsufP⟩ :=
    elsLit_reloc_slices stL stP hl_lt hoffL hszL hqp hps hszP hcpyP hpre hsuf
  have hwv : vsP.watch_vec.length = 4 * hP.max_vars.toNat := stP.lens .watch_vec (by decide)
  have hl2P : 2 * l.toNat < vsP.watch_vec.length := hwv.symm ▸ Nat.lt_of_succ_lt
    (lit_2l1_lt (stP.cur_vars.symm ▸ hl_lt) stP.bounds.dense.cur_vars_le)
  refine ⟨hl2P, congrArg FullHdrCfg.watch_stk hcfgP, (congrArg FullHdrCfg.watch_vec hcfgP).symm,
    lit_lt61_mv (hwv ▸ hl2P) stP.bounds.dense.max_vars_lt, hoffP, hszP', hpreP, hsufP,
    ?_, fun idx hidx => hscrP.symm ▸ hscrT idx hidx⟩
  rw [stP.cur_vars, ← stL.cur_vars, stP.frame.arena_len, ← stL.frame.arena_len, harP, hscrP]
  exact hdef
private noncomputable abbrev elsLitDeferPushBinAst (Jcont : Cont [i64, i64, i64])
    (Jout : Cont [i64, i64, i64, i64, i64])
    (hp wvecPtr wstkCur scrPtr dcap dn off pi' qi : BitVec 64) (l rl pay : BitVec 32) :
    Expr Val Cont [.bool] :=
  elsLitDeferPushBinSub hp l rl wvecPtr scrPtr dcap (Jout, ()) wstkCur dn off qi pi' pay (Jcont, ())
private theorem elsLit_defer_push_bin_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {Jcont : Cont [i64, i64, i64]} {Jout : Cont [i64, i64, i64, i64, i64]}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hL : FullHdr}
    {vs0 vsL : ArrVals} {l rl pay : BitVec 32} {dcap sz dn off pi' qi : BitVec 64}
    {R : Mem 64 → Prop} {mL : Mem 64} (stL : ElsState F0 F_cur l.toNat h0 vs0 hL vsL)
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat) (hrl_ne_l : rl.toNat ≠ l.toNat)
    (hoffL : off.toNat = watchOff vsL.watch_vec l.toNat)
    (hszL : sz.toNat = watchSize vsL.watch_vec l.toNat)
    (hqp : qi.toNat ≤ pi'.toNat) (hps : pi'.toNat ≤ sz.toNat)
    (hpre : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat off.toNat qi.toNat)
    (hsuf : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat (off.toNat + pi'.toNat) (sz.toNat - pi'.toNat))
    (hdef : ElsDefBufOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.scratch_buf
      rl dcap.toNat dn.toNat)
    (hscrT : ∀ idx, 1280 ≤ idx → vsL.scratch_buf[idx]? = vs0.scratch_buf[idx]?)
    (hpay_lt : pay.toNat < 2 * hL.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [rl.toNat, pay.toNat]))
    (hmL : (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs vsL ⋆ R) mL) (hJcont : ∀ wP dn' off' h' vs' m',
      ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' pi' qi h' vs' m' →
      Jcont (wP, dn', off', ()) m') (hJout : ∀ wP dn' off' h' vs' m',
      ElsLitExitInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' pi' qi h' vs' m' →
      Jout (wP, dn', off', pi', qi, ()) m') :
    wp Γ Q X (elsLitDeferPushBinAst Jcont Jout hp h0.watch_vec h0.watch_stk h0.scratch_buf
      dcap dn off pi' qi l rl pay) mL := by
  have hptrL_sc : h0.scratch_buf = hL.scratch_buf :=
    (congrArg FullHdrCfg.scratch_buf stL.frame.hdr.cfg).symm
  have hdn_1280 : dn.toNat ≤ 1280 := Nat.le_trans hdef.dn_le hdef.dcap_le
  have hdn2_nat : (dn + 2).toNat = dn.toNat + 2 := lit_bv64_add_1280 hdn_1280 (by decide)
  obtain ⟨hbw, hne_w, hmk_w⟩ := els_bv32_bin_word_props
    (lit_rl30 hpay_lt stL.bounds.dense.cur_vars_le stL.bounds.dense.max_vars_lt)
  unfold elsLitDeferPushBinAst elsLitDeferPushBinSub; c0_hfast_nogrp_nobound
  · have hdn_ok : dn.toNat + 2 ≤ dcap.toNat := by
      have h : (dn + 2).toNat ≤ dcap.toNat := by rw [BitVec.toNat_add]; assumption
      rwa [hdn2_nat] at h
    have hdn1_nat : (dn + 1#64).toNat = dn.toNat + 1 := lit_bv64_add_1280 hdn_1280 (by decide)
    have hdn1_scr : dn.toNat + 1 < vsL.scratch_buf.length :=
      Nat.lt_of_succ_le (Nat.le_trans hdn_ok hdef.dcap_scr)
    have hdn1_61 : dn.toNat + 1 < 2 ^ 61 :=
      Nat.lt_of_succ_le (Nat.le_trans (Nat.le_trans hdn_ok hdef.dcap_le) (by decide))
    refine wp_st_scr_e (els_addr_u64_eq hptrL_sc rfl) hmL (Nat.lt_of_succ_lt hdn1_scr)
      (Nat.lt_of_succ_lt hdn1_61) fun _ hm1 => ?_; c0_hfast_nogrp_nobound
    refine wp_st_scr_e (els_addr_u64_eq hptrL_sc hdn1_nat) hm1
      (by dsimp only; rw [List.length_set]; exact hdn1_scr) hdn1_61 fun mS hmS => ?_
    c0_hfast_nogrp_nobound; dsimp only [Arg.val] at hmS
    exact hJcont h0.watch_stk (dn + 2) off hL _ mS (elsLit_defer_step stL hoffL hszL hqp hps hpre
      hsuf hdef rfl (elsDefBufOk_push_bin hdef hdn_ok hbw hne_w (hmk_w.symm ▸ hpay_lt)
        (hmk_w.symm ▸ hent) hscrT) hmS)
  · refine els_call_push_watch_bin hPush stL hrl_ne_l hbw hne_w
      (by change ((pay &&& 0x7FFFFFFF#32 ||| 0x80000000#32) &&& 0x7FFFFFFF#32).toNat < _
          rw [hmk_w]; exact hpay_lt)
      (by change (cnfOfClauses F_cur).EntailsClause
            (cnfClause [rl.toNat, ((pay &&& 0x7FFFFFFF#32 ||| 0x80000000#32) &&&
              0x7FFFFFFF#32).toNat])
          rw [hmk_w]; exact hent) hmL
      fun _ hP vsP mP stP harP _ hscrP hpres hmP => by
        obtain ⟨hl2P, hws, hwv, h61, hoffP, hszP', hpreP, hsufP, hdefP, hscrTP⟩ :=
          elsLit_post_push_facts stL stP hl_lt hoffL hszL hqp hps hpre hsuf hdef hscrT
            harP hscrP hpres
        c0_hfast_nogrp_nobound
        · refine wp_ld_hdr64_e (off := 120) (by decide) (FullHdr.slice_watch_stk hP) hmP ?_
          c0_hfast_nogrp_nobound
          refine wp_ld32_e .watch_vec (by decide) rfl
            (els_addr_u64_eq hwv (els_bv64_shl1_toNat l)) hmP hl2P h61 ?_; c0_hfast_nogrp_nobound
          rw [hws]; exact hJcont h0.watch_stk dn _ hP vsP mP
            ⟨rfl, stP, hoffP, hszP', hqp, hps, hpreP, hsufP, hdefP, hscrTP, hmP⟩
        · refine wp_st_hdr64_e (off := 760) (h' := hP.set_oom _) (by decide) (by cases hP; rfl)
            (FullHdr.set_oom_toBytes hP _) hmP fun mO hmO => ?_; c0_hfast_nogrp_nobound
          exact hJout h0.watch_stk dn off (hP.set_oom 1#64) vsP mO
            ⟨rfl, elsState_set_oom stP 1#64, hszP', hqp, hps, hoffP ▸ hpreP, hoffP ▸ hsufP,
             hdefP, hscrTP, hmO⟩
set_option allowUnsafeReducibility true in
attribute [irreducible] elsLitDeferPushBinSub
private noncomputable abbrev elsLitDeferPushOccAst (Jcont : Cont [i64, i64, i64])
    (Jout : Cont [i64, i64, i64, i64, i64])
    (hp wvecPtr wstkCur scrPtr dcap dn off pi' qi : BitVec 64) (l rl pay cr : BitVec 32) :
    Expr Val Cont [.bool] :=
  elsLitDeferPushOccSub hp l rl wvecPtr scrPtr dcap (Jout, ()) dn qi cr pi' pay wstkCur off (Jcont,
    ())
private theorem elsLit_defer_push_occ_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {Jcont : Cont [i64, i64, i64]} {Jout : Cont [i64, i64, i64, i64, i64]}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hL : FullHdr}
    {vs0 vsL : ArrVals} {l rl pay cr : BitVec 32} {dcap sz dn off pi' qi : BitVec 64}
    {R : Mem 64 → Prop} {mL : Mem 64} (stL : ElsState F0 F_cur l.toNat h0 vs0 hL vsL)
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat) (hrl_ne_l : rl.toNat ≠ l.toNat)
    (hoffL : off.toNat = watchOff vsL.watch_vec l.toNat)
    (hszL : sz.toNat = watchSize vsL.watch_vec l.toNat)
    (hqp : qi.toNat ≤ pi'.toNat) (hps : pi'.toNat ≤ sz.toNat)
    (hpre : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat off.toNat qi.toNat)
    (hsuf : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat (off.toNat + pi'.toNat) (sz.toNat - pi'.toNat))
    (hdef : ElsDefBufOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.scratch_buf
      rl dcap.toNat dn.toNat)
    (hscrT : ∀ idx, 1280 ≤ idx → vsL.scratch_buf[idx]? = vs0.scratch_buf[idx]?)
    (hpay3 : 3 ≤ pay.toNat) (hpay_lt : pay.toNat < 0x80000000) (hcr_lt : cr.toNat < 0x80000000)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hmL : (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs vsL ⋆ R) mL) (hJcont : ∀ wP dn' off' h' vs' m',
      ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' pi' qi h' vs' m' →
      Jcont (wP, dn', off', ()) m') (hJout : ∀ wP dn' off' h' vs' m',
      ElsLitExitInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' pi' qi h' vs' m' →
      Jout (wP, dn', off', pi', qi, ()) m') :
    wp Γ Q X (elsLitDeferPushOccAst Jcont Jout hp h0.watch_vec h0.watch_stk h0.scratch_buf
      dcap dn off pi' qi l rl pay cr) mL := by
  have hptrL_sc : h0.scratch_buf = hL.scratch_buf :=
    (congrArg FullHdrCfg.scratch_buf stL.frame.hdr.cfg).symm
  have hdn_1280 : dn.toNat ≤ 1280 := Nat.le_trans hdef.dn_le hdef.dcap_le
  have hdn2_nat : (dn + 2).toNat = dn.toNat + 2 := lit_bv64_add_1280 hdn_1280 (by decide)
  have hmk : pay &&& 0x7FFFFFFF#32 = pay := bv32_and_7fffffff_of_lt_31 hpay_lt
  unfold elsLitDeferPushOccAst elsLitDeferPushOccSub; c0_hfast_nogrp_nobound
  · have hdn_ok : dn.toNat + 2 ≤ dcap.toNat := by
      have h : (dn + 2).toNat ≤ dcap.toNat := by rw [BitVec.toNat_add]; assumption
      rwa [hdn2_nat] at h
    have hdn1_nat : (dn + 1#64).toNat = dn.toNat + 1 := lit_bv64_add_1280 hdn_1280 (by decide)
    have hdn1_scr : dn.toNat + 1 < vsL.scratch_buf.length :=
      Nat.lt_of_succ_le (Nat.le_trans hdn_ok hdef.dcap_scr)
    have hdn1_61 : dn.toNat + 1 < 2 ^ 61 :=
      Nat.lt_of_succ_le (Nat.le_trans (Nat.le_trans hdn_ok hdef.dcap_le) (by decide))
    refine wp_st_scr_e (els_addr_u64_eq hptrL_sc rfl) hmL (Nat.lt_of_succ_lt hdn1_scr)
      (Nat.lt_of_succ_lt hdn1_61) fun _ hm1 => ?_; c0_hfast_nogrp_nobound
    refine wp_st_scr_e (els_addr_u64_eq hptrL_sc hdn1_nat) hm1
      (by dsimp only; rw [List.length_set]; exact hdn1_scr) hdn1_61 fun mS hmS => ?_
    c0_hfast_nogrp_nobound; dsimp only [Arg.val] at hmS
    exact hJcont h0.watch_stk (dn + 2) off hL _ mS (elsLit_defer_step stL hoffL hszL hqp hps hpre
      hsuf hdef rfl (hmk.symm ▸ elsDefBufOk_push_occ hdef hdn_ok (els_bv32_and_hi_zero hpay_lt)
        (bv32_ne_sent_of_lt hpay_lt) hpay3 hcr_lt (bv32_ne_sent_of_lt hcr_lt) hcr_ref hscrT) hmS)
  · refine els_call_push_watch_occ hPush stL hrl_ne_l
      (by change (pay &&& 0x7FFFFFFF#32) &&& 0x80000000#32 = 0#32
          rw [hmk]; exact els_bv32_and_hi_zero hpay_lt)
      (by change (pay &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32
          rw [hmk]; exact bv32_ne_sent_of_lt hpay_lt)
      (by change 3 ≤ (pay &&& 0x7FFFFFFF#32).toNat
          rw [hmk]; exact hpay3) hcr_lt (bv32_ne_sent_of_lt hcr_lt) hcr_ref hmL
      fun _ hP vsP mP stP harP _ hscrP hpres hmP => by
        obtain ⟨hl2P, hws, hwv, h61, hoffP, hszP', hpreP, hsufP, hdefP, hscrTP⟩ :=
          elsLit_post_push_facts stL stP hl_lt hoffL hszL hqp hps hpre hsuf hdef hscrT
            harP hscrP hpres
        c0_hfast_nogrp_nobound
        · refine wp_ld_hdr64_e (off := 120) (by decide) (FullHdr.slice_watch_stk hP) hmP ?_
          c0_hfast_nogrp_nobound
          refine wp_ld32_e .watch_vec (by decide) rfl
            (els_addr_u64_eq hwv (els_bv64_shl1_toNat l)) hmP hl2P h61 ?_; c0_hfast_nogrp_nobound
          rw [hws]; exact hJcont h0.watch_stk dn _ hP vsP mP
            ⟨rfl, stP, hoffP, hszP', hqp, hps, hpreP, hsufP, hdefP, hscrTP, hmP⟩
        · refine wp_st_hdr64_e (off := 760) (h' := hP.set_oom _) (by decide) (by cases hP; rfl)
            (FullHdr.set_oom_toBytes hP _) hmP fun mO hmO => ?_; c0_hfast_nogrp_nobound
          exact hJout h0.watch_stk dn off (hP.set_oom 1#64) vsP mO
            ⟨rfl, elsState_set_oom stP 1#64, hszP', hqp, hps, hoffP ▸ hpreP, hoffP ▸ hsufP,
             hdefP, hscrTP, hmO⟩
set_option allowUnsafeReducibility true in
attribute [irreducible] elsLitDeferPushOccSub
private noncomputable abbrev elsLitOpScanPushAst (Jstep Jout : Cont [i64, i64, i64, i64, i64])
    (hp wvecPtr wstkPtr scrPtr dcap dn off pi' qi ooff osz : BitVec 64) (l rl ot : BitVec 32) :
    Expr Val Cont [.bool] :=
  elsLitOpScanPushSub hp l rl wvecPtr scrPtr dcap (Jout, ()) wstkPtr dn off qi pi' (Jstep,
    ()) ot ooff osz
private theorem elsLit_op_scan_push_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec) {Jstep Jout : Cont [i64, i64, i64, i64, i64]}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hL : FullHdr}
    {vs0 vsL : ArrVals} {l rl ot : BitVec 32} {dcap sz dn off pi' qi ooff osz : BitVec 64}
    {R : Mem 64 → Prop} {mL : Mem 64} (stL : ElsState F0 F_cur l.toNat h0 vs0 hL vsL)
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat) (hrl_lt : rl.toNat < 2 * h0.cur_vars.toNat)
    (hrl_ne_l : rl.toNat ≠ l.toNat) (heqv_l_rl : LitEquiv (cnfOfClauses F_cur) l.toNat rl.toNat)
    (hot_ltL : ot.toNat < 2 * hL.cur_vars.toNat)
    (hent0 : (cnfOfClauses F_cur).EntailsClause (cnfClause [l.toNat, ot.toNat]))
    (hoffL : off.toNat = watchOff vsL.watch_vec l.toNat)
    (hszL : sz.toNat = watchSize vsL.watch_vec l.toNat)
    (hooff : ooff.toNat = watchOff vsL.watch_vec ot.toNat)
    (hosz : osz.toNat = watchSize vsL.watch_vec ot.toNat)
    (hqp : qi.toNat ≤ pi'.toNat) (hps : pi'.toNat ≤ sz.toNat)
    (hpre : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat off.toNat qi.toNat)
    (hsuf : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat (off.toNat + pi'.toNat) (sz.toNat - pi'.toNat))
    (hdef : ElsDefBufOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.scratch_buf
      rl dcap.toNat dn.toNat)
    (hscrT : ∀ idx, 1280 ≤ idx → vsL.scratch_buf[idx]? = vs0.scratch_buf[idx]?)
    (hmL : (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs vsL ⋆ R) mL) (hJstep : ∀ wP dn' off' h' vs' m',
      ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' pi' qi h' vs' m' →
      Jstep (wP, dn', off', pi', qi, ()) m') (hJout : ∀ wP dn' off' h' vs' m',
      ElsLitExitInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' pi' qi h' vs' m' →
      Jout (wP, dn', off', pi', qi, ()) m') :
    wp Γ Q X (elsLitOpScanPushAst Jstep Jout hp h0.watch_vec h0.watch_stk h0.scratch_buf
      dcap dn off pi' qi ooff osz l rl ot) mL := by
  unfold elsLitOpScanPushAst; rw [elsLitOpScanPushSub_decomp]; unfold elsLitOpScanSlice
  have hptrL_ws : h0.watch_stk = hL.watch_stk :=
    (congrArg FullHdrCfg.watch_stk stL.frame.hdr.cfg).symm
  have hcv_leL := stL.bounds.dense.cur_vars_le
  have hwcapL := stL.bounds.dense.wcap_lt; unfold dimacsBound at hwcapL
  have hwl_leL := stL.bounds.dense.wlen_le
  have hwsL_len : vsL.watch_stk.length = hL.wcap.toNat := stL.lens .watch_stk (by decide)
  have hrl_ltL : rl.toNat < 2 * hL.cur_vars.toNat := by rw [stL.cur_vars]; exact hrl_lt
  have hbd_ot := stL.inv.watches.layout.bounds ot.toNat hot_ltL
  refine wp_join_state1 (t := i64) (fun s : BitVec 64 × ArrVals => s.1)
    (fun (_, vsM) mM =>
      ElsState F0 F_cur l.toNat h0 vs0 hL vsM ∧ vsM.watch_vec = vsL.watch_vec ∧
      vsM.arena = vsL.arena ∧ vsM.scratch_buf = vsL.scratch_buf ∧
      DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsM.arena vsM.watch_stk
        l.toNat off.toNat qi.toNat ∧
      DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsM.arena vsM.watch_stk
        l.toNat (off.toNat + pi'.toNat) (sz.toNat - pi'.toNat) ∧
      (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs vsM ⋆ R) mM) ?_ ?_
  · rintro _ ⟨_, vsM⟩ mM ⟨stM, hwvM, harM, hscrM, hpreM, hsufM, hmM⟩
    rw [Blocks.get_here]
    refine wp_join_state (ts := [i64, i64, i64])
      (proj := fun s : BitVec 64 × BitVec 64 × BitVec 64 × FullHdr × ArrVals =>
        (s.1, s.2.1, s.2.2.1, ()))
      (fun (wP, dn', off', h', vs') m' =>
        ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' pi' qi h' vs' m') ?_ ?_
    · rintro _ ⟨wP, dn', off', h', vs'⟩ m' inv'
      rw [Blocks.get_here]; dsimp only; exact hJstep wP dn' off' h' vs' m' inv'
    · intro _ hJcont
      have hent_rl : (cnfOfClauses F_cur).EntailsClause (cnfClause [rl.toNat, ot.toNat]) :=
        els_entails_bin_subst heqv_l_rl (litEquiv_refl _ _) hent0
      exact elsLit_defer_push_bin_wp hPush stM hl_lt hrl_ne_l (by rw [hwvM]; exact hoffL)
        (by rw [hwvM]; exact hszL) hqp hps hpreM hsufM (by rw [harM, hscrM]; exact hdef)
        (fun idx hidx => by rw [hscrM]; exact hscrT idx hidx) hot_ltL hent_rl hmM
        (fun wP dn' off' h' vs' m' inv' => hJcont (wP, dn', off', h', vs') m' inv') hJout
  · intro _ hJop_out
    refine wp_while_state1 (t := i64) (fun op : BitVec 64 => op)
      (fun op => osz.toNat + 1 - op.toNat) (fun op mOp => op.toNat ≤ osz.toNat + 1 ∧ mL = mOp) ?_ ?_
    · intro _ hJop; c0_hfast_nogrp_nobound; exact hJop 0#64 mL ⟨Nat.zero_le _, rfl⟩
    · rintro _ op _ ⟨hop_le, rfl⟩ hJop
      rw [Blocks.get_here]; dsimp only; c0_hfast_nogrp_nobound
      · have hop_lt : op.toNat < osz.toNat := by assumption
        have hbd_cap : ooff.toNat + osz.toNat ≤ hL.wcap.toNat :=
          Nat.le_trans (hooff.symm ▸ hosz.symm ▸ hbd_ot) hwl_leL
        have hosz_cap : osz.toNat ≤ hL.wcap.toNat := Nat.le_trans (Nat.le_add_left _ _) hbd_cap
        have hoop : (ooff + op).toNat = ooff.toNat + op.toNat :=
          lit_bv64_add2 (Nat.add_le_add_left (Nat.le_of_lt hop_lt) _) hbd_cap hwcapL
        have hoop_bd : ooff.toNat + op.toNat < vsL.watch_stk.length :=
          hwsL_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hop_lt _) hbd_cap
        have hoop_61 : ooff.toNat + op.toNat < 2 ^ 61 := lit_lt61_cap (hwsL_len ▸ hoop_bd) hwcapL
        refine wp_ld32_e .watch_stk (by decide) rfl (els_addr_u64_eq hptrL_ws hoop) hmL
          hoop_bd hoop_61 ?_; c0_hfast_nogrp_nobound
        refine wp_join_state1 (t := i64) (fun op' : BitVec 64 => op')
          (fun op' m' => op.toNat < op'.toNat ∧ op'.toNat ≤ osz.toNat + 1 ∧ mL = m') ?_ ?_
        · rintro _ op' _ ⟨hgt, hle', rfl⟩
          rw [Blocks.get_here]; exact hJop op' mL (lit_sub_lt_sub hgt hle') ⟨hle', rfl⟩
        · intro _ hJnext; c0_hfast_nogrp_nobound
          · have hbin_ow : (vsL.watch_stk[ooff.toNat + op.toNat]'hoop_bd &&&
                0x80000000#32) ≠ 0#32 := by assumption
            have hl_ow : (vsL.watch_stk[ooff.toNat + op.toNat]'hoop_bd &&&
                0x7FFFFFFF#32) = l := by assumption
            refine wp_st_ws_e (els_addr_u64_eq hptrL_ws hoop) hmL hoop_bd hoop_61
              fun mR hmR => ?_; c0_hfast_nogrp_nobound; dsimp only [Arg.val] at hmR
            have hidx_bin : ∀ ow', vsL.watch_stk[ooff.toNat + op.toNat]? = some ow' →
                (ow' &&& 0x80000000#32) ≠ 0#32 ∧ (ow' &&& 0x7FFFFFFF#32) = l := by
              intro ow' hq; rw [List.getElem?_eq_getElem hoop_bd] at hq
              cases hq; exact ⟨hbin_ow, hl_ow⟩
            have hrl30 : rl.toNat < 2 ^ 30 := lit_rl30 hrl_ltL hcv_leL stL.bounds.dense.max_vars_lt
            have stR := elsState_watchReplace_bin stL hrl_ltL hrl30 heqv_l_rl hidx_bin
            have hpreR := denseWatchSliceOk_replace_bin_at hpre hrl_ltL hrl30 heqv_l_rl hidx_bin
            have hsufR := denseWatchSliceOk_replace_bin_at hsuf hrl_ltL hrl30 heqv_l_rl hidx_bin
            let wsR := vsL.watch_stk.set (ooff.toNat + op.toNat)
              ((rl &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
            exact hJop_out (op, { vsL with watch_stk := wsR }) mR
              ⟨stR, rfl, rfl, rfl, hpreR, hsufR, hmR⟩
          · have hop1 : (op + 1).toNat = op.toNat + 1 := lit_bv64_add hop_lt hosz_cap hwcapL
            exact hJnext (op + 1) mL
              ⟨hop1 ▸ Nat.lt_succ_self _, hop1 ▸ Nat.le_succ_of_le hop_lt, rfl⟩
          · have hop2 : (op + 2).toNat = op.toNat + 2 := by
              have hlt : op.toNat + 2 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.add_le_add_right hop_lt 1)
                  (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.add_le_add_right hosz_cap 1)
                    (Nat.add_lt_add_right hwcapL 1)) (by decide))
              rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt hlt]
            exact hJnext (op + 2) mL ⟨hop2 ▸ Nat.lt_succ_of_lt (Nat.lt_succ_self _),
              hop2 ▸ Nat.add_le_add_right hop_lt 1, rfl⟩
      · exact hJop_out (op, vsL) mL ⟨stL, rfl, rfl, rfl, hpre, hsuf, hmL⟩
private noncomputable abbrev elsLitOccBranchAst (Jloop Jstep Jout : Cont [i64, i64, i64, i64, i64])
    (hp wvecPtr scrPtr dcap dn pi2 qi : BitVec 64) (l rl w0 cr : BitVec 32) :
    Expr Val Cont [.bool] :=
  elsLitOccBranchSub hp l rl wvecPtr scrPtr dcap (Jout, ()) (Jloop, ()) dn qi w0 (Jstep, ()) cr pi2
private theorem elsLit_occ_branch_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hElsAr : Γ.Has "kissat_sweep_substitute_arena" sweepElsArSpec)
    {Jloop Jstep Jout : Cont [i64, i64, i64, i64, i64]}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hL : FullHdr}
    {vs0 vsL : ArrVals} {l rl w0 cr : BitVec 32} {dcap sz dn off pi qi : BitVec 64}
    {R : Mem 64 → Prop} {mL : Mem 64} (stL : ElsState F0 F_cur l.toNat h0 vs0 hL vsL)
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat) (hrl_lt : rl.toNat < 2 * h0.cur_vars.toNat)
    (hneq_var : l.toNat / 2 ≠ rl.toNat / 2)
    (heqv_l_rl : LitEquiv (cnfOfClauses F_cur) l.toNat rl.toNat)
    (hoffL : off.toNat = watchOff vsL.watch_vec l.toNat)
    (hszL : sz.toNat = watchSize vsL.watch_vec l.toNat)
    (hqp : qi.toNat ≤ pi.toNat) (hpi2_le : pi.toNat + 2 ≤ sz.toNat)
    (hpre : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat off.toNat qi.toNat)
    (hrest2 : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat (off.toNat + pi.toNat + 2) (sz.toNat - pi.toNat - 2))
    (hnb0 : (w0 &&& 0x80000000#32) = 0#32) (hsz30 : 3 ≤ w0.toNat) (hcr_lt0 : cr.toNat < 0x80000000)
    (hcr_ref0 : cr.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hdef : ElsDefBufOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.scratch_buf
      rl dcap.toNat dn.toNat)
    (hscrT : ∀ idx, 1280 ≤ idx → vsL.scratch_buf[idx]? = vs0.scratch_buf[idx]?)
    (hmL : (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs vsL ⋆ R) mL)
    (hJloop : ∀ wP dn' off' qi' h' vs' m',
      ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' (pi + 1 + 1) qi' h' vs' m' →
      Jloop (wP, dn', off', pi + 1 + 1, qi', ()) m') (hJstep : ∀ wP dn' off' h' vs' m',
      ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' (pi + 1 + 1) qi h' vs' m' →
      Jstep (wP, dn', off', pi + 1 + 1, qi, ()) m') (hJout : ∀ wP dn' off' qi' h' vs' m',
      ElsLitExitInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' (pi + 1 + 1) qi' h' vs' m' →
      Jout (wP, dn', off', pi + 1 + 1, qi', ()) m') :
    wp Γ Q X (elsLitOccBranchAst Jloop Jstep Jout hp h0.watch_vec h0.scratch_buf
      dcap dn (pi + 1 + 1) qi l rl w0 cr) mL := by
  unfold elsLitOccBranchAst; rw [elsLitOccBranchSub_decomp]; unfold elsLitOccBranchSlice
  have hl_ltL : l.toNat < 2 * hL.cur_vars.toNat := by rw [stL.cur_vars]; exact hl_lt
  have hrl_ltL : rl.toNat < 2 * hL.cur_vars.toNat := by rw [stL.cur_vars]; exact hrl_lt
  have hrl_ne_l : rl.toNat ≠ l.toNat := lit_ne_of_div2_ne hneq_var
  have hwcapL := stL.bounds.dense.wcap_lt; unfold dimacsBound at hwcapL
  have hwl_leL := stL.bounds.dense.wlen_le
  have hbdL := stL.inv.watches.layout.bounds l.toNat hl_ltL
  have hszL_cap : sz.toNat ≤ hL.wcap.toNat :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (hszL.symm ▸ hbdL) hwl_leL)
  have hpi1_lt : pi.toNat + 1 < sz.toNat := Nat.lt_of_succ_le hpi2_le
  have hpi1 : (pi + 1).toNat = pi.toNat + 1 :=
    lit_bv64_add (Nat.lt_of_succ_lt hpi1_lt) hszL_cap hwcapL
  have hpi2 : (pi + 1 + 1).toNat = pi.toNat + 2 := by
    have h1 : (pi + 1).toNat + 1 ≤ sz.toNat := hpi1.symm ▸ hpi1_lt
    have h := lit_bv64_add (k := 1) h1 hszL_cap hwcapL; rwa [hpi1] at h
  have hrest2' : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
      vsL.watch_stk l.toNat (off.toNat + (pi + 1 + 1).toNat) (sz.toNat - (pi + 1 + 1).toNat) :=
    denseWatchSliceOk_cast (by rw [hpi2, Nat.add_assoc]) (by rw [hpi2, Nat.sub_sub]) hrest2
  refine els_call_substitute_arena hElsAr stL hcr_ref0 hl_ltL hrl_ltL hneq_var heqv_l_rl hmL ?_
  intro res hA vsA mA stA hscrA hszA hcpyA hst_c hst2 hst3 hmA
  have hcfgA : h0.CfgEq hA := stA.frame.hdr.cfg
  have hqi_pi2 : qi.toNat ≤ (pi + 1 + 1).toNat := hpi2 ▸ Nat.le_trans hqp (Nat.le_add_right _ 2)
  have hpi2_sz : (pi + 1 + 1).toNat ≤ sz.toNat := hpi2 ▸ hpi2_le
  obtain ⟨hoffA, hszA', hpreA, hsufA⟩ :=
    elsLit_reloc_slices stL stA hl_lt hoffL hszL hqi_pi2 hpi2_sz hszA hcpyA hpre hrest2'
  have hwvA_len : vsA.watch_vec.length = 4 * hA.max_vars.toNat := stA.lens .watch_vec (by decide)
  have hwsA_len : vsA.watch_stk.length = hA.wcap.toNat := stA.lens .watch_stk (by decide)
  have hcvA_le := stA.bounds.dense.cur_vars_le
  have hwcapA := stA.bounds.dense.wcap_lt; unfold dimacsBound at hwcapA
  have hwl_leA := stA.bounds.dense.wlen_le
  have hl_ltA : l.toNat < 2 * hA.cur_vars.toNat := by rw [stA.cur_vars]; exact hl_lt
  have hbdA := stA.inv.watches.layout.bounds l.toNat hl_ltA
  have hptrA_ws : hA.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hcfgA
  have hptrA_wv : h0.watch_vec = hA.watch_vec := (congrArg FullHdrCfg.watch_vec hcfgA).symm
  have hrefsA : arenaClauseRefs vsA.arena hA.arena_len.toNat =
      arenaClauseRefs vsL.arena hL.arena_len.toNat := stA.refs.trans stL.refs.symm
  have hcr_refA : cr.toNat ∈ arenaClauseRefs vsA.arena hA.arena_len.toNat := by
    rw [hrefsA]; exact hcr_ref0
  have hdefA : ElsDefBufOk F_cur hA.cur_vars.toNat hA.arena_len.toNat vsA.arena vsA.scratch_buf rl
      dcap.toNat dn.toNat := by
    rw [stA.cur_vars, ← stL.cur_vars, hscrA]; exact elsDefBufOk_with_refs hdef hrefsA
  have hscrTA : ∀ idx, 1280 ≤ idx → vsA.scratch_buf[idx]? = vs0.scratch_buf[idx]? :=
    fun idx hidx => by rw [hscrA]; exact hscrT idx hidx
  have hl2A : 2 * l.toNat < vsA.watch_vec.length :=
    hwvA_len.symm ▸ Nat.lt_of_succ_lt (lit_2l1_lt hl_ltA hcvA_le)
  let offA := BitVec.setWidth 64 (vsA.watch_vec[2 * l.toNat]'hl2A)
  have hbdA_cap : offA.toNat + sz.toNat ≤ hA.wcap.toNat :=
    Nat.le_trans (hoffA.symm ▸ hszA'.symm ▸ hbdA) hwl_leA
  have hqi2_sz : qi.toNat + 2 ≤ sz.toNat := Nat.le_trans (Nat.add_le_add_right hqp 2) hpi2_le
  have hqi1_lt : qi.toNat + 1 < sz.toNat := Nat.lt_of_succ_le hqi2_sz
  have hqi_lt : qi.toNat < sz.toNat := Nat.lt_of_succ_lt hqi1_lt
  have hsufA2 : DenseWatchSliceOk F_cur hA.cur_vars.toNat hA.arena_len.toNat vsA.arena
      vsA.watch_stk l.toNat (offA.toNat + pi.toNat + 2) (sz.toNat - pi.toNat - 2) :=
    denseWatchSliceOk_cast (by rw [hpi2, Nat.add_assoc]) (by rw [hpi2, Nat.sub_sub]) hsufA
  let pay := BitVec.setWidth 32 (res &&& 0xFFFFFFFF#64)
  have hpay_n : pay.toNat = (res &&& 0xFFFFFFFF#64).toNat := elsLit_pay_toNat res
  have hoqA : (offA + qi).toNat = offA.toNat + qi.toNat :=
    lit_bv64_add2 (Nat.add_le_add_left (Nat.le_of_lt hqi_lt) _) hbdA_cap hwcapA
  have hoqA1 : (offA + qi + 1#64).toNat = offA.toNat + qi.toNat + 1 := by
    have h1 : (offA + qi).toNat + 1 ≤ hA.wcap.toNat := by
      rw [hoqA, Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hqi1_lt) _) hbdA_cap
    have h := lit_bv64_add (k := 1) h1 (Nat.le_refl _) hwcapA; rwa [hoqA] at h
  have hoqA1_bd : offA.toNat + qi.toNat + 1 < vsA.watch_stk.length := by
    rw [hwsA_len, Nat.add_assoc]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hqi1_lt _) hbdA_cap
  have hoqA_bd : offA.toNat + qi.toNat < vsA.watch_stk.length := Nat.lt_of_succ_lt hoqA1_bd
  have hoqA1_61 : offA.toNat + qi.toNat + 1 < 2 ^ 61 := lit_lt61_cap (hwsA_len ▸ hoqA1_bd) hwcapA
  have hoqA_61 : offA.toNat + qi.toNat < 2 ^ 61 := Nat.lt_of_succ_lt hoqA1_61
  c0_hfast_nogrp_nobound
  refine wp_ld_hdr64_e (off := 120) (by decide) (FullHdr.slice_watch_stk hA) hmA ?_
  c0_hfast_nogrp_nobound
  refine wp_ld32_e .watch_vec (by decide) rfl
    (els_addr_u64_eq hptrA_wv (els_bv64_shl1_toNat l)) hmA hl2A
    (lit_lt61_mv (hwvA_len ▸ hl2A) stA.bounds.dense.max_vars_lt) ?_
  c0_hfast_nogrp_nobound
  · refine wp_st_ws_e (els_addr_u64 hA.watch_stk _ hoqA) hmA hoqA_bd hoqA_61 fun m1 hm1 => ?_
    c0_hfast_nogrp_nobound
    refine wp_st_ws_e (els_addr_u64 hA.watch_stk _ hoqA1) hm1
      (by rw [List.length_set]; exact hoqA1_bd) hoqA1_61
      fun mS hmS => ?_; c0_hfast_nogrp_nobound; rw [hptrA_ws]; dsimp only [Arg.val] at hmS
    exact hJout h0.watch_stk dn offA (qi + 2) hA _ mS
      (elsLit_copy2 stA hl_lt hoffA hszA' hqp hpi2_le hpreA hsufA2
        hnb0 hsz30 hcr_lt0 hcr_refA hdefA hscrTA rfl hmS).toExit
  · refine wp_st_ws_e (els_addr_u64 hA.watch_stk _ hoqA) hmA hoqA_bd hoqA_61 fun m1 hm1 => ?_
    c0_hfast_nogrp_nobound
    refine wp_st_ws_e (els_addr_u64 hA.watch_stk _ hoqA1) hm1
      (by rw [List.length_set]; exact hoqA1_bd) hoqA1_61
      fun mS hmS => ?_; c0_hfast_nogrp_nobound; rw [hptrA_ws]; dsimp only [Arg.val] at hmS
    exact hJloop h0.watch_stk dn offA (qi + 2) hA _ mS
      (elsLit_copy2 stA hl_lt hoffA hszA' hqp hpi2_le hpreA hsufA2
        hnb0 hsz30 hcr_lt0 hcr_refA hdefA hscrTA rfl hmS)
  · refine wp_join_state (ts := [i64, i64, i64])
      (proj := fun s : BitVec 64 × BitVec 64 × BitVec 64 × FullHdr × ArrVals =>
        (s.1, s.2.1, s.2.2.1, ()))
      (fun (wP, dn', off', h', vs') m' =>
        ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' (pi + 1 + 1) qi h' vs' m') ?_ ?_
    · rintro _ ⟨wP, dn', off', h', vs'⟩ m' inv'
      rw [Blocks.get_here]; dsimp only; exact hJstep wP dn' off' h' vs' m' inv'
    · intro _ hJ234; c0_hfast_nogrp_nobound
      · have hst_eq2 : BitVec.setWidth 32 (res >>> 32) = 2#32 := by assumption
        obtain ⟨hpay_lt, hent_pay⟩ := hst2 (elsLit_st_eq hst_c hst_eq2 (by decide))
        refine wp_join_state (ts := [i64, i64, i64])
          (proj := fun s : BitVec 64 × BitVec 64 × BitVec 64 × FullHdr × ArrVals =>
            (s.1, s.2.1, s.2.2.1, ()))
          (fun (wP, dn', off', h', vs') m' =>
            ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' (pi + 1 + 1) qi
              h' vs' m') ?_ ?_
        · rintro _ ⟨wP, dn', off', h', vs'⟩ m' inv'
          rw [Blocks.get_here]; dsimp only; exact hJ234 (wP, dn', off', h', vs') m' inv'
        · intro _ hJc2; rw [hptrA_ws]
          exact elsLit_defer_push_bin_wp hPush stA hl_lt hrl_ne_l hoffA hszA' hqi_pi2
            hpi2_sz hpreA hsufA hdefA hscrTA
            (by change (BitVec.setWidth 32 (res &&& 0xFFFFFFFF#64)).toNat < _
                rw [elsLit_pay_toNat]; exact hpay_lt)
            (by change (cnfOfClauses F_cur).EntailsClause
                  (cnfClause [rl.toNat, (BitVec.setWidth 32 (res &&& 0xFFFFFFFF#64)).toNat])
                rw [elsLit_pay_toNat]; exact hent_pay) hmA
            (fun wP dn' off' h' vs' m' inv' => hJc2 (wP, dn', off', h', vs') m' inv')
            (fun wP dn' off' h' vs' m' inv' => hJout wP dn' off' qi h' vs' m' inv')
      · refine wp_join_state (ts := [i64, i64, i64])
          (proj := fun s : BitVec 64 × BitVec 64 × BitVec 64 × FullHdr × ArrVals =>
            (s.1, s.2.1, s.2.2.1, ()))
          (fun (wP, dn', off', h', vs') m' =>
            ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' (pi + 1 + 1) qi
              h' vs' m') ?_ ?_
        · rintro _ ⟨wP, dn', off', h', vs'⟩ m' inv'
          rw [Blocks.get_here]; dsimp only; exact hJ234 (wP, dn', off', h', vs') m' inv'
        · intro _ hJ34; c0_hfast_nogrp_nobound
          · have hst_eq3 : BitVec.setWidth 32 (res >>> 32) = 3#32 := by assumption
            obtain ⟨hpay3, hpay_lt31⟩ := hst3 (elsLit_st_eq hst_c hst_eq3 (by decide))
            refine wp_join_state (ts := [i64, i64, i64])
              (proj := fun s : BitVec 64 × BitVec 64 × BitVec 64 × FullHdr × ArrVals =>
                (s.1, s.2.1, s.2.2.1, ()))
              (fun (wP, dn', off', h', vs') m' =>
                ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' (pi + 1 + 1) qi
                  h' vs' m') ?_ ?_
            · rintro _ ⟨wP, dn', off', h', vs'⟩ m' inv'
              rw [Blocks.get_here]; dsimp only; exact hJ34 (wP, dn', off', h', vs') m' inv'
            · intro _ hJc3; rw [hptrA_ws]
              exact elsLit_defer_push_occ_wp hPush stA hl_lt hrl_ne_l hoffA hszA' hqi_pi2
                hpi2_sz hpreA hsufA hdefA hscrTA
                (by change 3 ≤ (BitVec.setWidth 32 (res &&& 0xFFFFFFFF#64)).toNat
                    rw [elsLit_pay_toNat]; exact hpay3)
                (by change (BitVec.setWidth 32 (res &&& 0xFFFFFFFF#64)).toNat < 0x80000000
                    rw [elsLit_pay_toNat]; exact hpay_lt31) hcr_lt0 hcr_refA hmA
                (fun wP dn' off' h' vs' m' inv' => hJc3 (wP, dn', off', h', vs') m' inv')
                (fun wP dn' off' h' vs' m' inv' => hJout wP dn' off' qi h' vs' m' inv')
          · rw [hptrA_ws]
            exact hJ34 (h0.watch_stk, dn, offA, hA, vsA) mA
              ⟨rfl, stA, hoffA, hszA', hqi_pi2, hpi2_sz, hpreA, hsufA, hdefA, hscrTA, hmA⟩
private noncomputable abbrev elsLitBinBranchAst (Jloop Jstep Jout : Cont [i64, i64, i64, i64, i64])
    (hp valsPtr wvecPtr wstkPtr scrPtr nlits dcap dn off pi1 qi : BitVec 64)
    (l rl w0 ot : BitVec 32) : Expr Val Cont [.bool] :=
  elsLitBinBranchSub hp l rl nlits valsPtr wvecPtr scrPtr dcap (Jout, ()) (Jloop, ()) wstkPtr
    dn off qi w0 pi1 (Jstep, ()) ot
private theorem elsLit_bin_branch_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hUnit : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {Jloop Jstep Jout : Cont [i64, i64, i64, i64, i64]}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hL : FullHdr}
    {vs0 vsL : ArrVals} {l rl w0 : BitVec 32} {dcap sz dn off pi qi : BitVec 64}
    {R : Mem 64 → Prop} {mL : Mem 64} (stL : ElsState F0 F_cur l.toNat h0 vs0 hL vsL)
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat) (hrl_lt : rl.toNat < 2 * h0.cur_vars.toNat)
    (hrl_ne_l : rl.toNat ≠ l.toNat) (heqv_l_rl : LitEquiv (cnfOfClauses F_cur) l.toNat rl.toNat)
    (hoffL : off.toNat = watchOff vsL.watch_vec l.toNat)
    (hszL : sz.toNat = watchSize vsL.watch_vec l.toNat)
    (hqp : qi.toNat ≤ pi.toNat) (hpi_lt : pi.toNat < sz.toNat)
    (hpre : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat off.toNat qi.toNat)
    (hrest : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat (off.toNat + pi.toNat + 1) (sz.toNat - pi.toNat - 1))
    (hbin0 : (w0 &&& 0x80000000#32) ≠ 0#32) (hne_s0 : w0 ≠ 0xFFFFFFFF#32)
    (hpay0 : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * hL.cur_vars.toNat)
    (hent0 : (cnfOfClauses F_cur).EntailsClause (cnfClause [l.toNat, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hdef : ElsDefBufOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.scratch_buf
      rl dcap.toNat dn.toNat)
    (hscrT : ∀ idx, 1280 ≤ idx → vsL.scratch_buf[idx]? = vs0.scratch_buf[idx]?)
    (hmL : (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs vsL ⋆ R) mL)
    (hJloop : ∀ wP dn' off' qi' h' vs' m',
      ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' (pi + 1) qi' h' vs' m' →
      Jloop (wP, dn', off', pi + 1, qi', ()) m') (hJstep : ∀ wP dn' off' h' vs' m',
      ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' (pi + 1) qi h' vs' m' →
      Jstep (wP, dn', off', pi + 1, qi, ()) m') (hJout : ∀ wP dn' off' qi' h' vs' m',
      ElsLitExitInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' (pi + 1) qi' h' vs' m' →
      Jout (wP, dn', off', pi + 1, qi', ()) m') :
    wp Γ Q X (elsLitBinBranchAst Jloop Jstep Jout hp h0.values h0.watch_vec h0.watch_stk
      h0.scratch_buf (h0.cur_vars <<< 1#64) dcap dn off (pi + 1) qi l rl w0
      (w0 &&& 0x7FFFFFFF#32)) mL := by
  unfold elsLitBinBranchAst; rw [elsLitBinBranchSub_decomp]; unfold elsLitBinBranchSlice
  have hcfgL : h0.CfgEq hL := stL.frame.hdr.cfg
  have hptrL_va : h0.values = hL.values := (congrArg FullHdrCfg.values hcfgL).symm
  have hptrL_wv : h0.watch_vec = hL.watch_vec := (congrArg FullHdrCfg.watch_vec hcfgL).symm
  have hptrL_ws : h0.watch_stk = hL.watch_stk := (congrArg FullHdrCfg.watch_stk hcfgL).symm
  have hcvL : hL.cur_vars = h0.cur_vars := stL.cur_vars
  have hl_ltL : l.toNat < 2 * hL.cur_vars.toNat := by rw [hcvL]; exact hl_lt
  have hcv_leL := stL.bounds.dense.cur_vars_le
  have hwcapL := stL.bounds.dense.wcap_lt; unfold dimacsBound at hwcapL
  have hwl_leL := stL.bounds.dense.wlen_le
  have hvaL_len : vsL.values.length = 2 * hL.max_vars.toNat := stL.lens .values (by decide)
  have hwvL_len : vsL.watch_vec.length = 4 * hL.max_vars.toNat := stL.lens .watch_vec (by decide)
  have hwsL_len : vsL.watch_stk.length = hL.wcap.toNat := stL.lens .watch_stk (by decide)
  have hbdL := stL.inv.watches.layout.bounds l.toNat hl_ltL
  have hbdL_cap : off.toNat + sz.toNat ≤ hL.wcap.toNat :=
    Nat.le_trans (hoffL.symm ▸ hszL.symm ▸ hbdL) hwl_leL
  have hszL_cap : sz.toNat ≤ hL.wcap.toNat := Nat.le_trans (Nat.le_add_left _ _) hbdL_cap
  have hqi_lt : qi.toNat < sz.toNat := Nat.lt_of_le_of_lt hqp hpi_lt
  have hpi1 : (pi + 1).toNat = pi.toNat + 1 := lit_bv64_add hpi_lt hszL_cap hwcapL
  have hoqL : (off + qi).toNat = off.toNat + qi.toNat :=
    lit_bv64_add2 (Nat.add_le_add_left (Nat.le_of_lt hqi_lt) _) hbdL_cap hwcapL
  have hoqL_bd : off.toNat + qi.toNat < vsL.watch_stk.length :=
    hwsL_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hqi_lt _) hbdL_cap
  have hoqL_61 : off.toNat + qi.toNat < 2 ^ 61 := lit_lt61_cap (hwsL_len ▸ hoqL_bd) hwcapL
  let ot := w0 &&& 0x7FFFFFFF#32; have hot_ltL : ot.toNat < 2 * hL.cur_vars.toNat := hpay0
  have hot_va : ot.toNat < vsL.values.length :=
    hvaL_len.symm ▸ Nat.lt_of_lt_of_le hot_ltL (Nat.mul_le_mul_left 2 hcv_leL)
  refine wp_join_state0 (fun (_ : Unit) mj2 => mj2 = mL) ?_ ?_
  · rintro _ _ mj2 hmj; subst mj2; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    refine wp_st_ws_e (els_addr_u64_eq hptrL_ws hoqL) hmL hoqL_bd hoqL_61 fun mS hmS => ?_
    c0_hfast_nogrp_nobound; dsimp only [Arg.val] at hmS
    exact hJloop h0.watch_stk dn off (qi + 1) hL _ mS
      (elsLit_copy1 stL hl_lt hoffL hszL hqp hpi_lt hpre hrest hbin0 hne_s0 hpay0 hent0 hdef
        hscrT rfl hmS)
  · intro _ hJskip; c0_hfast_nogrp_nobound
    · exact hJskip () mL rfl
    · exact hJskip () mL rfl
    · refine wp_ld8_e hptrL_va hmL (Proofs.Common.bv32_setWidth64_toNat ot) hot_va ?_
      c0_hfast_nogrp_nobound
      · refine wp_st_ws_e (els_addr_u64_eq hptrL_ws hoqL) hmL hoqL_bd hoqL_61 fun mS hmS => ?_
        c0_hfast_nogrp_nobound; dsimp only [Arg.val] at hmS
        exact hJout h0.watch_stk dn off (qi + 1) hL _ mS
          (elsLit_copy1 stL hl_lt hoffL hszL hqp hpi_lt hpre hrest hbin0 hne_s0 hpay0 hent0 hdef
            hscrT rfl hmS).toExit
      · refine wp_st_ws_e (els_addr_u64_eq hptrL_ws hoqL) hmL hoqL_bd hoqL_61 fun mS hmS => ?_
        c0_hfast_nogrp_nobound; dsimp only [Arg.val] at hmS
        exact hJloop h0.watch_stk dn off (qi + 1) hL _ mS
          (elsLit_copy1 stL hl_lt hoffL hszL hqp hpi_lt hpre hrest hbin0 hne_s0 hpay0 hent0 hdef
            hscrT rfl hmS)
      · have hot_rl : ot = rl := by assumption
        refine wp_st_ws_e (els_addr_u64_eq hptrL_ws hoqL) hmL hoqL_bd hoqL_61 fun mS hmS => ?_
        c0_hfast_nogrp_nobound; dsimp only [Arg.val] at hmS
        have inv1 := elsLit_copy1 stL hl_lt hoffL hszL hqp hpi_lt hpre hrest hbin0 hne_s0 hpay0
          hent0 hdef hscrT rfl hmS
        have hent_u : (cnfOfClauses F_cur).EntailsClause (cnfClause [l.toNat]) :=
          els_entails_unit_of_dup (els_entails_bin_subst (litEquiv_refl _ _) heqv_l_rl.symm
            (by rw [← hot_rl]; exact hent0))
        refine els_call_assign_unit hUnit inv1.st hl_ltL hent_u inv1.mem ?_
        intro _ hA vsA mA stA harA hwvA hwsA _ hscrA _ hmA
        have hcvA : hA.cur_vars = hL.cur_vars := stA.cur_vars.trans hcvL.symm
        have halA : hA.arena_len = hL.arena_len :=
          stA.frame.arena_len.trans stL.frame.arena_len.symm
        c0_hfast_nogrp_nobound; have inv1e := inv1.toExit
        exact hJout h0.watch_stk dn off (qi + 1) hA vsA mA
          ⟨rfl, stA, by rw [hwvA]; exact inv1e.sz_eq, inv1e.qi_le, inv1e.pi_le,
           by rw [hcvA, halA, harA, hwvA, hwsA]; exact inv1e.pre,
           by rw [hcvA, halA, harA, hwvA, hwsA]; exact inv1e.suf,
           by rw [hcvA, halA, harA, hscrA]; exact inv1e.def_ok,
           fun idx hidx => by rw [hscrA]; exact inv1e.scr_tail idx hidx, hmA⟩
      · have hot21_nat := els_bv64_shl1_add1_toNat ot
        have hot21_ok : 2 * ot.toNat + 1 < vsL.watch_vec.length :=
          hwvL_len.symm ▸ lit_2l1_lt hot_ltL hcv_leL
        have hot2_ok : 2 * ot.toNat < vsL.watch_vec.length := Nat.lt_of_succ_lt hot21_ok
        have hot21_61 : 2 * ot.toNat + 1 < 2 ^ 61 :=
          lit_lt61_mv (hwvL_len ▸ hot21_ok) stL.bounds.dense.max_vars_lt
        refine wp_ld32_e .watch_vec (by decide) rfl
          (els_addr_u64_eq hptrL_wv (els_bv64_shl1_toNat ot)) hmL hot2_ok
          (Nat.lt_of_succ_lt hot21_61) ?_
        c0_hfast_nogrp_nobound
        refine wp_ld32_e .watch_vec (by decide) rfl (els_addr_u64_eq hptrL_wv hot21_nat) hmL
          hot21_ok hot21_61 ?_; c0_hfast_nogrp_nobound
        have hooff : (BitVec.setWidth 64 (vsL.watch_vec[2 * ot.toNat]'hot2_ok)).toNat =
            watchOff vsL.watch_vec ot.toNat := by
          simp only [watchOff, lit_sw64_toNat, List.getElem?_eq_getElem hot2_ok, Option.getD_some]
        have hosz : (BitVec.setWidth 64 (vsL.watch_vec[2 * ot.toNat + 1]'hot21_ok)).toNat =
            watchSize vsL.watch_vec ot.toNat := by
          simp only [watchSize, lit_sw64_toNat, List.getElem?_eq_getElem hot21_ok, Option.getD_some]
        have hsuf1 : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
            vsL.watch_stk l.toNat (off.toNat + (pi + 1).toNat) (sz.toNat - (pi + 1).toNat) :=
          denseWatchSliceOk_cast (by rw [hpi1, Nat.add_assoc]) (by rw [hpi1, Nat.sub_sub]) hrest
        exact elsLit_op_scan_push_wp hPush (pi' := pi + 1) stL hl_lt hrl_lt hrl_ne_l heqv_l_rl
          hot_ltL hent0 hoffL hszL (by dsimp only; exact hooff) (by dsimp only; exact hosz)
          (hpi1 ▸ Nat.le_succ_of_le hqp) (hpi1 ▸ hpi_lt) hpre hsuf1 hdef hscrT hmL hJstep
          (fun wP dn' off' h' vs' m' inv' => hJout wP dn' off' qi h' vs' m' inv')

/-! ## 5. Main Proof (`kissat_sweep_substitute_literal_wp`) -/

private theorem elsLit_top_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {l rl : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Expr Val Cont [.bool]} (hb0 : SweepHdrBounds h0) (hinvW0 : SweepDenseInvW F0 F_cur h0 vs0)
    (hlen0 : ArrLensOk h0 sweepElsArArrs vs0)
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat) (hrl_lt : rl.toNat < 2 * h0.cur_vars.toNat)
    (hm : (Eq (h0.At hp) ⋆ ArrSet h0 sweepElsArArrs vs0 ⋆ R) m)
    (hQ : ElsLitPostQ F0 F_cur hp h0 vs0 R Q) (hCont : ∀ (dcap off0 sz : BitVec 64),
      dcap.toNat ≤ 1280 → dcap.toNat ≤ h0.scratch_cap.toNat →
      off0.toNat = watchOff vs0.watch_vec l.toNat → sz.toNat = watchSize vs0.watch_vec l.toNat →
      wp Γ Q X (cont (h0.cur_vars <<< 1#64) h0.values h0.watch_vec h0.watch_stk
        h0.scratch_buf dcap off0 sz) m) : wp Γ Q X (elsLitTopSub hp l rl cont) m := by
  have hCB : True ∧ _ := ⟨trivial, hCont⟩; clear hCont
  have hQB : True ∧ _ := ⟨trivial, hQ⟩; clear hQ
  have hcv_le := hb0.dense.cur_vars_le
  have hva_len : vs0.values.length = 2 * h0.max_vars.toNat := hlen0 .values (by decide)
  have hwv_len : vs0.watch_vec.length = 4 * h0.max_vars.toNat := hlen0 .watch_vec (by decide)
  have st0_full : ElsState F0 F_cur (2 * h0.cur_vars.toNat) h0 vs0 h0 vs0 :=
    ⟨SweepDenseFrame.refl hinvW0.cur_level_zero, rfl, rfl, hb0,
     sweepDenseInvW_to_exceptL hinvW0 (2 * h0.cur_vars.toNat), hlen0,
     fun _ _ => rfl, rfl, rfl, fun _ _ _ _ => rfl, rfl⟩
  unfold elsLitTopSub; c0_hfast_nogrp_nobound
  refine wp_ld_hdr64_e (off := 776) (by decide) (FullHdr.slice_cur_vars h0) hm ?_
  c0_hfast_nogrp_nobound
  refine wp_ld_hdr64_e (off := 64) (by decide) (FullHdr.slice_values h0) hm ?_
  c0_hfast_nogrp_nobound
  refine wp_join_state0 (fun (_ : Unit) mj => mj = m) ?_ ?_
  · rintro _ _ mj hmj; subst mj; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    refine wp_ld_hdr64_e (off := 1024) (by decide) (FullHdr.slice_inconsistent h0) hm ?_
    c0_hfast_nogrp_nobound
    refine elsLit_ret st0_full (fun _ _ => rfl) (fun hf => ?_) hm hQB.2
    have hne : h0.inconsistent ≠ 0#64 := by intro h0i; rw [h0i] at hf; simp at hf
    exact ⟨sweepDenseInvExceptL_unsat_of_inconsistent st0_full.inv hne, hne⟩
  · intro _ hJret; c0_hfast_nogrp_nobound
    refine wp_ld_hdr64_e (off := 1024) (by decide) (FullHdr.slice_inconsistent h0) hm ?_
    c0_hfast_nogrp_nobound
    · exact hJret () m rfl
    · exact hJret () m rfl
    · exact hJret () m rfl
    · refine wp_ld8_e rfl hm (Proofs.Common.bv32_setWidth64_toNat l)
        (hva_len.symm ▸ Nat.lt_of_lt_of_le hl_lt (Nat.mul_le_mul_left 2 hcv_le)) ?_
      c0_hfast_nogrp_nobound
      · exact hJret () m rfl
      · refine wp_ld8_e rfl hm (Proofs.Common.bv32_setWidth64_toNat rl)
          (hva_len.symm ▸ Nat.lt_of_lt_of_le hrl_lt (Nat.mul_le_mul_left 2 hcv_le)) ?_
        c0_hfast_nogrp_nobound
        · exact hJret () m rfl
        · refine wp_ld_hdr64_e (off := 104) (by decide) (FullHdr.slice_watch_vec h0) hm ?_
          c0_hfast_nogrp_nobound
          refine wp_ld_hdr64_e (off := 120) (by decide) (FullHdr.slice_watch_stk h0) hm ?_
          c0_hfast_nogrp_nobound
          refine wp_ld_hdr64_e (off := 920) (by decide) (FullHdr.slice_scratch_buf h0) hm ?_
          c0_hfast_nogrp_nobound
          refine wp_ld_hdr64_e (off := 928) (by decide) (FullHdr.slice_scratch_cap h0) hm ?_
          c0_hfast_nogrp_nobound
          refine wp_call_of_spec _ _ (hMaxV (h0.scratch_cap, ()) m _ X ?_)
          unfold kittenMaxVarsSpec; dsimp only; c0_hfast_nogrp_nobound
          refine wp_join_state1 (t := i64) (fun dcap : BitVec 64 => dcap)
            (fun dcap mj => mj = m ∧ dcap.toNat ≤ 1280 ∧ dcap.toNat ≤ h0.scratch_cap.toNat) ?_ ?_
          · rintro _ dcap mj ⟨hmj, hdcap_le, hdcap_scr⟩; subst mj
            rw [Blocks.get_here]; dsimp only; c0_hfast_nogrp_nobound
            have hl21 : 2 * l.toNat + 1 < vs0.watch_vec.length :=
              hwv_len.symm ▸ lit_2l1_lt hl_lt hcv_le
            have hl2 : 2 * l.toNat < vs0.watch_vec.length := Nat.lt_of_succ_lt hl21
            have hl21_61 : 2 * l.toNat + 1 < 2 ^ 61 :=
              lit_lt61_mv (hwv_len ▸ hl21) hb0.dense.max_vars_lt
            refine wp_ld32_e .watch_vec (by decide) rfl
              (els_addr_u64 h0.watch_vec _ (els_bv64_shl1_toNat l)) hm hl2
              (Nat.lt_of_succ_lt hl21_61) ?_
            c0_hfast_nogrp_nobound
            refine wp_ld32_e .watch_vec (by decide) rfl
              (els_addr_u64 h0.watch_vec _ (els_bv64_shl1_add1_toNat l)) hm hl21 hl21_61 ?_
            c0_hfast_nogrp_nobound
            let off0 := BitVec.setWidth 64 (vs0.watch_vec[2 * l.toNat]'hl2)
            let sz := BitVec.setWidth 64 (vs0.watch_vec[2 * l.toNat + 1]'hl21)
            have hoff0 : off0.toNat = watchOff vs0.watch_vec l.toNat := by
              simp only [off0, watchOff, lit_sw64_toNat, List.getElem?_eq_getElem hl2,
                Option.getD_some]
            have hsz_eq0 : sz.toNat = watchSize vs0.watch_vec l.toNat := by
              simp only [sz, watchSize, lit_sw64_toNat, List.getElem?_eq_getElem hl21,
                Option.getD_some]
            exact hCB.2 dcap off0 sz hdcap_le hdcap_scr hoff0 hsz_eq0
          · intro _ hJdcap; c0_hfast_nogrp_nobound
            · have hpos : 0 < (BitVec.setWidth 32 (BitVec.ofNat 64
                  (kittenMaxVars h0.scratch_cap.toNat))).toNat := by assumption
              have hnz : kittenMaxVars h0.scratch_cap.toNat ≠ 0 := by
                intro h0k; rw [h0k] at hpos; simp at hpos
              have hge : kittenMinScr ≤ h0.scratch_cap.toNat := by
                unfold kittenMaxVars at hnz
                by_cases hlt : h0.scratch_cap.toNat < kittenMinScr
                · simp only [hlt, ↓reduceIte] at hnz; exact absurd rfl hnz
                · exact Nat.not_lt.mp hlt
              exact hJdcap 1280#64 m ⟨rfl, by decide,
                Nat.le_trans (by decide : (1280#64 : BitVec 64).toNat ≤ kittenMinScr) hge⟩
            · exact hJdcap 0#64 m ⟨rfl, by decide, Nat.zero_le _⟩
private theorem elsLit_step_join_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {Jloop Jout : Cont [i64, i64, i64, i64, i64]}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hL : FullHdr}
    {vs0 vsL : ArrVals} {l rl w0 : BitVec 32} {dcap sz dn off pi qi : BitVec 64}
    {R : Mem 64 → Prop} {mL : Mem 64}
    {kBin : Tup Cont [[i64, i64, i64, i64, i64]] → Val i32 → Expr Val Cont [.bool]}
    {kOcc : Tup Cont [[i64, i64, i64, i64, i64]] → Val i32 → Val i64 → Expr Val Cont [.bool]}
    (stL : ElsState F0 F_cur l.toNat h0 vs0 hL vsL) (hl_lt : l.toNat < 2 * h0.cur_vars.toNat)
    (hoffL : off.toNat = watchOff vsL.watch_vec l.toNat)
    (hszL : sz.toNat = watchSize vsL.watch_vec l.toNat)
    (_hqp : qi.toNat ≤ pi.toNat) (hpi_lt : pi.toNat < sz.toNat)
    (hsuf : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
      l.toNat (off.toNat + pi.toNat) (sz.toNat - pi.toNat))
    (hw0_eq : vsL.watch_stk[off.toNat + pi.toNat]? = some w0)
    (hmL : (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs vsL ⋆ R) mL)
    (hJloop : ∀ wP dn' off' pi' qi' h' vs' m', pi.toNat < pi'.toNat →
      ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' pi' qi' h' vs' m' →
      Jloop (wP, dn', off', pi', qi', ()) m') (hkBin : ∀ (Jstep : Cont [i64, i64, i64, i64, i64]),
      DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
        l.toNat (off.toNat + pi.toNat + 1) (sz.toNat - pi.toNat - 1) →
      (w0 &&& 0x80000000#32) ≠ 0#32 → w0 ≠ 0xFFFFFFFF#32 →
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * hL.cur_vars.toNat →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [l.toNat, (w0 &&& 0x7FFFFFFF#32).toNat]) →
      (∀ wP dn' off' h' vs' m',
        ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' (pi + 1) qi h' vs' m' →
        Jstep (wP, dn', off', pi + 1, qi, ()) m') →
      wp Γ Q X (kBin (Jstep, ()) (w0 &&& 0x7FFFFFFF#32)) mL)
    (hkOcc : ∀ (Jstep : Cont [i64, i64, i64, i64, i64]) (cr : BitVec 32), pi.toNat + 2 ≤ sz.toNat →
      DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
        l.toNat (off.toNat + pi.toNat + 2) (sz.toNat - pi.toNat - 2) →
      (w0 &&& 0x80000000#32) = 0#32 → 3 ≤ w0.toNat → cr.toNat < 0x80000000 →
      cr.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat →
      (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs vsL ⋆ R) mL → (∀ wP dn' off' h' vs' m',
        ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' (pi + 1 + 1) qi h' vs' m' →
        Jstep (wP, dn', off', pi + 1 + 1, qi, ()) m') →
      wp Γ Q X (kOcc (Jstep, ()) cr (pi + 1 + 1)) mL) :
    wp Γ Q X (elsLitStepJoinSlice sz (Jout, ()) (Jloop, ()) h0.watch_stk dn off qi w0 (pi + 1)
      kBin kOcc) mL := by
  have hkBB : True ∧ _ := ⟨trivial, hkBin⟩; clear hkBin
  have hkOB : True ∧ _ := ⟨trivial, hkOcc⟩; clear hkOcc
  have hptrL_ws : h0.watch_stk = hL.watch_stk :=
    (congrArg FullHdrCfg.watch_stk stL.frame.hdr.cfg).symm
  have hl_ltL : l.toNat < 2 * hL.cur_vars.toNat := by rw [stL.cur_vars]; exact hl_lt
  have hwcapL := stL.bounds.dense.wcap_lt; unfold dimacsBound at hwcapL
  have hwl_leL := stL.bounds.dense.wlen_le
  have hwsL_len : vsL.watch_stk.length = hL.wcap.toNat := stL.lens .watch_stk (by decide)
  have hbdL := stL.inv.watches.layout.bounds l.toNat hl_ltL
  have hbdL_cap : off.toNat + sz.toNat ≤ hL.wcap.toNat :=
    Nat.le_trans (hoffL.symm ▸ hszL.symm ▸ hbdL) hwl_leL
  have hszL_cap : sz.toNat ≤ hL.wcap.toNat := Nat.le_trans (Nat.le_add_left _ _) hbdL_cap
  have hpi1 : (pi + 1).toNat = pi.toNat + 1 := lit_bv64_add hpi_lt hszL_cap hwcapL
  unfold elsLitStepJoinSlice
  refine wp_join_state (ts := [i64, i64, i64, i64, i64])
    (proj := fun s : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
        BitVec 64 × FullHdr × ArrVals =>
      (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()))
    (fun (wP, dn', off', pi', qi', h', vs') m' =>
      pi.toNat < pi'.toNat ∧
      ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' pi' qi' h' vs' m') ?_ ?_
  · rintro _ ⟨wP, dn', off', pi', qi', h', vs'⟩ m' ⟨hprog, inv'⟩
    rw [Blocks.get_here]; dsimp only; exact hJloop wP dn' off' pi' qi' h' vs' m' hprog inv'
  · intro Jstep hJstep; c0_hfast_nogrp_nobound
    · have hbin_w0 : (w0 &&& 0x80000000#32) ≠ 0#32 := by assumption
      generalize hrem : sz.toNat - pi.toNat = rem at hsuf
      cases hsuf with
      | empty => exact absurd (Nat.sub_pos_of_lt hpi_lt) (hrem ▸ Nat.lt_irrefl 0)
      | occ hget0 _ hnb =>
        rw [hw0_eq] at hget0; cases hget0; exact absurd hnb hbin_w0
      | bin hget0 hbin0 hne_s0 hpay0 hent0 hrest0 =>
        rw [hw0_eq] at hget0; cases hget0
        exact hkBB.2 Jstep (denseWatchSliceOk_cast rfl (by rw [hrem, Nat.add_sub_cancel]) hrest0)
          hbin0 hne_s0 hpay0 hent0
          (fun wP dn' off' h' vs' m' inv' =>
            hJstep (wP, dn', off', pi + 1, qi, h', vs') m' ⟨hpi1 ▸ Nat.lt_succ_self _, inv'⟩)
    · have hnb_w0 : (w0 &&& 0x80000000#32) = 0#32 := by assumption
      have hge : sz.toNat ≤ (pi + 1).toNat := by
        have h : sz.toNat ≤ (pi.toNat + (1#64).toNat) % 2 ^ 64 := by assumption
        rwa [← BitVec.toNat_add] at h
      generalize hrem : sz.toNat - pi.toNat = rem at hsuf
      cases hsuf with
      | empty => exact absurd (Nat.sub_pos_of_lt hpi_lt) (hrem ▸ Nat.lt_irrefl 0)
      | bin hget0 hbin0 =>
        rw [hw0_eq] at hget0; cases hget0; exact absurd hnb_w0 hbin0
      | occ =>
        rw [hpi1] at hge
        have h1 : sz.toNat - pi.toNat ≤ 1 := Nat.sub_le_of_le_add (Nat.add_comm _ 1 ▸ hge)
        rw [hrem] at h1
        exact absurd h1
          (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_left 2 _)))
    · have hnb_w0 : (w0 &&& 0x80000000#32) = 0#32 := by assumption
      generalize hrem : sz.toNat - pi.toNat = rem at hsuf
      cases hsuf with
      | empty => exact absurd (Nat.sub_pos_of_lt hpi_lt) (hrem ▸ Nat.lt_irrefl 0)
      | bin hget0 hbin0 =>
        rw [hw0_eq] at hget0; cases hget0; exact absurd hnb_w0 hbin0
      | occ hget0 hget1 hnb0 hsz30 hcr_lt0 hcr_ref0 hrest2 =>
        rw [hw0_eq] at hget0; cases hget0
        have hpi2_le : pi.toNat + 2 ≤ sz.toNat := by
          have h := Nat.add_sub_of_le (Nat.le_of_lt hpi_lt)
          rw [hrem, ← Nat.add_assoc, Nat.add_right_comm] at h; exact h ▸ Nat.le_add_right _ _
        have hpi1_lt : pi.toNat + 1 < sz.toNat := Nat.lt_of_succ_le hpi2_le
        have hpi2 : (pi + 1 + 1).toNat = pi.toNat + 2 := by
          have h1 : (pi + 1).toNat + 1 ≤ sz.toNat := hpi1.symm ▸ hpi1_lt
          have h := lit_bv64_add (k := 1) h1 hszL_cap hwcapL; rwa [hpi1] at h
        have hidx1 : off.toNat + pi.toNat + 1 < vsL.watch_stk.length := by
          rw [hwsL_len, Nat.add_assoc]
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpi1_lt _) hbdL_cap
        have hop1 : (off + (pi + 1)).toNat = off.toNat + pi.toNat + 1 := by
          have h := lit_bv64_add2 (a := off) (b := pi + 1)
            (hpi1.symm ▸ Nat.add_le_add_left (Nat.le_of_lt hpi1_lt) _) hbdL_cap hwcapL
          rwa [hpi1, ← Nat.add_assoc] at h
        refine wp_ld32_e .watch_stk (by decide) rfl (els_addr_u64_eq hptrL_ws hop1) hmL hidx1
          (lit_lt61_cap (hwsL_len ▸ hidx1) hwcapL) ?_; c0_hfast_nogrp_nobound
        let cr := vsL.watch_stk[off.toNat + pi.toNat + 1]'hidx1
        have hcr_eq : vsL.watch_stk[off.toNat + pi.toNat + 1]? = some cr :=
          List.getElem?_eq_getElem hidx1
        rw [hcr_eq] at hget1; have hcr_val := Option.some.inj hget1
        rw [← hcr_val] at hcr_lt0 hcr_ref0
        exact hkOB.2 Jstep cr hpi2_le
          (denseWatchSliceOk_cast rfl (by rw [hrem, Nat.add_sub_cancel]) hrest2)
          hnb0 hsz30 hcr_lt0 hcr_ref0 hmL
          (fun wP dn' off' h' vs' m' inv' =>
            hJstep (wP, dn', off', pi + 1 + 1, qi, h', vs') m'
              ⟨hpi2 ▸ Nat.lt_succ_of_lt (Nat.lt_succ_self _), inv'⟩)
private theorem elsLit_root_slice_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {l rl : BitVec 32} {dcap off0 sz : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {kTail : Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [.bool]}
    {kStep : Tup Cont [[i64, i64, i64, i64, i64]] → Tup Cont [[i64, i64, i64, i64, i64]] →
      Val i64 → Val i64 → Val i64 → Val i64 → Val i32 → Val i64 → Expr Val Cont [.bool]}
    (hb0 : SweepHdrBounds h0) (hinvW0 : SweepDenseInvW F0 F_cur h0 vs0)
    (hlen0 : ArrLensOk h0 sweepElsArArrs vs0) (hl_lt : l.toNat < 2 * h0.cur_vars.toNat)
    (hdcap_le : dcap.toNat ≤ 1280) (hdcap_scr : dcap.toNat ≤ h0.scratch_cap.toNat)
    (hoff0 : off0.toNat = watchOff vs0.watch_vec l.toNat)
    (hsz_eq0 : sz.toNat = watchSize vs0.watch_vec l.toNat)
    (hm : (Eq (h0.At hp) ⋆ ArrSet h0 sweepElsArArrs vs0 ⋆ R) m)
    (hkTail : ∀ wstkP dn pi qi hL vsL mE,
      ElsLitExitInv F0 F_cur hp h0 vs0 l rl dcap sz R wstkP dn pi qi hL vsL mE →
      wp Γ Q X (kTail wstkP dn pi qi) mE) (hkStep : ∀ (Jloop Jout : Cont [i64, i64, i64, i64, i64])
        (dn off pi qi : BitVec 64) (w0 : BitVec 32) (hL : FullHdr) (vsL : ArrVals) (mL : Mem 64),
      ElsState F0 F_cur l.toNat h0 vs0 hL vsL → off.toNat = watchOff vsL.watch_vec l.toNat →
      sz.toNat = watchSize vsL.watch_vec l.toNat → qi.toNat ≤ pi.toNat → pi.toNat < sz.toNat →
      DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
        l.toNat off.toNat qi.toNat →
      DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk
        l.toNat (off.toNat + pi.toNat) (sz.toNat - pi.toNat) →
      vsL.watch_stk[off.toNat + pi.toNat]? = some w0 →
      ElsDefBufOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.scratch_buf
        rl dcap.toNat dn.toNat →
      (∀ idx, 1280 ≤ idx → vsL.scratch_buf[idx]? = vs0.scratch_buf[idx]?) →
      (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs vsL ⋆ R) mL → (∀ wP dn' off' pi' qi' h' vs' m',
        pi.toNat < pi'.toNat →
        ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' pi' qi' h' vs' m' →
        Jloop (wP, dn', off', pi', qi', ()) m') → (∀ wP dn' off' pi' qi' h' vs' m',
        ElsLitExitInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' pi' qi' h' vs' m' →
        Jout (wP, dn', off', pi', qi', ()) m') →
      wp Γ Q X (kStep (Jout, ()) (Jloop, ()) h0.watch_stk dn off qi w0 (pi + 1)) mL) :
    wp Γ Q X (elsLitRootSlice hp h0.watch_stk off0 sz kTail kStep) m := by
  have hkTB : True ∧ _ := ⟨trivial, hkTail⟩; clear hkTail
  have hkSB : True ∧ _ := ⟨trivial, hkStep⟩; clear hkStep
  have hscr_len : vs0.scratch_buf.length = h0.scratch_cap.toNat := hlen0 .scratch_buf (by decide)
  have st0 : ElsState F0 F_cur l.toNat h0 vs0 h0 vs0 :=
    ⟨SweepDenseFrame.refl hinvW0.cur_level_zero, rfl, rfl, hb0,
     sweepDenseInvW_to_exceptL hinvW0 l.toNat, hlen0,
     fun _ _ => rfl, rfl, rfl, fun _ _ _ _ => rfl, rfl⟩
  unfold elsLitRootSlice
  refine wp_join_state (ts := [i64, i64, i64, i64, i64])
    (proj := fun s : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
        BitVec 64 × FullHdr × ArrVals =>
      (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()))
    (fun (wstkP, dn, _, pi, qi, hL, vsL) mE =>
      ElsLitExitInv F0 F_cur hp h0 vs0 l rl dcap sz R wstkP dn pi qi hL vsL mE) ?_ ?_
  · rintro _ ⟨wstkP, dn, _, pi, qi, hL, vsL⟩ mE inv
    rw [Blocks.get_here]; dsimp only; exact hkTB.2 wstkP dn pi qi hL vsL mE inv
  · intro Jout hJout
    have hinv0_slice : DenseWatchSliceOk F_cur h0.cur_vars.toNat
        h0.arena_len.toNat vs0.arena vs0.watch_stk l.toNat
        (watchOff vs0.watch_vec l.toNat) (watchSize vs0.watch_vec l.toNat) := by
      have hmw := hinvW0.witness.watches
      simp only [ModeWatchesInv, hinvW0.dense_nz, ↓reduceIte] at hmw; exact hmw.slices l.toNat hl_lt
    refine wp_while_state (ts := [i64, i64, i64, i64, i64])
      (proj := fun s : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
          BitVec 64 × FullHdr × ArrVals =>
        (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ())) (fun s => sz.toNat - s.2.2.2.1.toNat)
      (fun (wstkP, dn, off, pi, qi, hL, vsL) mL =>
        ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wstkP dn off pi qi hL vsL mL) ?_ ?_
    · intro _ hJloop; c0_hfast_nogrp_nobound
      have hsuf0 : DenseWatchSliceOk F_cur h0.cur_vars.toNat
          h0.arena_len.toNat vs0.arena vs0.watch_stk l.toNat (off0.toNat + (0#64 : BitVec 64).toNat)
          (sz.toNat - (0#64 : BitVec 64).toNat) := by
        have h1 : DenseWatchSliceOk F_cur h0.cur_vars.toNat
            h0.arena_len.toNat vs0.arena vs0.watch_stk l.toNat off0.toNat sz.toNat := by
          rw [hoff0, hsz_eq0]; exact hinv0_slice
        exact denseWatchSliceOk_cast (by simp) (by simp) h1
      exact hJloop (h0.watch_stk, 0#64, off0, 0#64, 0#64, h0, vs0) m
        ⟨rfl, st0, hoff0, hsz_eq0, Nat.le_refl _, Nat.zero_le _, .empty, hsuf0,
         elsDefBufOk_init hdcap_le (by rw [hscr_len]; exact hdcap_scr), (fun _ _ => rfl), hm⟩
    · rintro Jloop ⟨wstkP, dn, off, pi, qi, hL, vsL⟩ mL inv hJloop
      rw [Blocks.get_here]; dsimp only
      rcases inv with ⟨rfl, stL, hoffL, hszL, hqp, hps, hpre, hsuf, hdef, hscrT, hmL⟩
      have hptrL_ws : h0.watch_stk = hL.watch_stk :=
        (congrArg FullHdrCfg.watch_stk stL.frame.hdr.cfg).symm
      have hl_ltL : l.toNat < 2 * hL.cur_vars.toNat := by rw [stL.cur_vars]; exact hl_lt
      have hwcapL := stL.bounds.dense.wcap_lt; unfold dimacsBound at hwcapL
      have hwl_leL := stL.bounds.dense.wlen_le
      have hwsL_len : vsL.watch_stk.length = hL.wcap.toNat := stL.lens .watch_stk (by decide)
      have hbdL := stL.inv.watches.layout.bounds l.toNat hl_ltL
      have hExit := hJout (h0.watch_stk, dn, off, pi, qi, hL, vsL) mL
        ⟨rfl, stL, hszL, hqp, hps, hoffL ▸ hpre, hoffL ▸ hsuf, hdef, hscrT, hmL⟩
      c0_hfast_nogrp_nobound
      · have hpi_lt : pi.toNat < sz.toNat := by assumption
        refine wp_ld_hdr64_e (off := 760) (by decide) (FullHdr.slice_oom hL) hmL ?_
        c0_hfast_nogrp_nobound
        · refine wp_ld_hdr64_e (off := 1024) (by decide) (FullHdr.slice_inconsistent hL) hmL ?_
          c0_hfast_nogrp_nobound
          · have hbdL_cap : off.toNat + sz.toNat ≤ hL.wcap.toNat :=
              Nat.le_trans (hoffL.symm ▸ hszL.symm ▸ hbdL) hwl_leL
            have hidx0 : off.toNat + pi.toNat < vsL.watch_stk.length :=
              hwsL_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpi_lt _) hbdL_cap
            have hopi : (off + pi).toNat = off.toNat + pi.toNat :=
              lit_bv64_add2 (Nat.add_le_add_left (Nat.le_of_lt hpi_lt) _) hbdL_cap hwcapL
            refine wp_ld32_e .watch_stk (by decide) rfl (els_addr_u64_eq hptrL_ws hopi) hmL hidx0
              (lit_lt61_cap (hwsL_len ▸ hidx0) hwcapL) ?_; c0_hfast_nogrp_nobound
            exact hkSB.2 Jloop Jout dn off pi qi (vsL.watch_stk[off.toNat + pi.toNat]'hidx0)
              hL vsL mL stL hoffL hszL hqp hpi_lt hpre hsuf (List.getElem?_eq_getElem hidx0)
              hdef hscrT hmL
              (fun wP dn' off' pi' qi' h' vs' m' hprog inv' =>
                hJloop (wP, dn', off', pi', qi', h', vs') m' (lit_sub_lt_sub hprog inv'.pi_le) inv')
              (fun wP dn' off' pi' qi' h' vs' m' inv' =>
                hJout (wP, dn', off', pi', qi', h', vs') m' inv')
          · exact hExit
        · exact hExit
      · exact hExit

public theorem kissat_sweep_substitute_literal_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hUnit : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hElsAr : Γ.Has "kissat_sweep_substitute_arena" sweepElsArSpec) :
    ∀ args m Q X, sweepElsLitSpec args m Q X →
      Func.wp Γ kissat_sweep_substitute_literal_body args m Q X := by
  rintro ⟨hp, l, rl, ⟨⟩⟩ m Q X
    ⟨h0, F0, F_cur, vs0, R, hb0, hinvW0, hlen0, hl_lt, hrl_lt, hneq_var, heqv_l_rl, hm0, hQ⟩
  have hrl_ne_l : rl.toNat ≠ l.toNat := lit_ne_of_div2_ne hneq_var; rw [Func.wp, elsLit_body_eq]
  refine elsLit_top_wp hMaxV hb0 hinvW0 hlen0 hl_lt hrl_lt hm0 hQ
    fun dcap off0 sz hdcap_le hdcap_scr hoff0 hsz_eq0 => ?_
  rw [elsLit_root_eq]
  refine elsLit_root_slice_wp (rl := rl) hb0 hinvW0 hlen0 hl_lt hdcap_le hdcap_scr hoff0 hsz_eq0
    hm0 ?_ ?_
  · rintro wstkP dn pi qi hL vsL mE ⟨rfl, stL, hszL, hqp, hps, hpre, hsuf, hdef, hscrT, hmE⟩
    exact elsLit_tail_flush_wp hPush stL hl_lt hrl_lt hszL hqp hps hpre hsuf hdef hscrT hmE hQ
  · intro Jloop Jout dn off pi qi w0 hL vsL mL stL hoffL hszL hqp hpi_lt hpre hsuf hw0_eq
      hdef hscrT hmL hJloop hJout
    rw [elsLitStepJoinSub_decomp]
    have hbdL := stL.inv.watches.layout.bounds l.toNat (stL.cur_vars.symm ▸ hl_lt)
    have hszL_cap : sz.toNat ≤ hL.wcap.toNat :=
      Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (hszL.symm ▸ hbdL) stL.bounds.dense.wlen_le)
    have hwcapL := stL.bounds.dense.wcap_lt; unfold dimacsBound at hwcapL
    have hpi1 : (pi + 1).toNat = pi.toNat + 1 := lit_bv64_add hpi_lt hszL_cap hwcapL
    refine elsLit_step_join_wp stL hl_lt hoffL hszL hqp hpi_lt hsuf hw0_eq hmL hJloop ?_ ?_
    · intro Jstep hrest hbin0 hne_s0 hpay0 hent0 hJstep
      exact elsLit_bin_branch_wp hUnit hPush stL hl_lt hrl_lt hrl_ne_l heqv_l_rl hoffL hszL hqp
        hpi_lt hpre hrest hbin0 hne_s0 hpay0 hent0 hdef hscrT hmL
        (fun wP dn' off' qi' h' vs' m' inv' =>
          hJloop wP dn' off' (pi + 1) qi' h' vs' m' (hpi1 ▸ Nat.lt_succ_self _) inv') hJstep
        (fun wP dn' off' qi' h' vs' m' inv' =>
          hJout wP dn' off' (pi + 1) qi' h' vs' m' inv')
    · intro Jstep cr hpi2_le hrest2 hnb0 hsz30 hcr_lt0 hcr_ref0 hmL_pk hJstep
      have hpi2 : (pi + 1 + 1).toNat = pi.toNat + 2 := by
        have h1 : (pi + 1).toNat + 1 ≤ sz.toNat := hpi1.symm ▸ Nat.lt_of_succ_le hpi2_le
        have h := lit_bv64_add (k := 1) h1 hszL_cap hwcapL; rwa [hpi1] at h
      exact elsLit_occ_branch_wp hPush hElsAr stL hl_lt hrl_lt hneq_var heqv_l_rl hoffL hszL hqp
        hpi2_le hpre hrest2 hnb0 hsz30 hcr_lt0 hcr_ref0 hdef hscrT hmL_pk
        (fun wP dn' off' qi' h' vs' m' inv' =>
          hJloop wP dn' off' (pi + 1 + 1) qi' h' vs' m'
            (hpi2 ▸ Nat.lt_succ_of_lt (Nat.lt_succ_self _)) inv') hJstep
        (fun wP dn' off' qi' h' vs' m' inv' =>
          hJout wP dn' off' (pi + 1 + 1) qi' h' vs' m' inv')

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
