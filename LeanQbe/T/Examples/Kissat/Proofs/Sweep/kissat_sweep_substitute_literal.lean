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
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Spec.Ref.Sweep

/-!
# WP Soundness Proof for `kissat_sweep_substitute_literal`
(`Proofs.Sweep.kissat_sweep_substitute_literal`)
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
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. Pure Watch-Slice, Deferred-Buffer & Carving Helpers -/

private theorem denseWatchSliceOk_cast {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {l off1 off2 sz1 sz2 : Nat}
    (hoff : off1 = off2) (hsz : sz1 = sz2)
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
      rw [show off + (k' + 1) = off + 1 + k' by omega]
      exact ih k' (by omega)
  | @occ off rem w0 cref hget0 hget1 hnb _ hcr_lt _ _ ih =>
    intro k hk
    cases k with
    | zero =>
      rw [Nat.add_zero, hget0]; intro heq
      have hw : w0 = 0xFFFFFFFF#32 := Option.some.inj heq
      rw [hw] at hnb; cases hnb
    | succ k' =>
      cases k' with
      | zero =>
        rw [hget1]; intro heq
        have hc : cref = 0xFFFFFFFF#32 := Option.some.inj heq
        rw [hc] at hcr_lt
        have : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
        omega
      | succ k'' =>
        rw [show off + (k'' + 2) = off + 2 + k'' by omega]
        exact ih k'' (by omega)

private theorem bv32_ne_sent_of_and_hi_zero {w : BitVec 32} (h : (w &&& 0x80000000#32) = 0#32) :
    w ≠ 0xFFFFFFFF#32 := by
  intro heq; rw [heq] at h; cases h

private theorem bv32_ne_sent_of_lt {x : BitVec 32} (hx : x.toNat < 0x80000000) :
    x ≠ 0xFFFFFFFF#32 := by
  intro heq; rw [heq] at hx
  have : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
  omega

private theorem bv32_and_7fffffff_of_lt_31 {x : BitVec 32} (hx : x.toNat < 0x80000000) :
    (x &&& 0x7FFFFFFF#32) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (x.toNat &&& (2 ^ 31 - 1)) = x.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

private structure ElsDefBufOk (F_cur : List (List Nat)) (cv al : Nat)
    (ar scr : List (BitVec 32)) (rl : BitVec 32) (dcap dn : Nat) : Prop where
  even : dn % 2 = 0
  dn_le : dn ≤ dcap
  dcap_le : dcap ≤ 1280
  dcap_scr : dcap ≤ scr.length
  entries : ∀ j, 2 * j + 1 < dn →
    let d0 := scr[2 * j]?.getD 0#32
    let d1 := scr[2 * j + 1]?.getD 0#32
    ((d0 &&& 0x80000000#32) ≠ 0#32 ∧ d0 ≠ 0xFFFFFFFF#32 ∧
     (d0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
     (cnfOfClauses F_cur).EntailsClause
       (cnfClause [rl.toNat, (d0 &&& 0x7FFFFFFF#32).toNat])) ∨
    ((d0 &&& 0x80000000#32) = 0#32 ∧ d0 ≠ 0xFFFFFFFF#32 ∧ 3 ≤ d0.toNat ∧
     d1.toNat < 0x80000000 ∧ d1 ≠ 0xFFFFFFFF#32 ∧ d1.toNat ∈ arenaClauseRefs ar al)

private theorem elsDefBufOk_init {F_cur : List (List Nat)} {cv al : Nat}
    {ar scr : List (BitVec 32)} {rl : BitVec 32} {dcap : Nat}
    (hle : dcap ≤ 1280) (hscr : dcap ≤ scr.length) :
    ElsDefBufOk F_cur cv al ar scr rl dcap 0 :=
  ⟨by omega, Nat.zero_le _, hle, hscr, fun _ h => by omega⟩

private theorem elsDefBufOk_with_refs {F_cur : List (List Nat)} {cv al al' : Nat}
    {ar ar' scr : List (BitVec 32)} {rl : BitVec 32} {dcap dn : Nat}
    (h : ElsDefBufOk F_cur cv al ar scr rl dcap dn)
    (href : arenaClauseRefs ar' al' = arenaClauseRefs ar al) :
    ElsDefBufOk F_cur cv al' ar' scr rl dcap dn :=
  ⟨h.even, h.dn_le, h.dcap_le, h.dcap_scr, fun j hj =>
    (h.entries j hj).imp_right fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
      ⟨h1, h2, h3, h4, h5, href ▸ h6⟩⟩

private theorem elsDefBufOk_push_bin {F_cur : List (List Nat)} {cv al : Nat}
    {ar scr scr0 : List (BitVec 32)} {rl w0 : BitVec 32} {dcap dn : Nat}
    (h : ElsDefBufOk F_cur cv al ar scr rl dcap dn) (hcap : dn + 2 ≤ dcap)
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hpay_lt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [rl.toNat, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (htail : ∀ idx, 1280 ≤ idx → scr[idx]? = scr0[idx]?) :
    let scr' := (scr.set dn w0).set (dn + 1) 0#32
    ElsDefBufOk F_cur cv al ar scr' rl dcap (dn + 2) ∧
    (∀ idx, 1280 ≤ idx → scr'[idx]? = scr0[idx]?) := by
  intro scr'
  have hev := h.even; have hdl := h.dcap_le; have hds := h.dcap_scr
  refine ⟨⟨by omega, by omega, hdl, by simp [scr']; omega, fun j hj => ?_⟩, fun idx hidx => ?_⟩
  · by_cases hje : 2 * j = dn
    · left
      have h0 : scr'[2 * j]?.getD 0#32 = w0 := by
        dsimp only [scr']
        rw [List.getElem?_set_ne (by omega), hje, List.getElem?_set_self (by omega),
          Option.getD_some]
      simpa only [h0] using ⟨hbin, hne, hpay_lt, hent⟩
    · have hj_lt : 2 * j + 1 < dn := by omega
      have h0 : scr'[2 * j]?.getD 0#32 = scr[2 * j]?.getD 0#32 := by
        dsimp only [scr']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      have h1 : scr'[2 * j + 1]?.getD 0#32 = scr[2 * j + 1]?.getD 0#32 := by
        dsimp only [scr']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      simpa only [h0, h1] using h.entries j hj_lt
  · dsimp only [scr']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact htail idx hidx

private theorem elsDefBufOk_push_occ {F_cur : List (List Nat)} {cv al : Nat}
    {ar scr scr0 : List (BitVec 32)} {rl w0 cr : BitVec 32} {dcap dn : Nat}
    (h : ElsDefBufOk F_cur cv al ar scr rl dcap dn) (hcap : dn + 2 ≤ dcap)
    (hnb : (w0 &&& 0x80000000#32) = 0#32) (hne : w0 ≠ 0xFFFFFFFF#32) (h3 : 3 ≤ w0.toNat)
    (hcr_lt : cr.toNat < 0x80000000) (hcr_ne : cr ≠ 0xFFFFFFFF#32)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs ar al)
    (htail : ∀ idx, 1280 ≤ idx → scr[idx]? = scr0[idx]?) :
    let scr' := (scr.set dn w0).set (dn + 1) cr
    ElsDefBufOk F_cur cv al ar scr' rl dcap (dn + 2) ∧
    (∀ idx, 1280 ≤ idx → scr'[idx]? = scr0[idx]?) := by
  intro scr'
  have hev := h.even; have hdl := h.dcap_le; have hds := h.dcap_scr
  refine ⟨⟨by omega, by omega, hdl, by simp [scr']; omega, fun j hj => ?_⟩, fun idx hidx => ?_⟩
  · by_cases hje : 2 * j = dn
    · right
      have h0 : scr'[2 * j]?.getD 0#32 = w0 := by
        dsimp only [scr']
        rw [List.getElem?_set_ne (by omega), hje, List.getElem?_set_self (by omega),
          Option.getD_some]
      have h1 : scr'[2 * j + 1]?.getD 0#32 = cr := by
        dsimp only [scr']
        rw [show 2 * j + 1 = dn + 1 by omega, List.getElem?_set_self (by simp; omega),
          Option.getD_some]
      simpa only [h0, h1] using ⟨hnb, hne, h3, hcr_lt, hcr_ne, hcr_ref⟩
    · have hj_lt : 2 * j + 1 < dn := by omega
      have h0 : scr'[2 * j]?.getD 0#32 = scr[2 * j]?.getD 0#32 := by
        dsimp only [scr']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      have h1 : scr'[2 * j + 1]?.getD 0#32 = scr[2 * j + 1]?.getD 0#32 := by
        dsimp only [scr']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      simpa only [h0, h1] using h.entries j hj_lt
  · dsimp only [scr']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact htail idx hidx

private theorem elsLit_finish_compact {F0 : CNF Nat} {F_cur : List (List Nat)} {l : BitVec 32}
    {h0 hL : FullHdr} {vs0 vsL : ArrVals} (st : ElsState F0 F_cur l.toNat h0 vs0 hL vsL)
    (hl_lt : l.toNat < 2 * hL.cur_vars.toNat) {qi' : Nat}
    (hqi_le : qi' ≤ watchSize vsL.watch_vec l.toNat) {wstkF : List (BitVec 32)}
    (hws_len : wstkF.length = hL.wcap.toNat)
    (hout : ∀ idx, idx < watchOff vsL.watch_vec l.toNat ∨
      watchOff vsL.watch_vec l.toNat + watchSize vsL.watch_vec l.toNat ≤ idx →
      wstkF[idx]? = vsL.watch_stk[idx]?)
    (hslF : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena wstkF l.toNat
      (watchOff vsL.watch_vec l.toNat) qi')
    (wu' : BitVec 64) :
    let wvecF := vsL.watch_vec.set (2 * l.toNat + 1) (BitVec.ofNat 32 qi')
    let hF := hL.set_wusable wu'
    let vsF := { vsL with watch_vec := wvecF, watch_stk := wstkF }
    ElsState F0 F_cur (2 * h0.cur_vars.toNat) h0 vs0 hF vsF := by
  intro wvecF hF vsF
  have hcv_le := st.bounds.dense.cur_vars_le
  have hmv := st.bounds.dense.max_vars_lt; unfold dimacsBound at hmv
  have hwcap := st.bounds.dense.wcap_lt; unfold dimacsBound at hwcap
  have hwl_le := st.bounds.dense.wlen_le
  have hwv_len : vsL.watch_vec.length = 4 * hL.max_vars.toNat := st.lens .watch_vec (by decide)
  have hbd_l := st.inv.watches.layout.bounds l.toNat hl_lt
  have hqi_lt32 : qi' < 2 ^ 32 := by omega
  have hoff_eq : ∀ j, watchOff wvecF j = watchOff vsL.watch_vec j := fun j => by
    unfold watchOff; dsimp only [wvecF]
    rw [List.getElem?_set_ne (by omega)]
  have hsz_self : watchSize wvecF l.toNat = qi' := by
    unfold watchSize; dsimp only [wvecF]
    rw [List.getElem?_set_self (by omega), Option.getD_some, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hqi_lt32
  have hsz_other : ∀ j, j ≠ l.toNat → watchSize wvecF j = watchSize vsL.watch_vec j :=
    fun j hne => by
      unfold watchSize; dsimp only [wvecF]
      rw [List.getElem?_set_ne (by omega)]
  have hlayF : WatchStackLayout hF.cur_vars.toNat hF.wlen.toNat wvecF wstkF := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [hoff_eq]
      by_cases hjl : j = l.toNat
      · subst hjl; rw [hsz_self]; change watchOff vsL.watch_vec l.toNat + qi' ≤ hL.wlen.toNat; omega
      · rw [hsz_other j hjl]; exact st.inv.watches.layout.bounds j hj
    · intro j hj hszp
      rw [hoff_eq]
      by_cases hjl : j = l.toNat
      · subst hjl; rw [hsz_self] at hszp
        exact st.inv.watches.layout.pos_off l.toNat hl_lt (by omega)
      · rw [hsz_other j hjl] at hszp
        exact st.inv.watches.layout.pos_off j hj hszp
    · intro i j hi hj hne hszi hszj
      rw [hoff_eq, hoff_eq]
      by_cases hil : i = l.toNat
      · subst hil; rw [hsz_self] at hszi ⊢; rw [hsz_other j (Ne.symm hne)] at hszj ⊢
        have hdisj := st.inv.watches.layout.disjoint l.toNat j hl_lt hj hne (by omega) hszj
        omega
      · by_cases hjl : j = l.toNat
        · subst hjl; rw [hsz_other i hil] at hszi ⊢; rw [hsz_self] at hszj ⊢
          have hdisj := st.inv.watches.layout.disjoint i l.toNat hi hl_lt hne hszi (by omega)
          omega
        · rw [hsz_other i hil] at hszi; rw [hsz_other j hjl] at hszj
          rw [hsz_other i hil, hsz_other j hjl]
          exact st.inv.watches.layout.disjoint i j hi hj hne hszi hszj
    · intro j hj k hk
      rw [hoff_eq]
      by_cases hjl : j = l.toNat
      · subst hjl; rw [hsz_self] at hk
        exact denseWatchSliceOk_no_sentinel hslF k hk
      · rw [hsz_other j hjl] at hk
        by_cases hsz0 : watchSize vsL.watch_vec l.toNat = 0
        · rw [hout (watchOff vsL.watch_vec j + k) (by omega)]
          exact st.inv.watches.layout.no_sentinel j hj k hk
        · have hdisj := st.inv.watches.layout.disjoint j l.toNat hj hl_lt hjl (by omega) (by omega)
          rw [hout (watchOff vsL.watch_vec j + k) (by omega)]
          exact st.inv.watches.layout.no_sentinel j hj k hk
  have hinv_el : SweepDenseInvExceptL F0 F_cur hF vsF l.toNat :=
    { trail_ok := clauseTrailOk_congr st.inv.trail_ok rfl rfl rfl
        st.inv.trail_ok.inconsistent_sound rfl rfl rfl rfl rfl rfl
      cur_level_zero := st.inv.cur_level_zero
      arena := st.inv.arena
      watches := ⟨hlayF, fun j hj hne => by
        dsimp only [vsF]; rw [hoff_eq, hsz_other j hne]
        refine denseWatchSliceOk_relocate (fun k hk => ?_) (st.inv.watches.slices j hj hne)
        by_cases hsz0 : watchSize vsL.watch_vec l.toNat = 0
        · exact hout (watchOff vsL.watch_vec j + k) (by omega)
        · have hdisj := st.inv.watches.layout.disjoint j l.toNat hj hl_lt hne (by omega) (by omega)
          exact hout (watchOff vsL.watch_vec j + k) (by omega)⟩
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
      lens := fun a ha => by
        cases a with
        | watch_vec => change wvecF.length = 4 * hL.max_vars.toNat; simp [wvecF, hwv_len]
        | watch_stk => exact hws_len
        | _ => exact st.lens _ ha
      unowned := fun a ha => by
        cases a <;> first | exact absurd (by decide) ha | exact st.unowned _ ha
      repr_eq := st.repr_eq
      lm_eq := st.lm_eq
      gu_other := st.gu_other
      refs := st.refs }

private theorem elsLit_ret {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 hR : FullHdr} {vs0 vsR : ArrVals} {R : Mem 64 → Prop} {mR : Mem 64}
    {Q : Post [.bool]} {ok : Bool}
    (st : ElsState F0 F_cur (2 * h0.cur_vars.toNat) h0 vs0 hR vsR)
    (hscr : ∀ idx, 1280 ≤ idx → vsR.scratch_buf[idx]? = vs0.scratch_buf[idx]?)
    (hf : ok = false → F0.Unsat ∧ hR.inconsistent ≠ 0#64)
    (hmR : (Eq (hR.At hp) ⋆ ArrSet hR sweepElsArArrs vsR ⋆ R) mR)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SweepDenseFrame h0 h' → h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel →
      SweepHdrBounds h' → SweepDenseInvW F0 F_cur h' vs' → ArrLensOk h' sweepElsArArrs vs' →
      (∀ a : ArrayFieldTag, a ∉ sweepElsArArrs → vs' a = vs0 a) →
      vs'.repr = vs0.repr → vs'.lit_mark = vs0.lit_mark →
      (∀ idx, 1280 ≤ idx → vs'.scratch_buf[idx]? = vs0.scratch_buf[idx]?) →
      (∀ i < 64, i ≠ 24 → i ≠ 25 → vs'.glue_used[i]? = vs0.glue_used[i]?) →
      arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs' ⋆ R) m' → Q (ok, ()) m') :
    Q (ok, ()) mR :=
  hQ ok hR vsR mR st.frame st.cur_vars st.fuel st.bounds
    (sweepDenseInvExceptL_to_denseInvW st.inv (fun h => by rw [st.cur_vars] at h; omega))
    st.lens st.unowned st.repr_eq st.lm_eq hscr st.gu_other st.refs hf hmR

private def elsLitArrs : List ArrayFieldTag := [.values, .watch_vec, .watch_stk, .scratch_buf]
private def elsLitRest : List ArrayFieldTag := sweepElsArArrs.filter (· ∉ elsLitArrs)

private theorem elsLit_carve (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepElsArArrs vs =
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
       array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
       ArrSet h elsLitRest vs) := by
  have hc := ArrSet.carve (h := h) (as := sweepElsArArrs) (vs := vs)
    elsLitArrs (by decide) sweepElsArArrs_nodup (by decide)
  rw [hc]; simp only [elsLitArrs, elsLitRest, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

private theorem elsLit_unpack {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h elsLitRest vs ⋆ R) m := by
  rw [elsLit_carve h vs] at hm; simpa only [sep_assoc] using hm

private theorem elsLit_pack {hp : BitVec 64} {h h' : FullHdr} {vs : ArrVals}
    {wvec wstk scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h.CfgEq h')
    (hm : (Eq (h'.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
      array (t := i32) h.scratch_buf scr ⋆ ArrSet h elsLitRest vs ⋆ R) m) :
    let vs' := { vs with watch_vec := wvec, watch_stk := wstk, scratch_buf := scr }
    (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs' ⋆ R) m := by
  intro vs'
  rw [elsLit_carve h' vs']
  have h1 : h'.values = h.values := congrArg FullHdrCfg.values hcfg
  have h2 : h'.watch_vec = h.watch_vec := congrArg FullHdrCfg.watch_vec hcfg
  have h3 : h'.watch_stk = h.watch_stk := congrArg FullHdrCfg.watch_stk hcfg
  have h4 : h'.scratch_buf = h.scratch_buf := congrArg FullHdrCfg.scratch_buf hcfg
  have hrest : ArrSet h' elsLitRest vs' = ArrSet h elsLitRest vs := by
    rw [ArrSet.congr_hdr hcfg.symm]
    refine ArrSet.congr_vals fun a ha => ?_
    have hnot : a ∉ elsLitArrs := by
      simpa [elsLitRest, List.mem_filter] using (List.mem_filter.mp ha).2
    cases a <;> first | exact absurd (by decide) hnot | rfl
  rw [h1, h2, h3, h4, hrest]; simpa only [vs', sep_assoc] using hm

/-! ## 2. Factored Tail-Compaction & Deferred-Flush Sub-Proof (`elsLit_tail_flush_wp`) -/

private theorem elsLit_call_push_watch_def {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {rl d0 d1 cnt : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (st : ElsState F0 F_cur (2 * h0.cur_vars.toNat) h0 vs0 h vs)
    (hrl_lt : rl.toNat < 2 * h0.cur_vars.toNat)
    (hdef : (cnt = 1#32 ∧ (d0 &&& 0x80000000#32) ≠ 0#32 ∧ d0 ≠ 0xFFFFFFFF#32 ∧
        (d0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause [rl.toNat, (d0 &&& 0x7FFFFFFF#32).toNat])) ∨
      (cnt = 2#32 ∧ (d0 &&& 0x80000000#32) = 0#32 ∧ d0 ≠ 0xFFFFFFFF#32 ∧ 3 ≤ d0.toNat ∧
        d1.toNat < 0x80000000 ∧ d1 ≠ 0xFFFFFFFF#32 ∧
        d1.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m)
    (hk : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElsState F0 F_cur (2 * h0.cur_vars.toNat) h0 vs0 h' vs' →
      vs'.arena = vs.arena → vs'.scratch_buf = vs.scratch_buf →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs' ⋆ R) m' → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
        (Arg.var hp, Arg.var rl, Arg.var d0, Arg.var d1, Arg.var cnt, ()) k) m := by
  have hsub : [.watch_vec, .watch_stk, .wsort] ⊆ sweepElsArArrs := by decide
  have hcarve := ArrSet.carve (h := h) (as := sweepElsArArrs) (vs := vs)
    [.watch_vec, .watch_stk, .wsort] hsub sweepElsArArrs_nodup (by decide)
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hcarve
  rw [hcarve] at hm
  have hne_skip : rl.toNat ≠ 2 * h0.cur_vars.toNat := by omega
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
    sep_cast hm (by ac_rfl), ?_⟩
  intro ok wlen' wusable' wvec' wstk' wsort' m'
  dsimp only; intro hpost hm'
  let h' := (h.set_wlen wlen').set_wusable wusable'
  let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  obtain ⟨hwl', hwv_l', hws_l', hwsrt_l', hlay', hoth, hok_t, hok_f⟩ := hpost
  have hdw' : DenseWatchesExceptL F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat
      vs.arena wvec' wstk' (2 * h0.cur_vars.toNat) := by
    rcases hdef with ⟨rfl, hbin, hne, hpay, hent⟩ | ⟨rfl, hnb, hne, h3, hlt1, _, href1⟩
    · exact denseWatchesExceptL_of_push_bin st.inv.watches hne_skip hlay' hoth
        (fun ht => by
          obtain ⟨h1, _, h2, h3, h4, _⟩ := hok_t ht
          exact ⟨h1, by rw [h2]; rfl, h3, h4⟩)
        hok_f hbin hne hpay hent
    · exact denseWatchesExceptL_of_push_occ st.inv.watches hne_skip hlay' hoth
        (fun ht => by
          obtain ⟨h1, _, h2, h3, h4, h5⟩ := hok_t ht
          exact ⟨h1, by rw [h2]; rfl, h3, h4, h5 rfl⟩)
        hok_f hnb h3 hlt1 href1
  have st' : ElsState F0 F_cur (2 * h0.cur_vars.toNat) h0 vs0 h' vs' :=
    { frame := (st.frame.trans (sweepDenseFrame_set_wlen st.inv.cur_level_zero wlen')).trans
        (sweepDenseFrame_set_wusable (h := h.set_wlen wlen') st.inv.cur_level_zero wusable')
      cur_vars := st.cur_vars, fuel := st.fuel
      bounds := sweepHdrBounds_set_wusable (sweepHdrBounds_set_wlen st.bounds wlen' hwl') wusable'
      inv :=
        { trail_ok := clauseTrailOk_congr st.inv.trail_ok rfl rfl rfl
            st.inv.trail_ok.inconsistent_sound rfl rfl rfl rfl rfl rfl
          cur_level_zero := st.inv.cur_level_zero, arena := st.inv.arena, watches := hdw',
          srch_ok := st.inv.srch_ok, lit_marks_clear := st.inv.lit_marks_clear,
          arena_nodup := st.inv.arena_nodup, dense_nz := st.inv.dense_nz }
      lens := fun a ha => by
        cases a <;> first | exact hwv_l' | exact hws_l' | exact hwsrt_l' | exact st.lens _ ha
      unowned := fun a ha => by
        cases a <;> first | exact absurd (by decide) ha | exact st.unowned _ ha
      repr_eq := st.repr_eq, lm_eq := st.lm_eq, gu_other := st.gu_other, refs := st.refs }
  have hcarve' := ArrSet.carve (h := h') (as := sweepElsArArrs) (vs := vs')
    [.watch_vec, .watch_stk, .wsort] hsub sweepElsArArrs_nodup (by decide)
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hcarve'
  have hrest_eq : ArrSet h' (sweepElsArArrs.filter (· ∉ [.watch_vec, .watch_stk, .wsort])) vs' =
      ArrSet h (sweepElsArArrs.filter (· ∉ [.watch_vec, .watch_stk, .wsort])) vs := by
    rw [ArrSet.congr_hdr (h' := h) rfl]
    refine ArrSet.congr_vals fun a ha => ?_
    have hnot : a ∉ ([.watch_vec, .watch_stk, .wsort] : List ArrayFieldTag) := by
      simpa [List.mem_filter] using (List.mem_filter.mp ha).2
    cases a <;> first | exact absurd (by decide) hnot | rfl
  refine hk ok h' vs' m' st' rfl rfl ?_
  rw [hcarve', hrest_eq]; exact sep_cast hm' (by ac_rfl)

private abbrev litA64 (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.add i64) (a, b, ())) k
private abbrev litS64 (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.sub i64) (a, b, ())) k
private abbrev litM64 (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.mul i64) (a, b, ())) k
private abbrev litShl64 (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.shl i64) (a, b, ())) k
private abbrev litZ32 (a : Arg Val i32) (k : Tup Val [i64] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.zext 32 64) (a, ())) k
private abbrev litSx (a : Arg Val i32) (k : Tup Val [i64] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.sext 32 64) (a, ())) k
private abbrev litTr64 (a : Arg Val i64) (k : Tup Val [i32] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.trunc 64 32) (a, ())) k
private abbrev litN32 (a b : Arg Val i32) (k : Tup Val [i32] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.and i32) (a, b, ())) k
private abbrev litO32 (a b : Arg Val i32) (k : Tup Val [i32] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.or i32) (a, b, ())) k
private abbrev litX32 (a b : Arg Val i32) (k : Tup Val [i32] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.xor i32) (a, b, ())) k
private abbrev litTr32_8 (a : Arg Val i32) (k : Tup Val [i8] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.trunc 32 8) (a, ())) k
private abbrev litSx8_32 (a : Arg Val i8) (k : Tup Val [i32] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.sext 8 32) (a, ())) k
private abbrev litN64 (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.and i64) (a, b, ())) k
private abbrev litLshr64 (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont [.bool]) :=
  Expr.let_ (Op.mk (OpCode.lshr i64) (a, b, ())) k
private abbrev litC32 (op : CmpOp) (a b : Arg Val i32)
    (k : Tup Val [.bool] → Expr Val Cont [.bool]) :=
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp op i32 .bool (by decide), args := (a, b, ()) } k
private abbrev litC64 (op : CmpOp) (a b : Arg Val i64)
    (k : Tup Val [.bool] → Expr Val Cont [.bool]) :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp op i64 .bool (by decide), args := (a, b, ()) } k

private abbrev elsLitTailFlushCoreAst (hp wvecPtr wstkPtr scrPtr sz dn off pi qi : BitVec 64)
    (l rl : BitVec 32) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun p =>
    litC64 .ult (Arg.var p.1) (Arg.var sz) fun p1 =>
    Expr.jnz (Arg.var p1.1)
      (litA64 (Arg.var off) (Arg.var p.2.1) fun p2 =>
      litM64 (Arg.var p2.1) (Arg.imm 4) fun p3 =>
      litA64 (Arg.var wstkPtr) (Arg.var p3.1) fun p4 =>
      litA64 (Arg.var off) (Arg.var p.1) fun p5 =>
      litM64 (Arg.var p5.1) (Arg.imm 4) fun p6 =>
      litA64 (Arg.var wstkPtr) (Arg.var p6.1) fun p7 =>
      Expr.load i32 (Arg.var p7.1) fun ld =>
      Expr.store (Arg.var ld) (Arg.var p4.1)
        (litA64 (Arg.var p.2.1) (Arg.imm 1) fun p8 =>
        litA64 (Arg.var p.1) (Arg.imm 1) fun p => Expr.jump Js.1 (Arg.var p.1, Arg.var p8.1, ())))
      (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p2 =>
        litC64 .ult (Arg.var p2.1) (Arg.var sz) fun p3 =>
        Expr.jnz (Arg.var p3.1)
          (litA64 (Arg.var off) (Arg.var p2.1) fun p =>
          litM64 (Arg.var p.1) (Arg.imm 4) fun p =>
          litA64 (Arg.var wstkPtr) (Arg.var p.1) fun p =>
          Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.1)
            (litA64 (Arg.var p2.1) (Arg.imm 1) fun p => Expr.jump Js.1 (Arg.var p.1, ())))
          (litZ32 (Arg.var l) fun p4 => litSx (Arg.imm 1) fun p5 =>
          litShl64 (Arg.var p4.1) (Arg.var p5.1) fun p6 =>
          litA64 (Arg.var p6.1) (Arg.imm 1) fun p7 =>
          litM64 (Arg.var p7.1) (Arg.imm 4) fun p8 =>
          litA64 (Arg.var wvecPtr) (Arg.var p8.1) fun p9 =>
          litTr64 (Arg.var p.2.1) fun p10 =>
          Expr.store (Arg.var p10.1) (Arg.var p9.1)
            (litA64 (Arg.var hp) (Arg.imm 464) fun p11 =>
            Expr.load i64 (Arg.var p11.1) fun ld =>
            litS64 (Arg.var sz) (Arg.var p.2.1) fun p =>
            litA64 (Arg.var ld) (Arg.var p.1) fun p =>
            litA64 (Arg.var hp) (Arg.imm 464) fun p12 =>
            Expr.store (Arg.var p.1) (Arg.var p12.1)
              (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun _ =>
                litA64 (Arg.var hp) (Arg.imm 1024) fun p =>
                Expr.load i64 (Arg.var p.1) fun ld =>
                litC64 .eq (Arg.var ld) (Arg.imm 0) fun p =>
                Expr.ret (Arg.var p.1, ())) Blocks.nil) fun Js =>
              Expr.group (sig := [[i64]]) (fun Js1 => Blocks.cons (fun p =>
                litC64 .ult (Arg.var p.1) (Arg.var dn) fun p13 =>
                Expr.jnz (Arg.var p13.1)
                  (litA64 (Arg.var hp) (Arg.imm 760) fun p14 =>
                  Expr.load i64 (Arg.var p14.1) fun ld =>
                  litC64 .eq (Arg.var ld) (Arg.imm 0) fun p15 =>
                  Expr.jnz (Arg.var p15.1)
                    (litM64 (Arg.var p.1) (Arg.imm 4) fun p16 =>
                    litA64 (Arg.var scrPtr) (Arg.var p16.1) fun p17 =>
                    Expr.load i32 (Arg.var p17.1) fun d0 =>
                    litA64 (Arg.var p.1) (Arg.imm 1) fun p18 =>
                    litM64 (Arg.var p18.1) (Arg.imm 4) fun p19 =>
                    litA64 (Arg.var scrPtr) (Arg.var p19.1) fun p20 =>
                    Expr.load i32 (Arg.var p20.1) fun d1 =>
                    litA64 (Arg.var p.1) (Arg.imm 2) fun di2 =>
                    Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun pc =>
                      Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool])
                        "kissat_push_watch"
                        (Arg.var hp, Arg.var rl, Arg.var d0, Arg.var d1, Arg.var pc.1, ()) fun ok =>
                      Expr.jnz (Arg.var ok.1) (Expr.jump Js1.1 (Arg.var di2.1, ()))
                        (litA64 (Arg.var hp) (Arg.imm 760) fun po =>
                        Expr.store (t := i64) (Arg.imm 1) (Arg.var po.1)
                          (Expr.jump Js.1 (Arg.var di2.1, ())))) Blocks.nil) fun Jc =>
                    litN32 (Arg.var d0) (Arg.imm 2147483648) fun pn =>
                    litC32 .ne (Arg.var pn.1) (Arg.imm 0) fun pb =>
                    Expr.jnz (Arg.var pb.1) (Expr.jump Jc.1 (Arg.imm 1, ()))
                      (Expr.jump Jc.1 (Arg.imm 2, ())))
                    (Expr.jump Js.1 (Arg.var p.1, ())))
                  (Expr.jump Js.1 (Arg.var p.1, ()))) Blocks.nil) fun Js =>
              Expr.jump Js.1 (Arg.imm 0, ()))))) Blocks.nil) fun Js =>
      Expr.jump Js.1 (Arg.var p.2.1, ()))) Blocks.nil) fun Js =>
  Expr.jump Js.1 (Arg.var pi, Arg.var qi, ())

private abbrev elsLitTailFlushAst (hp wvecPtr wstkPtr scrPtr sz dn pi qi : BitVec 64)
    (l rl : BitVec 32) : Expr Val Cont [.bool] :=
  litZ32 (Arg.var l) fun pl0 => litSx (Arg.imm 1) fun pl1 =>
  litShl64 (Arg.var pl0.1) (Arg.var pl1.1) fun pl2 =>
  litM64 (Arg.var pl2.1) (Arg.imm 4) fun pl3 =>
  litA64 (Arg.var wvecPtr) (Arg.var pl3.1) fun pl4 =>
  Expr.load i32 (Arg.var pl4.1) fun off32 =>
  litZ32 (Arg.var off32) fun off64 =>
  elsLitTailFlushCoreAst hp wvecPtr wstkPtr scrPtr sz dn off64.1 pi qi l rl

private theorem elsLit_tail_flush_core_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hL : FullHdr}
    {vs0 vsL : ArrVals} {l rl : BitVec 32} {dcap sz dn off pi qi : BitVec 64}
    {R : Mem 64 → Prop} {mE : Mem 64}
    (st : ElsState F0 F_cur l.toNat h0 vs0 hL vsL)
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
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SweepDenseFrame h0 h' → h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel →
      SweepHdrBounds h' → SweepDenseInvW F0 F_cur h' vs' → ArrLensOk h' sweepElsArArrs vs' →
      (∀ a : ArrayFieldTag, a ∉ sweepElsArArrs → vs' a = vs0 a) →
      vs'.repr = vs0.repr → vs'.lit_mark = vs0.lit_mark →
      (∀ idx, 1280 ≤ idx → vs'.scratch_buf[idx]? = vs0.scratch_buf[idx]?) →
      (∀ i < 64, i ≠ 24 → i ≠ 25 → vs'.glue_used[i]? = vs0.glue_used[i]?) →
      arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X
      (elsLitTailFlushCoreAst hp h0.watch_vec h0.watch_stk h0.scratch_buf sz dn off pi qi l rl)
      mE := by
  have hmv := st.bounds.dense.max_vars_lt; unfold dimacsBound at hmv
  have hcv_le := st.bounds.dense.cur_vars_le
  have hwcap := st.bounds.dense.wcap_lt; unfold dimacsBound at hwcap
  have hwl_le := st.bounds.dense.wlen_le
  have hwv_len : vsL.watch_vec.length = 4 * hL.max_vars.toNat := st.lens .watch_vec (by decide)
  have hws_len : vsL.watch_stk.length = hL.wcap.toNat := st.lens .watch_stk (by decide)
  have hscr_len : vsL.scratch_buf.length = hL.scratch_cap.toNat := st.lens .scratch_buf (by decide)
  have hl_ltL : l.toNat < 2 * hL.cur_vars.toNat := by rw [st.cur_vars]; exact hl_lt
  have hbd_l := st.inv.watches.layout.bounds l.toNat hl_ltL
  have hcfg0 : h0.CfgEq hL := st.frame.hdr.cfg
  have hptr_wv : hL.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hcfg0
  have hptr_ws : hL.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hcfg0
  have hptr_sc : hL.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hcfg0
  have hmE_u := elsLit_unpack hmE
  rw [hptr_wv, hptr_ws, hptr_sc] at hmE_u
  clear hmE
  -- Loop 1: copy [off + pi ..< off + sz) to [off + qi ..)
  refine wp_while_state (ts := [i64, i64])
    (proj := fun s : BitVec 64 × BitVec 64 × List (BitVec 32) => (s.1, s.2.1, ()))
    (fun s => sz.toNat - s.1.toNat)
    (fun (piC, qiC, wstkC) mC =>
      pi.toNat ≤ piC.toNat ∧ piC.toNat ≤ sz.toNat ∧
      qiC.toNat = qi.toNat + (piC.toNat - pi.toNat) ∧ wstkC.length = hL.wcap.toNat ∧
      (∀ idx, idx < off.toNat + qi.toNat ∨ off.toNat + qiC.toNat ≤ idx →
        wstkC[idx]? = vsL.watch_stk[idx]?) ∧
      (∀ j < piC.toNat - pi.toNat,
        wstkC[off.toNat + qi.toNat + j]? = vsL.watch_stk[off.toNat + pi.toNat + j]?) ∧
      (Eq (hL.At hp) ⋆ array (t := i8) hL.values vsL.values ⋆
        array (t := i32) h0.watch_vec vsL.watch_vec ⋆ array (t := i32) h0.watch_stk wstkC ⋆
        array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ ArrSet hL elsLitRest vsL ⋆ R) mC) ?_ ?_
  · intro _ hJcp
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJcp (pi, qi, vsL.watch_stk) mE
          ⟨Nat.le_refl _, hpi_sz, by omega, hws_len, (fun _ _ => rfl), (fun _ h => by omega),
           hmE_u⟩
  · rintro _ ⟨piC, qiC, wstkC⟩ mC ⟨hpi_lo, hpi_hi, hqi_eq, hwsC_len, houtC, hcpC, hmC⟩ hJcp
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hpi_lt : piC.toNat < sz.toNat := by assumption
        have hpi1 : (piC + 1).toNat = piC.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
        have hqi1 : (qiC + 1).toNat = qiC.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
        rename_i mS wstkS hwstkS_eq hwstkS_len hmS
        have hv_eq : wstkC[off.toNat + piC.toNat]'(by omega) =
            vsL.watch_stk[off.toNat + piC.toNat]'(by omega) := by
          have hq := houtC (off.toNat + piC.toNat) (Or.inr (by omega))
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hq
          exact Option.some.inj hq
        refine hJcp (piC + 1, qiC + 1, wstkS) mS (by dsimp only; omega)
          ⟨by omega, by omega, by omega, by rw [hwstkS_len, hwsC_len], ?_, ?_,
           by simpa only [FullHdr.At, sep_assoc] using hmS⟩
        · intro idx hidx
          rw [hwstkS_eq, List.getElem?_set_ne (by omega)]
          exact houtC idx (by omega)
        · intro j hj
          by_cases hje : j = piC.toNat - pi.toNat
          · subst hje
            rw [hwstkS_eq,
              show off.toNat + qi.toNat + (piC.toNat - pi.toNat) = off.toNat + qiC.toNat by omega,
              List.getElem?_set_self (by omega),
              show off.toNat + pi.toNat + (piC.toNat - pi.toNat) = off.toNat + piC.toNat by omega,
              List.getElem?_eq_getElem (by omega), hv_eq]
          · rw [hwstkS_eq, List.getElem?_set_ne (by omega)]
            exact hcpC j (by omega)
      · ftactic =>
        have hpi_eq : piC.toNat = sz.toNat := by
          have h : ¬ (piC.toNat < sz.toNat) := by assumption
          omega
        -- Loop 2: fill [off + qiC ..< off + sz) with 0xFFFFFFFF
        refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
          (fun s => s.1) (fun s => sz.toNat - s.1.toNat)
          (fun (kF, wstkF) mF => qiC.toNat ≤ kF.toNat ∧ kF.toNat ≤ sz.toNat ∧
            wstkF.length = hL.wcap.toNat ∧
            (∀ idx, idx < off.toNat + qiC.toNat ∨ off.toNat + kF.toNat ≤ idx →
              wstkF[idx]? = wstkC[idx]?) ∧
            (Eq (hL.At hp) ⋆ array (t := i8) hL.values vsL.values ⋆
              array (t := i32) h0.watch_vec vsL.watch_vec ⋆ array (t := i32) h0.watch_stk wstkF ⋆
              array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ ArrSet hL elsLitRest vsL ⋆ R)
              mF) ?_ ?_
        · intro _ hJf
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hJf (qiC, wstkC) mC ⟨Nat.le_refl _, by omega, hwsC_len, (fun _ _ => rfl), hmC⟩
        · rintro _ ⟨kF, wstkF⟩ mF ⟨hk_lo, hk_hi, hwsF_len, houtF, hmF⟩ hJf
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hk_lt : kF.toNat < sz.toNat := by assumption
              have hk1 : (kF + 1).toNat = kF.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
              rename_i mS wstkS hwstkS_eq hwstkS_len hmS
              refine hJf (kF + 1, wstkS) mS (by dsimp only; omega)
                ⟨by omega, by omega, by rw [hwstkS_len, hwsF_len], ?_,
                 by simpa only [FullHdr.At, sep_assoc] using hmS⟩
              intro idx hidx
              rw [hwstkS_eq, List.getElem?_set_ne (by omega)]
              exact houtF idx (by omega)
            · ftactic =>
              have hk_eq : kF.toNat = sz.toNat := by
                have h : ¬ (kF.toNat < sz.toNat) := by assumption
                omega
              -- Update wvec[2*l + 1] = qiC and h->wusable += sz - qiC
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i wvecF hwvecF_eq _ _ mU hmU
                  have hout_all : ∀ idx, idx < watchOff vsL.watch_vec l.toNat ∨
                      watchOff vsL.watch_vec l.toNat + watchSize vsL.watch_vec l.toNat ≤ idx →
                      wstkF[idx]? = vsL.watch_stk[idx]? := fun idx hidx =>
                    (houtF idx (by omega)).trans (houtC idx (by omega))
                  have hsl_preF : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat
                      vsL.arena wstkF l.toNat off.toNat qi.toNat :=
                    denseWatchSliceOk_relocate (fun j hj =>
                      (houtF (off.toNat + j) (Or.inl (by omega))).trans
                        (houtC (off.toNat + j) (Or.inl (by omega)))) hsl_pre
                  have hsl_sufF : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat
                      vsL.arena wstkF l.toNat (off.toNat + qi.toNat) (sz.toNat - pi.toNat) :=
                    denseWatchSliceOk_relocate (fun j hj =>
                      (houtF (off.toNat + qi.toNat + j) (Or.inl (by omega))).trans
                        (hcpC j (by omega))) hsl_suf
                  have hsl_all : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat
                      vsL.arena wstkF l.toNat (watchOff vsL.watch_vec l.toNat) qiC.toNat := by
                    rw [← hoff_eq, show qiC.toNat = qi.toNat + (sz.toNat - pi.toNat) by omega]
                    exact denseWatchSliceOk_append hsl_preF hsl_sufF
                  let hU := hL.set_wusable (hL.wusable + (sz - qiC))
                  have hwvecF_eq' : wvecF = vsL.watch_vec.set (2 * l.toNat + 1)
                      (BitVec.ofNat 32 qiC.toNat) := by
                    rw [hwvecF_eq]; congr 1
                  let vsU := { vsL with watch_vec := wvecF, watch_stk := wstkF }
                  have stU : ElsState F0 F_cur (2 * h0.cur_vars.toNat) h0 vs0 hU vsU := by
                    dsimp only [vsU]; rw [hwvecF_eq']
                    exact elsLit_finish_compact st hl_ltL (by omega) hwsF_len hout_all hsl_all
                      (hL.wusable + (sz - qiC))
                  have hmU_pk : (Eq (hU.At hp) ⋆ ArrSet hU sweepElsArArrs vsU ⋆ R) mU := by
                    have hmU' : (Eq (hU.At hp) ⋆ array (t := i8) hL.values vsL.values ⋆
                        array (t := i32) hL.watch_vec wvecF ⋆ array (t := i32) hL.watch_stk wstkF ⋆
                        array (t := i32) hL.scratch_buf vsL.scratch_buf ⋆
                        ArrSet hL elsLitRest vsL ⋆ R) mU := by
                      rw [hptr_wv, hptr_ws, hptr_sc]
                      simpa only [FullHdr.At, sep_assoc] using hmU
                    exact elsLit_pack (h := hL) (h' := hU) (vs := vsL) rfl hmU'
                  -- Loop 3: flush deferred scr[0..dn) onto rl!
                  refine wp_join_state1 (t := i64)
                    (fun s : BitVec 64 × FullHdr × ArrVals => s.1)
                    (fun (_, hD, vsD) mD =>
                      ElsState F0 F_cur (2 * h0.cur_vars.toNat) h0 vs0 hD vsD ∧
                      (∀ idx, 1280 ≤ idx → vsD.scratch_buf[idx]? = vs0.scratch_buf[idx]?) ∧
                      (Eq (hD.At hp) ⋆ ArrSet hD sweepElsArArrs vsD ⋆ R) mD) ?_ ?_
                  · rintro _ ⟨_, hD, vsD⟩ mD ⟨stD, hscrD, hmD⟩
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine elsLit_ret stD hscrD (fun hf => ?_) hmD hQ
                        have hne : hD.inconsistent ≠ 0#64 := by
                          intro h0i; rw [h0i] at hf; simp at hf
                        exact ⟨sweepDenseInvExceptL_unsat_of_inconsistent stD.inv hne, hne⟩
                  · intro _ hJdone
                    refine wp_while_state1 (t := i64) (α := BitVec 64 × FullHdr × ArrVals)
                      (fun s => s.1) (fun s => dn.toNat - s.1.toNat)
                      (fun (di, hD, vsD) mD => di.toNat % 2 = 0 ∧ di.toNat ≤ dn.toNat ∧
                        ElsState F0 F_cur (2 * h0.cur_vars.toNat) h0 vs0 hD vsD ∧
                        vsD.arena = vsL.arena ∧ vsD.scratch_buf = vsL.scratch_buf ∧
                        (Eq (hD.At hp) ⋆ ArrSet hD sweepElsArArrs vsD ⋆ R) mD) ?_ ?_
                    · intro _ hJdi
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact hJdi (0#64, hU, vsU) mU ⟨by decide, Nat.zero_le _, stU, rfl, rfl,
                            hmU_pk⟩
                    · rintro _ ⟨di, hD, vsD⟩ mD ⟨hdi_ev, hdi_le, stD, harD, hscrD, hmD⟩ hJdi
                      rw [Blocks.get_here]; dsimp only
                      have hscrD_len : vsD.scratch_buf.length = hL.scratch_cap.toNat := by
                        rw [hscrD, hscr_len]
                      have hcfgD : h0.CfgEq hD := stD.frame.hdr.cfg
                      have hptrD_sc : hD.scratch_buf = h0.scratch_buf :=
                        congrArg FullHdrCfg.scratch_buf hcfgD
                      have hmD_u := elsLit_unpack hmD
                      rw [hptrD_sc] at hmD_u
                      clear hmD
                      have hdn_le := hdef.dn_le
                      have hdcap_scr := hdef.dcap_scr
                      have hdn_ev := hdef.even
                      have hdcap_le := hdef.dcap_le
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hmD : (Eq (hD.At hp) ⋆ ArrSet hD sweepElsArArrs vsD ⋆ R) mD :=
                            elsLit_pack rfl (by rw [hptrD_sc]; exact hmD_u)
                          have hdi_lt : di.toNat < dn.toNat := by assumption
                          have hdi1_lt : di.toNat + 1 < vsD.scratch_buf.length := by omega
                          have hdi2_nat : (di + 2).toNat = di.toNat + 2 := by
                            rw [BitVec.toNat_add]; simp; omega
                          let d0 := vsD.scratch_buf[di.toNat]'(by omega)
                          let d1 := vsD.scratch_buf[di.toNat + 1]'hdi1_lt
                          have hent_d := hdef.entries (di.toNat / 2) (by
                            have := hdef.even; omega)
                          have hd0_eq : vsL.scratch_buf[2 * (di.toNat / 2)]?.getD 0#32 = d0 := by
                            rw [show 2 * (di.toNat / 2) = di.toNat by omega, ← hscrD,
                              List.getElem?_eq_getElem (by omega), Option.getD_some]
                          have hd1_eq :
                              vsL.scratch_buf[2 * (di.toNat / 2) + 1]?.getD 0#32 = d1 := by
                            rw [show 2 * (di.toNat / 2) + 1 = di.toNat + 1 by omega, ← hscrD,
                              List.getElem?_eq_getElem hdi1_lt, Option.getD_some]
                          rw [hd0_eq, hd1_eq] at hent_d
                          refine wp_join_state1 (t := i32) (fun cnt : BitVec 32 => cnt)
                            (fun cnt mJ => mJ = mD ∧
                              ((cnt = 1#32 ∧ (d0 &&& 0x80000000#32) ≠ 0#32 ∧ d0 ≠ 0xFFFFFFFF#32 ∧
                                (d0 &&& 0x7FFFFFFF#32).toNat < 2 * hD.cur_vars.toNat ∧
                                (cnfOfClauses F_cur).EntailsClause
                                  (cnfClause [rl.toNat, (d0 &&& 0x7FFFFFFF#32).toNat])) ∨
                               (cnt = 2#32 ∧ (d0 &&& 0x80000000#32) = 0#32 ∧ d0 ≠ 0xFFFFFFFF#32 ∧
                                3 ≤ d0.toNat ∧ d1.toNat < 0x80000000 ∧ d1 ≠ 0xFFFFFFFF#32 ∧
                                d1.toNat ∈ arenaClauseRefs vsD.arena hD.arena_len.toNat))) ?_ ?_
                          · rintro _ cnt mJ ⟨rfl, hcnt_ok⟩
                            rw [Blocks.get_here]; dsimp only
                            refine elsLit_call_push_watch_def hPush stD hrl_lt hcnt_ok hmD ?_
                            intro ok hP vsP mP stP harP hscrP hmP
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                exact hJdi (di + 2, hP, vsP) mP (by dsimp only; omega)
                                  ⟨by omega, by have := hdef.even; omega, stP,
                                   harP.trans harD, hscrP.trans hscrD, hmP⟩
                              · ftactic =>
                                rename_i mO hmO
                                refine hJdone (di + 2, hP.set_oom 1#64, vsP) mO
                                  ⟨elsState_set_oom stP 1#64,
                                   fun idx hidx => by
                                     rw [hscrP, hscrD]; exact hscr_tail idx hidx, ?_⟩
                                rw [ArrSet.congr_hdr (h := hP.set_oom 1#64) (h' := hP) rfl]
                                simpa only [FullHdr.At, sep_assoc] using hmO
                          · intro _ hJcnt
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hbin_d0 : (d0 &&& 0x80000000#32) ≠ 0#32 := by assumption
                                refine ⟨rfl, Or.inl ?_⟩
                                rcases hent_d with ⟨h1, h2, h3, h4⟩ | ⟨hnb, _⟩
                                · exact ⟨rfl, h1, h2,
                                    by rw [stD.cur_vars, ← st.cur_vars]; exact h3, h4⟩
                                · exact absurd hnb hbin_d0
                              · ftactic =>
                                have hnb_d0 : (d0 &&& 0x80000000#32) = 0#32 := by assumption
                                refine ⟨rfl, Or.inr ?_⟩
                                rcases hent_d with ⟨hb, _⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
                                · exact absurd hnb_d0 hb
                                · refine ⟨rfl, h1, h2, h3, h4, h5, ?_⟩
                                  rw [harD, stD.frame.arena_len, ← st.frame.arena_len]; exact h6
                        · ftactic =>
                          have hmD : (Eq (hD.At hp) ⋆ ArrSet hD sweepElsArArrs vsD ⋆ R) mD :=
                            elsLit_pack rfl (by rw [hptrD_sc]; exact hmD_u)
                          exact hJdone (di, hD, vsD) mD
                            ⟨stD, fun idx hidx => by rw [hscrD]; exact hscr_tail idx hidx, hmD⟩
                        · ftactic =>
                          have hmD : (Eq (hD.At hp) ⋆ ArrSet hD sweepElsArArrs vsD ⋆ R) mD :=
                            elsLit_pack rfl (by rw [hptrD_sc]; exact hmD_u)
                          exact hJdone (di, hD, vsD) mD
                            ⟨stD, fun idx hidx => by rw [hscrD]; exact hscr_tail idx hidx, hmD⟩

private theorem elsLit_tail_flush_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hL : FullHdr}
    {vs0 vsL : ArrVals} {l rl : BitVec 32} {dcap sz dn pi qi : BitVec 64}
    {R : Mem 64 → Prop} {mE : Mem 64}
    (st : ElsState F0 F_cur l.toNat h0 vs0 hL vsL)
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
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SweepDenseFrame h0 h' → h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel →
      SweepHdrBounds h' → SweepDenseInvW F0 F_cur h' vs' → ArrLensOk h' sweepElsArArrs vs' →
      (∀ a : ArrayFieldTag, a ∉ sweepElsArArrs → vs' a = vs0 a) →
      vs'.repr = vs0.repr → vs'.lit_mark = vs0.lit_mark →
      (∀ idx, 1280 ≤ idx → vs'.scratch_buf[idx]? = vs0.scratch_buf[idx]?) →
      (∀ i < 64, i ≠ 24 → i ≠ 25 → vs'.glue_used[i]? = vs0.glue_used[i]?) →
      arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (elsLitTailFlushAst hp h0.watch_vec h0.watch_stk h0.scratch_buf sz dn pi qi l rl)
      mE := by
  have hcfg0 : h0.CfgEq hL := st.frame.hdr.cfg
  have hptr_wv : hL.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hcfg0
  have hwv_len : vsL.watch_vec.length = 4 * hL.max_vars.toNat := st.lens .watch_vec (by decide)
  have hcv_le := st.bounds.dense.cur_vars_le
  have hl_ltL : l.toNat < 2 * hL.cur_vars.toNat := by rw [st.cur_vars]; exact hl_lt
  have hmE_u := elsLit_unpack hmE
  rw [hptr_wv] at hmE_u
  clear hmE
  sym =>
    fsteps_nogrp
    ftactic =>
      have hl2 : 2 * l.toNat < vsL.watch_vec.length := by omega
      let off := BitVec.setWidth 64 (vsL.watch_vec[2 * l.toNat]'hl2)
      have hoff_eq : off.toNat = watchOff vsL.watch_vec l.toNat := by
        simp only [off, watchOff, BitVec.toNat_setWidth, List.getElem?_eq_getElem hl2,
          Option.getD_some]
        exact Nat.mod_eq_of_lt (by have := (vsL.watch_vec[2 * l.toNat]'hl2).isLt; omega)
      have hmE_pk : (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs vsL ⋆ R) mE :=
        elsLit_pack (h := hL) (h' := hL) (vs := vsL) rfl (by rw [hptr_wv]; exact hmE_u)
      exact elsLit_tail_flush_core_wp hPush st hl_lt hrl_lt hoff_eq hsz_eq hqi_pi hpi_sz
        (hoff_eq.symm ▸ hsl_pre) (hoff_eq.symm ▸ hsl_suf) hdef hscr_tail hmE_pk hQ

private theorem denseWatchSliceOk_refs {F_cur : List (List Nat)} {cv al al' : Nat}
    {ar ar' wstk : List (BitVec 32)} {l off sz : Nat}
    (href : ∀ r, r ∈ arenaClauseRefs ar al → r ∈ arenaClauseRefs ar' al')
    (h : DenseWatchSliceOk F_cur cv al ar wstk l off sz) :
    DenseWatchSliceOk F_cur cv al' ar' wstk l off sz := by
  induction h with
  | empty => exact .empty
  | bin hg hb hn hp he _ ih => exact .bin hg hb hn hp he ih
  | occ hg0 hg1 hnb h3 hlt hr _ ih => exact .occ hg0 hg1 hnb h3 hlt (href _ hr) ih

private theorem elsLit_unpack_cfg {hp : BitVec 64} {h0 hL : FullHdr} {vsL : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h0.CfgEq hL)
    (hm : (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs vsL ⋆ R) m) :
    (Eq (hL.At hp) ⋆ array (t := i8) h0.values vsL.values ⋆
      array (t := i32) h0.watch_vec vsL.watch_vec ⋆
      array (t := i32) h0.watch_stk vsL.watch_stk ⋆
      array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ ArrSet hL elsLitRest vsL ⋆ R) m := by
  have hu := elsLit_unpack hm
  have h1 : hL.values = h0.values := congrArg FullHdrCfg.values hcfg
  have h2 : hL.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hcfg
  have h3 : hL.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hcfg
  have h4 : hL.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hcfg
  rw [h1, h2, h3, h4] at hu; exact hu

private theorem elsLit_pack_cfg {hp : BitVec 64} {h0 hL : FullHdr} {vsL : ArrVals}
    {wvec wstk scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h0.CfgEq hL)
    (hm : (Eq (hL.At hp) ⋆ array (t := i8) h0.values vsL.values ⋆
      array (t := i32) h0.watch_vec wvec ⋆ array (t := i32) h0.watch_stk wstk ⋆
      array (t := i32) h0.scratch_buf scr ⋆ ArrSet hL elsLitRest vsL ⋆ R) m) :
    (Eq (hL.At hp) ⋆ ArrSet hL sweepElsArArrs
      { vsL with watch_vec := wvec, watch_stk := wstk, scratch_buf := scr } ⋆ R) m := by
  have h1 : hL.values = h0.values := congrArg FullHdrCfg.values hcfg
  have h2 : hL.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hcfg
  have h3 : hL.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hcfg
  have h4 : hL.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hcfg
  exact elsLit_pack (h := hL) (h' := hL) (vs := vsL) rfl (by rw [h1, h2, h3, h4]; exact hm)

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
    {dcap sz dn off pi qi : BitVec 64} {R : Mem 64 → Prop} {mS : Mem 64}
    {wstkS : List (BitVec 32)}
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
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [l.toNat, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hdef : ElsDefBufOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.scratch_buf
      rl dcap.toNat dn.toNat)
    (hscrT : ∀ idx, 1280 ≤ idx → vsL.scratch_buf[idx]? = vs0.scratch_buf[idx]?)
    (hwS_eq : wstkS = vsL.watch_stk.set (off.toNat + qi.toNat) w0)
    (hmS : (Eq (hL.At hp) ⋆ array (t := i8) h0.values vsL.values ⋆
      array (t := i32) h0.watch_vec vsL.watch_vec ⋆ array (t := i32) h0.watch_stk wstkS ⋆
      array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ ArrSet hL elsLitRest vsL ⋆ R) mS) :
    ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R h0.watch_stk dn off (pi + 1) (qi + 1)
      hL { vsL with watch_stk := wstkS } mS := by
  have hws_len : vsL.watch_stk.length = hL.wcap.toNat := st.lens .watch_stk (by decide)
  have hwl_le := st.bounds.dense.wlen_le
  have hwcap := st.bounds.dense.wcap_lt; unfold dimacsBound at hwcap
  have hl_ltL : l.toNat < 2 * hL.cur_vars.toNat := by rw [st.cur_vars]; exact hl_lt
  have hbd := st.inv.watches.layout.bounds l.toNat hl_ltL
  have hpi1 : (pi + 1).toNat = pi.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  have hqi1 : (qi + 1).toNat = qi.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  have hwS_len : wstkS.length = hL.wcap.toNat := by rw [hwS_eq, List.length_set, hws_len]
  have st' : ElsState F0 F_cur l.toNat h0 vs0 hL { vsL with watch_stk := wstkS } :=
    elsState_watchMutate_skipL st hl_ltL hwS_len
      (fun idx hidx => by rw [hwS_eq, List.getElem?_set_ne (by omega)])
      (fun k hk => by
        by_cases hkq : k = qi.toNat
        · subst hkq; rw [hwS_eq, ← hoff, List.getElem?_set_self (by omega)]; simp [hne_s]
        · rw [hwS_eq, List.getElem?_set_ne (by omega)]
          exact st.inv.watches.layout.no_sentinel l.toNat hl_ltL k hk)
  have hpre' : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena wstkS
      l.toNat off.toNat (qi + 1).toNat := by
    rw [hqi1]
    exact denseWatchSliceOk_append_bin
      (fun j hj => by rw [hwS_eq, List.getElem?_set_ne (by omega)]) hpre
      (by rw [hwS_eq, List.getElem?_set_self (by omega)]) hbin hne_s hpay hent
  have hsuf' : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena wstkS
      l.toNat (off.toNat + (pi + 1).toNat) (sz.toNat - (pi + 1).toNat) := by
    have hrel : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena wstkS
        l.toNat (off.toNat + pi.toNat + 1) (sz.toNat - pi.toNat - 1) :=
      denseWatchSliceOk_relocate (fun j hj => by rw [hwS_eq, List.getElem?_set_ne (by omega)]) hrest
    exact denseWatchSliceOk_cast (by omega) (by omega) hrel
  have hm_pk := elsLit_pack_cfg st.frame.hdr.cfg hmS
  exact ⟨rfl, st', hoff, hsz, by omega, by omega, hpre', hsuf', hdef, hscrT, hm_pk⟩

private theorem elsLit_copy2 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 hL : FullHdr} {vs0 vsL : ArrVals} {l rl w0 cr : BitVec 32}
    {dcap sz dn off pi qi : BitVec 64} {R : Mem 64 → Prop} {mS : Mem 64}
    {wstkS : List (BitVec 32)}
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
    (hmS : (Eq (hL.At hp) ⋆ array (t := i8) h0.values vsL.values ⋆
      array (t := i32) h0.watch_vec vsL.watch_vec ⋆ array (t := i32) h0.watch_stk wstkS ⋆
      array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ ArrSet hL elsLitRest vsL ⋆ R) mS) :
    ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R h0.watch_stk dn off (pi + 1 + 1) (qi + 2)
      hL { vsL with watch_stk := wstkS } mS := by
  have hws_len : vsL.watch_stk.length = hL.wcap.toNat := st.lens .watch_stk (by decide)
  have hwl_le := st.bounds.dense.wlen_le
  have hwcap := st.bounds.dense.wcap_lt; unfold dimacsBound at hwcap
  have hl_ltL : l.toNat < 2 * hL.cur_vars.toNat := by rw [st.cur_vars]; exact hl_lt
  have hbd := st.inv.watches.layout.bounds l.toNat hl_ltL
  have hpi1 : (pi + 1).toNat = pi.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  have hpi2 : (pi + 1 + 1).toNat = pi.toNat + 2 := by rw [BitVec.toNat_add, hpi1]; simp; omega
  have hqi2 : (qi + 2).toNat = qi.toNat + 2 := by rw [BitVec.toNat_add]; simp; omega
  have hwS_len : wstkS.length = hL.wcap.toNat := by
    rw [hwS_eq, List.length_set, List.length_set, hws_len]
  have hw0_ne : w0 ≠ 0xFFFFFFFF#32 := bv32_ne_sent_of_and_hi_zero hnb
  have hcr_ne : cr ≠ 0xFFFFFFFF#32 := bv32_ne_sent_of_lt hcr_lt
  have st' : ElsState F0 F_cur l.toNat h0 vs0 hL { vsL with watch_stk := wstkS } :=
    elsState_watchMutate_skipL st hl_ltL hwS_len
      (fun idx hidx => by
        rw [hwS_eq, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
      (fun k hk => by
        by_cases hk1 : k = qi.toNat + 1
        · subst hk1
          rw [hwS_eq, show watchOff vsL.watch_vec l.toNat + (qi.toNat + 1) =
              off.toNat + qi.toNat + 1 by omega,
            List.getElem?_set_self (by rw [List.length_set]; omega)]
          simp [hcr_ne]
        · by_cases hk0 : k = qi.toNat
          · subst hk0
            rw [hwS_eq, List.getElem?_set_ne (by omega), ← hoff,
              List.getElem?_set_self (by omega)]
            simp [hw0_ne]
          · rw [hwS_eq, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
            exact st.inv.watches.layout.no_sentinel l.toNat hl_ltL k hk)
  have hpre' : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena wstkS
      l.toNat off.toNat (qi + 2).toNat := by
    rw [hqi2]
    exact denseWatchSliceOk_append_occ
      (fun j hj => by
        rw [hwS_eq, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]) hpre
      (by rw [hwS_eq, List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)])
      (by rw [hwS_eq, List.getElem?_set_self (by rw [List.length_set]; omega)])
      hnb hsz3 hcr_lt hcr_ref
  have hsuf' : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena wstkS
      l.toNat (off.toNat + (pi + 1 + 1).toNat) (sz.toNat - (pi + 1 + 1).toNat) := by
    have hrel : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena wstkS
        l.toNat (off.toNat + pi.toNat + 2) (sz.toNat - pi.toNat - 2) :=
      denseWatchSliceOk_relocate (fun j hj => by
        rw [hwS_eq, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]) hrest
    exact denseWatchSliceOk_cast (by omega) (by omega) hrel
  have hm_pk := elsLit_pack_cfg st.frame.hdr.cfg hmS
  exact ⟨rfl, st', hoff, hsz, by omega, by omega, hpre', hsuf', hdef, hscrT, hm_pk⟩

private theorem elsLit_defer_bin {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 hL : FullHdr} {vs0 vsL : ArrVals} {l rl pay : BitVec 32}
    {dcap sz dn off pi' qi : BitVec 64} {R : Mem 64 → Prop} {mS : Mem 64}
    {scrS : List (BitVec 32)}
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
    (hscrT : ∀ idx, 1280 ≤ idx → vsL.scratch_buf[idx]? = vs0.scratch_buf[idx]?)
    (hdn2 : dn.toNat + 2 ≤ dcap.toNat) (hpay_lt : pay.toNat < 2 * hL.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [rl.toNat, pay.toNat]))
    (hscrS_eq : scrS = (vsL.scratch_buf.set dn.toNat
      ((pay &&& 0x7FFFFFFF#32) ||| 0x80000000#32)).set (dn.toNat + 1) 0#32)
    (hmS : (Eq (hL.At hp) ⋆ array (t := i8) h0.values vsL.values ⋆
      array (t := i32) h0.watch_vec vsL.watch_vec ⋆ array (t := i32) h0.watch_stk vsL.watch_stk ⋆
      array (t := i32) h0.scratch_buf scrS ⋆ ArrSet hL elsLitRest vsL ⋆ R) mS) :
    ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R h0.watch_stk (dn + 2) off pi' qi
      hL { vsL with scratch_buf := scrS } mS := by
  have hmv := st.bounds.dense.max_vars_lt; unfold dimacsBound at hmv
  have hcv_le := st.bounds.dense.cur_vars_le
  have hscr_len : vsL.scratch_buf.length = hL.scratch_cap.toNat := st.lens .scratch_buf (by decide)
  have hdcap_le := hdef.dcap_le
  have hdn2_bv : (dn + 2).toNat = dn.toNat + 2 := by rw [BitVec.toNat_add]; simp; omega
  obtain ⟨hbin, hne_s, hmask⟩ := els_bv32_bin_word_props (x := pay) (by omega)
  obtain ⟨hdef0, hscrT0⟩ := elsDefBufOk_push_bin hdef hdn2 hbin hne_s
    (by rw [hmask]; exact hpay_lt) (by rw [hmask]; exact hent) hscrT
  have hdef' : ElsDefBufOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena scrS rl
      dcap.toNat (dn + 2).toNat := by rw [hdn2_bv, hscrS_eq]; exact hdef0
  have hscrT' : ∀ idx, 1280 ≤ idx → scrS[idx]? = vs0.scratch_buf[idx]? := by
    rw [hscrS_eq]; exact hscrT0
  have st' := elsState_set_scr st (scr' := scrS) (by
    rw [hscrS_eq, List.length_set, List.length_set, hscr_len])
  have hm_pk := elsLit_pack_cfg st.frame.hdr.cfg hmS
  exact ⟨rfl, st', hoff, hsz, hqi_pi, hpi_sz, hpre, hsuf, hdef', hscrT', hm_pk⟩

private theorem elsLit_defer_occ {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 hL : FullHdr} {vs0 vsL : ArrVals} {l rl pay cr : BitVec 32}
    {dcap sz dn off pi' qi : BitVec 64} {R : Mem 64 → Prop} {mS : Mem 64}
    {scrS : List (BitVec 32)}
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
    (hscrT : ∀ idx, 1280 ≤ idx → vsL.scratch_buf[idx]? = vs0.scratch_buf[idx]?)
    (hdn2 : dn.toNat + 2 ≤ dcap.toNat) (hpay3 : 3 ≤ pay.toNat) (hpay_lt : pay.toNat < 0x80000000)
    (hcr_lt : cr.toNat < 0x80000000)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hscrS_eq : scrS = (vsL.scratch_buf.set dn.toNat (pay &&& 0x7FFFFFFF#32)).set
      (dn.toNat + 1) cr)
    (hmS : (Eq (hL.At hp) ⋆ array (t := i8) h0.values vsL.values ⋆
      array (t := i32) h0.watch_vec vsL.watch_vec ⋆ array (t := i32) h0.watch_stk vsL.watch_stk ⋆
      array (t := i32) h0.scratch_buf scrS ⋆ ArrSet hL elsLitRest vsL ⋆ R) mS) :
    ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R h0.watch_stk (dn + 2) off pi' qi
      hL { vsL with scratch_buf := scrS } mS := by
  have hscr_len : vsL.scratch_buf.length = hL.scratch_cap.toNat := st.lens .scratch_buf (by decide)
  have hdcap_le := hdef.dcap_le
  have hdn2_bv : (dn + 2).toNat = dn.toNat + 2 := by rw [BitVec.toNat_add]; simp; omega
  have hmask : pay &&& 0x7FFFFFFF#32 = pay := bv32_and_7fffffff_of_lt_31 hpay_lt
  obtain ⟨hdef0, hscrT0⟩ := elsDefBufOk_push_occ hdef hdn2 (els_bv32_and_hi_zero hpay_lt)
    (bv32_ne_sent_of_lt hpay_lt) hpay3 hcr_lt (bv32_ne_sent_of_lt hcr_lt) hcr_ref hscrT
  have hdef' : ElsDefBufOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena scrS rl
      dcap.toNat (dn + 2).toNat := by rw [hdn2_bv, hscrS_eq, hmask]; exact hdef0
  have hscrT' : ∀ idx, 1280 ≤ idx → scrS[idx]? = vs0.scratch_buf[idx]? := by
    rw [hscrS_eq, hmask]; exact hscrT0
  have st' := elsState_set_scr st (scr' := scrS) (by
    rw [hscrS_eq, List.length_set, List.length_set, hscr_len])
  have hm_pk := elsLit_pack_cfg st.frame.hdr.cfg hmS
  exact ⟨rfl, st', hoff, hsz, hqi_pi, hpi_sz, hpre, hsuf, hdef', hscrT', hm_pk⟩

private theorem elsLit_reloc_slices {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL hP : FullHdr} {vs0 vsL vsP : ArrVals} {l : BitVec 32} {sz off pi' qi : BitVec 64}
    (stL : ElsState F0 F_cur l.toNat h0 vs0 hL vsL)
    (stP : ElsState F0 F_cur l.toNat h0 vs0 hP vsP)
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat)
    (hoffL : off.toNat = watchOff vsL.watch_vec l.toNat)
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
      have hcv := stP.bounds.dense.cur_vars_le
      rw [← stP.cur_vars] at hl_lt; omega
    let offP := BitVec.setWidth 64 (vsP.watch_vec[2 * l.toNat]'hwvP_len)
    offP.toNat = watchOff vsP.watch_vec l.toNat ∧
    sz.toNat = watchSize vsP.watch_vec l.toNat ∧
    DenseWatchSliceOk F_cur hP.cur_vars.toNat hP.arena_len.toNat vsP.arena vsP.watch_stk
      l.toNat offP.toNat qi.toNat ∧
    DenseWatchSliceOk F_cur hP.cur_vars.toNat hP.arena_len.toNat vsP.arena vsP.watch_stk
      l.toNat (offP.toNat + pi'.toNat) (sz.toNat - pi'.toNat) := by
  intro hwvP_len offP
  have hoffP : offP.toNat = watchOff vsP.watch_vec l.toNat := by
    simp only [offP, watchOff, BitVec.toNat_setWidth, List.getElem?_eq_getElem hwvP_len,
      Option.getD_some]
    exact Nat.mod_eq_of_lt (by have := (vsP.watch_vec[2 * l.toNat]'hwvP_len).isLt; omega)
  have hcv : hP.cur_vars.toNat = hL.cur_vars.toNat := by rw [stP.cur_vars, stL.cur_vars]
  have hrefs : arenaClauseRefs vsP.arena hP.arena_len.toNat =
      arenaClauseRefs vsL.arena hL.arena_len.toNat := stP.refs.trans stL.refs.symm
  refine ⟨hoffP, by omega, ?_, ?_⟩
  · have h1 := denseWatchSliceOk_refs (fun r hr => hrefs ▸ hr) hpre
    rw [← hcv] at h1
    exact denseWatchSliceOk_relocate (fun j hj => by
      rw [hoffP, hoffL]; exact hcpy j (by omega)) h1
  · have h2 := denseWatchSliceOk_refs (fun r hr => hrefs ▸ hr) hsuf
    rw [← hcv] at h2
    exact denseWatchSliceOk_relocate (fun j hj => by
      rw [hoffP, hoffL, Nat.add_assoc, Nat.add_assoc]; exact hcpy (pi'.toNat + j) (by omega)) h2

private theorem elsLit_st_eq {r : BitVec 64} {k : Nat}
    (hc : r >>> 32 = 0#64 ∨ r >>> 32 = 1#64 ∨ r >>> 32 = 2#64 ∨ r >>> 32 = 3#64 ∨
      r >>> 32 = 4#64)
    (heq : BitVec.setWidth 32 (r >>> 32) = BitVec.ofNat 32 k) (hk : k ≤ 4) :
    r >>> 32 = BitVec.ofNat 64 k := by
  rcases hc with h | h | h | h | h <;> rw [h] at heq ⊢ <;>
    (have hk' := congrArg BitVec.toNat heq; simp at hk'; rw [Nat.mod_eq_of_lt (by omega)] at hk';
     subst hk'; rfl)

private theorem elsLit_pay_toNat (r : BitVec 64) :
    (BitVec.setWidth 32 (r &&& 0xFFFFFFFF#64)).toNat = (r &&& 0xFFFFFFFF#64).toNat := by
  have hlt : (r &&& 0xFFFFFFFF#64).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]

/-! ## 4. Factored Main-Loop Branch Sub-Proofs -/

private abbrev elsLitDeferPushBinAst (Jcont : Cont [i64, i64, i64])
    (Jout : Cont [i64, i64, i64, i64, i64])
    (hp wvecPtr wstkCur scrPtr dcap dn off pi' qi : BitVec 64) (l rl pay : BitVec 32) :
    Expr Val Cont [.bool] :=
  litA64 (Arg.var dn) (Arg.imm 2) fun p =>
  litC64 .ule (Arg.var p.1) (Arg.var dcap) fun p =>
  Expr.jnz (Arg.var p.1)
    (litM64 (Arg.var dn) (Arg.imm 4) fun p =>
    litA64 (Arg.var scrPtr) (Arg.var p.1) fun p =>
    litN32 (Arg.var pay) (Arg.imm 2147483647) fun p1 =>
    litO32 (Arg.var p1.1) (Arg.imm 2147483648) fun p2 =>
    Expr.store (Arg.var p2.1) (Arg.var p.1)
      (litA64 (Arg.var dn) (Arg.imm 1) fun p =>
      litM64 (Arg.var p.1) (Arg.imm 4) fun p =>
      litA64 (Arg.var scrPtr) (Arg.var p.1) fun p =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p.1)
        (litA64 (Arg.var dn) (Arg.imm 2) fun p =>
        Expr.jump Jcont (Arg.var wstkCur, Arg.var p.1, Arg.var off, ()))))
    (litN32 (Arg.var pay) (Arg.imm 2147483647) fun p =>
    litO32 (Arg.var p.1) (Arg.imm 2147483648) fun p =>
    Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
      (Arg.var hp, Arg.var rl, Arg.var p.1, Arg.imm 0, Arg.imm 1, ()) fun p =>
    Expr.jnz (Arg.var p.1)
      (litA64 (Arg.var hp) (Arg.imm 120) fun p =>
      Expr.load i64 (Arg.var p.1) fun ld =>
      litZ32 (Arg.var l) fun p => litSx (Arg.imm 1) fun p1 =>
      litShl64 (Arg.var p.1) (Arg.var p1.1) fun p =>
      litM64 (Arg.var p.1) (Arg.imm 4) fun p =>
      litA64 (Arg.var wvecPtr) (Arg.var p.1) fun p =>
      Expr.load i32 (Arg.var p.1) fun ld1 =>
      litZ32 (Arg.var ld1) fun p =>
      Expr.jump Jcont (Arg.var ld, Arg.var dn, Arg.var p.1, ()))
      (litA64 (Arg.var hp) (Arg.imm 760) fun p =>
      Expr.store (t := i64) (Arg.imm 1) (Arg.var p.1)
        (Expr.jump Jout (Arg.var wstkCur, Arg.var dn, Arg.var off, Arg.var pi', Arg.var qi, ()))))

private theorem elsLit_defer_push_bin_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {Jcont : Cont [i64, i64, i64]} {Jout : Cont [i64, i64, i64, i64, i64]}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hL : FullHdr}
    {vs0 vsL : ArrVals} {l rl pay : BitVec 32} {dcap sz dn off pi' qi : BitVec 64}
    {R : Mem 64 → Prop} {mL : Mem 64}
    (stL : ElsState F0 F_cur l.toNat h0 vs0 hL vsL)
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
    (hmL_u : (Eq (hL.At hp) ⋆ array (t := i8) h0.values vsL.values ⋆
      array (t := i32) h0.watch_vec vsL.watch_vec ⋆ array (t := i32) h0.watch_stk vsL.watch_stk ⋆
      array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ ArrSet hL elsLitRest vsL ⋆ R) mL)
    (hJcont : ∀ wP dn' off' h' vs' m',
      ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' pi' qi h' vs' m' →
      Jcont (wP, dn', off', ()) m')
    (hJout : ∀ wP dn' off' h' vs' m',
      ElsLitExitInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' pi' qi h' vs' m' →
      Jout (wP, dn', off', pi', qi, ()) m') :
    wp Γ Q X (elsLitDeferPushBinAst Jcont Jout hp h0.watch_vec h0.watch_stk h0.scratch_buf
      dcap dn off pi' qi l rl pay) mL := by
  have hcfgL : h0.CfgEq hL := stL.frame.hdr.cfg
  have hmvL := stL.bounds.dense.max_vars_lt; unfold dimacsBound at hmvL
  have hcv_leL := stL.bounds.dense.cur_vars_le
  have hl_ltL : l.toNat < 2 * hL.cur_vars.toNat := by rw [stL.cur_vars]; exact hl_lt
  have hscrL_len : vsL.scratch_buf.length = hL.scratch_cap.toNat :=
    stL.lens .scratch_buf (by decide)
  have hdn_le := hdef.dn_le; have hdcap_le := hdef.dcap_le; have hdcap_scr := hdef.dcap_scr
  have hdn2_nat : (dn + 2).toNat = dn.toNat + 2 := by rw [BitVec.toNat_add]; simp; omega
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hdn_ok : dn.toNat + 2 ≤ dcap.toNat := by
        have h : (dn.toNat + (2#64).toNat) % 2 ^ 64 ≤ dcap.toNat := by assumption
        have h2 : (2#64).toNat = 2 := by decide
        omega
      rename_i s1 hs1_eq _ _ mS s2 hs2_eq _ hmS
      have hs2_eq' : s2 = (vsL.scratch_buf.set dn.toNat
          ((pay &&& 0x7FFFFFFF#32) ||| 0x80000000#32)).set (dn.toNat + 1) 0#32 := by
        rw [hs2_eq, hs1_eq]
      exact hJcont h0.watch_stk (dn + 2) off hL { vsL with scratch_buf := s2 } mS
        (elsLit_defer_bin stL hoffL hszL hqp hps hpre hsuf hdef hscrT hdn_ok hpay_lt hent hs2_eq'
          (by simpa only [FullHdr.At, sep_assoc] using hmS))
    · ftactic =>
      obtain ⟨hbw, hne_w, hmk_w⟩ := els_bv32_bin_word_props (x := pay) (by omega)
      have hmL_pk := elsLit_pack_cfg hcfgL hmL_u
      clear hmL_u
      refine els_call_push_watch_bin hPush stL hrl_ne_l hbw hne_w
        (by change ((pay &&& 0x7FFFFFFF#32 ||| 0x80000000#32) &&& 0x7FFFFFFF#32).toNat < _
            rw [hmk_w]; exact hpay_lt)
        (by change (cnfOfClauses F_cur).EntailsClause
              (cnfClause [rl.toNat, ((pay &&& 0x7FFFFFFF#32 ||| 0x80000000#32) &&&
                0x7FFFFFFF#32).toNat])
            rw [hmk_w]; exact hent) hmL_pk ?_
      intro ok hP vsP mP stP harP _ hscrP hpres hmP
      have hcfgP : h0.CfgEq hP := stP.frame.hdr.cfg
      have hmP_u := elsLit_unpack_cfg hcfgP hmP
      clear hmP
      obtain ⟨hszP, hcpyP⟩ := hpres hl_ltL
      obtain ⟨hoffP, hszP', hpreP, hsufP⟩ :=
        elsLit_reloc_slices stL stP hl_lt hoffL hszL hqp hps hszP hcpyP hpre hsuf
      have hwvP_len : vsP.watch_vec.length = 4 * hP.max_vars.toNat :=
        stP.lens .watch_vec (by decide)
      have hcvP_le := stP.bounds.dense.cur_vars_le
      have hl_ltP : l.toNat < 2 * hP.cur_vars.toNat := by rw [stP.cur_vars]; exact hl_lt
      have hptrP_ws : hP.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hcfgP
      have hdefP : ElsDefBufOk F_cur hP.cur_vars.toNat hP.arena_len.toNat vsP.arena vsP.scratch_buf
          rl dcap.toNat dn.toNat := by
        rw [stP.cur_vars, ← stL.cur_vars, stP.frame.arena_len, ← stL.frame.arena_len, harP, hscrP]
        exact hdef
      have hscrTP : ∀ idx, 1280 ≤ idx → vsP.scratch_buf[idx]? = vs0.scratch_buf[idx]? :=
        fun idx hidx => by rw [hscrP]; exact hscrT idx hidx
      sym =>
        fsteps_nogrp
        · ftactic =>
          rw [hptrP_ws]
          exact hJcont h0.watch_stk dn (BitVec.setWidth 64 (vsP.watch_vec[2 * l.toNat]'(by omega)))
            hP vsP mP ⟨rfl, stP, hoffP, hszP', hqp, hps, hpreP, hsufP, hdefP, hscrTP,
              elsLit_pack_cfg hcfgP hmP_u⟩
        · ftactic =>
          rename_i mO hmO
          have hmO_pk : (Eq ((hP.set_oom 1#64).At hp) ⋆
              ArrSet (hP.set_oom 1#64) sweepElsArArrs vsP ⋆ R) mO :=
            elsLit_pack_cfg (hL := hP.set_oom 1#64) hcfgP (by
              rw [ArrSet.congr_hdr (h := hP.set_oom 1#64) (h' := hP) rfl]
              simpa only [FullHdr.At, sep_assoc] using hmO)
          exact hJout h0.watch_stk dn off (hP.set_oom 1#64) vsP mO
            ⟨rfl, elsState_set_oom stP 1#64, hszP', hqp, hps, hoffP ▸ hpreP, hoffP ▸ hsufP,
             hdefP, hscrTP, hmO_pk⟩

private abbrev elsLitDeferPushOccAst (Jcont : Cont [i64, i64, i64])
    (Jout : Cont [i64, i64, i64, i64, i64])
    (hp wvecPtr wstkCur scrPtr dcap dn off pi' qi : BitVec 64) (l rl pay cr : BitVec 32) :
    Expr Val Cont [.bool] :=
  litA64 (Arg.var dn) (Arg.imm 2) fun p =>
  litC64 .ule (Arg.var p.1) (Arg.var dcap) fun p =>
  Expr.jnz (Arg.var p.1)
    (litM64 (Arg.var dn) (Arg.imm 4) fun p =>
    litA64 (Arg.var scrPtr) (Arg.var p.1) fun p =>
    litN32 (Arg.var pay) (Arg.imm 2147483647) fun p1 =>
    Expr.store (t := i32) (Arg.var p1.1) (Arg.var p.1)
      (litA64 (Arg.var dn) (Arg.imm 1) fun p =>
      litM64 (Arg.var p.1) (Arg.imm 4) fun p =>
      litA64 (Arg.var scrPtr) (Arg.var p.1) fun p =>
      Expr.store (t := i32) (Arg.var cr) (Arg.var p.1)
        (litA64 (Arg.var dn) (Arg.imm 2) fun p =>
        Expr.jump Jcont (Arg.var wstkCur, Arg.var p.1, Arg.var off, ()))))
    (litN32 (Arg.var pay) (Arg.imm 2147483647) fun p =>
    Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
      (Arg.var hp, Arg.var rl, Arg.var p.1, Arg.var cr, Arg.imm 2, ()) fun p =>
    Expr.jnz (Arg.var p.1)
      (litA64 (Arg.var hp) (Arg.imm 120) fun p =>
      Expr.load i64 (Arg.var p.1) fun ld =>
      litZ32 (Arg.var l) fun p => litSx (Arg.imm 1) fun p1 =>
      litShl64 (Arg.var p.1) (Arg.var p1.1) fun p =>
      litM64 (Arg.var p.1) (Arg.imm 4) fun p =>
      litA64 (Arg.var wvecPtr) (Arg.var p.1) fun p =>
      Expr.load i32 (Arg.var p.1) fun ld1 =>
      litZ32 (Arg.var ld1) fun p =>
      Expr.jump Jcont (Arg.var ld, Arg.var dn, Arg.var p.1, ()))
      (litA64 (Arg.var hp) (Arg.imm 760) fun p =>
      Expr.store (t := i64) (Arg.imm 1) (Arg.var p.1)
        (Expr.jump Jout (Arg.var wstkCur, Arg.var dn, Arg.var off, Arg.var pi', Arg.var qi, ()))))

private theorem elsLit_defer_push_occ_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {Jcont : Cont [i64, i64, i64]} {Jout : Cont [i64, i64, i64, i64, i64]}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hL : FullHdr}
    {vs0 vsL : ArrVals} {l rl pay cr : BitVec 32} {dcap sz dn off pi' qi : BitVec 64}
    {R : Mem 64 → Prop} {mL : Mem 64}
    (stL : ElsState F0 F_cur l.toNat h0 vs0 hL vsL)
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
    (hmL_u : (Eq (hL.At hp) ⋆ array (t := i8) h0.values vsL.values ⋆
      array (t := i32) h0.watch_vec vsL.watch_vec ⋆ array (t := i32) h0.watch_stk vsL.watch_stk ⋆
      array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ ArrSet hL elsLitRest vsL ⋆ R) mL)
    (hJcont : ∀ wP dn' off' h' vs' m',
      ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' pi' qi h' vs' m' →
      Jcont (wP, dn', off', ()) m')
    (hJout : ∀ wP dn' off' h' vs' m',
      ElsLitExitInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' pi' qi h' vs' m' →
      Jout (wP, dn', off', pi', qi, ()) m') :
    wp Γ Q X (elsLitDeferPushOccAst Jcont Jout hp h0.watch_vec h0.watch_stk h0.scratch_buf
      dcap dn off pi' qi l rl pay cr) mL := by
  have hcfgL : h0.CfgEq hL := stL.frame.hdr.cfg
  have hl_ltL : l.toNat < 2 * hL.cur_vars.toNat := by rw [stL.cur_vars]; exact hl_lt
  have hscrL_len : vsL.scratch_buf.length = hL.scratch_cap.toNat :=
    stL.lens .scratch_buf (by decide)
  have hdn_le := hdef.dn_le; have hdcap_le := hdef.dcap_le; have hdcap_scr := hdef.dcap_scr
  have hdn2_nat : (dn + 2).toNat = dn.toNat + 2 := by rw [BitVec.toNat_add]; simp; omega
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hdn_ok : dn.toNat + 2 ≤ dcap.toNat := by
        have h : (dn.toNat + (2#64).toNat) % 2 ^ 64 ≤ dcap.toNat := by assumption
        have h2 : (2#64).toNat = 2 := by decide
        omega
      rename_i s1 hs1_eq _ _ mS s2 hs2_eq _ hmS
      have hs2_eq' : s2 = (vsL.scratch_buf.set dn.toNat (pay &&& 0x7FFFFFFF#32)).set
          (dn.toNat + 1) cr := by rw [hs2_eq, hs1_eq]
      exact hJcont h0.watch_stk (dn + 2) off hL { vsL with scratch_buf := s2 } mS
        (elsLit_defer_occ stL hoffL hszL hqp hps hpre hsuf hdef hscrT hdn_ok hpay3 hpay_lt hcr_lt
          hcr_ref hs2_eq' (by simpa only [FullHdr.At, sep_assoc] using hmS))
    · ftactic =>
      have hmk : pay &&& 0x7FFFFFFF#32 = pay := bv32_and_7fffffff_of_lt_31 hpay_lt
      have hmL_pk := elsLit_pack_cfg hcfgL hmL_u
      clear hmL_u
      refine els_call_push_watch_occ hPush stL hrl_ne_l
        (by change (pay &&& 0x7FFFFFFF#32) &&& 0x80000000#32 = 0#32
            rw [hmk]; exact els_bv32_and_hi_zero hpay_lt)
        (by change (pay &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32
            rw [hmk]; exact bv32_ne_sent_of_lt hpay_lt)
        (by change 3 ≤ (pay &&& 0x7FFFFFFF#32).toNat
            rw [hmk]; exact hpay3) hcr_lt (bv32_ne_sent_of_lt hcr_lt) hcr_ref hmL_pk ?_
      intro ok hP vsP mP stP harP _ hscrP hpres hmP
      have hcfgP : h0.CfgEq hP := stP.frame.hdr.cfg
      have hmP_u := elsLit_unpack_cfg hcfgP hmP
      clear hmP
      obtain ⟨hszP, hcpyP⟩ := hpres hl_ltL
      obtain ⟨hoffP, hszP', hpreP, hsufP⟩ :=
        elsLit_reloc_slices stL stP hl_lt hoffL hszL hqp hps hszP hcpyP hpre hsuf
      have hwvP_len : vsP.watch_vec.length = 4 * hP.max_vars.toNat :=
        stP.lens .watch_vec (by decide)
      have hcvP_le := stP.bounds.dense.cur_vars_le
      have hl_ltP : l.toNat < 2 * hP.cur_vars.toNat := by rw [stP.cur_vars]; exact hl_lt
      have hptrP_ws : hP.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hcfgP
      have hdefP : ElsDefBufOk F_cur hP.cur_vars.toNat hP.arena_len.toNat vsP.arena vsP.scratch_buf
          rl dcap.toNat dn.toNat := by
        rw [stP.cur_vars, ← stL.cur_vars, stP.frame.arena_len, ← stL.frame.arena_len, harP, hscrP]
        exact hdef
      have hscrTP : ∀ idx, 1280 ≤ idx → vsP.scratch_buf[idx]? = vs0.scratch_buf[idx]? :=
        fun idx hidx => by rw [hscrP]; exact hscrT idx hidx
      sym =>
        fsteps_nogrp
        · ftactic =>
          rw [hptrP_ws]
          exact hJcont h0.watch_stk dn (BitVec.setWidth 64 (vsP.watch_vec[2 * l.toNat]'(by omega)))
            hP vsP mP ⟨rfl, stP, hoffP, hszP', hqp, hps, hpreP, hsufP, hdefP, hscrTP,
              elsLit_pack_cfg hcfgP hmP_u⟩
        · ftactic =>
          rename_i mO hmO
          have hmO_pk : (Eq ((hP.set_oom 1#64).At hp) ⋆
              ArrSet (hP.set_oom 1#64) sweepElsArArrs vsP ⋆ R) mO :=
            elsLit_pack_cfg (hL := hP.set_oom 1#64) hcfgP (by
              rw [ArrSet.congr_hdr (h := hP.set_oom 1#64) (h' := hP) rfl]
              simpa only [FullHdr.At, sep_assoc] using hmO)
          exact hJout h0.watch_stk dn off (hP.set_oom 1#64) vsP mO
            ⟨rfl, elsState_set_oom stP 1#64, hszP', hqp, hps, hoffP ▸ hpreP, hoffP ▸ hsufP,
             hdefP, hscrTP, hmO_pk⟩

private abbrev elsLitOpScanPushAst (Jstep Jout : Cont [i64, i64, i64, i64, i64])
    (hp wvecPtr wstkPtr scrPtr dcap dn off pi' qi ooff osz : BitVec 64) (l rl ot : BitVec 32) :
    Expr Val Cont [.bool] :=
  Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun _ =>
    Expr.group (sig := [[i64, i64, i64]]) (fun _ => Blocks.cons (fun p =>
      Expr.jump Jstep (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var pi', Arg.var qi, ()))
      Blocks.nil) fun Js =>
    elsLitDeferPushBinAst Js.1 Jout hp wvecPtr wstkPtr scrPtr dcap dn off pi' qi l rl ot)
    Blocks.nil) fun Js =>
  Expr.group (sig := [[i64]]) (fun Js1 => Blocks.cons (fun p =>
    litC64 .ult (Arg.var p.1) (Arg.var osz) fun p1 =>
    Expr.jnz (Arg.var p1.1)
      (litA64 (Arg.var ooff) (Arg.var p.1) fun p2 =>
      litM64 (Arg.var p2.1) (Arg.imm 4) fun p3 =>
      litA64 (Arg.var wstkPtr) (Arg.var p3.1) fun p4 =>
      Expr.load i32 (Arg.var p4.1) fun ld =>
      Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p =>
        Expr.jump Js1.1 (Arg.var p.1, ())) Blocks.nil) fun Js2 =>
      litN32 (Arg.var ld) (Arg.imm 2147483648) fun p5 =>
      litC32 .ne (Arg.var p5.1) (Arg.imm 0) fun p6 =>
      Expr.jnz (Arg.var p6.1)
        (litN32 (Arg.var ld) (Arg.imm 2147483647) fun p7 =>
        litC32 .eq (Arg.var p7.1) (Arg.var l) fun p8 =>
        Expr.jnz (Arg.var p8.1)
          (litA64 (Arg.var ooff) (Arg.var p.1) fun p9 =>
          litM64 (Arg.var p9.1) (Arg.imm 4) fun p10 =>
          litA64 (Arg.var wstkPtr) (Arg.var p10.1) fun p11 =>
          litN32 (Arg.var rl) (Arg.imm 2147483647) fun p12 =>
          litO32 (Arg.var p12.1) (Arg.imm 2147483648) fun p13 =>
          Expr.store (Arg.var p13.1) (Arg.var p11.1) (Expr.jump Js.1 (Arg.var p.1, ())))
          (litA64 (Arg.var p.1) (Arg.imm 1) fun p => Expr.jump Js2.1 (Arg.var p.1, ())))
        (litA64 (Arg.var p.1) (Arg.imm 2) fun p => Expr.jump Js2.1 (Arg.var p.1, ())))
      (Expr.jump Js.1 (Arg.var p.1, ()))) Blocks.nil) fun Js =>
  Expr.jump Js.1 (Arg.imm 0, ())

private theorem elsLit_op_scan_push_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {Jstep Jout : Cont [i64, i64, i64, i64, i64]}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hL : FullHdr}
    {vs0 vsL : ArrVals} {l rl ot : BitVec 32} {dcap sz dn off pi' qi ooff osz : BitVec 64}
    {R : Mem 64 → Prop} {mL : Mem 64}
    (stL : ElsState F0 F_cur l.toNat h0 vs0 hL vsL)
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
    (hmL_u : (Eq (hL.At hp) ⋆ array (t := i8) h0.values vsL.values ⋆
      array (t := i32) h0.watch_vec vsL.watch_vec ⋆ array (t := i32) h0.watch_stk vsL.watch_stk ⋆
      array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ ArrSet hL elsLitRest vsL ⋆ R) mL)
    (hJstep : ∀ wP dn' off' h' vs' m',
      ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' pi' qi h' vs' m' →
      Jstep (wP, dn', off', pi', qi, ()) m')
    (hJout : ∀ wP dn' off' h' vs' m',
      ElsLitExitInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' pi' qi h' vs' m' →
      Jout (wP, dn', off', pi', qi, ()) m') :
    wp Γ Q X (elsLitOpScanPushAst Jstep Jout hp h0.watch_vec h0.watch_stk h0.scratch_buf
      dcap dn off pi' qi ooff osz l rl ot) mL := by
  have hmvL := stL.bounds.dense.max_vars_lt; unfold dimacsBound at hmvL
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
      (Eq (hL.At hp) ⋆ array (t := i8) h0.values vsM.values ⋆
        array (t := i32) h0.watch_vec vsM.watch_vec ⋆ array (t := i32) h0.watch_stk vsM.watch_stk ⋆
        array (t := i32) h0.scratch_buf vsM.scratch_buf ⋆ ArrSet hL elsLitRest vsM ⋆ R) mM) ?_ ?_
  · rintro _ ⟨_, vsM⟩ mM ⟨stM, hwvM, harM, hscrM, hpreM, hsufM, hmM_u⟩
    rw [Blocks.get_here]
    refine wp_join_state (ts := [i64, i64, i64])
      (proj := fun s : BitVec 64 × BitVec 64 × BitVec 64 × FullHdr × ArrVals =>
        (s.1, s.2.1, s.2.2.1, ()))
      (fun (wP, dn', off', h', vs') m' =>
        ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' pi' qi h' vs' m') ?_ ?_
    · rintro _ ⟨wP, dn', off', h', vs'⟩ m' inv'
      rw [Blocks.get_here]; dsimp only
      exact hJstep wP dn' off' h' vs' m' inv'
    · intro _ hJcont
      have hent_rl : (cnfOfClauses F_cur).EntailsClause (cnfClause [rl.toNat, ot.toNat]) :=
        els_entails_bin_subst heqv_l_rl (litEquiv_refl _ _) hent0
      exact elsLit_defer_push_bin_wp hPush stM hl_lt hrl_ne_l (by rw [hwvM]; exact hoffL)
        (by rw [hwvM]; exact hszL) hqp hps hpreM hsufM (by rw [harM, hscrM]; exact hdef)
        (fun idx hidx => by rw [hscrM]; exact hscrT idx hidx) hot_ltL hent_rl hmM_u
        (fun wP dn' off' h' vs' m' inv' => hJcont (wP, dn', off', h', vs') m' inv') hJout
  · intro _ hJop_out
    refine wp_while_state1 (t := i64) (fun op : BitVec 64 => op)
      (fun op => osz.toNat + 1 - op.toNat) (fun op mOp => op.toNat ≤ osz.toNat + 1 ∧ mL = mOp) ?_ ?_
    · intro _ hJop
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨Nat.zero_le _, rfl⟩
    · rintro _ op _ ⟨hop_le, rfl⟩ hJop
      rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hop_lt : op.toNat < osz.toNat := by assumption
          refine wp_join_state1 (t := i64) (fun op' : BitVec 64 => op')
            (fun op' m' => op.toNat < op'.toNat ∧ op'.toNat ≤ osz.toNat + 1 ∧ mL = m') ?_ ?_
          · rintro _ op' _ ⟨hgt, hle', rfl⟩
            rw [Blocks.get_here]
            exact hJop op' mL (by omega) ⟨hle', rfl⟩
          · intro _ hJnext
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hbin_ow : (vsL.watch_stk[ooff.toNat + op.toNat]'(by omega) &&&
                    0x80000000#32) ≠ 0#32 := by assumption
                have hl_ow : (vsL.watch_stk[ooff.toNat + op.toNat]'(by omega) &&&
                    0x7FFFFFFF#32) = l := by assumption
                rename_i mR wstkR hwR_eq _ hmR
                have hidx_bin : ∀ ow', vsL.watch_stk[ooff.toNat + op.toNat]? = some ow' →
                    (ow' &&& 0x80000000#32) ≠ 0#32 ∧ (ow' &&& 0x7FFFFFFF#32) = l := by
                  intro ow' hq; rw [List.getElem?_eq_getElem (by omega)] at hq
                  cases hq; exact ⟨hbin_ow, hl_ow⟩
                have hrl30 : rl.toNat < 2 ^ 30 := by omega
                have stR := elsState_watchReplace_bin stL hrl_ltL hrl30 heqv_l_rl hidx_bin
                have hpreR := denseWatchSliceOk_replace_bin_at hpre hrl_ltL hrl30 heqv_l_rl hidx_bin
                have hsufR := denseWatchSliceOk_replace_bin_at hsuf hrl_ltL hrl30 heqv_l_rl hidx_bin
                have hrestR : ArrSet hL elsLitRest { vsL with watch_stk := wstkR } =
                    ArrSet hL elsLitRest vsL := ArrSet.congr_vals fun a ha => by
                  have hnot : a ∉ elsLitArrs := by
                    simpa [elsLitRest, List.mem_filter] using (List.mem_filter.mp ha).2
                  cases a <;> first | exact absurd (by decide) hnot | rfl
                exact hJop_out (op, { vsL with watch_stk := wstkR }) mR
                  ⟨by rw [hwR_eq]; exact stR, rfl, rfl, rfl, by rw [hwR_eq]; exact hpreR,
                   by rw [hwR_eq]; exact hsufR,
                   by dsimp only; rw [hrestR]; simpa only [FullHdr.At, sep_assoc] using hmR⟩
              · ftactic =>
                have hop1 : (op + 1).toNat = op.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
                exact ⟨by omega, by omega, rfl⟩
              · ftactic =>
                have hop2 : (op + 2).toNat = op.toNat + 2 := by rw [BitVec.toNat_add]; simp; omega
                exact ⟨by omega, by omega, rfl⟩
        · ftactic =>
          exact hJop_out (op, vsL) mL ⟨stL, rfl, rfl, rfl, hpre, hsuf, hmL_u⟩

private abbrev elsLitOccBranchAst (Jloop Jstep Jout : Cont [i64, i64, i64, i64, i64])
    (hp wvecPtr scrPtr dcap dn pi2 qi : BitVec 64) (l rl w0 cr : BitVec 32) :
    Expr Val Cont [.bool] :=
  Expr.call (as := [i64, i32, i32, i32]) (bs := [i64]) "kissat_sweep_substitute_arena"
    (Arg.var hp, Arg.var cr, Arg.var l, Arg.var rl, ()) fun p =>
  litSx (Arg.imm 32) fun p1 => litLshr64 (Arg.var p.1) (Arg.var p1.1) fun p2 =>
  litTr64 (Arg.var p2.1) fun p3 =>
  litN64 (Arg.var p.1) (Arg.imm 4294967295) fun p => litTr64 (Arg.var p.1) fun p =>
  litA64 (Arg.var hp) (Arg.imm 120) fun p4 => Expr.load i64 (Arg.var p4.1) fun ld =>
  litZ32 (Arg.var l) fun p5 => litSx (Arg.imm 1) fun p6 =>
  litShl64 (Arg.var p5.1) (Arg.var p6.1) fun p7 => litM64 (Arg.var p7.1) (Arg.imm 4) fun p8 =>
  litA64 (Arg.var wvecPtr) (Arg.var p8.1) fun p9 => Expr.load i32 (Arg.var p9.1) fun ld1 =>
  litZ32 (Arg.var ld1) fun p10 =>
  litC32 .eq (Arg.var p3.1) (Arg.imm 0) fun p11 =>
  Expr.jnz (Arg.var p11.1)
    (litA64 (Arg.var p10.1) (Arg.var qi) fun p => litM64 (Arg.var p.1) (Arg.imm 4) fun p =>
    litA64 (Arg.var ld) (Arg.var p.1) fun p => Expr.store (t := i32) (Arg.var w0) (Arg.var p.1)
      (litA64 (Arg.var p10.1) (Arg.var qi) fun p => litA64 (Arg.var p.1) (Arg.imm 1) fun p =>
      litM64 (Arg.var p.1) (Arg.imm 4) fun p => litA64 (Arg.var ld) (Arg.var p.1) fun p =>
      Expr.store (t := i32) (Arg.var cr) (Arg.var p.1)
        (litA64 (Arg.var qi) (Arg.imm 2) fun p =>
        Expr.jump Jout (Arg.var ld, Arg.var dn, Arg.var p10.1, Arg.var pi2, Arg.var p.1, ()))))
    (litC32 .eq (Arg.var p3.1) (Arg.imm 1) fun p12 =>
    Expr.jnz (Arg.var p12.1)
      (litA64 (Arg.var p10.1) (Arg.var qi) fun p => litM64 (Arg.var p.1) (Arg.imm 4) fun p =>
      litA64 (Arg.var ld) (Arg.var p.1) fun p => Expr.store (t := i32) (Arg.var w0) (Arg.var p.1)
        (litA64 (Arg.var p10.1) (Arg.var qi) fun p => litA64 (Arg.var p.1) (Arg.imm 1) fun p =>
        litM64 (Arg.var p.1) (Arg.imm 4) fun p => litA64 (Arg.var ld) (Arg.var p.1) fun p =>
        Expr.store (t := i32) (Arg.var cr) (Arg.var p.1)
          (litA64 (Arg.var qi) (Arg.imm 2) fun p =>
          Expr.jump Jloop (Arg.var ld, Arg.var dn, Arg.var p10.1, Arg.var pi2, Arg.var p.1, ()))))
      (Expr.group (sig := [[i64, i64, i64]]) (fun _ => Blocks.cons (fun p =>
        Expr.jump Jstep (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var pi2, Arg.var qi, ()))
        Blocks.nil) fun Js =>
      litC32 .eq (Arg.var p3.1) (Arg.imm 2) fun p13 =>
      Expr.jnz (Arg.var p13.1)
        (Expr.group (sig := [[i64, i64, i64]]) (fun _ => Blocks.cons (fun p =>
          Expr.jump Js.1 (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, ())) Blocks.nil) fun Js =>
        elsLitDeferPushBinAst Js.1 Jout hp wvecPtr ld scrPtr dcap dn p10.1 pi2 qi l rl p.1)
        (Expr.group (sig := [[i64, i64, i64]]) (fun _ => Blocks.cons (fun p =>
          Expr.jump Js.1 (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, ())) Blocks.nil) fun Js =>
        litC32 .eq (Arg.var p3.1) (Arg.imm 3) fun p14 =>
        Expr.jnz (Arg.var p14.1)
          (Expr.group (sig := [[i64, i64, i64]]) (fun _ => Blocks.cons (fun p =>
            Expr.jump Js.1 (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, ())) Blocks.nil) fun Js =>
          elsLitDeferPushOccAst Js.1 Jout hp wvecPtr ld scrPtr dcap dn p10.1 pi2 qi l rl p.1 cr)
          (Expr.jump Js.1 (Arg.var ld, Arg.var dn, Arg.var p10.1, ())))))

private theorem elsLit_occ_branch_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hElsAr : Γ.Has "kissat_sweep_substitute_arena" sweepElsArSpec)
    {Jloop Jstep Jout : Cont [i64, i64, i64, i64, i64]}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hL : FullHdr}
    {vs0 vsL : ArrVals} {l rl w0 cr : BitVec 32} {dcap sz dn off pi qi : BitVec 64}
    {R : Mem 64 → Prop} {mL : Mem 64}
    (stL : ElsState F0 F_cur l.toNat h0 vs0 hL vsL)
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
      Jloop (wP, dn', off', pi + 1 + 1, qi', ()) m')
    (hJstep : ∀ wP dn' off' h' vs' m',
      ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' (pi + 1 + 1) qi h' vs' m' →
      Jstep (wP, dn', off', pi + 1 + 1, qi, ()) m')
    (hJout : ∀ wP dn' off' qi' h' vs' m',
      ElsLitExitInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' (pi + 1 + 1) qi' h' vs' m' →
      Jout (wP, dn', off', pi + 1 + 1, qi', ()) m') :
    wp Γ Q X (elsLitOccBranchAst Jloop Jstep Jout hp h0.watch_vec h0.scratch_buf
      dcap dn (pi + 1 + 1) qi l rl w0 cr) mL := by
  have hl_ltL : l.toNat < 2 * hL.cur_vars.toNat := by rw [stL.cur_vars]; exact hl_lt
  have hrl_ltL : rl.toNat < 2 * hL.cur_vars.toNat := by rw [stL.cur_vars]; exact hrl_lt
  have hrl_ne_l : rl.toNat ≠ l.toNat := by omega
  have hwcapL := stL.bounds.dense.wcap_lt; unfold dimacsBound at hwcapL
  have hwl_leL := stL.bounds.dense.wlen_le
  have hbdL := stL.inv.watches.layout.bounds l.toNat hl_ltL
  have hpi1 : (pi + 1).toNat = pi.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  have hpi2 : (pi + 1 + 1).toNat = pi.toNat + 2 := by rw [BitVec.toNat_add, hpi1]; simp; omega
  have hrest2' : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
      vsL.watch_stk l.toNat (off.toNat + (pi + 1 + 1).toNat) (sz.toNat - (pi + 1 + 1).toNat) :=
    denseWatchSliceOk_cast (by omega) (by omega) hrest2
  refine els_call_substitute_arena hElsAr stL hcr_ref0 hl_ltL hrl_ltL hneq_var heqv_l_rl hmL ?_
  intro res hA vsA mA stA hscrA hszA hcpyA hst_c hst2 hst3 hmA
  have hcfgA : h0.CfgEq hA := stA.frame.hdr.cfg
  have hmA_u := elsLit_unpack_cfg hcfgA hmA
  clear hmA
  obtain ⟨hoffA, hszA', hpreA, hsufA⟩ :=
    elsLit_reloc_slices stL stA hl_lt hoffL hszL (by omega) (by omega) hszA hcpyA hpre hrest2'
  have hwvA_len : vsA.watch_vec.length = 4 * hA.max_vars.toNat := stA.lens .watch_vec (by decide)
  have hwsA_len : vsA.watch_stk.length = hA.wcap.toNat := stA.lens .watch_stk (by decide)
  have hcvA_le := stA.bounds.dense.cur_vars_le
  have hmvA := stA.bounds.dense.max_vars_lt; unfold dimacsBound at hmvA
  have hwcapA := stA.bounds.dense.wcap_lt; unfold dimacsBound at hwcapA
  have hwl_leA := stA.bounds.dense.wlen_le
  have hl_ltA : l.toNat < 2 * hA.cur_vars.toNat := by rw [stA.cur_vars]; exact hl_lt
  have hbdA := stA.inv.watches.layout.bounds l.toNat hl_ltA
  have hptrA_ws : hA.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hcfgA
  have hrefsA : arenaClauseRefs vsA.arena hA.arena_len.toNat =
      arenaClauseRefs vsL.arena hL.arena_len.toNat := stA.refs.trans stL.refs.symm
  have hcr_refA : cr.toNat ∈ arenaClauseRefs vsA.arena hA.arena_len.toNat := by
    rw [hrefsA]; exact hcr_ref0
  have hdefA : ElsDefBufOk F_cur hA.cur_vars.toNat hA.arena_len.toNat vsA.arena vsA.scratch_buf rl
      dcap.toNat dn.toNat := by
    rw [stA.cur_vars, ← stL.cur_vars, hscrA]; exact elsDefBufOk_with_refs hdef hrefsA
  have hscrTA : ∀ idx, 1280 ≤ idx → vsA.scratch_buf[idx]? = vs0.scratch_buf[idx]? :=
    fun idx hidx => by rw [hscrA]; exact hscrT idx hidx
  have hl2A : 2 * l.toNat < vsA.watch_vec.length := by omega
  let offA := BitVec.setWidth 64 (vsA.watch_vec[2 * l.toNat]'hl2A)
  have hoffA_n : offA.toNat = (vsA.watch_vec[2 * l.toNat]'hl2A).toNat := by
    simp only [offA, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := (vsA.watch_vec[2 * l.toNat]'hl2A).isLt; omega)
  have hsufA2 : DenseWatchSliceOk F_cur hA.cur_vars.toNat hA.arena_len.toNat vsA.arena
      vsA.watch_stk l.toNat (offA.toNat + pi.toNat + 2) (sz.toNat - pi.toNat - 2) :=
    denseWatchSliceOk_cast (by dsimp only [offA]; omega) (by omega) hsufA
  let pay := BitVec.setWidth 32 (res &&& 0xFFFFFFFF#64)
  have hpay_n : pay.toNat = (res &&& 0xFFFFFFFF#64).toNat := elsLit_pay_toNat res
  sym =>
    fsteps_nogrp
    · ftactic =>
      rw [hptrA_ws]
      rename_i w1 hw1_eq _ _ mS w2 hw2_eq _ hmS
      have hw2_eq' : w2 = (vsA.watch_stk.set (offA.toNat + qi.toNat) w0).set
          (offA.toNat + qi.toNat + 1) cr := by
        rw [hw2_eq, hw1_eq,
          show qi.toNat + (vsA.watch_vec[2 * l.toNat]'hl2A).toNat = offA.toNat + qi.toNat by omega]
      exact hJout h0.watch_stk dn offA (qi + 2) hA { vsA with watch_stk := w2 } mS
        (elsLit_copy2 stA hl_lt hoffA hszA' hqp hpi2_le hpreA hsufA2
          hnb0 hsz30 hcr_lt0 hcr_refA hdefA hscrTA hw2_eq'
          (by simpa only [FullHdr.At, sep_assoc] using hmS)).toExit
    · ftactic =>
      rw [hptrA_ws]
      rename_i w1 hw1_eq _ _ mS w2 hw2_eq _ hmS
      have hw2_eq' : w2 = (vsA.watch_stk.set (offA.toNat + qi.toNat) w0).set
          (offA.toNat + qi.toNat + 1) cr := by
        rw [hw2_eq, hw1_eq,
          show qi.toNat + (vsA.watch_vec[2 * l.toNat]'hl2A).toNat = offA.toNat + qi.toNat by omega]
      exact hJloop h0.watch_stk dn offA (qi + 2) hA { vsA with watch_stk := w2 } mS
        (elsLit_copy2 stA hl_lt hoffA hszA' hqp hpi2_le hpreA hsufA2
          hnb0 hsz30 hcr_lt0 hcr_refA hdefA hscrTA hw2_eq'
          (by simpa only [FullHdr.At, sep_assoc] using hmS))
    · ftactic =>
      refine wp_join_state (ts := [i64, i64, i64])
        (proj := fun s : BitVec 64 × BitVec 64 × BitVec 64 × FullHdr × ArrVals =>
          (s.1, s.2.1, s.2.2.1, ()))
        (fun (wP, dn', off', h', vs') m' =>
          ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' (pi + 1 + 1) qi h' vs' m')
        ?_ ?_
      · rintro _ ⟨wP, dn', off', h', vs'⟩ m' inv'
        rw [Blocks.get_here]; dsimp only
        exact hJstep wP dn' off' h' vs' m' inv'
      · intro _ hJ234
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hst_eq2 : BitVec.setWidth 32 (res >>> 32) = 2#32 := by assumption
            obtain ⟨hpay_lt, hent_pay⟩ := hst2 (elsLit_st_eq hst_c hst_eq2 (by decide))
            refine wp_join_state (ts := [i64, i64, i64])
              (proj := fun s : BitVec 64 × BitVec 64 × BitVec 64 × FullHdr × ArrVals =>
                (s.1, s.2.1, s.2.2.1, ()))
              (fun (wP, dn', off', h', vs') m' =>
                ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' (pi + 1 + 1) qi
                  h' vs' m') ?_ ?_
            · rintro _ ⟨wP, dn', off', h', vs'⟩ m' inv'
              rw [Blocks.get_here]; dsimp only
              exact hJ234 (wP, dn', off', h', vs') m' inv'
            · intro _ hJc2
              rw [hptrA_ws]
              exact elsLit_defer_push_bin_wp hPush stA hl_lt hrl_ne_l hoffA hszA' (by omega)
                (by omega) hpreA hsufA hdefA hscrTA
                (by change (BitVec.setWidth 32 (res &&& 0xFFFFFFFF#64)).toNat < _
                    rw [elsLit_pay_toNat]; exact hpay_lt)
                (by change (cnfOfClauses F_cur).EntailsClause
                      (cnfClause [rl.toNat, (BitVec.setWidth 32 (res &&& 0xFFFFFFFF#64)).toNat])
                    rw [elsLit_pay_toNat]; exact hent_pay) hmA_u
                (fun wP dn' off' h' vs' m' inv' => hJc2 (wP, dn', off', h', vs') m' inv')
                (fun wP dn' off' h' vs' m' inv' => hJout wP dn' off' qi h' vs' m' inv')
          · ftactic =>
            refine wp_join_state (ts := [i64, i64, i64])
              (proj := fun s : BitVec 64 × BitVec 64 × BitVec 64 × FullHdr × ArrVals =>
                (s.1, s.2.1, s.2.2.1, ()))
              (fun (wP, dn', off', h', vs') m' =>
                ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' (pi + 1 + 1) qi
                  h' vs' m') ?_ ?_
            · rintro _ ⟨wP, dn', off', h', vs'⟩ m' inv'
              rw [Blocks.get_here]; dsimp only
              exact hJ234 (wP, dn', off', h', vs') m' inv'
            · intro _ hJ34
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hst_eq3 : BitVec.setWidth 32 (res >>> 32) = 3#32 := by assumption
                  obtain ⟨hpay3, hpay_lt31⟩ := hst3 (elsLit_st_eq hst_c hst_eq3 (by decide))
                  refine wp_join_state (ts := [i64, i64, i64])
                    (proj := fun s : BitVec 64 × BitVec 64 × BitVec 64 × FullHdr × ArrVals =>
                      (s.1, s.2.1, s.2.2.1, ()))
                    (fun (wP, dn', off', h', vs') m' =>
                      ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' (pi + 1 + 1) qi
                        h' vs' m') ?_ ?_
                  · rintro _ ⟨wP, dn', off', h', vs'⟩ m' inv'
                    rw [Blocks.get_here]; dsimp only
                    exact hJ34 (wP, dn', off', h', vs') m' inv'
                  · intro _ hJc3
                    rw [hptrA_ws]
                    exact elsLit_defer_push_occ_wp hPush stA hl_lt hrl_ne_l hoffA hszA' (by omega)
                      (by omega) hpreA hsufA hdefA hscrTA
                      (by change 3 ≤ (BitVec.setWidth 32 (res &&& 0xFFFFFFFF#64)).toNat
                          rw [elsLit_pay_toNat]; exact hpay3)
                      (by change (BitVec.setWidth 32 (res &&& 0xFFFFFFFF#64)).toNat < 0x80000000
                          rw [elsLit_pay_toNat]; exact hpay_lt31) hcr_lt0 hcr_refA hmA_u
                      (fun wP dn' off' h' vs' m' inv' => hJc3 (wP, dn', off', h', vs') m' inv')
                      (fun wP dn' off' h' vs' m' inv' => hJout wP dn' off' qi h' vs' m' inv')
                · ftactic =>
                  rw [hptrA_ws]
                  exact hJ34 (h0.watch_stk, dn, offA, hA, vsA) mA
                    ⟨rfl, stA, hoffA, hszA', by omega, by omega, hpreA, hsufA, hdefA, hscrTA,
                     elsLit_pack_cfg hcfgA hmA_u⟩

private abbrev elsLitBinBranchAst (Jloop Jstep Jout : Cont [i64, i64, i64, i64, i64])
    (hp valsPtr wvecPtr wstkPtr scrPtr nlits dcap dn off pi1 qi : BitVec 64)
    (l rl w0 ot : BitVec 32) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    litA64 (Arg.var off) (Arg.var qi) fun p => litM64 (Arg.var p.1) (Arg.imm 4) fun p =>
    litA64 (Arg.var wstkPtr) (Arg.var p.1) fun p => Expr.store (t := i32) (Arg.var w0) (Arg.var p.1)
      (litA64 (Arg.var qi) (Arg.imm 1) fun p =>
      Expr.jump Jloop (Arg.var wstkPtr, Arg.var dn, Arg.var off, Arg.var pi1, Arg.var p.1, ())))
    Blocks.nil) fun Js =>
  litZ32 (Arg.var ot) fun p1 => litC64 .uge (Arg.var p1.1) (Arg.var nlits) fun p2 =>
  Expr.jnz (Arg.var p2.1) (Expr.jump Js.1 ())
    (litX32 (Arg.var rl) (Arg.imm 1) fun p3 => litC32 .eq (Arg.var ot) (Arg.var p3.1) fun p4 =>
    Expr.jnz (Arg.var p4.1) (Expr.jump Js.1 ())
      (litZ32 (Arg.var ot) fun p5 => litA64 (Arg.var valsPtr) (Arg.var p5.1) fun p6 =>
      Expr.load i8 (Arg.var p6.1) fun ld =>
      litTr32_8 (Arg.imm 0) fun p7 => litSx8_32 (Arg.var ld) fun p8 =>
      litSx8_32 (Arg.var p7.1) fun p9 => litC32 .slt (Arg.var p8.1) (Arg.var p9.1) fun p10 =>
      Expr.jnz (Arg.var p10.1)
        (litA64 (Arg.var off) (Arg.var qi) fun p => litM64 (Arg.var p.1) (Arg.imm 4) fun p =>
        litA64 (Arg.var wstkPtr) (Arg.var p.1) fun p =>
        Expr.store (t := i32) (Arg.var w0) (Arg.var p.1)
          (litA64 (Arg.var qi) (Arg.imm 1) fun p =>
          Expr.jump Jout (Arg.var wstkPtr, Arg.var dn, Arg.var off, Arg.var pi1, Arg.var p.1, ())))
        (litTr32_8 (Arg.imm 0) fun p11 => litSx8_32 (Arg.var ld) fun p12 =>
        litSx8_32 (Arg.var p11.1) fun p13 => litC32 .sgt (Arg.var p12.1) (Arg.var p13.1) fun p14 =>
        Expr.jnz (Arg.var p14.1)
          (litA64 (Arg.var off) (Arg.var qi) fun p => litM64 (Arg.var p.1) (Arg.imm 4) fun p =>
          litA64 (Arg.var wstkPtr) (Arg.var p.1) fun p =>
          Expr.store (t := i32) (Arg.var w0) (Arg.var p.1)
            (litA64 (Arg.var qi) (Arg.imm 1) fun p =>
            Expr.jump Jloop (Arg.var wstkPtr, Arg.var dn, Arg.var off, Arg.var pi1, Arg.var p.1,
              ())))
          (litC32 .eq (Arg.var ot) (Arg.var rl) fun p15 =>
          Expr.jnz (Arg.var p15.1)
            (litA64 (Arg.var off) (Arg.var qi) fun p => litM64 (Arg.var p.1) (Arg.imm 4) fun p =>
            litA64 (Arg.var wstkPtr) (Arg.var p.1) fun p =>
            Expr.store (t := i32) (Arg.var w0) (Arg.var p.1)
              (litA64 (Arg.var qi) (Arg.imm 1) fun p =>
              Expr.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit"
                (Arg.var hp, Arg.var l, ()) fun _ =>
              Expr.jump Jout (Arg.var wstkPtr, Arg.var dn, Arg.var off, Arg.var pi1, Arg.var p.1,
                ())))
            (litZ32 (Arg.var ot) fun p => litSx (Arg.imm 1) fun p1 =>
            litShl64 (Arg.var p.1) (Arg.var p1.1) fun p => litM64 (Arg.var p.1) (Arg.imm 4) fun p =>
            litA64 (Arg.var wvecPtr) (Arg.var p.1) fun p => Expr.load i32 (Arg.var p.1) fun ld =>
            litZ32 (Arg.var ld) fun pOoff =>
            litZ32 (Arg.var ot) fun p => litSx (Arg.imm 1) fun p1 =>
            litShl64 (Arg.var p.1) (Arg.var p1.1) fun p => litA64 (Arg.var p.1) (Arg.imm 1) fun p =>
            litM64 (Arg.var p.1) (Arg.imm 4) fun p =>
            litA64 (Arg.var wvecPtr) (Arg.var p.1) fun p => Expr.load i32 (Arg.var p.1) fun ld =>
            litZ32 (Arg.var ld) fun pOsz =>
            elsLitOpScanPushAst Jstep Jout hp wvecPtr wstkPtr scrPtr dcap dn off pi1 qi
              pOoff.1 pOsz.1 l rl ot)))))

private theorem elsLit_bin_branch_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hUnit : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {Jloop Jstep Jout : Cont [i64, i64, i64, i64, i64]}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hL : FullHdr}
    {vs0 vsL : ArrVals} {l rl w0 : BitVec 32} {dcap sz dn off pi qi : BitVec 64}
    {R : Mem 64 → Prop} {mL : Mem 64}
    (stL : ElsState F0 F_cur l.toNat h0 vs0 hL vsL)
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
    (hent0 : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [l.toNat, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hdef : ElsDefBufOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.scratch_buf
      rl dcap.toNat dn.toNat)
    (hscrT : ∀ idx, 1280 ≤ idx → vsL.scratch_buf[idx]? = vs0.scratch_buf[idx]?)
    (hmL_u : (Eq (hL.At hp) ⋆ array (t := i8) h0.values vsL.values ⋆
      array (t := i32) h0.watch_vec vsL.watch_vec ⋆ array (t := i32) h0.watch_stk vsL.watch_stk ⋆
      array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ ArrSet hL elsLitRest vsL ⋆ R) mL)
    (hJloop : ∀ wP dn' off' qi' h' vs' m',
      ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' (pi + 1) qi' h' vs' m' →
      Jloop (wP, dn', off', pi + 1, qi', ()) m')
    (hJstep : ∀ wP dn' off' h' vs' m',
      ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' (pi + 1) qi h' vs' m' →
      Jstep (wP, dn', off', pi + 1, qi, ()) m')
    (hJout : ∀ wP dn' off' qi' h' vs' m',
      ElsLitExitInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' (pi + 1) qi' h' vs' m' →
      Jout (wP, dn', off', pi + 1, qi', ()) m') :
    wp Γ Q X (elsLitBinBranchAst Jloop Jstep Jout hp h0.values h0.watch_vec h0.watch_stk
      h0.scratch_buf (h0.cur_vars <<< 1#64) dcap dn off (pi + 1) qi l rl w0
      (w0 &&& 0x7FFFFFFF#32)) mL := by
  have hcvL : hL.cur_vars = h0.cur_vars := stL.cur_vars
  have hl_ltL : l.toNat < 2 * hL.cur_vars.toNat := by rw [hcvL]; exact hl_lt
  have hmvL := stL.bounds.dense.max_vars_lt; unfold dimacsBound at hmvL
  have hcv_leL := stL.bounds.dense.cur_vars_le
  have hwcapL := stL.bounds.dense.wcap_lt; unfold dimacsBound at hwcapL
  have hwl_leL := stL.bounds.dense.wlen_le
  have hvaL_len : vsL.values.length = 2 * hL.max_vars.toNat := stL.lens .values (by decide)
  have hwvL_len : vsL.watch_vec.length = 4 * hL.max_vars.toNat := stL.lens .watch_vec (by decide)
  have hwsL_len : vsL.watch_stk.length = hL.wcap.toNat := stL.lens .watch_stk (by decide)
  have hbdL := stL.inv.watches.layout.bounds l.toNat hl_ltL
  have hpi1 : (pi + 1).toNat = pi.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  let ot := w0 &&& 0x7FFFFFFF#32
  have hot_ltL : ot.toNat < 2 * hL.cur_vars.toNat := hpay0
  refine wp_join_state0 (fun (_ : Unit) mj2 => mj2 = mL) ?_ ?_
  · rintro _ _ mj2 rfl
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i mS wstkS hwS_eq _ hmS
        exact hJloop h0.watch_stk dn off (qi + 1) hL { vsL with watch_stk := wstkS } mS
          (elsLit_copy1 stL hl_lt hoffL hszL hqp hpi_lt hpre hrest hbin0 hne_s0 hpay0 hent0 hdef
            hscrT hwS_eq (by simpa only [FullHdr.At, sep_assoc] using hmS))
  · intro _ hJskip
    sym =>
      fsteps_nogrp
      · ftactic => exact hJskip () mL rfl
      · ftactic => exact hJskip () mL rfl
      · ftactic =>
        rename_i mS wstkS hwS_eq _ hmS
        exact hJout h0.watch_stk dn off (qi + 1) hL { vsL with watch_stk := wstkS } mS
          (elsLit_copy1 stL hl_lt hoffL hszL hqp hpi_lt hpre hrest hbin0 hne_s0 hpay0 hent0 hdef
            hscrT hwS_eq (by simpa only [FullHdr.At, sep_assoc] using hmS)).toExit
      · ftactic =>
        rename_i mS wstkS hwS_eq _ hmS
        exact hJloop h0.watch_stk dn off (qi + 1) hL { vsL with watch_stk := wstkS } mS
          (elsLit_copy1 stL hl_lt hoffL hszL hqp hpi_lt hpre hrest hbin0 hne_s0 hpay0 hent0 hdef
            hscrT hwS_eq (by simpa only [FullHdr.At, sep_assoc] using hmS))
      · ftactic =>
        have hot_rl : ot = rl := by assumption
        rename_i mS wstkS hwS_eq _ hmS
        have inv1 := elsLit_copy1 stL hl_lt hoffL hszL hqp hpi_lt hpre hrest hbin0 hne_s0 hpay0
          hent0 hdef hscrT hwS_eq (by simpa only [FullHdr.At, sep_assoc] using hmS)
        have hent_u : (cnfOfClauses F_cur).EntailsClause (cnfClause [l.toNat]) :=
          els_entails_unit_of_dup (els_entails_bin_subst (litEquiv_refl _ _) heqv_l_rl.symm
            (by rw [← hot_rl]; exact hent0))
        refine els_call_assign_unit hUnit inv1.st hl_ltL hent_u inv1.mem ?_
        intro _ hA vsA mA stA harA hwvA hwsA _ hscrA _ hmA
        have hcvA : hA.cur_vars = hL.cur_vars := stA.cur_vars.trans hcvL.symm
        have halA : hA.arena_len = hL.arena_len :=
          stA.frame.arena_len.trans stL.frame.arena_len.symm
        sym =>
          fsteps_nogrp
          ftactic =>
            have inv1e := inv1.toExit
            exact hJout h0.watch_stk dn off (qi + 1) hA vsA mA
              ⟨rfl, stA, by rw [hwvA]; exact inv1e.sz_eq, inv1e.qi_le, inv1e.pi_le,
               by rw [hcvA, halA, harA, hwvA, hwsA]; exact inv1e.pre,
               by rw [hcvA, halA, harA, hwvA, hwsA]; exact inv1e.suf,
               by rw [hcvA, halA, harA, hscrA]; exact inv1e.def_ok,
               fun idx hidx => by rw [hscrA]; exact inv1e.scr_tail idx hidx, hmA⟩
      · ftactic =>
        have hot_mod : ot.toNat = w0.toNat % 2 ^ 31 := by
          dsimp only [ot]; rw [BitVec.toNat_and]
          change (w0.toNat &&& (2 ^ 31 - 1)) = _
          exact Nat.and_two_pow_sub_one_eq_mod _ 31
        have hot2_ok : 2 * (w0.toNat % 2 ^ 31) < vsL.watch_vec.length := by omega
        have hot21_ok : 2 * (w0.toNat % 2 ^ 31) + 1 < vsL.watch_vec.length := by omega
        have hooff : (BitVec.setWidth 64 (vsL.watch_vec[2 * (w0.toNat % 2 ^ 31)]'hot2_ok)).toNat =
            watchOff vsL.watch_vec ot.toNat := by
          rw [hot_mod]; simp only [watchOff, BitVec.toNat_setWidth,
            List.getElem?_eq_getElem hot2_ok, Option.getD_some]
          exact Nat.mod_eq_of_lt (by
            have := (vsL.watch_vec[2 * (w0.toNat % 2 ^ 31)]'hot2_ok).isLt; omega)
        have hosz : (BitVec.setWidth 64
            (vsL.watch_vec[2 * (w0.toNat % 2 ^ 31) + 1]'hot21_ok)).toNat =
            watchSize vsL.watch_vec ot.toNat := by
          rw [hot_mod]; simp only [watchSize, BitVec.toNat_setWidth,
            List.getElem?_eq_getElem hot21_ok, Option.getD_some]
          exact Nat.mod_eq_of_lt (by
            have := (vsL.watch_vec[2 * (w0.toNat % 2 ^ 31) + 1]'hot21_ok).isLt; omega)
        have hsuf1 : DenseWatchSliceOk F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena
            vsL.watch_stk l.toNat (off.toNat + (pi + 1).toNat) (sz.toNat - (pi + 1).toNat) :=
          denseWatchSliceOk_cast (by omega) (by omega) hrest
        exact elsLit_op_scan_push_wp hPush (pi' := pi + 1) stL hl_lt hrl_lt hrl_ne_l heqv_l_rl
          hot_ltL hent0 hoffL hszL (by dsimp only; exact hooff) (by dsimp only; exact hosz)
          (by omega) (by omega) hpre hsuf1 hdef hscrT hmL_u hJstep
          (fun wP dn' off' h' vs' m' inv' => hJout wP dn' off' qi h' vs' m' inv')

/-! ## 5. Main Proof (`kissat_sweep_substitute_literal_wp`) -/

public theorem kissat_sweep_substitute_literal_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hUnit : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hElsAr : Γ.Has "kissat_sweep_substitute_arena" sweepElsArSpec) :
    ∀ args m Q X, sweepElsLitSpec args m Q X →
      Func.wp Γ kissat_sweep_substitute_literal_body args m Q X := by
  rintro ⟨hp, l, rl, ⟨⟩⟩ m Q X
    ⟨h0, F0, F_cur, vs0, R, hb0, hinvW0, hlen0, hl_lt, hrl_lt, hneq_var, heqv_l_rl, hm0, hQ⟩
  have hmv := hb0.dense.max_vars_lt; unfold dimacsBound at hmv
  have hcv_le := hb0.dense.cur_vars_le
  have hwcap := hb0.dense.wcap_lt; unfold dimacsBound at hwcap
  have hwl_le := hb0.dense.wlen_le
  have hva_len : vs0.values.length = 2 * h0.max_vars.toNat := hlen0 .values (by decide)
  have hwv_len : vs0.watch_vec.length = 4 * h0.max_vars.toNat := hlen0 .watch_vec (by decide)
  have hws_len : vs0.watch_stk.length = h0.wcap.toNat := hlen0 .watch_stk (by decide)
  have hscr_len : vs0.scratch_buf.length = h0.scratch_cap.toNat := hlen0 .scratch_buf (by decide)
  have st0_full : ElsState F0 F_cur (2 * h0.cur_vars.toNat) h0 vs0 h0 vs0 :=
    ⟨SweepDenseFrame.refl hinvW0.cur_level_zero, rfl, rfl, hb0,
     sweepDenseInvW_to_exceptL hinvW0 (2 * h0.cur_vars.toNat), hlen0,
     fun _ _ => rfl, rfl, rfl, fun _ _ _ _ => rfl, rfl⟩
  have st0 : ElsState F0 F_cur l.toNat h0 vs0 h0 vs0 :=
    ⟨SweepDenseFrame.refl hinvW0.cur_level_zero, rfl, rfl, hb0,
     sweepDenseInvW_to_exceptL hinvW0 l.toNat, hlen0,
     fun _ _ => rfl, rfl, rfl, fun _ _ _ _ => rfl, rfl⟩
  have hm := elsLit_unpack hm0
  clear hm0
  unfold Func.wp kissat_sweep_substitute_literal_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state0 (fun (_ : Unit) mj => mj = m) ?_ ?_
      · rintro _ _ mj rfl
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine elsLit_ret st0_full (fun _ _ => rfl) (fun hf => ?_)
              (elsLit_pack rfl hm) hQ
            have hne : h0.inconsistent ≠ 0#64 := by
              intro h0i; rw [h0i] at hf; simp at hf
            exact ⟨sweepDenseInvExceptL_unsat_of_inconsistent st0_full.inv hne, hne⟩
      · intro _ hJret
        sym =>
          fsteps_nogrp
          · ftactic => exact hJret () m rfl
          · ftactic => exact hJret () m rfl
          · ftactic => exact hJret () m rfl
          · ftactic => exact hJret () m rfl
          · ftactic => exact hJret () m rfl
          · ftactic =>
            refine wp_call_of_spec _ _ (hMaxV (h0.scratch_cap, ()) m _ X ?_)
            unfold kittenMaxVarsSpec; dsimp only
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_state1 (t := i64) (fun dcap : BitVec 64 => dcap)
                  (fun dcap mj => mj = m ∧ dcap.toNat ≤ 1280 ∧
                    dcap.toNat ≤ h0.scratch_cap.toNat) ?_ ?_
                · rintro _ dcap mj ⟨rfl, hdcap_le, hdcap_scr⟩
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      let sz := BitVec.setWidth 64 (vs0.watch_vec[2 * l.toNat + 1]'(by omega))
                      have hsz_eq0 : sz.toNat = watchSize vs0.watch_vec l.toNat := by
                        have h21 : 2 * l.toNat + 1 < vs0.watch_vec.length := by omega
                        simp only [sz, watchSize, BitVec.toNat_setWidth,
                          List.getElem?_eq_getElem h21, Option.getD_some]
                        exact Nat.mod_eq_of_lt (by
                          have := (vs0.watch_vec[2 * l.toNat + 1]'(by omega)).isLt; omega)
                      refine wp_join_state (ts := [i64, i64, i64, i64, i64])
                        (proj := fun s : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
                            BitVec 64 × FullHdr × ArrVals =>
                          (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()))
                        (fun (wstkP, dn, _, pi, qi, hL, vsL) mE =>
                          ElsLitExitInv F0 F_cur hp h0 vs0 l rl dcap sz R wstkP dn pi qi hL vsL
                            mE) ?_ ?_
                      · rintro _ ⟨wstkP, dn, _, pi, qi, hL, vsL⟩ mE inv
                        rw [Blocks.get_here]; dsimp only
                        rcases inv with
                          ⟨rfl, stL, hszL, hqp, hps, hpre, hsuf, hdef, hscrT, hmE⟩
                        exact elsLit_tail_flush_wp hPush stL hl_lt hrl_lt hszL hqp hps
                          hpre hsuf hdef hscrT hmE hQ
                      · intro _ hJout
                        have hinv0_slice : DenseWatchSliceOk F_cur h0.cur_vars.toNat
                            h0.arena_len.toNat vs0.arena vs0.watch_stk l.toNat
                            (watchOff vs0.watch_vec l.toNat) (watchSize vs0.watch_vec l.toNat) := by
                          have hmw := hinvW0.witness.watches
                          simp only [ModeWatchesInv, hinvW0.dense_nz, ↓reduceIte] at hmw
                          exact hmw.slices l.toNat hl_lt
                        have hrl_ne_l : rl.toNat ≠ l.toNat := by omega
                        refine wp_while_state (ts := [i64, i64, i64, i64, i64])
                          (proj := fun s : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
                              BitVec 64 × FullHdr × ArrVals =>
                            (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()))
                          (fun s => sz.toNat - s.2.2.2.1.toNat)
                          (fun (wstkP, dn, off, pi, qi, hL, vsL) mL =>
                            ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wstkP dn off pi qi
                              hL vsL mL) ?_ ?_
                        · intro _ hJloop
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              have hl2 : 2 * l.toNat < vs0.watch_vec.length := by omega
                              let off0 := BitVec.setWidth 64 (vs0.watch_vec[2 * l.toNat]'hl2)
                              have hoff0 : off0.toNat = watchOff vs0.watch_vec l.toNat := by
                                simp only [off0, watchOff, BitVec.toNat_setWidth,
                                  List.getElem?_eq_getElem hl2, Option.getD_some]
                                exact Nat.mod_eq_of_lt (by
                                  have := (vs0.watch_vec[2 * l.toNat]'hl2).isLt; omega)
                              have hsuf0 : DenseWatchSliceOk F_cur h0.cur_vars.toNat
                                  h0.arena_len.toNat vs0.arena vs0.watch_stk l.toNat
                                  (off0.toNat + (0#64 : BitVec 64).toNat)
                                  (sz.toNat - (0#64 : BitVec 64).toNat) := by
                                have h1 : DenseWatchSliceOk F_cur h0.cur_vars.toNat
                                    h0.arena_len.toNat vs0.arena vs0.watch_stk l.toNat
                                    off0.toNat sz.toNat := by
                                  rw [hoff0, hsz_eq0]; exact hinv0_slice
                                exact denseWatchSliceOk_cast (by simp) (by simp) h1
                              refine hJloop (h0.watch_stk, 0#64, off0, 0#64, 0#64, h0, vs0) mj
                                ⟨rfl, st0, hoff0, hsz_eq0, Nat.le_refl _, Nat.zero_le _, .empty,
                                 hsuf0,
                                 elsDefBufOk_init hdcap_le (by rw [hscr_len]; exact hdcap_scr),
                                 (fun _ _ => rfl), elsLit_pack rfl hm⟩
                        · rintro _ ⟨wstkP, dn, off, pi, qi, hL, vsL⟩ mL inv hJloop
                          rw [Blocks.get_here]; dsimp only
                          rcases inv with
                            ⟨rfl, stL, hoffL, hszL, hqp, hps, hpre, hsuf, hdef, hscrT, hmL⟩
                          have hcfgL : h0.CfgEq hL := stL.frame.hdr.cfg
                          have hmL_u := elsLit_unpack_cfg hcfgL hmL
                          clear hmL
                          have hcvL : hL.cur_vars = h0.cur_vars := stL.cur_vars
                          have hl_ltL : l.toNat < 2 * hL.cur_vars.toNat := by rw [hcvL]; exact hl_lt
                          have hrl_ltL : rl.toNat < 2 * hL.cur_vars.toNat := by
                            rw [hcvL]; exact hrl_lt
                          have hmvL := stL.bounds.dense.max_vars_lt; unfold dimacsBound at hmvL
                          have hcv_leL := stL.bounds.dense.cur_vars_le
                          have hwcapL := stL.bounds.dense.wcap_lt; unfold dimacsBound at hwcapL
                          have hwl_leL := stL.bounds.dense.wlen_le
                          have hvaL_len : vsL.values.length = 2 * hL.max_vars.toNat :=
                            stL.lens .values (by decide)
                          have hwvL_len : vsL.watch_vec.length = 4 * hL.max_vars.toNat :=
                            stL.lens .watch_vec (by decide)
                          have hwsL_len : vsL.watch_stk.length = hL.wcap.toNat :=
                            stL.lens .watch_stk (by decide)
                          have hscrL_len : vsL.scratch_buf.length = hL.scratch_cap.toNat :=
                            stL.lens .scratch_buf (by decide)
                          have hbdL := stL.inv.watches.layout.bounds l.toNat hl_ltL
                          have hdn_le := hdef.dn_le; have hdcap_scrL := hdef.dcap_scr
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                              have hpi_lt : pi.toNat < sz.toNat := by
                                have h : pi.toNat <
                                    (vs0.watch_vec[2 * l.toNat + 1]'(by omega)).toNat % 2 ^ 64 := by
                                  assumption
                                simpa only [sz, BitVec.toNat_setWidth] using h
                              have hpi1 : (pi + 1).toNat = pi.toNat + 1 := by
                                rw [BitVec.toNat_add]; simp; omega
                              let w0 := vsL.watch_stk[off.toNat + pi.toNat]'(by omega)
                              refine wp_join_state (ts := [i64, i64, i64, i64, i64])
                                (proj := fun s : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
                                    BitVec 64 × FullHdr × ArrVals =>
                                  (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()))
                                (fun (wP, dn', off', pi', qi', h', vs') m' =>
                                  pi.toNat < pi'.toNat ∧
                                  ElsLitLoopInv F0 F_cur hp h0 vs0 l rl dcap sz R wP dn' off' pi'
                                    qi' h' vs' m') ?_ ?_
                              · rintro _ ⟨wP, dn', off', pi', qi', h', vs'⟩ m' ⟨hprog, inv'⟩
                                rw [Blocks.get_here]; dsimp only
                                exact hJloop (wP, dn', off', pi', qi', h', vs') m'
                                  (by dsimp only; omega) inv'
                              · intro _ hJstep
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                    -- Binary watch branch: (w0 &&& 0x80000000) ≠ 0
                                    have hbin_w0 : (w0 &&& 0x80000000#32) ≠ 0#32 := by assumption
                                    generalize hrem : sz.toNat - pi.toNat = rem at hsuf
                                    cases hsuf with
                                    | empty => omega
                                    | occ hget0 _ hnb =>
                                      have hget : vsL.watch_stk[off.toNat + pi.toNat]? = some w0 :=
                                        List.getElem?_eq_getElem (by omega)
                                      rw [hget] at hget0; cases hget0; exact absurd hnb hbin_w0
                                    | bin hget0 hbin0 hne_s0 hpay0 hent0 hrest0 =>
                                      have hget : vsL.watch_stk[off.toNat + pi.toNat]? = some w0 :=
                                        List.getElem?_eq_getElem (by omega)
                                      rw [hget] at hget0; cases hget0
                                      have hrest : DenseWatchSliceOk F_cur hL.cur_vars.toNat
                                          hL.arena_len.toNat vsL.arena vsL.watch_stk l.toNat
                                          (off.toNat + pi.toNat + 1) (sz.toNat - pi.toNat - 1) :=
                                        denseWatchSliceOk_cast rfl (by omega) hrest0
                                      exact elsLit_bin_branch_wp hUnit hPush stL hl_lt hrl_lt
                                        hrl_ne_l heqv_l_rl hoffL hszL hqp hpi_lt hpre hrest
                                        hbin0 hne_s0 hpay0 hent0 hdef hscrT hmL_u
                                        (fun wP dn' off' qi' h' vs' m' inv' =>
                                          hJloop (wP, dn', off', pi + 1, qi', h', vs') m'
                                            (by dsimp only; omega) inv')
                                        (fun wP dn' off' h' vs' m' inv' =>
                                          hJstep (wP, dn', off', pi + 1, qi, h', vs') m'
                                            ⟨by omega, inv'⟩)
                                        (fun wP dn' off' qi' h' vs' m' inv' =>
                                          hJout (wP, dn', off', pi + 1, qi', h', vs') m' inv')
                                  · ftactic =>
                                    -- Occ watch branch: pi + 1 >= sz (impossible by hsuf .occ!)
                                    have hnb_w0 : (w0 &&& 0x80000000#32) = 0#32 := by assumption
                                    have hge : sz.toNat ≤ (pi + 1).toNat := by
                                      have h : (vs0.watch_vec[2 * l.toNat + 1]'(by omega)).toNat %
                                          2 ^ 64 ≤ (pi.toNat + (1#64).toNat) % 2 ^ 64 := by
                                        assumption
                                      have hsz_t : sz.toNat =
                                          (vs0.watch_vec[2 * l.toNat + 1]'(by omega)).toNat %
                                            2 ^ 64 := by simp [sz, BitVec.toNat_setWidth]
                                      have h1 : (1 : BitVec 64).toNat = 1 := by decide
                                      omega
                                    generalize hrem : sz.toNat - pi.toNat = rem at hsuf
                                    cases hsuf with
                                    | empty => omega
                                    | bin hget0 hbin0 =>
                                      have hget : vsL.watch_stk[off.toNat + pi.toNat]? = some w0 :=
                                        List.getElem?_eq_getElem (by omega)
                                      rw [hget] at hget0; cases hget0; exact absurd hnb_w0 hbin0
                                    | occ => omega
                                  · ftactic =>
                                    -- Occ watch branch: pi + 1 < sz
                                    have hnb_w0 : (w0 &&& 0x80000000#32) = 0#32 := by assumption
                                    generalize hrem : sz.toNat - pi.toNat = rem at hsuf
                                    cases hsuf with
                                    | empty => omega
                                    | bin hget0 hbin0 =>
                                      have hget : vsL.watch_stk[off.toNat + pi.toNat]? = some w0 :=
                                        List.getElem?_eq_getElem (by omega)
                                      rw [hget] at hget0; cases hget0; exact absurd hnb_w0 hbin0
                                    | occ hget0 hget1 hnb0 hsz30 hcr_lt0 hcr_ref0 hrest2 =>
                                      have hget : vsL.watch_stk[off.toNat + pi.toNat]? = some w0 :=
                                        List.getElem?_eq_getElem (by omega)
                                      rw [hget] at hget0; cases hget0
                                      have hpi2_le : pi.toNat + 2 ≤ sz.toNat := by omega
                                      have hpi2 : (pi + 1 + 1).toNat = pi.toNat + 2 := by
                                        rw [BitVec.toNat_add, hpi1]; simp; omega
                                      let cr := vsL.watch_stk[off.toNat + pi.toNat + 1]'(by omega)
                                      have hcr_eq : vsL.watch_stk[off.toNat + pi.toNat + 1]? =
                                          some cr := List.getElem?_eq_getElem (by omega)
                                      rw [hcr_eq] at hget1
                                      have hcr_val := Option.some.inj hget1
                                      rw [← hcr_val] at hcr_lt0 hcr_ref0
                                      have hmL_pk := elsLit_pack_cfg hcfgL hmL_u
                                      clear hmL_u
                                      exact elsLit_occ_branch_wp hPush hElsAr stL hl_lt hrl_lt
                                        hneq_var heqv_l_rl hoffL hszL hqp hpi2_le hpre
                                        (denseWatchSliceOk_cast rfl (by omega) hrest2)
                                        hnb0 hsz30 hcr_lt0 hcr_ref0 hdef hscrT hmL_pk
                                        (fun wP dn' off' qi' h' vs' m' inv' =>
                                          hJloop (wP, dn', off', pi + 1 + 1, qi', h', vs') m'
                                            (by dsimp only; omega) inv')
                                        (fun wP dn' off' h' vs' m' inv' =>
                                          hJstep (wP, dn', off', pi + 1 + 1, qi, h', vs') m'
                                            ⟨by omega, inv'⟩)
                                        (fun wP dn' off' qi' h' vs' m' inv' =>
                                          hJout (wP, dn', off', pi + 1 + 1, qi', h', vs') m' inv')
                            · ftactic =>
                              exact hJout (h0.watch_stk, dn, off, pi, qi, hL, vsL) mL
                                ⟨rfl, stL, hszL, hqp, hps, hoffL ▸ hpre, hoffL ▸ hsuf, hdef, hscrT,
                                 elsLit_pack_cfg hcfgL hmL_u⟩
                            · ftactic =>
                              exact hJout (h0.watch_stk, dn, off, pi, qi, hL, vsL) mL
                                ⟨rfl, stL, hszL, hqp, hps, hoffL ▸ hpre, hoffL ▸ hsuf, hdef, hscrT,
                                 elsLit_pack_cfg hcfgL hmL_u⟩
                            · ftactic =>
                              exact hJout (h0.watch_stk, dn, off, pi, qi, hL, vsL) mL
                                ⟨rfl, stL, hszL, hqp, hps, hoffL ▸ hpre, hoffL ▸ hsuf, hdef, hscrT,
                                 elsLit_pack_cfg hcfgL hmL_u⟩
                · intro _ hJdcap
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hpos : 0 < (BitVec.setWidth 32 (BitVec.ofNat 64
                          (kittenMaxVars h0.scratch_cap.toNat))).toNat := by assumption
                      have hnz : kittenMaxVars h0.scratch_cap.toNat ≠ 0 := by
                        intro h0k; rw [h0k] at hpos; simp at hpos
                      have hge : kittenMinScr ≤ h0.scratch_cap.toNat := by
                        unfold kittenMaxVars at hnz
                        by_cases hlt : h0.scratch_cap.toNat < kittenMinScr
                        · simp only [hlt, ↓reduceIte] at hnz; exact absurd rfl hnz
                        · omega
                      unfold kittenMinScr at hge
                      exact ⟨rfl, by decide, by
                        have : (1280 : BitVec 64).toNat = 1280 := by decide
                        omega⟩
                    · ftactic =>
                      exact ⟨rfl, by decide, Nat.zero_le _⟩

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
