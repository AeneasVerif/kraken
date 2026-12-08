/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_forward_reconnect_irredundant`
(`Proofs.Forward.kissat_forward_reconnect_irredundant`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Src.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Common

private noncomputable abbrev riHdr (h : FullHdr) (oom wlen wu ag ni nr : BitVec 64) : FullHdr :=
  (((((h.set_oom oom).set_wlen wlen).set_wusable wu).set_arena_garbage ag).set_num_irred
    ni).set_num_redundant nr

private theorem riHdr_set_wlen_wu (h : FullHdr) (oom wl wu ag ni nr wl' wu' : BitVec 64) :
    ((riHdr h oom wl wu ag ni nr).set_wlen wl').set_wusable wu' =
      riHdr h oom wl' wu' ag ni nr := by
  cases h; rfl

private theorem riHdr_set_ag (h : FullHdr) (oom wl wu ag ni nr ag' : BitVec 64) :
    (riHdr h oom wl wu ag ni nr).set_arena_garbage ag' = riHdr h oom wl wu ag' ni nr := by
  cases h; rfl

private theorem riHdr_set_oom (h : FullHdr) (oom wl wu ag ni nr oom' : BitVec 64) :
    (riHdr h oom wl wu ag ni nr).set_oom oom' = riHdr h oom' wl wu ag ni nr := by
  cases h; rfl

private theorem riHdr_decClauseCount (h : FullHdr) (oom wl wu ag ni nr : BitVec 64)
    (hdr : BitVec 32) :
    decClauseCountHdr (riHdr h oom wl wu ag ni nr) hdr =
      riHdr h oom wl wu ag (decClauseCountHdr (riHdr h oom wl wu ag ni nr) hdr).num_irred
        (decClauseCountHdr (riHdr h oom wl wu ag ni nr) hdr).num_redundant := by
  dsimp only [decClauseCountHdr]
  split
  · cases h; rfl
  · split <;> split <;> cases h <;> rfl

private theorem riHdr_frame (h : FullHdr) (oom wl wu ag ni nr : BitVec 64) :
    DenseHdrFrame h (riHdr h oom wl wu ag ni nr) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ri_denseWatchesInv_of_mode {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar wvec wstk : List (BitVec 32)} (hdm : dm ≠ 0#64)
    (hm : ModeWatchesInv F_cur cv al wl dm ar wvec wstk) :
    DenseWatchesInv F_cur cv al wl ar wvec wstk := by
  simpa only [ModeWatchesInv, hdm, ↓reduceIte] using hm

private theorem ri_modeWatchesInv_of_dense {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar wvec wstk : List (BitVec 32)} (hdm : dm ≠ 0#64)
    (hd : DenseWatchesInv F_cur cv al wl ar wvec wstk) :
    ModeWatchesInv F_cur cv al wl dm ar wvec wstk := by
  simpa only [ModeWatchesInv, hdm, ↓reduceIte] using hd

private theorem ri_denseWatchesInv_congr_refs {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar ar' wvec wstk : List (BitVec 32)}
    (hrefs : arenaClauseRefs ar' al = arenaClauseRefs ar al)
    (hd : DenseWatchesInv F_cur cv al wl ar wvec wstk) :
    DenseWatchesInv F_cur cv al wl ar' wvec wstk :=
  ⟨hd.layout, fun l hl => denseWatchSliceOk_congr_refs hrefs (hd.slices l hl)⟩

private theorem ri_ok_to_flushLargeOk {h : FullHdr} {vals : List (BitVec 8)}
    {fl ar wvec wstk wsort : List (BitVec 32)}
    (hok : ReconnectIrredOk h vals fl ar wvec wstk wsort) :
    FlushLargeOk h wvec wstk wsort :=
  ⟨hok.max_vars_lt, hok.wcap_lt, hok.cur_vars_le, hok.wlen_le,
   hok.wvec_len, hok.wstk_len, hok.wsort_len⟩

private theorem ri_ok_to_arenaOk {h : FullHdr} {vals : List (BitVec 8)}
    {fl ar wvec wstk wsort : List (BitVec 32)}
    (hok : ReconnectIrredOk h vals fl ar wvec wstk wsort) :
    ArenaOk h ar :=
  ⟨hok.arena_len_le, hok.ar_len, by
    have := hok.arena_cap_lt; unfold dimacsBound at this; omega⟩

private theorem ri_ok_after_flush {h : FullHdr} {vals : List (BitVec 8)}
    {fl ar wvec wstk wsort wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' : BitVec 64}
    (hok : ReconnectIrredOk h vals fl ar wvec wstk wsort)
    (hfl : FlushLargeOk ((h.set_wlen wlen').set_wusable wu') wvec' wstk' wsort') :
    ReconnectIrredOk ((h.set_wlen wlen').set_wusable wu') vals fl ar wvec' wstk' wsort' :=
  { hok with
    wlen_le := hfl.wlen_le,
    wvec_len := hfl.wvec_len,
    wstk_len := hfl.wstk_len,
    wsort_len := hfl.wsort_len }

private abbrev RIState (F : FwdExtraFrame) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h : FullHdr) (vals : List (BitVec 8)) (ar0 : List (BitVec 32))
    (R : Mem 64 → Prop) (oom wlen wu ag ni nr : BitVec 64)
    (fl ar wvec wstk wsort : List (BitVec 32)) (m : Mem 64) : Prop :=
  let h' := riHdr h oom wlen wu ag ni nr
  ReconnectIrredOk h' vals fl ar wvec wstk wsort ∧
  ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
  DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen.toNat ar wvec wstk ∧
  ArenaVarsNodup h.arena_len.toNat ar ∧
  arenaClauseRefs ar h.arena_len.toNat = arenaClauseRefs ar0 h.arena_len.toNat ∧
  Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar ∧
  (Eq (h'.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
    array (t := i32) h.arena ar ⋆ array (t := i32) h.watch_vec wvec ⋆
    array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ F hp h' ⋆ R) m

private abbrev RIPost (F : FwdExtraFrame) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h : FullHdr) (vals : List (BitVec 8)) (ar0 : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ oom wlen wu ag ni nr fl ar wvec wstk wsort,
    RIState F F_cur hp h vals ar0 R oom wlen wu ag ni nr fl ar wvec wstk wsort m

private theorem ri_push_step_facts {F : FwdExtraFrame} {F_cur : List (List Nat)}
    {hp p : BitVec 64} {szv : BitVec 32} {h : FullHdr}
    {vals : List (BitVec 8)} {ar0 fl ar wvec wstk wsort : List (BitVec 32)}
    {R : Mem 64 → Prop} {oom wlen wu ag ni nr : BitVec 64} {m : Mem 64}
    (hst : RIState F F_cur hp h vals ar0 R oom wlen wu ag ni nr fl ar wvec wstk wsort m)
    (hp_ref : p.toNat ∈ arenaClauseRefs ar h.arena_len.toNat)
    (hsz_eq : szv.toNat = arenaClauseSize ar p.toNat)
    (hsz3 : 3 ≤ szv.toNat)
    {k : BitVec 32} (hk_lt : k.toNat < szv.toNat) :
    (p.toNat + 3 + k.toNat) < ar.length ∧
    (k + 1#32).toNat = k.toNat + 1 ∧
    (p.setWidth 32).toNat = p.toNat ∧
    (szv &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 ∧
    (p.setWidth 32) ≠ 0xFFFFFFFF#32 ∧
    ((szv &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 ∧
    3 ≤ (szv &&& 0x7FFFFFFF#32).toNat ∧
    (p.setWidth 32).toNat < 0x80000000 := by
  obtain ⟨hok, ha, _, _, _, _, _⟩ := hst
  have hwf := ha.refs_wf p.toNat hp_ref
  have hwf1 := hwf.1; have hwf3 := hwf.2.2.1; have hwf4 := hwf.2.2.2.1
  have harc : h.arena_cap.toNat < 2 * dimacsBound := hok.arena_cap_lt
  unfold dimacsBound at harc
  have hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat := hok.arena_len_le
  have har_len : ar.length = h.arena_cap.toNat := hok.ar_len
  have hsz_lt31 : szv.toNat < 2 ^ 31 := by omega
  have hmask := bv32_mask_7fffffff_props hsz3 hsz_lt31
  have hp32 : (p.setWidth 32).toNat = p.toNat := bv64_setWidth32_toNat (by omega)
  have hk1 : (k + 1#32).toNat = k.toNat + 1 := by bv_omega
  exact ⟨by omega, hk1, hp32, hmask.2.1,
    fwd_bv32_ne_sent_of_lt (by rw [hp32]; omega), hmask.1, hmask.2.2, by rw [hp32]; omega⟩

private theorem ri_markGarb_step {F : FwdExtraFrame} {F_cur : List (List Nat)}
    {hp p : BitVec 64} {hdrp szp : BitVec 32} {h : FullHdr}
    {vals : List (BitVec 8)} {ar0 fl ar ar' wvec wstk wsort : List (BitVec 32)}
    {R : Mem 64 → Prop} {oom wlen wu ag ni nr : BitVec 64} {m m' : Mem 64}
    (hF : FwdFrameOk F)
    (hst : RIState F F_cur hp h vals ar0 R oom wlen wu ag ni nr fl ar wvec wstk wsort m)
    (hp_ref : p.toNat ∈ arenaClauseRefs ar h.arena_len.toNat)
    (hhdr_eq : hdrp = arenaHdr ar p.toNat)
    (har'_eq : ar' = ar.set p.toNat (hdrp ||| 0x00080000#32))
    (hm' : (Eq (((riHdr h oom wlen wu ag ni nr).set_arena_garbage
        (ag + 3#64 + szp.setWidth 64)).At hp) ⋆
      array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆ array (t := i32) h.arena ar' ⋆
      array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
      array (t := i32) h.wsort wsort ⋆ F hp (riHdr h oom wlen wu ag ni nr) ⋆ R) m') :
    RIPost F F_cur hp h vals ar0 R m' := by
  subst har'_eq
  obtain ⟨hok, ha, hw, hnd, hrefs, hsrch, _⟩ := hst
  have hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat := hok.arena_len_le
  have har_len : ar.length = h.arena_cap.toNat := hok.ar_len
  have hal : h.arena_len.toNat ≤ ar.length := by omega
  let ar1 := ar.set p.toNat (arenaHdr ar p.toNat ||| 0x00080000#32)
  let ag' := ag + 3#64 + szp.setWidth 64
  have hmg := arenaClausesInv_markGarb hal ha hp_ref
  have hnd' := arenaVarsNodup_markGarb hal ha hnd hp_ref
  have hsrch' : Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar1 h.arena_len.toNat) ar1 :=
    arenaLargeSrchOk_markGarb hal ha hp_ref hsrch
  have hF_eq : F hp (riHdr h oom wlen wu ag' ni nr) = F hp (riHdr h oom wlen wu ag ni nr) :=
    (hF hp h _ (riHdr_frame h oom wlen wu ag' ni nr)).symm.trans
      (hF hp h _ (riHdr_frame h oom wlen wu ag ni nr))
  refine ⟨oom, wlen, wu, ag', ni, nr, fl, ar1, wvec, wstk, wsort,
    { hok with ar_len := (by dsimp only [ar1]; rw [List.length_set]; exact har_len) },
    hmg.2.1, ri_denseWatchesInv_congr_refs hmg.1 hw, hnd', hmg.1.trans hrefs, hsrch', ?_⟩
  rw [hF_eq, ← riHdr_set_ag h oom wlen wu ag ni nr ag']
  simpa only [ar1, hhdr_eq] using hm'

private theorem ri_sat_loop_bounds {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {fl ar wvec wstk wsort : List (BitVec 32)}
    {p : BitVec 64} {szp k : BitVec 32}
    (hok : ReconnectIrredOk h vals fl ar wvec wstk wsort)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hp_ref : p.toNat ∈ arenaClauseRefs ar h.arena_len.toNat)
    (hng : arenaClauseGarb ar p.toNat = false)
    (hsz_eq : szp.toNat = arenaClauseSize ar p.toNat)
    (hk_lt : k.toNat < szp.toNat) :
    p.toNat + 3 + k.toNat < ar.length ∧
    (ar[p.toNat + 3 + k.toNat]'(by
      have hwf := ha.refs_wf p.toNat hp_ref
      have _ := hwf.2.2.1; have _ := hwf.2.2.2.1
      have := hok.arena_len_le; have := hok.ar_len; omega)).toNat < vals.length ∧
    (k + 1#32).toNat = k.toNat + 1 := by
  have hwf := ha.refs_wf p.toNat hp_ref
  have hwf3 := hwf.2.2.1; have hwf4 := hwf.2.2.2.1
  have harc := hok.arena_cap_lt; unfold dimacsBound at harc
  have hal_le := hok.arena_len_le; have har_len := hok.ar_len
  have hpi_lt : p.toNat + 3 + k.toNat < ar.length := by omega
  have hcl_lt : (ar[p.toNat + 3 + k.toNat]'hpi_lt).toNat < 2 * h.cur_vars.toNat := by
    have hmem : (ar[p.toNat + 3 + k.toNat]'hpi_lt).toNat ∈ arenaClauseLits ar p.toNat := by
      rw [arenaClauseLits_mem_iff (by omega)]
      exact ⟨k.toNat, by omega, by rw [List.getElem?_eq_getElem hpi_lt, Option.getD_some]⟩
    exact ha.lits_lt p.toNat hp_ref hng _ hmem
  have hlv_lt : (ar[p.toNat + 3 + k.toNat]'hpi_lt).toNat < vals.length := by
    rw [hok.vals_len]; have := hok.cur_vars_le; omega
  have hk1 : (k + 1#32).toNat = k.toNat + 1 := by bv_omega
  exact ⟨hpi_lt, hlv_lt, hk1⟩

private theorem ri_push_post_state {F : FwdExtraFrame} {F_cur : List (List Nat)}
    {hp p : BitVec 64} {szp lit : BitVec 32} {h : FullHdr}
    {vals : List (BitVec 8)} {ar0 fl ar wvec wstk wsort wvec' wstk' wsort' : List (BitVec 32)}
    {R : Mem 64 → Prop} {oom wlen wu ag ni nr wlen' wu' : BitVec 64} {ok : Bool} {m m' : Mem 64}
    (hst : RIState F F_cur hp h vals ar0 R oom wlen wu ag ni nr fl ar wvec wstk wsort m)
    (hp_ref : p.toNat ∈ arenaClauseRefs ar h.arena_len.toNat)
    (hp32 : (p.setWidth 32).toNat = p.toNat)
    (hnb : ((szp &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32)
    (hszm3 : 3 ≤ (szp &&& 0x7FFFFFFF#32).toNat)
    (hp32_lt : (p.setWidth 32).toNat < 0x80000000)
    (hpost : PushWatchPost (riHdr h oom wlen wu ag ni nr) wvec wstk lit
      (szp &&& 0x7FFFFFFF#32) (p.setWidth 32) 2#32 ok wlen' wvec' wstk' wsort')
    (hm' : (Eq (((riHdr h oom wlen wu ag ni nr).set_wlen wlen').set_wusable wu' |>.At hp) ⋆
      array (t := i32) h.watch_vec wvec' ⋆ array (t := i32) h.watch_stk wstk' ⋆
      array (t := i32) h.wsort wsort' ⋆
      F hp (((riHdr h oom wlen wu ag ni nr).set_wlen wlen').set_wusable wu') ⋆
      (array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.arena ar ⋆ R)) m') :
    RIState F F_cur hp h vals ar0 R oom wlen' wu' ag ni nr fl ar wvec' wstk' wsort' m' := by
  obtain ⟨hok, ha, hw, hnd, hrefs, hsrch, _⟩ := hst
  obtain ⟨hwl', hwv', hws', hso', hlay', hoth', hokt, hokf⟩ := hpost
  have hw' := denseWatchesInv_of_push_occ hw hlay' hoth'
    (fun ht => by
      obtain ⟨h1, _, h3, h4, h5, h6⟩ := hokt ht
      exact ⟨h1, h3, h4, h5, h6 rfl⟩)
    (fun hf => hokf hf) hnb hszm3 hp32_lt (by rw [hp32]; exact hp_ref)
  have hh' := riHdr_set_wlen_wu h oom wlen wu ag ni nr wlen' wu'
  rw [hh'] at hm'
  refine ⟨{ hok with wlen_le := hwl', wvec_len := hwv', wstk_len := hws', wsort_len := hso' },
    ha, hw', hnd, hrefs, hsrch, ?_⟩
  dsimp only [riHdr] at hm' ⊢
  framecalc

/-- `F`-framed WP soundness proof for `kissat_forward_reconnect_irredundant`. -/
public theorem kissat_forward_reconnect_irredundant_wp_framed (Γ : Env) (F : FwdExtraFrame)
    (hF : FwdFrameOk F)
    (hFlush : Γ.Has "kissat_forward_flush_large" (forwardFlushLargeSpecWith F))
    (hNext : Γ.Has "kissat_arena_next" (arenaNextSpecWith F))
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith F)) :
    ∀ a m Q X, forwardReconnectIrredundantSpecWith F a m Q X →
      Func.wp Γ kissat_forward_reconnect_irredundant_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, F_cur, vals, fl0, ar0, wvec0, wstk0, wsort0, R,
    hok0, ha0, hw0, hnd0, hsrch0, hm0, hQ⟩
  have hmx := hok0.max_vars_lt; have harc := hok0.arena_cap_lt; have hwc := hok0.wcap_lt
  unfold dimacsBound at hmx harc hwc
  unfold Func.wp kissat_forward_reconnect_irredundant_body
  refine wp_call_of_spec _ _ (hFlush (hp, ()) m0 _ X ?_)
  refine ⟨h, wvec0, wstk0, wsort0,
    array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl0 ⋆ array (t := i32) h.arena ar0 ⋆ R,
    ri_ok_to_flushLargeOk hok0, hw0.layout, ?_, ?_⟩
  · framecalc
  · intro wlen1 wu1 wvec1 wstk1 wsort1 m1
    dsimp only; intro hfl1 hlay1 _ hmode1 hm1
    have hok1 := ri_ok_after_flush hok0 hfl1
    have hw1 : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen1.toNat
        ar0 wvec1 wstk1 :=
      ri_denseWatchesInv_of_mode hok0.dense_nz
        (hmode1 F_cur h.arena_len.toNat ar0 (ri_modeWatchesInv_of_dense hok0.dense_nz hw0))
    have hst1 : RIState F F_cur hp h vals ar0 R h.oom wlen1 wu1 h.arena_garbage
        h.num_irred h.num_redundant fl0 ar0 wvec1 wstk1 wsort1 m1 := by
      have hh1 : riHdr h h.oom wlen1 wu1 h.arena_garbage h.num_irred h.num_redundant =
          (h.set_wlen wlen1).set_wusable wu1 := by cases h; rfl
      refine ⟨hh1.symm ▸ hok1, ha0, hw1, hnd0, rfl, hsrch0, ?_⟩
      rw [hh1]; framecalc
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_loop_inv (ts := [i64])
          (fun (p, ()) mp =>
            p.toNat ≤ h.arena_len.toNat ∧
            (p.toNat = h.arena_len.toNat ∨ p.toNat ∈ arenaClauseRefs ar0 h.arena_len.toNat) ∧
            RIPost F F_cur hp h vals ar0 R mp)
          (fun (p, ()) _ => h.arena_len.toNat - p.toNat) ?_ ?_
        · intro _ hLoop
          sym =>
            fsteps_nogrp
            ftactic =>
              refine ⟨Nat.zero_le _, ?_, h.oom, wlen1, wu1, h.arena_garbage,
                h.num_irred, h.num_redundant, fl0, ar0, wvec1, wstk1, wsort1, hst1⟩
              by_cases hz : h.arena_len.toNat = 0
              · exact Or.inl hz.symm
              · exact Or.inr (arenaClauseRefs_zero_mem ha0 (Nat.pos_of_ne_zero hz))
        · rintro _ ⟨p, ⟨⟩⟩ mp ⟨hp_le, hp_mem0, oom, wlen, wu, ag, ni, nr, fl, ar, wvec, wstk, wsort,
            hst⟩ hLoop
          obtain ⟨hok, ha, hw, hnd, hrefs, hsrch, hm⟩ := hst
          have hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat := hok.arena_len_le
          have har_len : ar.length = h.arena_cap.toNat := hok.ar_len
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hp_lt : p.toNat < h.arena_len.toNat := by
                  have hlt : p < h.arena_len := by assumption
                  exact BitVec.lt_def.mp hlt
                have hp_ref : p.toNat ∈ arenaClauseRefs ar h.arena_len.toNat := by
                  rw [hrefs]; exact hp_mem0.resolve_left (by omega)
                have hwf := ha.refs_wf p.toNat hp_ref
                have hwf1 := hwf.1; have hwf3 := hwf.2.2.1; have hwf4 := hwf.2.2.2.1
                have hp_ar : p.toNat < ar.length := by omega
                have hp2_ar : p.toNat + 2 < ar.length := by omega
                have hp32 : (p.setWidth 32).toNat = p.toNat := bv64_setWidth32_toNat (by omega)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    let hdrp := ar[p.toNat]'hp_ar
                    let szp := ar[p.toNat + 2]'hp2_ar
                    have hhdr_eq : hdrp = arenaHdr ar p.toNat := by
                      dsimp only [hdrp]; unfold arenaHdr
                      rw [List.getElem?_eq_getElem hp_ar, Option.getD_some]
                    have hsz_eq : szp.toNat = arenaClauseSize ar p.toNat := by
                      dsimp only [szp]; unfold arenaClauseSize
                      rw [List.getElem?_eq_getElem hp2_ar, Option.getD_some]
                    refine wp_call_of_spec _ _ (hNext (hp, p.setWidth 32, ()) mp _ X ?_)
                    refine ⟨riHdr h oom wlen wu ag ni nr, ar,
                      array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
                        array (t := i32) h.watch_vec wvec ⋆
                        array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ R,
                      ri_ok_to_arenaOk hok, ?_, ?_⟩
                    · dsimp only [riHdr] at hm ⊢; framecalc
                    · have hnb := arenaNextOff_bounds (ar := ar) (alen := h.arena_len.toNat)
                        (cref := p.toNat) hwf1
                      have hnp_mem := arenaClauseRefs_next_mem ha hp_ref
                      let np32 := BitVec.ofNat 32
                        (arenaNextOff ar h.arena_len.toNat (p.setWidth 32).toNat)
                      have hnp_n : (np32.setWidth 64).toNat =
                          arenaNextOff ar h.arena_len.toNat p.toNat := by
                        dsimp only [np32]
                        rw [Common.bv32_setWidth64_toNat, hp32, bv32_ofNat_toNat (by omega)]
                      have hbase : RIPost F F_cur hp h vals ar0 R mp :=
                        ⟨oom, wlen, wu, ag, ni, nr, fl, ar, wvec, wstk, wsort, hok, ha, hw, hnd,
                          hrefs, hsrch, hm⟩
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_group (ts := [])
                            (fun _ => RIPost F F_cur hp h vals ar0 R) ?_ ?_
                          · rintro _ ⟨⟩ mj hpostj
                            rw [Blocks.get_here]; dsimp only
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  change h.arena_len.toNat - (np32.setWidth 64).toNat <
                                    h.arena_len.toNat - p.toNat
                                  rw [hnp_n]; omega
                              · ftactic =>
                                  refine ⟨by change (np32.setWidth 64).toNat ≤ _; rw [hnp_n]; omega,
                                    ?_, hpostj⟩
                                  change (np32.setWidth 64).toNat = _ ∨
                                    (np32.setWidth 64).toNat ∈ _
                                  rw [hnp_n]; rw [hrefs] at hnp_mem; exact hnp_mem
                          · intro _ hJoin
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hmask0 : (hdrp &&& 0x00480000#32) = 0#32 := by assumption
                                  have hng : arenaClauseGarb ar p.toNat = false := by
                                    unfold arenaClauseGarb; rw [← hhdr_eq, bne_eq_false_iff_eq]
                                    exact bv32_and_garb_red_eq_zero hmask0
                                  have hsz3 : 3 ≤ szp.toNat := by rw [hsz_eq]; exact hwf.2.1
                                  refine wp_loop_break_group (brkTs := [.bool, i32])
                                    (lpTs := [i32])
                                    (fun (_, _, ()) ms => ms = mp)
                                    (fun rem_k (k, ()) mk => k.toNat ≤ szp.toNat ∧
                                      rem_k = szp.toNat - k.toNat ∧ mk = mp) ?_ ?_ ?_
                                  · rintro _ ⟨satb, _, ⟨⟩⟩ ms rfl
                                    rw [Blocks.get_here]
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine wp_join_group (ts := [i32])
                                          (fun _ => RIPost F F_cur hp h vals ar0 R) ?_ ?_
                                        · rintro _ ⟨_, ⟨⟩⟩ mj hpostj
                                          rw [Blocks.get_here]; dsimp only
                                          sym =>
                                            fsteps_nogrp
                                            ftactic => exact hpostj
                                        · intro _ hBranch
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                let h0d := riHdr h oom wlen wu ag ni nr
                                                refine wp_call_of_spec _ _
                                                  (hMarkRem (hp, p.setWidth 32, ()) ms _ X ?_)
                                                refine ⟨h0d, ar, vals, fl,
                                                  array (t := i32) h.watch_vec wvec ⋆
                                                  array (t := i32) h.watch_stk wstk ⋆
                                                  array (t := i32) h.wsort wsort ⋆ R,
                                                  hok.max_vars_lt, hok.arena_cap_lt,
                                                  hok.cur_vars_le, hok.arena_len_le, hok.ar_len,
                                                  hok.vals_len, hok.fl_len,
                                                  by rw [hp32]; exact hp2_ar,
                                                  fun _ => by
                                                    rw [hp32]
                                                    have hszd :
                                                        (ar[p.toNat + 2]?.getD 0#32).toNat =
                                                          arenaClauseSize ar p.toNat := rfl
                                                    change p.toNat + 3 +
                                                      (ar[p.toNat + 2]?.getD 0#32).toNat ≤
                                                      h.arena_len.toNat
                                                    rw [hszd]; omega,
                                                  ?_, ?_⟩
                                                · dsimp only [h0d, riHdr] at hm ⊢; framecalc
                                                · intro flm mm hflm_len _ hmm
                                                  refine wp_call_of_spec _ _
                                                    (hDec (hp, hdrp, ()) mm _ X ?_)
                                                  refine ⟨h0d,
                                                    array (t := i8) h.values vals ⋆
                                                    array (t := i32) h.flags flm ⋆
                                                    array (t := i32) h.arena ar ⋆
                                                    array (t := i32) h.watch_vec wvec ⋆
                                                    array (t := i32) h.watch_stk wstk ⋆
                                                    array (t := i32) h.wsort wsort ⋆ R,
                                                    ?_, ?_⟩
                                                  · dsimp only [h0d, riHdr] at hmm ⊢; framecalc
                                                  · intro md hmd
                                                    let h1d := decClauseCountHdr h0d hdrp
                                                    have hh1d : h1d =
                                                        riHdr h oom wlen wu ag h1d.num_irred
                                                          h1d.num_redundant :=
                                                      riHdr_decClauseCount h oom wlen wu ag ni nr
                                                        hdrp
                                                    have hokd : ReconnectIrredOk (riHdr h oom wlen
                                                        wu ag h1d.num_irred h1d.num_redundant)
                                                        vals flm ar wvec wstk wsort :=
                                                      { hok with
                                                          fl_len := hflm_len.trans hok.fl_len }
                                                    have hmd_st : (Eq ((riHdr h oom wlen wu ag
                                                          h1d.num_irred h1d.num_redundant).At hp) ⋆
                                                        array (t := i8) h.values vals ⋆
                                                        array (t := i32) h.flags flm ⋆
                                                        array (t := i32) h.arena ar ⋆
                                                        array (t := i32) h.watch_vec wvec ⋆
                                                        array (t := i32) h.watch_stk wstk ⋆
                                                        array (t := i32) h.wsort wsort ⋆
                                                        F hp (riHdr h oom wlen wu ag h1d.num_irred
                                                          h1d.num_redundant) ⋆ R) md := by
                                                      rw [← hh1d]; dsimp only [h1d]; framecalc
                                                    have hstd : RIState F F_cur hp h vals ar0 R
                                                        oom wlen wu ag h1d.num_irred
                                                        h1d.num_redundant flm ar wvec wstk wsort
                                                        md :=
                                                      ⟨hokd, ha, hw, hnd, hrefs, hsrch, hmd_st⟩
                                                    clear hmd hmm hm
                                                    sym =>
                                                      fsteps_nogrp
                                                      ftactic =>
                                                        refine ri_markGarb_step (szp := szp) hF hstd
                                                          hp_ref hhdr_eq (by assumption) ?_
                                                        dsimp only [riHdr]
                                                        framecalc
                                            · ftactic =>
                                                refine wp_join_group (ts := [i32])
                                                  (fun _ => RIPost F F_cur hp h vals ar0 R) ?_ ?_
                                                · rintro _ ⟨_, ⟨⟩⟩ mj hpostj
                                                  rw [Blocks.get_here]; dsimp only
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic => exact hpostj
                                                · intro _ hPushDone
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      refine wp_loop_inv (ts := [i32])
                                                        (fun (k, ()) mw =>
                                                          k.toNat ≤ szp.toNat ∧
                                                          ∃ wlenw wuw wvecw wstkw wsortw,
                                                            RIState F F_cur hp h vals ar0 R
                                                              oom wlenw wuw ag ni nr fl ar wvecw
                                                              wstkw wsortw mw)
                                                        (fun (k, ()) _ => szp.toNat - k.toNat)
                                                        ?_ ?_
                                                      · intro _ hPL
                                                        sym =>
                                                          fsteps_nogrp
                                                          ftactic =>
                                                            exact ⟨Nat.zero_le _, wlen, wu,
                                                              wvec, wstk, wsort, hok, ha, hw,
                                                              hnd, hrefs, hsrch, hm⟩
                                                      · rintro _ ⟨k, ⟨⟩⟩ mw
                                                          ⟨hk_le, wlenw, wuw, wvecw, wstkw,
                                                            wsortw, hstw⟩ hPL
                                                        rw [Blocks.get_here]; dsimp only
                                                        sym =>
                                                          fsteps_nogrp
                                                          · ftactic =>
                                                              have hk_lt :
                                                                  k.toNat < szp.toNat := by
                                                                assumption
                                                              obtain ⟨hpi_lt, hk1, hp32', hne0,
                                                                hne1, hnb, hszm3, hp32_lt⟩ :=
                                                                ri_push_step_facts hstw hp_ref
                                                                  hsz_eq hsz3 hk_lt
                                                              obtain ⟨hokw, haw, hww, hndw,
                                                                hrefsw, hsrchw, hmw⟩ := hstw
                                                              sym =>
                                                                fsteps_nogrp
                                                                ftactic =>
                                                                  refine wp_call_of_spec _ _
                                                                    (hPush (hp,
                                                                      ar[p.toNat + k.toNat + 3]'(by
                                                                        omega),
                                                                      szp &&& 0x7FFFFFFF#32,
                                                                      p.setWidth 32, 2#32, ())
                                                                      mw _ X ?_)
                                                                  refine ⟨riHdr h oom wlenw
                                                                      wuw ag ni nr,
                                                                    wvecw, wstkw, wsortw,
                                                                    array (t := i8) h.values vals ⋆
                                                                    array (t := i32) h.flags fl ⋆
                                                                    array (t := i32) h.arena ar ⋆ R,
                                                                    ri_ok_to_flushLargeOk hokw,
                                                                    hww.layout,
                                                                    fun h1 => by simp at h1,
                                                                    fun _ => ⟨hne0, hne1⟩, ?_, ?_⟩
                                                                  · dsimp only [riHdr] at hmw ⊢
                                                                    framecalc
                                                                  · intro ok wlen2 wu2 wvec2 wstk2
                                                                      wsort2 m2
                                                                    dsimp only; intro hpost2 hm2
                                                                    have hst2 := ri_push_post_state
                                                                      ⟨hokw, haw, hww, hndw, hrefsw,
                                                                        hsrchw, hmw⟩
                                                                      hp_ref hp32' hnb hszm3 hp32_lt
                                                                      hpost2 hm2
                                                                    obtain ⟨hok2, haw2, hww2, hnd2,
                                                                      hrefs2, hsrch2, hm2'⟩ := hst2
                                                                    clear hm2
                                                                    sym =>
                                                                      fsteps_nogrp
                                                                      · ftactic =>
                                                                          change szp.toNat -
                                                                            (k + 1#32).toNat <
                                                                            szp.toNat - k.toNat
                                                                          omega
                                                                      · ftactic =>
                                                                          refine ⟨?_, wlen2, wu2,
                                                                            wvec2, wstk2, wsort2,
                                                                            hok2, haw2, hww2, hnd2,
                                                                            hrefs2, hsrch2, hm2'⟩
                                                                          change
                                                                            (k + 1#32).toNat ≤ _
                                                                          omega
                                                                      · ftactic =>
                                                                          refine ⟨1#64, wlen2, wu2,
                                                                            ag, ni, nr, fl, ar,
                                                                            wvec2, wstk2, wsort2,
                                                                            { hok2 with
                                                                              wlen_le :=
                                                                                hok2.wlen_le },
                                                                            haw2, hww2, hnd2,
                                                                            hrefs2, hsrch2, ?_⟩
                                                                          have hFo :=
                                                                            (hF hp h _
                                                                              (riHdr_frame h 1#64
                                                                                wlen2 wu2 ag
                                                                                ni nr)).symm.trans
                                                                              (hF hp h _
                                                                                (riHdr_frame h oom
                                                                                  wlen2 wu2 ag
                                                                                  ni nr))
                                                                          have hso :=
                                                                            riHdr_set_oom h oom
                                                                              wlen2 wu2 ag ni nr
                                                                              1#64
                                                                          dsimp only [riHdr] at hFo
                                                                          dsimp only [riHdr] at hso
                                                                          rw [hFo, ← hso]
                                                                          framecalc
                                                          · ftactic =>
                                                              exact ⟨oom, wlenw, wuw, ag, ni, nr,
                                                                fl, ar, wvecw, wstkw, wsortw,
                                                                hstw⟩
                                  · rintro Bk Lk rem_k ⟨k, ⟨⟩⟩ mk hBk hLk ⟨hk_le, rfl, rfl⟩
                                    rw [Blocks.get_here]; dsimp only
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hk_lt : k.toNat < szp.toNat := by assumption
                                          obtain ⟨hpi_lt, hlv_lt, hk1⟩ :=
                                            ri_sat_loop_bounds hok ha hp_ref hng hsz_eq hk_lt
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic => rfl
                                            · ftactic =>
                                                exact hLk (szp.toNat - (k + 1#32).toNat)
                                                  (k + 1#32, ()) mk (by omega)
                                                  ⟨by omega, rfl, rfl⟩
                                      · ftactic => rfl
                                  · intro _ Lk _ hLk
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact hLk szp.toNat (0#32, ()) mp
                                          ⟨Nat.zero_le _, by simp, rfl⟩
                              · ftactic => exact hbase
            · ftactic =>
                exact hQ oom wlen wu ag ni nr fl ar wvec wstk wsort mp hok ha hw hnd hrefs hsrch hm
            · ftactic =>
                exact hQ oom wlen wu ag ni nr fl ar wvec wstk wsort mp hok ha hw hnd hrefs hsrch hm

/-- Canonical empty-frame WP soundness proof for `kissat_forward_reconnect_irredundant`. -/
public theorem kissat_forward_reconnect_irredundant_wp (Γ : Env)
    (hFlush : Γ.Has "kissat_forward_flush_large" forwardFlushLargeSpec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec) :
    ∀ a m Q X, forwardReconnectIrredundantSpec a m Q X →
      Func.wp Γ kissat_forward_reconnect_irredundant_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F_cur, vals, fl, ar, wvec, wstk, wsort, R,
    hok, ha, hw, hnd, hsrch, hm, hQ⟩
  exact kissat_forward_reconnect_irredundant_wp_framed Γ fwdEmpFrame fwdEmpFrame_ok
    (forwardFlushLargeSpecWith_emp_of_spec hFlush)
    (arenaNextSpecWith_emp_of_spec hNext)
    (forwardMarkRemovedClauseSpecWith_emp_of_spec hMarkRem)
    (decClauseCountSpecWith_emp_of_spec hDec) hPush
    (hp, ()) m Q X
    ⟨h, F_cur, vals, fl, ar, wvec, wstk, wsort, R, hok, ha, hw, hnd, hsrch,
      by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun oom' wl' wu' ag' ni' nr' fl' ar' wvec' wstk' wsort' m' hok' ha' hw' hnd' hrefs' hsrch'
          hm' =>
        hQ oom' wl' wu' ag' ni' nr' fl' ar' wvec' wstk' wsort' m' hok' ha' hw' hnd' hrefs' hsrch'
          (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Forward
