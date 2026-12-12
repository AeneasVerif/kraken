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
set_option framecalc.normIdx true
set_option framecalc.foldPk true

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

private noncomputable def riHdr (h : FullHdr) (oom wlen wu ag ni nr : BitVec 64) : FullHdr :=
  (((((h.set_oom oom).set_wlen wlen).set_wusable wu).set_arena_garbage ag).set_num_irred
    ni).set_num_redundant nr

private theorem riHdr_set_wlen_wu (h : FullHdr) (oom wl wu ag ni nr wl' wu' : BitVec 64) :
    ((riHdr h oom wl wu ag ni nr).set_wlen wl').set_wusable wu' =
      riHdr h oom wl' wu' ag ni nr := rfl

private theorem riHdr_set_ag (h : FullHdr) (oom wl wu ag ni nr ag' : BitVec 64) :
    (riHdr h oom wl wu ag ni nr).set_arena_garbage ag' = riHdr h oom wl wu ag' ni nr := rfl

private theorem riHdr_set_oom (h : FullHdr) (oom wl wu ag ni nr oom' : BitVec 64) :
    (riHdr h oom wl wu ag ni nr).set_oom oom' = riHdr h oom' wl wu ag ni nr := rfl

private theorem riHdr_decClauseCount (h : FullHdr) (oom wl wu ag ni nr : BitVec 64)
    (hdr : BitVec 32) :
    decClauseCountHdr (riHdr h oom wl wu ag ni nr) hdr =
      riHdr h oom wl wu ag (decClauseCountHdr (riHdr h oom wl wu ag ni nr) hdr).num_irred
        (decClauseCountHdr (riHdr h oom wl wu ag ni nr) hdr).num_redundant := by
  unfold riHdr; dsimp only [decClauseCountHdr]
  split
  · rfl
  · split <;> split <;> rfl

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
  ⟨hok.arena_len_le, hok.ar_len, Nat.lt_trans hok.arena_cap_lt (by decide)⟩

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

private def RIState (F : FwdExtraFrame) (F_cur : List (List Nat)) (hp : BitVec 64)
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

private def RIPost (F : FwdExtraFrame) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h : FullHdr) (vals : List (BitVec 8)) (ar0 : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ oom wlen wu ag ni nr fl ar wvec wstk wsort,
    RIState F F_cur hp h vals ar0 R oom wlen wu ag ni nr fl ar wvec wstk wsort m

/-! ## 1. Polymorphic Separation-Logic Reassociation Helpers -/

private theorem ri_sep9_to_push
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8) m) :
    (P0 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P8)) m :=
  Eq.mp (congrFun (by ac_rfl) m) hm

private theorem ri_sep9_from_push
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P8)) m) :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8) m :=
  Eq.mp (congrFun (by ac_rfl) m) hm

private theorem ri_sep9_to_hdr
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8) m) :
    (P0 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8)) m :=
  Eq.mp (congrFun (by ac_rfl) m) hm

private theorem ri_sep9_from_hdr
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8)) m) :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8) m :=
  Eq.mp (congrFun (by ac_rfl) m) hm

private theorem ri_sep9_to_ar
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8) m) :
    (P3 ⋆ (P0 ⋆ (P1 ⋆ P2 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8))) m :=
  Eq.mp (congrFun (by ac_rfl) m) hm

private theorem ri_sep9_to_next
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8) m) :
    (P0 ⋆ P3 ⋆ P7 ⋆ (P1 ⋆ P2 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P8)) m :=
  Eq.mp (congrFun (by ac_rfl) m) hm

private theorem ri_sep9_to_sat
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8) m) :
    (P1 ⋆ P3 ⋆ (P0 ⋆ P2 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8)) m :=
  Eq.mp (congrFun (by ac_rfl) m) hm

private theorem ri_sep9_to_markrem
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8) m) :
    (P0 ⋆ P3 ⋆ P1 ⋆ P2 ⋆ P7 ⋆ (P4 ⋆ P5 ⋆ P6 ⋆ P8)) m :=
  Eq.mp (congrFun (by ac_rfl) m) hm

private theorem ri_sep9_markrem_to_dec
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ P3 ⋆ P1 ⋆ P2 ⋆ P7 ⋆ (P4 ⋆ P5 ⋆ P6 ⋆ P8)) m) :
    (P0 ⋆ P7 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P8)) m :=
  Eq.mp (congrFun (by ac_rfl) m) hm

private theorem ri_sep9_from_dec
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ P7 ⋆ (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P8)) m) :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8) m :=
  Eq.mp (congrFun (by ac_rfl) m) hm

private theorem ri_sep3_swap12
    {A B C : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := by
  rwa [← Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm B A, Std.ExtHashMap.sep_assoc]

private theorem ri_sep9_from_garb
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ (P3 ⋆ (P1 ⋆ P2 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8))) m) :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8) m :=
  Eq.mp (congrFun (by ac_rfl) m) hm

private theorem ri_sep8_add_emp7
    {P0 P1 P2 P3 P4 P5 P6 P8 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P8) m) :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ emp ⋆ P8) m := by
  simpa only [sep_emp] using hm

private theorem ri_sep9_drop_emp7
    {P0 P1 P2 P3 P4 P5 P6 P8 : Mem 64 → Prop} {m : Mem 64}
    (hm : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ emp ⋆ P8) m) :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P8) m := by
  simpa only [sep_emp] using hm

private theorem ri_bv_push_facts {p : BitVec 64} {szv k : BitVec 32} {ac : Nat}
    (harc : ac < 2 * dimacsBound) (hfit : p.toNat + 3 + szv.toNat ≤ ac)
    (hsz3 : 3 ≤ szv.toNat) (hk_lt : k.toNat < szv.toNat) :
    p.toNat + 3 + k.toNat < ac ∧
    p.toNat + k.toNat + 3 < ac ∧
    (k + 1#32).toNat = k.toNat + 1 ∧
    (p.setWidth 32).toNat = p.toNat ∧
    (szv &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 ∧
    (p.setWidth 32) ≠ 0xFFFFFFFF#32 ∧
    ((szv &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 ∧
    3 ≤ (szv &&& 0x7FFFFFFF#32).toNat ∧
    (p.setWidth 32).toNat < 0x80000000 := by
  have hac31 : ac < 2 ^ 31 := Nat.lt_trans harc (by decide)
  have hac32 : ac < 2 ^ 32 := Nat.lt_trans hac31 (by decide)
  have hpi_lt : p.toNat + 3 + k.toNat < ac :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt (p.toNat + 3)) hfit
  have hpk3_lt : p.toNat + k.toNat + 3 < ac := by
    simpa only [Nat.add_right_comm] using hpi_lt
  have hsz_le_ac : szv.toNat ≤ ac :=
    Nat.le_trans (Nat.le_add_left szv.toNat (p.toNat + 3)) hfit
  have hp_lt_ac : p.toNat < ac :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
      (Nat.le_add_right (p.toNat + 3) szv.toNat)) hfit
  have hsz_lt31 : szv.toNat < 2 ^ 31 := Nat.lt_of_le_of_lt hsz_le_ac hac31
  have hp_lt31 : p.toNat < 2 ^ 31 := Nat.lt_trans hp_lt_ac hac31
  have hmask := bv32_mask_7fffffff_props hsz3 hsz_lt31
  have hp32 : (p.setWidth 32).toNat = p.toNat :=
    bv64_setWidth32_toNat (Nat.lt_trans hp_lt_ac hac32)
  have hk1 : (k + 1#32).toNat = k.toNat + 1 :=
    bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hk_lt)
      (Nat.lt_of_le_of_lt hsz_le_ac hac32))
  exact ⟨hpi_lt, hpk3_lt, hk1, hp32, hmask.2.1,
    fwd_bv32_ne_sent_of_lt (hp32.symm ▸ hp_lt31),
    hmask.1, hmask.2.2, hp32.symm ▸ hp_lt31⟩

private theorem ri_bv_sat_facts {p : BitVec 64} {szp k : BitVec 32} {al ac : Nat}
    (harc : ac < 2 * dimacsBound) (hal : al ≤ ac)
    (hfit : p.toNat + 3 + szp.toNat ≤ al) (hk_lt : k.toNat < szp.toNat) :
    p.toNat + 3 + k.toNat < ac ∧ (k + 1#32).toNat = k.toNat + 1 := by
  have hfit_ac : p.toNat + 3 + szp.toNat ≤ ac := Nat.le_trans hfit hal
  have hpi_lt : p.toNat + 3 + k.toNat < ac :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt (p.toNat + 3)) hfit_ac
  have hk_lt32 : k.toNat + 1 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hk_lt)
      (Nat.le_trans (Nat.le_add_left _ _) hfit_ac)) (Nat.lt_trans harc (by decide))
  exact ⟨hpi_lt, bv32_add1_toNat hk_lt32⟩

private theorem ri_bv_next_facts {p : BitVec 64} {nxt al ac : Nat}
    (harc : ac < 2 * dimacsBound) (hal : al ≤ ac)
    (hp3 : p.toNat + 3 ≤ nxt) (hnxt : nxt ≤ al) :
    (p.setWidth 32).toNat = p.toNat ∧
    ((BitVec.ofNat 32 nxt).setWidth 64).toNat = nxt ∧
    al - nxt < al - p.toNat := by
  have hac32 : ac < 2 ^ 32 := Nat.lt_trans harc (by decide)
  have hnxt_lt32 : nxt < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_trans hnxt hal) hac32
  have hp_lt_nxt : p.toNat < nxt :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hp3
  refine ⟨bv64_setWidth32_toNat (Nat.lt_trans hp_lt_nxt hnxt_lt32), ?_,
    Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hp_lt_nxt hnxt) hp_lt_nxt⟩
  rw [Common.bv32_setWidth64_toNat, bv32_ofNat_toNat hnxt_lt32]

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
    (p.toNat + k.toNat + 3) < ar.length ∧
    (k + 1#32).toNat = k.toNat + 1 ∧
    (p.setWidth 32).toNat = p.toNat ∧
    (szv &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 ∧
    (p.setWidth 32) ≠ 0xFFFFFFFF#32 ∧
    ((szv &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 ∧
    3 ≤ (szv &&& 0x7FFFFFFF#32).toNat ∧
    (p.setWidth 32).toNat < 0x80000000 := by
  obtain ⟨hok, ha, _, _, _, _, _⟩ := hst
  have hwf := ha.refs_wf p.toNat hp_ref
  have hfit : p.toNat + 3 + szv.toNat ≤ ar.length :=
    hok.ar_len.symm ▸ Nat.le_trans (hsz_eq ▸ Nat.le_trans hwf.2.2.1 hwf.2.2.2.1) hok.arena_len_le
  exact ri_bv_push_facts (hok.ar_len.symm ▸ hok.arena_cap_lt) hfit hsz3 hk_lt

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
  have hal : h.arena_len.toNat ≤ ar.length := hok.ar_len.symm ▸ hok.arena_len_le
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
    { hok with ar_len := List.length_set.trans hok.ar_len },
    hmg.2.1, ri_denseWatchesInv_congr_refs hmg.1 hw, hnd', hmg.1.trans hrefs, hsrch', ?_⟩
  dsimp only [ar1]
  rw [hF_eq, ← riHdr_set_ag h oom wlen wu ag ni nr ag', ← hhdr_eq]
  exact hm'

private theorem ri_sat_loop_bounds {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {fl ar wvec wstk wsort : List (BitVec 32)}
    {p : BitVec 64} {szp k : BitVec 32}
    (hok : ReconnectIrredOk h vals fl ar wvec wstk wsort)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hp_ref : p.toNat ∈ arenaClauseRefs ar h.arena_len.toNat)
    (hng : arenaClauseGarb ar p.toNat = false)
    (hsz_eq : szp.toNat = arenaClauseSize ar p.toNat)
    (hk_lt : k.toNat < szp.toNat) :
    ∃ (hpi_lt : p.toNat + 3 + k.toNat < ar.length),
      (ar[p.toNat + 3 + k.toNat]'hpi_lt).toNat < vals.length ∧
      (k + 1#32).toNat = k.toNat + 1 := by
  have hwf := ha.refs_wf p.toNat hp_ref
  have hfit_al : p.toNat + 3 + szp.toNat ≤ h.arena_len.toNat :=
    hsz_eq ▸ Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
  have hfit_ar : p.toNat + 3 + arenaClauseSize ar p.toNat ≤ ar.length :=
    hok.ar_len.symm ▸ Nat.le_trans (hsz_eq.symm ▸ hfit_al) hok.arena_len_le
  obtain ⟨hpi_ac, hk1⟩ := ri_bv_sat_facts hok.arena_cap_lt hok.arena_len_le hfit_al hk_lt
  have hpi_lt : p.toNat + 3 + k.toNat < ar.length := hok.ar_len.symm ▸ hpi_ac
  have hcl_lt : (ar[p.toNat + 3 + k.toNat]'hpi_lt).toNat < 2 * h.cur_vars.toNat := by
    have hmem : (ar[p.toNat + 3 + k.toNat]'hpi_lt).toNat ∈ arenaClauseLits ar p.toNat := by
      rw [arenaClauseLits_mem_iff hfit_ar]
      exact ⟨k.toNat, hsz_eq ▸ hk_lt, by rw [List.getElem?_eq_getElem hpi_lt, Option.getD_some]⟩
    exact ha.lits_lt p.toNat hp_ref hng _ hmem
  have hlv_lt : (ar[p.toNat + 3 + k.toNat]'hpi_lt).toNat < vals.length :=
    hok.vals_len.symm ▸ Nat.lt_of_lt_of_le hcl_lt (Nat.mul_le_mul_left 2 hok.cur_vars_le)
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
  exact ⟨{ hok with wlen_le := hwl', wvec_len := hwv', wstk_len := hws', wsort_len := hso' },
    ha, hw', hnd, hrefs, hsrch, ri_sep9_from_push hm'⟩

/-! ## 2. Extracted Inner Sub-ASTs & Sub-Theorems -/

private noncomputable def riSatScanExpr
    (p arP valsP : BitVec 64) (szp : BitVec 32)
    (Jbrk : Cont [.bool, i32]) : Expr Val Cont [] :=
  Expr.group (sig := [[i32]]) (fun Js_1 =>
    Blocks.cons (fun p_k =>
      Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
        (Arg.var p_k.fst, Arg.var szp, ())⟩ fun p_21 =>
      Expr.jnz (Arg.var p_21.fst)
        (Expr.let_ ⟨OpCode.add i64, (Arg.var p, Arg.imm 3, ())⟩ fun p_22 =>
         Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_k.fst, ())⟩ fun p_23 =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var p_22.fst, Arg.var p_23.fst, ())⟩ fun p_24 =>
         Expr.let_ ⟨OpCode.mul i64, (Arg.var p_24.fst, Arg.imm 4, ())⟩ fun p_25 =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p_25.fst, ())⟩ fun p_26 =>
         Expr.load i32 (Arg.var p_26.fst) fun ld_lit =>
         Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_lit, ())⟩ fun p_27 =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var valsP, Arg.var p_27.fst, ())⟩ fun p_28 =>
         Expr.load i8 (Arg.var p_28.fst) fun ld_v =>
         Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_29 =>
         Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld_v, ())⟩ fun p_30 =>
         Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p_29.fst, ())⟩ fun p_31 =>
         Expr.let_ ⟨OpCode.cmp CmpOp.sgt i32 Ty.bool rfl,
           (Arg.var p_30.fst, Arg.var p_31.fst, ())⟩ fun p_32 =>
         Expr.jnz (Arg.var p_32.fst)
           (Expr.jump Jbrk (Arg.imm true, Arg.var p_k.fst, ()))
           (Expr.let_ ⟨OpCode.add i32, (Arg.var p_k.fst, Arg.imm 1, ())⟩ fun p_k1 =>
            Expr.jump Js_1.fst (Arg.var p_k1.fst, ())))
        (Expr.jump Jbrk (Arg.imm false, Arg.var p_k.fst, ())))
      Blocks.nil) fun Js_1 =>
    Expr.jump Js_1.fst (Arg.imm 0, ())

private theorem ri_sat_scan_wp {Γ : Env} {Q : Post []} {X : XPost}
    {p arP valsP : BitVec 64} {szp : BitVec 32}
    {vals : List (BitVec 8)} {ar : List (BitVec 32)} {R_sat : Mem 64 → Prop}
    {Jbrk : Cont [.bool, i32]} {mp : Mem 64}
    (hbds : ∀ (k : BitVec 32), k.toNat < szp.toNat →
      ∃ (hpi : p.toNat + 3 + k.toNat < ar.length),
        (ar[p.toNat + 3 + k.toNat]'hpi).toNat < vals.length ∧
        (k + 1#32).toNat = k.toNat + 1)
    (hmp : (array (t := i8) valsP vals ⋆ array (t := i32) arP ar ⋆ R_sat) mp)
    (hJbrk : ∀ (xs : Tup Val [.bool, i32]) (ms : Mem 64), ms = mp → Jbrk xs ms) :
    wp Γ Q X (riSatScanExpr p arP valsP szp Jbrk) mp := by
  unfold riSatScanExpr
  refine wp_loop_inv (ts := [i32])
    (fun (k, ()) mk => k.toNat ≤ szp.toNat ∧ mk = mp)
    (fun (k, ()) _ => szp.toNat - k.toNat) ?_ ?_
  · intro _ hLk
    exact (wp_jump _ _).mpr (hLk (0#32, ()) mp ⟨Nat.zero_le _, rfl⟩)
  · rintro _ ⟨k, ⟨⟩⟩ mk ⟨_hk_le, rfl⟩ hLk
    rw [Blocks.get_here]; dsimp only
    have _ := hmp
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k.toNat < szp.toNat := by assumption
          obtain ⟨hpi_lt, hlv_lt, hk1⟩ := hbds k hk_lt
          sym =>
            fsteps_nogrp
            · ftactic => rfl
            · ftactic =>
                change szp.toNat - (k + 1#32).toNat < szp.toNat - k.toNat
                rw [hk1]; exact Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self _)
            · ftactic =>
                refine ⟨?_, rfl⟩
                change (k + 1#32).toNat ≤ szp.toNat
                rw [hk1]; exact hk_lt
      · ftactic => rfl

private noncomputable def riRetireSatExpr
    (hp p arP : BitVec 64) (hdrp szp k_sat : BitVec 32)
    (Jbr : Cont [i32]) : Expr Val Cont [] :=
  Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p, ())⟩ fun p_22 =>
  Expr.call (as := [i64, i32]) (bs := []) "kissat_forward_mark_removed_clause"
    (Arg.var hp, Arg.var p_22.fst, ()) fun _ =>
  Expr.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
    (Arg.var hp, Arg.var hdrp, ()) fun _ =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p, Arg.imm 4, ())⟩ fun p_25 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p_25.fst, ())⟩ fun p_26 =>
  Expr.let_ ⟨OpCode.or i32, (Arg.var hdrp, Arg.imm 524288, ())⟩ fun p_27 =>
  Expr.store (t := i32) (Arg.var p_27.fst) (Arg.var p_26.fst)
    (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 472, ())⟩ fun p_28 =>
     Expr.load i64 (Arg.var p_28.fst) fun ld_ag =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var ld_ag, Arg.imm 3, ())⟩ fun p_29 =>
     Expr.let_ ⟨OpCode.zext 32 64, (Arg.var szp, ())⟩ fun p_30 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var p_29.fst, Arg.var p_30.fst, ())⟩ fun p_31 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 472, ())⟩ fun p_ag =>
     Expr.store (t := i64) (Arg.var p_31.fst) (Arg.var p_ag.fst)
       (Expr.jump Jbr (Arg.var k_sat, ())))

private theorem ri_garb_ar_store_wp {Γ : Env} {Q : Post []} {X : XPost}
    {p arP : BitVec 64} {hdrp : BitVec 32} {ar : List (BitVec 32)} {R_ar : Mem 64 → Prop}
    (K : Expr Val Cont []) {md : Mem 64}
    (_hp_ar : p.toNat < ar.length)
    (_hmd : (array (t := i32) arP ar ⋆ R_ar) md)
    (hK : ∀ m_ar ar', ar' = ar.set p.toNat (hdrp ||| 0x00080000#32) →
      (array (t := i32) arP ar' ⋆ R_ar) m_ar → wp Γ Q X K m_ar) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.mul i64, (Arg.var p, Arg.imm 4, ())⟩ fun p_25 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p_25.fst, ())⟩ fun p_26 =>
       Expr.let_ ⟨OpCode.or i32, (Arg.var hdrp, Arg.imm 524288, ())⟩ fun p_27 =>
       Expr.store (t := i32) (Arg.var p_27.fst) (Arg.var p_26.fst) K) md := by
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m_ar ar' har'_eq _ hm_ar
      exact hK m_ar ar' har'_eq hm_ar

private theorem ri_garb_hdr_upd_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {szp k_sat : BitVec 32} {h_garb : FullHdr} {R_hdr : Mem 64 → Prop}
    {Jbr : Cont [i32]} {m_ar : Mem 64}
    (_hm : (Eq (h_garb.At hp) ⋆ R_hdr) m_ar)
    (_hJbr : ∀ m_fin,
      (Eq ((h_garb.set_arena_garbage (h_garb.arena_garbage + 3#64 + szp.setWidth 64)).At hp) ⋆
        R_hdr) m_fin →
      Jbr (k_sat, ()) m_fin) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 472, ())⟩ fun p_28 =>
       Expr.load i64 (Arg.var p_28.fst) fun ld_ag =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var ld_ag, Arg.imm 3, ())⟩ fun p_29 =>
       Expr.let_ ⟨OpCode.zext 32 64, (Arg.var szp, ())⟩ fun p_30 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var p_29.fst, Arg.var p_30.fst, ())⟩ fun p_31 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 472, ())⟩ fun p_ag =>
       Expr.store (t := i64) (Arg.var p_31.fst) (Arg.var p_ag.fst)
         (Expr.jump Jbr (Arg.var k_sat, ()))) m_ar := by
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m_fin hm_fin
      exact hm_fin

private theorem ri_retire_sat_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F : FwdExtraFrame} (hF : FwdFrameOk F)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    {F_cur : List (List Nat)} {hp p : BitVec 64} {hdrp szp k_sat : BitVec 32}
    {h : FullHdr} {vals : List (BitVec 8)} {ar0 fl ar wvec wstk wsort : List (BitVec 32)}
    {R : Mem 64 → Prop} {oom wlen wu ag ni nr : BitVec 64}
    {Jbr : Cont [i32]} {ms : Mem 64}
    (hst : RIState F F_cur hp h vals ar0 R oom wlen wu ag ni nr fl ar wvec wstk wsort ms)
    (hp_ref : p.toNat ∈ arenaClauseRefs ar h.arena_len.toNat)
    (hp_ar : p.toNat < ar.length) (hp2_ar : p.toNat + 2 < ar.length)
    (hp32 : (p.setWidth 32).toNat = p.toNat)
    (hhdr_eq : hdrp = arenaHdr ar p.toNat)
    (hfit_p : p.toNat + 3 + arenaClauseSize ar p.toNat ≤ h.arena_len.toNat)
    (hJbr : ∀ (xs : Tup Val [i32]) (mj : Mem 64), RIPost F F_cur hp h vals ar0 R mj → Jbr xs mj) :
    wp Γ Q X (riRetireSatExpr hp p h.arena hdrp szp k_sat Jbr) ms := by
  obtain ⟨hok, ha, hw, hnd, hrefs, hsrch, hm⟩ := hst
  have harc := hok.arena_cap_lt; unfold dimacsBound at harc
  have har_len := hok.ar_len
  let h0d := riHdr h oom wlen wu ag ni nr
  unfold riRetireSatExpr
  rw [wp_let]
  refine wp_call_of_spec _ _ (hMarkRem (hp, p.setWidth 32, ()) ms _ X ?_)
  refine ⟨h0d, ar, vals, fl,
    array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
      array (t := i32) h.wsort wsort ⋆ R,
    hok.max_vars_lt, hok.arena_cap_lt, hok.cur_vars_le, hok.arena_len_le, hok.ar_len,
    hok.vals_len, hok.fl_len, by rw [hp32]; exact hp2_ar,
    fun _ => by
      rw [hp32]
      change p.toNat + 3 + arenaClauseSize ar p.toNat ≤ h.arena_len.toNat
      exact hfit_p,
    ri_sep9_to_markrem hm, ?_⟩
  intro flm mm hflm_len _ hmm
  refine wp_call_of_spec _ _ (hDec (hp, hdrp, ()) mm _ X ?_)
  refine ⟨h0d,
    array (t := i8) h.values vals ⋆ array (t := i32) h.flags flm ⋆
      array (t := i32) h.arena ar ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ R,
    ri_sep9_markrem_to_dec hmm, ?_⟩
  intro md hmd
  let h1d := decClauseCountHdr h0d hdrp
  have hh1d : h1d = riHdr h oom wlen wu ag h1d.num_irred h1d.num_redundant :=
    riHdr_decClauseCount h oom wlen wu ag ni nr hdrp
  have hokd : ReconnectIrredOk (riHdr h oom wlen wu ag h1d.num_irred h1d.num_redundant)
      vals flm ar wvec wstk wsort :=
    { hok with fl_len := hflm_len.trans hok.fl_len }
  have hmd_st : (Eq ((riHdr h oom wlen wu ag h1d.num_irred h1d.num_redundant).At hp) ⋆
      array (t := i8) h.values vals ⋆ array (t := i32) h.flags flm ⋆
      array (t := i32) h.arena ar ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆
      F hp (riHdr h oom wlen wu ag h1d.num_irred h1d.num_redundant) ⋆ R) md := by
    rw [← hh1d]; exact ri_sep9_from_dec hmd
  have hstd : RIState F F_cur hp h vals ar0 R oom wlen wu ag h1d.num_irred h1d.num_redundant
      flm ar wvec wstk wsort md :=
    ⟨hokd, ha, hw, hnd, hrefs, hsrch, hmd_st⟩
  refine ri_garb_ar_store_wp _ hp_ar (ri_sep9_to_ar hmd_st) fun m_ar ar' har'_eq hm_ar =>
    ri_garb_hdr_upd_wp (ri_sep3_swap12 hm_ar) fun m_fin hm_fin =>
      hJbr (k_sat, ()) m_fin
        (ri_markGarb_step (szp := szp) hF hstd hp_ref hhdr_eq har'_eq (ri_sep9_from_garb hm_fin))

private theorem ri_push_k_guard_wp {Γ : Env} {Q : Post []} {X : XPost}
    {k szp : BitVec 32} {K_t : Expr Val Cont []} {Jdone : Cont [i32]}
    {M : Mem 64 → Prop} {mw : Mem 64}
    (_hmw : M mw)
    (hT : k.toNat < szp.toNat → wp Γ Q X K_t mw)
    (_hF_done : Jdone (k, ()) mw) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
        (Arg.var k, Arg.var szp, ())⟩ fun p_23 =>
       Expr.jnz (Arg.var p_23.fst) K_t (Expr.jump Jdone (Arg.var k, ()))) mw := by
  sym =>
    fsteps_nogrp
    ftactic => exact hT (by assumption)

private theorem ri_push_ok_branch_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {k : BitVec 32} {ok : Bool} {h_oom : FullHdr} {R_oom : Mem 64 → Prop}
    {Jpl Jdone : Cont [i32]} {m2 : Mem 64}
    (_hm2 : (Eq (h_oom.At hp) ⋆ R_oom) m2)
    (_hOk : Jpl (k + 1#32, ()) m2)
    (_hOom : ∀ m_oom, (Eq ((h_oom.set_oom 1#64).At hp) ⋆ R_oom) m_oom → Jdone (k, ()) m_oom) :
    wp Γ Q X
      (Expr.jnz (Arg.var ok)
        (Expr.let_ ⟨OpCode.add i32, (Arg.var k, Arg.imm 1, ())⟩ fun p_k1 =>
         Expr.jump Jpl (Arg.var p_k1.fst, ()))
        (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 760, ())⟩ fun p_oom =>
         Expr.store (t := i64) (Arg.imm 1) (Arg.var p_oom.fst)
           (Expr.jump Jdone (Arg.var k, ())))) m2 := by
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m_oom hm_oom
      exact hm_oom

private theorem ri_load_push_lit_wp {Γ : Env} {Q : Post []} {X : XPost}
    {p arP : BitVec 64} {szp k : BitVec 32}
    {ar : List (BitVec 32)} {R_arp : Mem 64 → Prop} {mw : Mem 64}
    (K : BitVec 32 → BitVec 32 → BitVec 32 → Expr Val Cont [])
    (hpi_lt : p.toNat + 3 + k.toNat < ar.length)
    (hpk3_lt : p.toNat + k.toNat + 3 < ar.length)
    (_hmw : (array (t := i32) arP ar ⋆ R_arp) mw)
    (hK : wp Γ Q X (K (ar[p.toNat + k.toNat + 3]'hpk3_lt) (szp &&& 0x7FFFFFFF#32)
      (p.setWidth 32)) mw) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.add i64, (Arg.var p, Arg.imm 3, ())⟩ fun p_24 =>
       Expr.let_ ⟨OpCode.zext 32 64, (Arg.var k, ())⟩ fun p_25 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var p_24.fst, Arg.var p_25.fst, ())⟩ fun p_26 =>
       Expr.let_ ⟨OpCode.mul i64, (Arg.var p_26.fst, Arg.imm 4, ())⟩ fun p_27 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p_27.fst, ())⟩ fun p_28 =>
       Expr.load i32 (Arg.var p_28.fst) fun ld_lit =>
       Expr.let_ ⟨OpCode.and i32, (Arg.var szp, Arg.imm 2147483647, ())⟩ fun p_29 =>
       Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p, ())⟩ fun p_30 =>
       K ld_lit p_29.fst p_30.fst) mw := by
  have _ := hpi_lt
  sym =>
    fsteps_nogrp
    ftactic => exact hK

private noncomputable def riPushLoopExpr
    (hp p arP : BitVec 64) (szp : BitVec 32)
    (Jbr : Cont [i32]) : Expr Val Cont [] :=
  Expr.group (sig := [[i32]]) (fun _Js_2 =>
    Blocks.cons (fun p_p =>
      Expr.jump Jbr (Arg.var p_p.fst, ()))
      Blocks.nil) fun Js_done =>
  Expr.group (sig := [[i32]]) (fun Js_2 =>
    Blocks.cons (fun p_22 =>
      Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
        (Arg.var p_22.fst, Arg.var szp, ())⟩ fun p_23 =>
      Expr.jnz (Arg.var p_23.fst)
        (Expr.let_ ⟨OpCode.add i64, (Arg.var p, Arg.imm 3, ())⟩ fun p_24 =>
         Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_22.fst, ())⟩ fun p_25 =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var p_24.fst, Arg.var p_25.fst, ())⟩ fun p_26 =>
         Expr.let_ ⟨OpCode.mul i64, (Arg.var p_26.fst, Arg.imm 4, ())⟩ fun p_27 =>
         Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p_27.fst, ())⟩ fun p_28 =>
         Expr.load i32 (Arg.var p_28.fst) fun ld_lit =>
         Expr.let_ ⟨OpCode.and i32, (Arg.var szp, Arg.imm 2147483647, ())⟩ fun p_29 =>
         Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p, ())⟩ fun p_30 =>
         Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
           (Arg.var hp, Arg.var ld_lit, Arg.var p_29.fst, Arg.var p_30.fst, Arg.imm 2, ())
           fun p_31 =>
         Expr.jnz (Arg.var p_31.fst)
           (Expr.let_ ⟨OpCode.add i32, (Arg.var p_22.fst, Arg.imm 1, ())⟩ fun p_k1 =>
            Expr.jump Js_2.fst (Arg.var p_k1.fst, ()))
           (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 760, ())⟩ fun p_oom =>
            Expr.store (t := i64) (Arg.imm 1) (Arg.var p_oom.fst)
              (Expr.jump Js_done.fst (Arg.var p_22.fst, ()))))
        (Expr.jump Js_done.fst (Arg.var p_22.fst, ())))
      Blocks.nil) fun Js_2 =>
    Expr.jump Js_2.fst (Arg.imm 0, ())

private theorem ri_push_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F : FwdExtraFrame} (hF : FwdFrameOk F)
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith F))
    {F_cur : List (List Nat)} {hp p : BitVec 64} {szp : BitVec 32}
    {h : FullHdr} {vals : List (BitVec 8)} {ar0 fl ar wvec wstk wsort : List (BitVec 32)}
    {R : Mem 64 → Prop} {oom wlen wu ag ni nr : BitVec 64}
    {Jbr : Cont [i32]} {mp : Mem 64}
    (hst : RIState F F_cur hp h vals ar0 R oom wlen wu ag ni nr fl ar wvec wstk wsort mp)
    (hp_ref : p.toNat ∈ arenaClauseRefs ar h.arena_len.toNat)
    (hsz_eq : szp.toNat = arenaClauseSize ar p.toNat)
    (hsz3 : 3 ≤ szp.toNat)
    (hJbr : ∀ (xs : Tup Val [i32]) (mj : Mem 64), RIPost F F_cur hp h vals ar0 R mj → Jbr xs mj) :
    wp Γ Q X (riPushLoopExpr hp p h.arena szp Jbr) mp := by
  unfold riPushLoopExpr
  refine wp_join_group (ts := [i32]) (fun _ => RIPost F F_cur hp h vals ar0 R) ?_ ?_
  · rintro _ ⟨_, ⟨⟩⟩ mj hpostj
    rw [Blocks.get_here]; dsimp only
    exact (wp_jump _ _).mpr (hJbr _ mj hpostj)
  · intro Js_done hPushDone
    refine wp_loop_inv (ts := [i32])
      (fun (k, ()) mw =>
        k.toNat ≤ szp.toNat ∧
        ∃ wlenw wuw wvecw wstkw wsortw,
          RIState F F_cur hp h vals ar0 R oom wlenw wuw ag ni nr fl ar wvecw wstkw wsortw mw)
      (fun (k, ()) _ => szp.toNat - k.toNat) ?_ ?_
    · intro _ hPL
      exact (wp_jump _ _).mpr (hPL (0#32, ()) mp ⟨Nat.zero_le _, wlen, wu, wvec, wstk, wsort, hst⟩)
    · rintro Jpl ⟨k, ⟨⟩⟩ mw ⟨_hk_le, wlenw, wuw, wvecw, wstkw, wsortw, hstw⟩ hPL
      rw [Blocks.get_here]; dsimp only
      refine ri_push_k_guard_wp hstw.2.2.2.2.2.2 (fun hk_lt => ?_)
        (hPushDone (k, ()) mw ⟨oom, wlenw, wuw, ag, ni, nr, fl, ar, wvecw, wstkw, wsortw, hstw⟩)
      obtain ⟨hpi_lt, hpk3_lt, hk1, hp32', hne0, hne1, hnb, hszm3, hp32_lt⟩ :=
        ri_push_step_facts hstw hp_ref hsz_eq hsz3 hk_lt
      have ⟨hokw, _, hww, _, _, _, hmw⟩ := hstw
      refine ri_load_push_lit_wp
        (fun ld_lit szm p32 =>
          Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
            (Arg.var hp, Arg.var ld_lit, Arg.var szm, Arg.var p32, Arg.imm 2, ()) fun p_31 =>
          Expr.jnz (Arg.var p_31.fst)
            (Expr.let_ ⟨OpCode.add i32, (Arg.var k, Arg.imm 1, ())⟩ fun p_k1 =>
             Expr.jump Jpl (Arg.var p_k1.fst, ()))
            (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 760, ())⟩ fun p_oom =>
             Expr.store (t := i64) (Arg.imm 1) (Arg.var p_oom.fst)
               (Expr.jump Js_done (Arg.var k, ()))))
        hpi_lt hpk3_lt (ri_sep9_to_ar hmw) ?_
      refine wp_call_of_spec _ _
        (hPush (hp, ar[p.toNat + k.toNat + 3]'hpk3_lt,
          szp &&& 0x7FFFFFFF#32, p.setWidth 32, 2#32, ()) mw _ X ?_)
      refine ⟨riHdr h oom wlenw wuw ag ni nr, wvecw, wstkw, wsortw,
        array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
          array (t := i32) h.arena ar ⋆ R,
        ri_ok_to_flushLargeOk hokw, hww.layout,
        fun h1 => by simp at h1, fun _ => ⟨hne0, hne1⟩,
        ri_sep9_to_push hmw, ?_⟩
      intro ok wlen2 wu2 wvec2 wstk2 wsort2 m2
      dsimp only; intro hpost2 hm2
      have hst2 := ri_push_post_state hstw hp_ref hp32' hnb hszm3 hp32_lt hpost2 hm2
      clear hm2
      refine ri_push_ok_branch_wp (ri_sep9_to_hdr hst2.2.2.2.2.2.2)
        (hPL (k + 1#32, ()) m2
          (by change szp.toNat - (k + 1#32).toNat < szp.toNat - k.toNat
              rw [hk1]; exact Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self _))
          ⟨by change (k + 1#32).toNat ≤ szp.toNat; rw [hk1]; exact hk_lt,
            wlen2, wu2, wvec2, wstk2, wsort2, hst2⟩)
        fun m_oom hm_oom => hPushDone (k, ()) m_oom ?_
      obtain ⟨hok2, haw2, hww2, hnd2, hrefs2, hsrch2, _⟩ := hst2
      have hso := riHdr_set_oom h oom wlen2 wu2 ag ni nr 1#64
      rw [hso] at hm_oom
      have hFo : F hp (riHdr h oom wlen2 wu2 ag ni nr) =
          F hp (riHdr h 1#64 wlen2 wu2 ag ni nr) :=
        (hF hp h _ (riHdr_frame h oom wlen2 wu2 ag ni nr)).symm.trans
          (hF hp h _ (riHdr_frame h 1#64 wlen2 wu2 ag ni nr))
      rw [hFo] at hm_oom
      exact ⟨1#64, wlen2, wu2, ag, ni, nr, fl, ar, wvec2, wstk2, wsort2,
        { hok2 with wlen_le := hok2.wlen_le }, haw2, hww2, hnd2, hrefs2, hsrch2,
        ri_sep9_from_hdr hm_oom⟩

private theorem ri_load_hdr_sz_wp {Γ : Env} {Q : Post []} {X : XPost}
    {p arP : BitVec 64} {ar : List (BitVec 32)} {R_ar : Mem 64 → Prop} {mp : Mem 64}
    (K : BitVec 32 → BitVec 32 → BitVec 32 → Expr Val Cont [])
    (hp_ar : p.toNat < ar.length) (hp2_ar : p.toNat + 2 < ar.length)
    (_hm : (array (t := i32) arP ar ⋆ R_ar) mp)
    (hK : wp Γ Q X (K (ar[p.toNat]'hp_ar) (ar[p.toNat + 2]'hp2_ar) (p.setWidth 32)) mp) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.mul i64, (Arg.var p, Arg.imm 4, ())⟩ fun p_9 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p_9.fst, ())⟩ fun p_10 =>
       Expr.load i32 (Arg.var p_10.fst) fun ld_4 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var p, Arg.imm 2, ())⟩ fun p_11 =>
       Expr.let_ ⟨OpCode.mul i64, (Arg.var p_11.fst, Arg.imm 4, ())⟩ fun p_12 =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p_12.fst, ())⟩ fun p_13 =>
       Expr.load i32 (Arg.var p_13.fst) fun ld_5 =>
       Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p, ())⟩ fun p_14 =>
       K ld_4 ld_5 p_14.fst) mp := by
  sym =>
    fsteps_nogrp
    ftactic => exact hK

private theorem ri_irred_guard_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hdrp szp : BitVec 32} {Js_join : Cont []} {K : Expr Val Cont []}
    {M : Mem 64 → Prop} {mp : Mem 64}
    (_hsz3 : 3 ≤ szp.toNat) (_hm : M mp)
    (_hSkip : Js_join () mp)
    (hIrred : (hdrp &&& 0x00480000#32) = 0#32 → wp Γ Q X K mp) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.or i32, (Arg.imm 524288, Arg.imm 4194304, ())⟩ fun p_17 =>
       Expr.let_ ⟨OpCode.and i32, (Arg.var hdrp, Arg.var p_17.fst, ())⟩ fun p_18 =>
       Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
         (Arg.var p_18.fst, Arg.imm 0, ())⟩ fun p_19 =>
       Expr.jnz (Arg.var p_19.fst)
         (Expr.let_ ⟨OpCode.cmp CmpOp.uge i32 Ty.bool rfl,
           (Arg.var szp, Arg.imm 3, ())⟩ fun p_20 =>
          Expr.jnz (Arg.var p_20.fst) K (Expr.jump Js_join ()))
         (Expr.jump Js_join ())) mp := by
  sym =>
    fsteps_nogrp
    ftactic => exact hIrred (by assumption)

private noncomputable def riPostNextExpr
    (hp p nsrc64 arP valsP : BitVec 64) (hdrp szp : BitVec 32)
    (Jloop : Cont [i64]) : Expr Val Cont [] :=
  Expr.group (sig := [[]]) (fun _Js_1 =>
    Blocks.cons (fun _ =>
      Expr.jump Jloop (Arg.var nsrc64, ()))
      Blocks.nil) fun Js_join =>
  Expr.let_ ⟨OpCode.or i32, (Arg.imm 524288, Arg.imm 4194304, ())⟩ fun p_17 =>
  Expr.let_ ⟨OpCode.and i32, (Arg.var hdrp, Arg.var p_17.fst, ())⟩ fun p_18 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
    (Arg.var p_18.fst, Arg.imm 0, ())⟩ fun p_19 =>
  Expr.jnz (Arg.var p_19.fst)
    (Expr.let_ ⟨OpCode.cmp CmpOp.uge i32 Ty.bool rfl,
      (Arg.var szp, Arg.imm 3, ())⟩ fun p_20 =>
     Expr.jnz (Arg.var p_20.fst)
       (Expr.group (sig := [[.bool, i32]]) (fun _Js_1 =>
         Blocks.cons (fun p_21 =>
           Expr.group (sig := [[i32]]) (fun _Js_2 =>
             Blocks.cons (fun _ =>
               Expr.jump Js_join.fst ())
               Blocks.nil) fun Js_br =>
           Expr.jnz (Arg.var p_21.fst)
             (riRetireSatExpr hp p arP hdrp szp p_21.snd.fst Js_br.fst)
             (riPushLoopExpr hp p arP szp Js_br.fst))
           Blocks.nil) fun Js_brk =>
         riSatScanExpr p arP valsP szp Js_brk.fst)
       (Expr.jump Js_join.fst ()))
    (Expr.jump Js_join.fst ())

private noncomputable def riLoadAndCallExpr
    (hp p arP valsP : BitVec 64) (Jloop : Cont [i64]) : Expr Val Cont [] :=
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p, Arg.imm 4, ())⟩ fun p_9 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p_9.fst, ())⟩ fun p_10 =>
  Expr.load i32 (Arg.var p_10.fst) fun ld_4 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var p, Arg.imm 2, ())⟩ fun p_11 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p_11.fst, Arg.imm 4, ())⟩ fun p_12 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var arP, Arg.var p_12.fst, ())⟩ fun p_13 =>
  Expr.load i32 (Arg.var p_13.fst) fun ld_5 =>
  Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p, ())⟩ fun p_14 =>
  Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
    (Arg.var hp, Arg.var p_14.fst, ()) fun p_15 =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_15.fst, ())⟩ fun p_16 =>
  riPostNextExpr hp p p_16.fst arP valsP ld_4 ld_5 Jloop

private noncomputable def riOuterIterExpr
    (hp p arP valsP : BitVec 64) (Jloop : Cont [i64]) : Expr Val Cont [] :=
  Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 48, ())⟩ fun p_5 =>
  Expr.load i64 (Arg.var p_5.fst) fun ld_2 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
    (Arg.var p, Arg.var ld_2, ())⟩ fun p_6 =>
  Expr.jnz (Arg.var p_6.fst)
    (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 760, ())⟩ fun p_7 =>
     Expr.load i64 (Arg.var p_7.fst) fun ld_3 =>
     Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
       (Arg.var ld_3, Arg.imm 0, ())⟩ fun p_8 =>
     Expr.jnz (Arg.var p_8.fst)
       (riLoadAndCallExpr hp p arP valsP Jloop)
       (Expr.ret ()))
    (Expr.ret ())

private theorem ri_outer_hdr_guard_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp p : BitVec 64} {h_cur : FullHdr} {R_hdr : Mem 64 → Prop}
    {K : Expr Val Cont []} {mp : Mem 64}
    (_hm : (Eq (h_cur.At hp) ⋆ R_hdr) mp)
    (_hRet : Q () mp)
    (hGo : p.toNat < h_cur.arena_len.toNat → wp Γ Q X K mp) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 48, ())⟩ fun p_5 =>
       Expr.load i64 (Arg.var p_5.fst) fun ld_2 =>
       Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
         (Arg.var p, Arg.var ld_2, ())⟩ fun p_6 =>
       Expr.jnz (Arg.var p_6.fst)
         (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 760, ())⟩ fun p_7 =>
          Expr.load i64 (Arg.var p_7.fst) fun ld_3 =>
          Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
            (Arg.var ld_3, Arg.imm 0, ())⟩ fun p_8 =>
          Expr.jnz (Arg.var p_8.fst) K (Expr.ret ()))
         (Expr.ret ())) mp := by
  sym =>
    fsteps_nogrp
    ftactic => exact hGo (by assumption)

private theorem ri_outer_iter_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F : FwdExtraFrame} (hF : FwdFrameOk F)
    (hNext : Γ.Has "kissat_arena_next" (arenaNextSpecWith F))
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" (forwardMarkRemovedClauseSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" (decClauseCountSpecWith F hF))
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith F))
    {F_cur : List (List Nat)} {hp p : BitVec 64} {h : FullHdr}
    {vals : List (BitVec 8)} {ar0 : List (BitVec 32)} {R : Mem 64 → Prop}
    {Jloop : Cont [i64]} {mp : Mem 64}
    (hp_mem0 : p.toNat = h.arena_len.toNat ∨ p.toNat ∈ arenaClauseRefs ar0 h.arena_len.toNat)
    (hpost0 : RIPost F F_cur hp h vals ar0 R mp)
    (hLoop : ∀ (xs : Tup Val [i64]) (m' : Mem 64),
      h.arena_len.toNat - xs.1.toNat < h.arena_len.toNat - p.toNat →
      (xs.1.toNat ≤ h.arena_len.toNat ∧
        (xs.1.toNat = h.arena_len.toNat ∨ xs.1.toNat ∈ arenaClauseRefs ar0 h.arena_len.toNat) ∧
        RIPost F F_cur hp h vals ar0 R m') →
      Jloop xs m')
    (hQ : ∀ oom' wl' wu' ag' ni' nr' fl' ar' wvec' wstk' wsort' m',
      ReconnectIrredOk (riHdr h oom' wl' wu' ag' ni' nr') vals fl' ar' wvec' wstk' wsort' →
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl'.toNat ar' wvec' wstk' →
      ArenaVarsNodup h.arena_len.toNat ar' →
      arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs ar0 h.arena_len.toNat →
      Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' →
      (Eq ((riHdr h oom' wl' wu' ag' ni' nr').At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.flags fl' ⋆ array (t := i32) h.arena ar' ⋆
        array (t := i32) h.watch_vec wvec' ⋆ array (t := i32) h.watch_stk wstk' ⋆
        array (t := i32) h.wsort wsort' ⋆ F hp (riHdr h oom' wl' wu' ag' ni' nr') ⋆ R) m' →
      Q () m') :
    wp Γ Q X (riOuterIterExpr hp p h.arena h.values Jloop) mp := by
  obtain ⟨oom, wlen, wu, ag, ni, nr, fl, ar, wvec, wstk, wsort, hst⟩ := hpost0
  obtain ⟨hok, ha, hw, hnd, hrefs, hsrch, hm⟩ := hst
  have hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat := hok.arena_len_le
  have har_len : ar.length = h.arena_cap.toNat := hok.ar_len
  unfold riOuterIterExpr
  refine ri_outer_hdr_guard_wp (ri_sep9_to_hdr hm)
    (hQ oom wlen wu ag ni nr fl ar wvec wstk wsort mp hok ha hw hnd hrefs hsrch hm)
    fun hp_lt => ?_
  have hp_ref : p.toNat ∈ arenaClauseRefs ar h.arena_len.toNat := by
    rw [hrefs]; exact hp_mem0.resolve_left (Nat.ne_of_lt hp_lt)
  have hwf := ha.refs_wf p.toNat hp_ref
  have hwf1 := hwf.1; have hwf3 := hwf.2.2.1; have hwf4 := hwf.2.2.2.1
  have hp_ar : p.toNat < ar.length := har_len.symm ▸ Nat.lt_of_lt_of_le hp_lt hal_le
  have hp2_ar : p.toNat + 2 < ar.length := har_len.symm ▸ Nat.lt_of_lt_of_le hwf1 hal_le
  have hnb := arenaNextOff_bounds (ar := ar) (alen := h.arena_len.toNat)
    (cref := p.toNat) hwf1
  obtain ⟨hp32, hnp_n0, hdec_np⟩ := ri_bv_next_facts hok.arena_cap_lt hal_le hnb.1 hnb.2
  unfold riLoadAndCallExpr
  refine ri_load_hdr_sz_wp
    (fun ld_4 ld_5 p32 =>
      Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
        (Arg.var hp, Arg.var p32, ()) fun p_15 =>
      Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_15.fst, ())⟩ fun p_16 =>
      riPostNextExpr hp p p_16.fst h.arena h.values ld_4 ld_5 Jloop)
    hp_ar hp2_ar (ri_sep9_to_ar hm) ?_
  let hdrp := ar[p.toNat]'hp_ar
  let szp := ar[p.toNat + 2]'hp2_ar
  have hhdr_eq : hdrp = arenaHdr ar p.toNat := by
    dsimp only [hdrp]; unfold arenaHdr
    rw [List.getElem?_eq_getElem hp_ar, Option.getD_some]
  have hsz_eq : szp.toNat = arenaClauseSize ar p.toNat := by
    dsimp only [szp]; unfold arenaClauseSize
    rw [List.getElem?_eq_getElem hp2_ar, Option.getD_some]
  have hsz3 : 3 ≤ szp.toNat := hsz_eq.symm ▸ hwf.2.1
  refine wp_call_of_spec _ _ (hNext (hp, p.setWidth 32, ()) mp _ X ?_)
  refine ⟨riHdr h oom wlen wu ag ni nr, ar,
    array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl ⋆
      array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
      array (t := i32) h.wsort wsort ⋆ R,
    ri_ok_to_arenaOk hok, ri_sep9_to_next hm, ?_⟩
  have hnp_mem := arenaClauseRefs_next_mem ha hp_ref
  let np32 := BitVec.ofNat 32 (arenaNextOff ar h.arena_len.toNat (p.setWidth 32).toNat)
  have hnp_n : (np32.setWidth 64).toNat =
      arenaNextOff ar h.arena_len.toNat p.toNat := by
    dsimp only [np32]; rw [hp32]; exact hnp_n0
  have hst_cur : RIState F F_cur hp h vals ar0 R oom wlen wu ag ni nr
      fl ar wvec wstk wsort mp :=
    ⟨hok, ha, hw, hnd, hrefs, hsrch, hm⟩
  have hbase : RIPost F F_cur hp h vals ar0 R mp :=
    ⟨oom, wlen, wu, ag, ni, nr, fl, ar, wvec, wstk, wsort, hst_cur⟩
  dsimp only
  rw [wp_let]
  unfold riPostNextExpr
  refine wp_join_group (ts := []) (fun _ => RIPost F F_cur hp h vals ar0 R) ?_ ?_
  · rintro _ ⟨⟩ mj hpostj
    rw [Blocks.get_here]
    refine (wp_jump _ _).mpr (hLoop _ mj ?_ ⟨?_, ?_, hpostj⟩)
    · change h.arena_len.toNat - (np32.setWidth 64).toNat < h.arena_len.toNat - p.toNat
      rw [hnp_n]; exact hdec_np
    · change (np32.setWidth 64).toNat ≤ h.arena_len.toNat
      rw [hnp_n]; exact hnb.2
    · change (np32.setWidth 64).toNat = _ ∨ (np32.setWidth 64).toNat ∈ _
      rw [hnp_n]; rw [hrefs] at hnp_mem; exact hnp_mem
  · intro Js_join hJoin
    refine ri_irred_guard_wp hsz3 hm (hJoin () mp hbase) fun hmask0 => ?_
    have hng : arenaClauseGarb ar p.toNat = false := by
      unfold arenaClauseGarb; rw [← hhdr_eq, bne_eq_false_iff_eq]
      exact bv32_and_garb_red_eq_zero hmask0
    refine wp_join_group (ts := [.bool, i32]) (fun _ ms => ms = mp) ?_ ?_
    · rintro _ ⟨satb, k_sat, ⟨⟩⟩ ms rfl
      rw [Blocks.get_here]; dsimp only
      refine wp_join_group (ts := [i32])
        (fun _ => RIPost F F_cur hp h vals ar0 R) ?_ ?_
      · rintro _ ⟨_, ⟨⟩⟩ mj hpostj
        rw [Blocks.get_here]
        exact (wp_jump _ _).mpr (hJoin () mj hpostj)
      · intro Jbr hBranch
        cases satb
        · exact wp_jnz_false (c := Arg.var false) rfl
            (ri_push_loop_wp hF hPush hst_cur hp_ref hsz_eq hsz3 hBranch)
        · exact wp_jnz_true (c := Arg.var true) rfl
            (ri_retire_sat_wp hF hMarkRem hDec hst_cur hp_ref hp_ar hp2_ar
              hp32 hhdr_eq (Nat.le_trans hwf3 hwf4) hBranch)
    · intro Jbrk hJbrk
      exact ri_sat_scan_wp
        (fun k hk_lt => ri_sat_loop_bounds hok ha hp_ref hng hsz_eq hk_lt)
        (ri_sep9_to_sat hm) hJbrk

/-! ## 3. Framed & Empty-Frame Top-Level WP Theorems -/

private theorem ri_body_eq (hp : BitVec 64) :
    @kissat_forward_reconnect_irredundant_body Val Cont (hp, ()) =
      (Expr.call (as := [i64]) (bs := []) "kissat_forward_flush_large" (Arg.var hp, ()) fun _ =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 112, ())⟩ fun p_2 =>
       Expr.load i64 (Arg.var p_2.fst) fun ld =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 64, ())⟩ fun p_3 =>
       Expr.load i64 (Arg.var p_3.fst) fun ld_1 =>
       Expr.group (sig := [[i64]])
         (fun Js => Blocks.cons (fun p_4 => riOuterIterExpr hp p_4.fst ld ld_1 Js.fst) Blocks.nil)
         (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) := rfl

private theorem ri_load_entry_ptrs_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h_init : FullHdr} {R_init : Mem 64 → Prop}
    (K : BitVec 64 → BitVec 64 → Expr Val Cont []) {m1 : Mem 64}
    (_hm1 : (Eq (h_init.At hp) ⋆ R_init) m1)
    (hK : wp Γ Q X (K h_init.arena h_init.values) m1) :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 112, ())⟩ fun p_2 =>
       Expr.load i64 (Arg.var p_2.fst) fun ld =>
       Expr.let_ ⟨OpCode.add i64, (Arg.var hp, Arg.imm 64, ())⟩ fun p_3 =>
       Expr.load i64 (Arg.var p_3.fst) fun ld_1 =>
       K ld ld_1) m1 := by
  sym =>
    fsteps_nogrp
    ftactic => exact hK

/-- `F`-framed WP soundness proof for `kissat_forward_reconnect_irredundant`. -/
private theorem kissat_forward_reconnect_irredundant_wp_framed (Γ : Env) (F : FwdExtraFrame)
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
  unfold Func.wp; rw [ri_body_eq]
  refine wp_call_of_spec _ _ (hFlush (hp, ()) m0 _ X ?_)
  refine ⟨h, wvec0, wstk0, wsort0,
    array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl0 ⋆ array (t := i32) h.arena ar0 ⋆ R,
    ri_ok_to_flushLargeOk hok0, hw0.layout, ri_sep9_to_push hm0, ?_⟩
  intro wlen1 wu1 wvec1 wstk1 wsort1 m1
  dsimp only; intro hfl1 _ _ hmode1 hm1
  have hok1 := ri_ok_after_flush hok0 hfl1
  have hw1 : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen1.toNat
      ar0 wvec1 wstk1 :=
    ri_denseWatchesInv_of_mode hok0.dense_nz
      (hmode1 F_cur h.arena_len.toNat ar0 (ri_modeWatchesInv_of_dense hok0.dense_nz hw0))
  have hh1 : riHdr h h.oom wlen1 wu1 h.arena_garbage h.num_irred h.num_redundant =
      (h.set_wlen wlen1).set_wusable wu1 := rfl
  have hm1_st : (Eq ((riHdr h h.oom wlen1 wu1 h.arena_garbage h.num_irred
        h.num_redundant).At hp) ⋆
      array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl0 ⋆
      array (t := i32) h.arena ar0 ⋆ array (t := i32) h.watch_vec wvec1 ⋆
      array (t := i32) h.watch_stk wstk1 ⋆ array (t := i32) h.wsort wsort1 ⋆
      F hp (riHdr h h.oom wlen1 wu1 h.arena_garbage h.num_irred h.num_redundant) ⋆ R) m1 :=
    ri_sep9_from_push hm1
  have hst1 : RIState F F_cur hp h vals ar0 R h.oom wlen1 wu1 h.arena_garbage
      h.num_irred h.num_redundant fl0 ar0 wvec1 wstk1 wsort1 m1 :=
    ⟨hok1, ha0, hw1, hnd0, rfl, hsrch0, hm1_st⟩
  refine ri_load_entry_ptrs_wp
    (fun ld ld_1 =>
      Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun p_4 => riOuterIterExpr hp p_4.fst ld ld_1 Js.fst) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ())))
    (ri_sep9_to_hdr hm1_st) ?_
  refine wp_loop_inv (ts := [i64])
    (fun (p, ()) mp =>
      p.toNat ≤ h.arena_len.toNat ∧
      (p.toNat = h.arena_len.toNat ∨ p.toNat ∈ arenaClauseRefs ar0 h.arena_len.toNat) ∧
      RIPost F F_cur hp h vals ar0 R mp)
    (fun (p, ()) _ => h.arena_len.toNat - p.toNat) ?_ ?_
  · intro _ hLoop
    refine (wp_jump _ _).mpr (hLoop (0#64, ()) m1 ⟨Nat.zero_le _, ?_,
      h.oom, wlen1, wu1, h.arena_garbage, h.num_irred, h.num_redundant,
      fl0, ar0, wvec1, wstk1, wsort1, hst1⟩)
    by_cases hz : h.arena_len.toNat = 0
    · exact Or.inl hz.symm
    · exact Or.inr (arenaClauseRefs_zero_mem ha0 (Nat.pos_of_ne_zero hz))
  · rintro Jloop ⟨p, ⟨⟩⟩ mp ⟨_hp_le, hp_mem0, hpost0⟩ hLoop
    rw [Blocks.get_here]; dsimp only
    exact ri_outer_iter_wp hF hNext hMarkRem hDec hPush hp_mem0 hpost0
      (fun xs m' hdec hinv => hLoop xs m' hdec hinv) hQ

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
      ri_sep8_add_emp7 hm,
      fun oom' wl' wu' ag' ni' nr' fl' ar' wvec' wstk' wsort' m' hok' ha' hw' hnd' hrefs' hsrch'
          hm' =>
        hQ oom' wl' wu' ag' ni' nr' fl' ar' wvec' wstk' wsort' m' hok' ha' hw' hnd' hrefs' hsrch'
          (ri_sep9_drop_emp7 hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Forward
