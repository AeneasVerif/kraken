/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# Shared Invariant & Callee-Bridge Helpers for `kissat_forward_subsume_during_elimination`
(`Proofs.Forward.SubsumeHelpers`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `public section`.
Provides `SubsumeInv` and one-shot `ArrSet` carve/uncarve wrappers for all `8` callees
of `kissat_forward_subsume_during_elimination`, plus flag, header-bit, and cursor update lemmas.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Common
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

/-! ## 1. Subset Lists & `ArrSet` Carve Helpers -/

@[expose] public def subFlagsArrs : List ArrayFieldTag := [.flags]
@[expose] public def subArenaArrs : List ArrayFieldTag := [.arena]
@[expose] public def subRrArArrs : List ArrayFieldTag := [.red_refs, .arena]
@[expose] public def subFlRrArArrs : List ArrayFieldTag := [.flags, .red_refs, .arena]
@[expose] public def subFlArArrs : List ArrayFieldTag := [.flags, .arena]
@[expose] public def subOccWvArrs : List ArrayFieldTag := [.work_stk2, .watch_vec]
@[expose] public def subTrlOccWvArrs : List ArrayFieldTag := [.trail, .work_stk2, .watch_vec]

public theorem subFlagsArrs_sub : subFlagsArrs ⊆ forwardSubArrs := by decide
public theorem subFlagsArrs_nodup : subFlagsArrs.Nodup := by decide
public theorem subArenaArrs_sub : subArenaArrs ⊆ forwardSubArrs := by decide
public theorem subArenaArrs_nodup : subArenaArrs.Nodup := by decide
public theorem subRrArArrs_sub : subRrArArrs ⊆ forwardSubArrs := by decide
public theorem subRrArArrs_nodup : subRrArArrs.Nodup := by decide
public theorem subFlRrArArrs_sub : subFlRrArArrs ⊆ forwardSubArrs := by decide
public theorem subFlRrArArrs_nodup : subFlRrArArrs.Nodup := by decide
public theorem subFlArArrs_sub : subFlArArrs ⊆ forwardSubArrs := by decide
public theorem subFlArArrs_nodup : subFlArArrs.Nodup := by decide
public theorem subOccWvArrs_sub : subOccWvArrs ⊆ forwardSubArrs := by decide
public theorem subOccWvArrs_nodup : subOccWvArrs.Nodup := by decide
public theorem subTrlOccWvArrs_sub : subTrlOccWvArrs ⊆ forwardSubArrs := by decide
public theorem subTrlOccWvArrs_nodup : subTrlOccWvArrs.Nodup := by decide

public theorem sub_sep_arr1 {P0 P1 P2 P3 P4 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ ((P1 ⋆ emp) ⋆ P2) ⋆ P3 ⋆ P4) m ↔ (P0 ⋆ P1 ⋆ P3 ⋆ (P2 ⋆ P4)) m := by fperm

public theorem sub_sep_arr2 {P0 P1 P2 P3 P4 P5 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ ((P1 ⋆ (P2 ⋆ emp)) ⋆ P3) ⋆ P4 ⋆ P5) m ↔ (P0 ⋆ P1 ⋆ P2 ⋆ P4 ⋆ (P3 ⋆ P5)) m := by fperm

public theorem sub_sep_arr3 {P0 P1 P2 P3 P4 P5 P6 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ ((P1 ⋆ (P2 ⋆ (P3 ⋆ emp))) ⋆ P4) ⋆ P5 ⋆ P6) m ↔
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P5 ⋆ (P4 ⋆ P6)) m := by fperm

/-! ## 2. Unified State Invariant (`SubsumeInv`) -/

/-- Unified invariant threaded through `kissat_forward_subsume_during_elimination`. -/
public structure SubsumeInv (F : FwdExtraFrame) (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop)
    (h : FullHdr) (vs : ArrVals) (m : Mem 64) : Prop where
  frame : ForwardDenseFrame h0 h
  bounds : DenseHdrBounds h
  cap : ForwardCapBounds h
  lens : ArrLensOk h forwardSubArrs vs
  wit : CoreWitnessInv F0 F_cur h vs
  lm : LitMarksClear h.max_vars.toNat vs.lit_mark
  nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  refs : arenaClauseRefs vs.arena h.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat
  gu23 : vs.glue_used[23]? = vs0.glue_used[23]?
  mem : (Eq (h.At hp) ⋆ ArrSet h forwardSubArrs vs ⋆ F hp h ⋆ R) m

private theorem SubsumeInv.dense_nz {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m) (hdm0 : h0.dense_mode ≠ 0#64) :
    h.dense_mode ≠ 0#64 :=
  hs.frame.dense_mode ▸ hdm0

private theorem SubsumeInv.denseWatches {F : FwdExtraFrame} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m) (hdm0 : h0.dense_mode ≠ 0#64) :
    DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
  simpa only [ModeWatchesInv, hs.dense_nz hdm0, ↓reduceIte] using hs.wit.watches

public theorem SubsumeInv.unsat_of_inc {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m) (hinc : h.inconsistent ≠ 0#64) :
    F0.Unsat :=
  hs.wit.ext_sound.2 (hs.wit.inconsistent_sound hinc)

/-! ## 3. Pure State-Update Bridges (`flags`, `ant_sz`, `propagated`, `PH_SUBSUME`) -/

public theorem sub_set_flags {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m m' : Mem 64}
    {fl' : List (BitVec 32)}
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m)
    (hfl' : fl'.length = h.max_vars.toNat)
    (hm' : (Eq (h.At hp) ⋆ array (t := i32) h.flags fl' ⋆ F hp h ⋆
      (ArrSet h (forwardSubArrs.filter (· ∉ subFlagsArrs)) vs ⋆ R)) m') :
    let vs' := { vs with flags := fl' }
    SubsumeInv F F0 F_cur hp h0 vs0 R h vs' m' := by
  intro vs'
  exact ⟨hs.frame, hs.bounds, hs.cap, arrLensOk_set hs.lens .flags fl' hfl',
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hs.lm, hs.nodup, hs.refs, hs.gu23,
    by fcarve [.flags]; dsimp only [ArrSet.cons, ArrSet.nil, arrAtom, vs']; sep_perm using hm'⟩

public theorem sub_set_occ {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m m' : Mem 64}
    {occ' : List (BitVec 32)}
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m)
    (hocc' : occ'.length = 2 * h.max_vars.toNat)
    (hm' : (Eq (h.At hp) ⋆ array (t := i32) h.work_stk2 occ' ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆ F hp h ⋆
      (ArrSet h (forwardSubArrs.filter (· ∉ subOccWvArrs)) vs ⋆ R)) m') :
    let vs' := { vs with work_stk2 := occ' }
    SubsumeInv F F0 F_cur hp h0 vs0 R h vs' m' := by
  intro vs'
  exact ⟨hs.frame, hs.bounds, hs.cap, arrLensOk_set hs.lens .work_stk2 occ' hocc',
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hs.lm, hs.nodup, hs.refs, hs.gu23,
    by fcarve [.work_stk2, .watch_vec]
       dsimp only [ArrSet.cons, ArrSet.nil, arrAtom, vs']
       sep_perm using hm'⟩

public theorem sub_set_occ_trl {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m m' : Mem 64}
    {occ' : List (BitVec 32)}
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m)
    (hocc' : occ'.length = 2 * h.max_vars.toNat)
    (hm' : (Eq (h.At hp) ⋆ array (t := i32) h.trail vs.trail ⋆
      array (t := i32) h.work_stk2 occ' ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆ F hp h ⋆
      (ArrSet h (forwardSubArrs.filter (· ∉ subTrlOccWvArrs)) vs ⋆ R)) m') :
    let vs' := { vs with work_stk2 := occ' }
    SubsumeInv F F0 F_cur hp h0 vs0 R h vs' m' := by
  intro vs'
  exact ⟨hs.frame, hs.bounds, hs.cap, arrLensOk_set hs.lens .work_stk2 occ' hocc',
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hs.lm, hs.nodup, hs.refs, hs.gu23,
    by fcarve [.trail, .work_stk2, .watch_vec]
       dsimp only [ArrSet.cons, ArrSet.nil, arrAtom, vs']
       sep_perm using hm'⟩

public theorem sub_set_ant_sz {F : FwdExtraFrame} (hF : FwdFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m m' : Mem 64} (a : BitVec 64)
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m)
    (hm' : (Eq ((h.set_ant_sz a).At hp) ⋆ ArrSet h forwardSubArrs vs ⋆ F hp h ⋆ R) m') :
    SubsumeInv F F0 F_cur hp h0 vs0 R (h.set_ant_sz a) vs m' := by
  have hFeq : F hp h = F hp (h.set_ant_sz a) :=
    hF hp h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨hs.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
      hs.frame.cur_level_zero⟩,
    denseHdrBounds_set_ant_sz hs.bounds a, ⟨hs.cap.red_cap_lt, hs.cap.scratch_cap_lt⟩, hs.lens,
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hs.lm, hs.nodup, hs.refs, hs.gu23,
    by rw [← ArrSet.congr_hdr (h' := h.set_ant_sz a) rfl, ← hFeq]; exact hm'⟩

public theorem sub_set_propagated {F : FwdExtraFrame} (hF : FwdFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m m' : Mem 64} (sp : BitVec 64)
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m)
    (hsp_le : sp.toNat ≤ h.trail_end.toNat)
    (hm' : (Eq ((h.set_propagated sp).At hp) ⋆ ArrSet h forwardSubArrs vs ⋆ F hp h ⋆ R) m') :
    SubsumeInv F F0 F_cur hp h0 vs0 R (h.set_propagated sp) vs m' := by
  have hFeq : F hp h = F hp (h.set_propagated sp) :=
    hF hp h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨hs.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
      hs.frame.cur_level_zero⟩,
    { hs.bounds with propagated_le := hsp_le }, ⟨hs.cap.red_cap_lt, hs.cap.scratch_cap_lt⟩, hs.lens,
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hs.lm, hs.nodup, hs.refs, hs.gu23,
    by rw [← ArrSet.congr_hdr (h' := h.set_propagated sp) rfl, ← hFeq]; exact hm'⟩

public theorem sub_clear_subsume_bit {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m m' : Mem 64}
    {p : Nat} {fl' : List (BitVec 32)}
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m)
    (href : p ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hfl' : fl'.length = h.max_vars.toNat)
    (hm' : (Eq (h.At hp) ⋆ array (t := i32) h.flags fl' ⋆
      array (t := i32) h.arena (vs.arena.set p (arenaHdr vs.arena p &&& ~~~0x01000000#32)) ⋆
      F hp h ⋆ (ArrSet h (forwardSubArrs.filter (· ∉ subFlArArrs)) vs ⋆ R)) m') :
    let ar' := vs.arena.set p (arenaHdr vs.arena p &&& ~~~0x01000000#32)
    let vs' := { vs with flags := fl', arena := ar' }
    SubsumeInv F F0 F_cur hp h0 vs0 R h vs' m' := by
  intro ar' vs'
  have har_len : vs.arena.length = h.arena_cap.toNat := hs.lens .arena (by decide)
  have har'_len : ar'.length = h.arena_cap.toNat := by simp [ar', har_len]
  have hbits := fwd_bit24_clear_pres (arenaHdr vs.arena p)
  obtain ⟨ha', hrefs', hper'⟩ := arenaClausesInv_update_hdr_pres
    (by rw [har_len]; exact hs.bounds.arena_len_le) hs.wit.arena href hbits.1 hbits.2
  have hnd' : ArenaVarsNodup h.arena_len.toNat ar' := fun r hr hng => by
    rw [hrefs'] at hr
    have hp := hper' r hr
    rw [hp.1] at hng; rw [hp.2.2]; exact hs.nodup r hr hng
  have hgb_eq : ((ar'[p]?.getD 0#32 &&& 0x00080000#32) != 0#32) =
      ((vs.arena[p]?.getD 0#32 &&& 0x00080000#32) != 0#32) := by
    have hwf := hs.wit.arena.refs_wf p href
    have hlt : p < vs.arena.length := by have := hs.bounds.arena_len_le; rw [har_len]; omega
    dsimp only [ar']; rw [List.getElem?_set_self hlt, Option.getD_some, hbits.1]; rfl
  exact ⟨hs.frame, hs.bounds, hs.cap,
    arrLensOk_set (arrLensOk_set hs.lens .flags fl' hfl') .arena ar' har'_len,
    coreWitnessInv_update_arena_watches_lvl0 hs.wit hs.frame.cur_level_zero rfl
      hs.frame.cur_level_zero rfl hs.wit.inconsistent_sound rfl rfl rfl rfl rfl rfl ha'
      (modeWatchesInv_congr_refs hrefs' hs.wit.watches)
      (arenaLargeSrchOk_set_hdr_pres hs.wit.arena href hs.wit.srch_ok hrefs'
        (fun _ hne => List.getElem?_set_ne hne.symm) hgb_eq),
    hs.lm, hnd', hrefs'.trans hs.refs, hs.gu23,
    by fcarve [.flags, .arena]; dsimp only [ArrSet.cons, ArrSet.nil, arrAtom, vs']
       sep_perm using hm'⟩

/-! ## 4. One-Shot Callee Bridges (`SubsumeInv` → `SubsumeInv`) -/

public theorem sub_call_reconnect {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hRec : Γ.Has "kissat_forward_reconnect_irredundant" (forwardReconnectIrredundantSpecWith F))
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m) (hdm0 : h0.dense_mode ≠ 0#64)
    (hK : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SubsumeInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      h'.inconsistent = h.inconsistent → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64]) "kissat_forward_reconnect_irredundant"
      (Arg.var hp, PUnit.unit) k) m := by
  have hdm := hs.dense_nz hdm0
  have hlens := hs.lens
  have hm := hs.mem
  fcarve [.values, .flags, .arena, .watch_vec, .watch_stk, .wsort] at hm
  dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hm
  refine wp_call_of_spec _ _ (hRec _ m _ X ?_)
  dsimp only [forwardReconnectIrredundantSpecWith, vals, Arg.val]
  refine ⟨h, F_cur, vs.values, vs.flags, vs.arena, vs.watch_vec, vs.watch_stk, vs.wsort, _,
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le,
     hs.bounds.arena_len_le, hs.bounds.wlen_le, hlens .values (by decide),
     hlens .flags (by decide), hlens .arena (by decide), hlens .watch_vec (by decide),
     hlens .watch_stk (by decide), hlens .wsort (by decide), hdm⟩,
    hs.wit.arena, hs.denseWatches hdm0, hs.nodup, hs.wit.srch_ok, fperm% hm, ?_⟩
  intro oom' wl' wu' ag' ni' nr' fl' ar' wvec' wstk' wsort' m' hrok' ha' hdw' hnd' hrefs'
    hsrch' hm'
  let h' := (((((h.set_oom oom').set_wlen wl').set_wusable wu').set_arena_garbage ag').set_num_irred
    ni').set_num_redundant nr'
  let vs' :=
    { vs with flags := fl', arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  have hlen' : ArrLensOk h' forwardSubArrs vs' :=
    arrLensOk_set (arrLensOk_set (arrLensOk_set (arrLensOk_set (arrLensOk_set hlens .flags fl'
      hrok'.fl_len) .arena ar' hrok'.ar_len) .watch_vec wvec' hrok'.wvec_len)
      .watch_stk wstk' hrok'.wstk_len) .wsort wsort' hrok'.wsort_len
  exact hK h' vs' m'
    ⟨hs.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
       hs.frame.cur_level_zero⟩,
     { hs.bounds with wlen_le := hrok'.wlen_le },
     ⟨hs.cap.red_cap_lt, hs.cap.scratch_cap_lt⟩, hlen',
     coreWitnessInv_update_arena_watches_lvl0 hs.wit hs.frame.cur_level_zero rfl
       hs.frame.cur_level_zero rfl hs.wit.inconsistent_sound rfl rfl rfl rfl rfl rfl ha'
       (by simp only [ModeWatchesInv, show h'.dense_mode ≠ 0#64 from hdm, ↓reduceIte]; exact hdw')
       hsrch',
     hs.lm, hnd', hrefs'.trans hs.refs, hs.gu23,
     by rw [← ArrSet.congr_hdr (h := h) (h' := h') rfl]
        fcarve [.values, .flags, .arena, .watch_vec, .watch_stk, .wsort]
        dsimp only [ArrSet.cons, ArrSet.nil, arrAtom, vs']
        sep_perm using hm'⟩ rfl

public theorem sub_call_dedup {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hDedup : Γ.Has "kissat_remove_duplicated_binaries" (removeDuplicatedBinariesSpecWith F))
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m) (hdm0 : h0.dense_mode ≠ 0#64)
    (hK : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SubsumeInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      (ok = false → F0.Unsat) → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (.call (as := [i64]) "kissat_remove_duplicated_binaries"
      (Arg.var hp, PUnit.unit) k) m := by
  have hlens := hs.lens
  have hm := hs.mem
  rw [ArrSet.carve dedupBinsArrs (by decide) (by decide) (by decide)] at hm
  refine wp_call_of_spec _ _ (hDedup _ m _ X ?_)
  dsimp only [removeDuplicatedBinariesSpecWith, vals, Arg.val]
  refine ⟨h, F0, F_cur, vs, _, hs.bounds, by arr_lens_sub, hs.wit, hs.lm,
    hs.frame.cur_level_zero, hs.dense_nz hdm0, fperm% hm, ?_⟩
  intro ok h' vs' m' hfr' _ har' hb' hlen' hw' hlm' huns hm'
  let vs'' := ArrVals.ofFn fun a => if a ∈ dedupBinsArrs then vs' a else vs a
  have hcfg := hfr'.hdr.cfg
  exact hK ok h' vs'' m'
    ⟨hs.frame.trans hfr', hb', forwardCapBounds_of_cfg hcfg hs.cap,
     arrLensOk_ofFn_merge hcfg hlens hlen',
     coreWitnessInv_congr hw' rfl rfl rfl rfl rfl rfl hw'.inconsistent_sound
       rfl rfl rfl rfl rfl rfl har'.symm rfl rfl,
     hlm',
     by change ArenaVarsNodup h'.arena_len.toNat vs.arena; rw [hfr'.arena_len]; exact hs.nodup,
     by change arenaClauseRefs vs.arena h'.arena_len.toNat = _; rw [hfr'.arena_len]; exact hs.refs,
     hs.gu23,
     by rw [← arrSet_merge_ofFn hcfg (sub := dedupBinsArrs) (by decide) (by decide) (by decide)]
        fperm hm'⟩ huns

public theorem sub_call_flush_units {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hFlush : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWithFwd F))
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m) (hdm0 : h0.dense_mode ≠ 0#64)
    (hK : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SubsumeInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      (ok = false → F0.Unsat) → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (.call (as := [i64]) "kissat_dense_flush_units"
      (Arg.var hp, PUnit.unit) k) m := by
  have hlens := hs.lens
  have hm := hs.mem
  rw [ArrSet.carve denseUnitArrs (by decide) (by decide) (by decide)] at hm
  refine wp_call_of_spec _ _ (hFlush _ m _ X ?_)
  dsimp only [denseFlushUnitsSpecWithFwd, vals, Arg.val]
  refine ⟨h, F0, F_cur, vs, _, hs.bounds, by arr_lens_sub, hs.wit, hs.nodup,
    hs.frame.cur_level_zero, hs.dense_nz hdm0, fperm% hm, ?_⟩
  intro ok h' vs' m' hdp' hb' hlen' hw' hnd' hl0' huns hm'
  have hfr' := ForwardDenseFrame.of_denseFlushFrame hdp' hl0'
  have hcfg := hfr'.hdr.cfg
  let vs'' := ArrVals.ofFn fun a => if a ∈ denseUnitArrs then vs' a else vs a
  exact hK ok h' vs'' m'
    ⟨hs.frame.trans hfr', hb', forwardCapBounds_of_cfg hcfg hs.cap,
     arrLensOk_ofFn_merge hcfg hlens hlen',
     coreWitnessInv_congr hw' rfl rfl rfl rfl rfl rfl hw'.inconsistent_sound
       rfl rfl rfl rfl rfl rfl rfl rfl rfl,
     by have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
        change LitMarksClear h'.max_vars.toNat vs.lit_mark; rw [hmv]; exact hs.lm, hnd',
     by change arenaClauseRefs vs'.arena h'.arena_len.toNat = _
        rw [hdp'.arena_refs]; exact hs.refs,
     hs.gu23,
     by rw [← arrSet_merge_ofFn hcfg (sub := denseUnitArrs) (by decide) (by decide) (by decide)]
        fperm hm'⟩ huns

public theorem sub_call_collect {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hCol : Γ.Has "kissat_forward_collect_and_sort" (forwardCollectAndSortSpecWith F))
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m)
    (hK : ∀ (ncand : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SubsumeInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      ncand.toNat ≤ h'.red_cap.toNat / 2 →
      (∀ i < ncand.toNat,
        (vs'.red_refs[i]?.getD 0#32).toNat ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      wp Γ Q X (k (ncand, ())) m') :
    wp Γ Q X (.call (as := [i64]) "kissat_forward_collect_and_sort"
      (Arg.var hp, PUnit.unit) k) m := by
  have hlens := hs.lens
  have hm := hs.mem
  fcarve [.values, .flags, .arena, .red_refs, .scratch_buf] at hm
  dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hm
  refine wp_call_of_spec _ _ (hCol _ m _ X ?_)
  dsimp only [forwardCollectAndSortSpecWith, vals, Arg.val]
  refine ⟨h, F_cur, vs.values, vs.flags, vs.arena, vs.red_refs, vs.scratch_buf, _,
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.cap.red_cap_lt, hs.cap.scratch_cap_lt,
     hs.bounds.cur_vars_le, hs.bounds.arena_len_le, hlens .values (by decide),
     hlens .flags (by decide), hlens .arena (by decide), hlens .red_refs (by decide),
     hlens .scratch_buf (by decide)⟩,
    hs.wit.arena, hs.nodup, hs.wit.srch_ok, fperm% hm, ?_⟩
  intro ncand ag' ni' nr' fl' ar' rr' scr' m' hcok' ha' hnd' hrefs' hsrch' hnc hrr hm'
  let h' := ((h.set_arena_garbage ag').set_num_irred ni').set_num_redundant nr'
  let vs' := { vs with flags := fl', arena := ar', red_refs := rr', scratch_buf := scr' }
  have hlen' : ArrLensOk h' forwardSubArrs vs' :=
    arrLensOk_set (arrLensOk_set (arrLensOk_set (arrLensOk_set hlens .flags fl' hcok'.fl_len)
      .arena ar' hcok'.ar_len) .red_refs rr' hcok'.rr_len) .scratch_buf scr' hcok'.scr_len
  exact hK ncand h' vs' m'
    ⟨hs.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
       hs.frame.cur_level_zero⟩,
     { denseHdrBounds_set_arena_garbage hs.bounds ag' with max_vars_lt := hs.bounds.max_vars_lt },
     ⟨hs.cap.red_cap_lt, hs.cap.scratch_cap_lt⟩, hlen',
     coreWitnessInv_update_arena_watches_lvl0 hs.wit hs.frame.cur_level_zero rfl
       hs.frame.cur_level_zero rfl hs.wit.inconsistent_sound rfl rfl rfl rfl rfl rfl ha'
       (modeWatchesInv_congr_refs hrefs' hs.wit.watches) hsrch',
     hs.lm, hnd', hrefs'.trans hs.refs, hs.gu23,
     by rw [← ArrSet.congr_hdr (h := h) (h' := h') rfl]
        fcarve [.values, .flags, .arena, .red_refs, .scratch_buf]
        dsimp only [ArrSet.cons, ArrSet.nil, arrAtom, vs']
        sep_perm using hm'⟩ hnc hrr

public theorem sub_call_flush_large {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hFl : Γ.Has "kissat_forward_flush_large" (forwardFlushLargeSpecWith F))
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m) (hdm0 : h0.dense_mode ≠ 0#64)
    (hK : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SubsumeInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      vs'.red_refs = vs.red_refs → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64]) "kissat_forward_flush_large"
      (Arg.var hp, PUnit.unit) k) m := by
  have hlens := hs.lens
  have hm := hs.mem
  fcarve [.watch_vec, .watch_stk, .wsort] at hm
  dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hm
  refine wp_call_of_spec _ _ (hFl _ m _ X ?_)
  dsimp only [forwardFlushLargeSpecWith, vals, Arg.val]
  refine ⟨h, vs.watch_vec, vs.watch_stk, vs.wsort, _,
    ⟨hs.bounds.max_vars_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le, hs.bounds.wlen_le,
     hlens .watch_vec (by decide), hlens .watch_stk (by decide), hlens .wsort (by decide)⟩,
    (hs.denseWatches hdm0).layout, fperm% hm, ?_⟩
  intro wlen' wu' wvec' wstk' wsort' m' hfok' _ _ hmode' hm'
  let h' := (h.set_wlen wlen').set_wusable wu'
  let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  have hlen' : ArrLensOk h' forwardSubArrs vs' :=
    arrLensOk_set (arrLensOk_set (arrLensOk_set hlens .watch_vec wvec' hfok'.wvec_len)
      .watch_stk wstk' hfok'.wstk_len) .wsort wsort' hfok'.wsort_len
  exact hK h' vs' m'
    ⟨hs.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
       hs.frame.cur_level_zero⟩,
     { hs.bounds with wlen_le := hfok'.wlen_le },
     ⟨hs.cap.red_cap_lt, hs.cap.scratch_cap_lt⟩, hlen',
     coreWitnessInv_update_arena_watches_lvl0 hs.wit hs.frame.cur_level_zero rfl
       hs.frame.cur_level_zero rfl hs.wit.inconsistent_sound rfl rfl rfl rfl rfl rfl hs.wit.arena
       (hmode' F_cur h.arena_len.toNat vs.arena hs.wit.watches) hs.wit.srch_ok,
     hs.lm, hs.nodup, hs.refs, hs.gu23,
     by rw [← ArrSet.congr_hdr (h := h) (h' := h') rfl]
        fcarve [.watch_vec, .watch_stk, .wsort]
        dsimp only [ArrSet.cons, ArrSet.nil, arrAtom, vs']
        sep_perm using hm'⟩ rfl

public theorem sub_call_check_clause {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {cr : BitVec 32} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [.bool] → Expr Val Cont rs}
    (hChk : Γ.Has "kissat_forward_check_clause" (forwardCheckClauseSpecWith F))
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m) (hdm0 : h0.dense_mode ≠ 0#64)
    (href : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hK : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SubsumeInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      vs'.red_refs = vs.red_refs → (ok = false → F0.Unsat) →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) "kissat_forward_check_clause"
      (Arg.var hp, Arg.var cr, PUnit.unit) k) m := by
  have hlens := hs.lens
  have hm := hs.mem
  rw [ArrSet.carve checkClauseArrs (by decide) (by decide) (by decide)] at hm
  refine wp_call_of_spec _ _ (hChk _ m _ X ?_)
  dsimp only [forwardCheckClauseSpecWith, vals, Arg.val]
  refine ⟨h, F0, F_cur, vs, _, hs.bounds, by arr_lens_sub, hs.wit, hs.lm, hs.nodup,
    hs.frame.cur_level_zero, hs.dense_nz hdm0, href, fperm% hm, ?_⟩
  intro ok h' vs' m' hfr' hb' hlen' hw' hlm' hnd' hrefs' huns hgu23' hm'
  let vs'' := ArrVals.ofFn fun a => if a ∈ checkClauseArrs then vs' a else vs a
  have hcfg := hfr'.hdr.cfg
  exact hK ok h' vs'' m'
    ⟨hs.frame.trans hfr', hb', forwardCapBounds_of_cfg hcfg hs.cap,
     arrLensOk_ofFn_merge hcfg hlens hlen',
     coreWitnessInv_congr hw' rfl rfl rfl rfl rfl rfl hw'.inconsistent_sound
       rfl rfl rfl rfl rfl rfl rfl rfl rfl,
     hlm', hnd', hrefs'.trans hs.refs,
     by change vs'.glue_used[23]? = vs0.glue_used[23]?; rw [hgu23']; exact hs.gu23,
     by rw [← arrSet_merge_ofFn hcfg (sub := checkClauseArrs) (by decide) (by decide) (by decide)]
        fperm hm'⟩ rfl huns

public theorem sub_call_connect {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {cr : BitVec 32} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [] → Expr Val Cont rs}
    (hConn : Γ.Has "kissat_forward_connect_subsumer" (forwardConnectSubsumerSpecWith F))
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m) (hdm0 : h0.dense_mode ≠ 0#64)
    (href : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hK : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SubsumeInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      vs'.red_refs = vs.red_refs → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i32]) "kissat_forward_connect_subsumer"
      (Arg.var hp, Arg.var cr, PUnit.unit) k) m := by
  have hdm := hs.dense_nz hdm0
  have hlens := hs.lens
  have hm := hs.mem
  fcarve [.flags, .arena, .watch_vec, .watch_stk, .wsort, .work_stk2] at hm
  dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hm
  refine wp_call_of_spec _ _ (hConn _ m _ X ?_)
  dsimp only [forwardConnectSubsumerSpecWith, vals, Arg.val]
  refine ⟨h, F_cur, vs.flags, vs.arena, vs.watch_vec, vs.watch_stk, vs.wsort, vs.work_stk2, _,
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le,
     hs.bounds.arena_len_le, hs.bounds.wlen_le, hlens .flags (by decide),
     hlens .arena (by decide), hlens .watch_vec (by decide), hlens .watch_stk (by decide),
     hlens .wsort (by decide), hlens .work_stk2 (by decide), hdm⟩,
    hs.wit.arena, hs.denseWatches hdm0, href, fperm% hm, ?_⟩
  intro oom' wl' wu' wvec' wstk' wsort' occ' m' hcok' hdw' hm'
  let h' := ((h.set_oom oom').set_wlen wl').set_wusable wu'
  let vs' :=
    { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort', work_stk2 := occ' }
  have hlen' : ArrLensOk h' forwardSubArrs vs' :=
    arrLensOk_set (arrLensOk_set (arrLensOk_set (arrLensOk_set hlens .watch_vec wvec'
      hcok'.wvec_len) .watch_stk wstk' hcok'.wstk_len) .wsort wsort' hcok'.wsort_len)
      .work_stk2 occ' hcok'.occ_len
  exact hK h' vs' m'
    ⟨hs.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl,
       hs.frame.cur_level_zero⟩,
     { hs.bounds with wlen_le := hcok'.wlen_le },
     ⟨hs.cap.red_cap_lt, hs.cap.scratch_cap_lt⟩, hlen',
     coreWitnessInv_update_arena_watches_lvl0 hs.wit hs.frame.cur_level_zero rfl
       hs.frame.cur_level_zero rfl hs.wit.inconsistent_sound rfl rfl rfl rfl rfl rfl hs.wit.arena
       (by simp only [ModeWatchesInv, show h'.dense_mode ≠ 0#64 from hdm, ↓reduceIte]; exact hdw')
       hs.wit.srch_ok,
     hs.lm, hs.nodup, hs.refs, hs.gu23,
     by rw [← ArrSet.congr_hdr (h := h) (h' := h') rfl]
        fcarve [.flags, .arena, .watch_vec, .watch_stk, .wsort, .work_stk2]
        dsimp only [ArrSet.cons, ArrSet.nil, arrAtom, vs']
        sep_perm using hm'⟩ rfl

public theorem sub_call_arena_next {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {cr : BitVec 32} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hNext : Γ.Has "kissat_arena_next" (arenaNextSpecWith F))
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m)
    (hK : wp Γ Q X (k (BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat cr.toNat), ())) m) :
    wp Γ Q X (.call (as := [i64, i32]) "kissat_arena_next"
      (Arg.var hp, Arg.var cr, PUnit.unit) k) m := by
  have hm := hs.mem
  fcarve [.arena] at hm; dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hm
  refine wp_call_of_spec _ _ (hNext _ m _ X ?_)
  dsimp only [arenaNextSpecWith, vals, Arg.val]
  exact ⟨h, vs.arena, _,
    ⟨hs.bounds.arena_len_le, hs.lens .arena (by decide), by
      have := hs.bounds.arena_cap_lt; unfold dimacsBound at this; omega⟩,
    fperm% hm, hK⟩

end LeanQbe.T.Examples.Kissat.Proofs.Forward
