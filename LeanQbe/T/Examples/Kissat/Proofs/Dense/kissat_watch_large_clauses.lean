/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_watch_large_clauses
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_watch_large_clauses` (`Proofs.Dense.kissat_watch_large_clauses`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Dense

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Src.Dense

private theorem wl_set_oom_self (h : FullHdr) (wlen' wusable' : BitVec 64) :
    ((h.set_oom h.oom).set_wlen wlen').set_wusable wusable' =
      (h.set_wlen wlen').set_wusable wusable' := by
  cases h; rfl

private theorem wl_set_oom_comm (h : FullHdr) (oom' wlen' wusable' : BitVec 64) :
    ((h.set_wlen wlen').set_wusable wusable').set_oom oom' =
      ((h.set_oom oom').set_wlen wlen').set_wusable wusable' := by
  cases h; rfl

private theorem wl_watchesInv_of_refs {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar ar' wvec wstk : List (BitVec 32)}
    (hw : WatchesInv F_cur cv al wl ar wvec wstk)
    (href : arenaClauseRefs ar' al = arenaClauseRefs ar al) :
    WatchesInv F_cur cv al wl ar' wvec wstk :=
  ⟨hw.layout, fun l hl =>
    watchSliceOk_mono (by rw [CNF.entails_def]; exact fun _ p => p) (Nat.le_refl _)
      (fun r hr => href.symm ▸ hr) (fun _ _ => rfl) (hw.slices l hl)⟩

private theorem wl_swap_pres {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {ar ar0 lvl wvec wstk wsort : List (BitVec 32)} {p a b : Nat}
    (hok : WatchLargeOk h ar vals lvl wvec wstk wsort)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hw : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk)
    (hperm : ArenaPermEq h.arena_len.toNat ar0 ar)
    (hp : p ∈ arenaClauseRefs ar h.arena_len.toNat)
    (ha_lt : a < arenaClauseSize ar p) (hb_lt : b < arenaClauseSize ar p) :
    let pa := p + 3 + a; let pb := p + 3 + b
    let hbd : p + 3 + arenaClauseSize ar p ≤ ar.length := by
      have := (ha.refs_wf p hp).2.2.1; have := (ha.refs_wf p hp).2.2.2.1
      have := hok.arena_len_le; have := hok.ar_len; omega
    let ar' := (ar.set pa (ar[pb]'(by omega))).set pb (ar[pa]'(by omega))
    WatchLargeOk h ar' vals lvl wvec wstk wsort ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' ∧
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar' wvec wstk ∧
    ArenaPermEq h.arena_len.toNat ar0 ar' ∧
    p ∈ arenaClauseRefs ar' h.arena_len.toNat ∧
    arenaClauseSize ar' p = arenaClauseSize ar p ∧
    arenaClauseGarb ar' p = arenaClauseGarb ar p := by
  intro pa pb hbd ar'
  have hlen' : ar'.length = ar.length := by simp [ar']
  have hout : ∀ i, i < p + 1 ∨ p + 3 + arenaClauseSize ar p ≤ i → ar'[i]? = ar[i]? := by
    intro i hi; dsimp only [ar', pa, pb]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have h2 : ar'[p + 2]? = ar[p + 2]? := by
    dsimp only [ar', pa, pb]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hsz_eq : arenaClauseSize ar' p = arenaClauseSize ar p := by
    unfold arenaClauseSize; rw [h2]
  have hp_perm : (arenaClauseLits ar' p).Perm (arenaClauseLits ar p) := by
    unfold arenaClauseLits; rw [hsz_eq]
    exact swapClauseLits_perm ha_lt hb_lt hbd
  have hal : h.arena_len.toNat ≤ ar.length := by
    have := hok.arena_len_le; have := hok.ar_len; omega
  obtain ⟨ha', hpe'⟩ := modifyClauseBody_preserves_arena hal hlen' ha hp hout h2 hp_perm
  exact ⟨{ hok with ar_len := hlen'.trans hok.ar_len }, ha', wl_watchesInv_of_refs hw hpe'.1,
    arenaPermEq_trans hperm hpe', hpe'.1.symm ▸ hp, hsz_eq, (hpe'.2 p hp).2.1⟩

private theorem wl_set_search_pres {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {ar ar0 lvl wvec wstk wsort : List (BitVec 32)} {p : Nat}
    (hok : WatchLargeOk h ar vals lvl wvec wstk wsort)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hw : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk)
    (hperm : ArenaPermEq h.arena_len.toNat ar0 ar)
    (hp : p ∈ arenaClauseRefs ar h.arena_len.toNat) :
    let ar' := ar.set (p + 1) 2#32
    WatchLargeOk h ar' vals lvl wvec wstk wsort ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' ∧
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar' wvec wstk ∧
    ArenaPermEq h.arena_len.toNat ar0 ar' ∧
    p ∈ arenaClauseRefs ar' h.arena_len.toNat ∧
    arenaClauseSize ar' p = arenaClauseSize ar p ∧
    arenaClauseGarb ar' p = arenaClauseGarb ar p := by
  intro ar'
  have hlen' : ar'.length = ar.length := by simp [ar']
  have hbd : p + 3 + arenaClauseSize ar p ≤ ar.length := by
    have := (ha.refs_wf p hp).2.2.1; have := (ha.refs_wf p hp).2.2.2.1
    have := hok.arena_len_le; have := hok.ar_len; omega
  have hout : ∀ i, i < p + 1 ∨ p + 3 + arenaClauseSize ar p ≤ i → ar'[i]? = ar[i]? := by
    intro i hi; exact List.getElem?_set_ne (by omega)
  have h2 : ar'[p + 2]? = ar[p + 2]? := List.getElem?_set_ne (by omega)
  have hsz_eq : arenaClauseSize ar' p = arenaClauseSize ar p := by
    unfold arenaClauseSize; rw [h2]
  have hbd' : p + 3 + arenaClauseSize ar' p ≤ ar'.length := by rw [hsz_eq, hlen']; exact hbd
  have hlits_eq : arenaClauseLits ar' p = arenaClauseLits ar p :=
    arenaClauseLits_eq_of_hold hbd hbd' hsz_eq fun j _ => List.getElem?_set_ne (by omega)
  have hal : h.arena_len.toNat ≤ ar.length := by
    have := hok.arena_len_le; have := hok.ar_len; omega
  obtain ⟨ha', hpe'⟩ := modifyClauseBody_preserves_arena hal hlen' ha hp hout h2 (by rw [hlits_eq])
  exact ⟨{ hok with ar_len := hlen'.trans hok.ar_len }, ha', wl_watchesInv_of_refs hw hpe'.1,
    arenaPermEq_trans hperm hpe', hpe'.1.symm ▸ hp, hsz_eq, (hpe'.2 p hp).2.1⟩

private theorem wl_watchesInv_of_push {F_cur : List (List Nat)} {h : FullHdr}
    {ar wvec wstk wvec' wstk' wsort' : List (BitVec 32)} {wlen' : BitVec 64}
    {lit w0 cref : BitVec 32} {ok : Bool}
    (hw : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk)
    (hpost : PushWatchPost h wvec wstk lit w0 cref 2#32 ok wlen' wvec' wstk' wsort')
    (hw0_flag : (w0 &&& 0x80000000#32) = 0#32)
    (hcref_lt : cref.toNat < 0x80000000)
    (hcref_mem : cref.toNat ∈ arenaClauseRefs ar h.arena_len.toNat) :
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat ar wvec' wstk' := by
  obtain ⟨_, _, _, _, hlay', hoth, honT, honF⟩ := hpost
  refine ⟨hlay', fun l hl => ?_⟩
  by_cases hll : l = lit.toNat
  · subst hll
    cases ok with
    | false =>
      obtain ⟨hsz, hpre⟩ := honF rfl hl
      rw [hsz]
      exact watchSliceOk_relocate hpre (hw.slices lit.toNat hl)
    | true =>
      obtain ⟨_, _, hsz, hpre, hw0', hw1'⟩ := honT rfl
      rw [hsz]
      exact watchSliceOk_append_large hpre (hw.slices lit.toNat hl) hw0' (hw1' rfl)
        hw0_flag hcref_lt hcref_mem
  · obtain ⟨hsz, hpre⟩ := hoth l hl hll
    rw [hsz]
    exact watchSliceOk_relocate hpre (hw.slices l hl)

private theorem wl_arrSet_eq {h : FullHdr} {vs : ArrVals} :
    ArrSet h watchLargeArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort) := by
  simp only [watchLargeArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

private theorem wl_arrLensOk_of_ok {h : FullHdr} {vs : ArrVals}
    (hok : WatchLargeOk h vs.arena vs.values vs.level vs.watch_vec vs.watch_stk vs.wsort) :
    ArrLensOk h watchLargeArrs vs := fun a ha => by
  cases a with
  | arena => exact hok.ar_len
  | values => exact hok.vals_len
  | level => exact hok.lvl_len
  | watch_vec => exact hok.wvec_len
  | watch_stk => exact hok.wstk_len
  | wsort => exact hok.wsort_len
  | _ => exact absurd ha (by decide)

private abbrev WLBase (F : BitVec 64 → FullHdr → Mem 64 → Prop) (F_cur : List (List Nat))
    (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) (mE : Mem 64) : Prop :=
  ∃ (hE : FullHdr) (wlenE wuE : BitVec 64) (arE wvecE wstkE wsortE : List (BitVec 32)),
    hE = (h.set_wlen wlenE).set_wusable wuE ∧
    WatchLargeOk hE arE vs.values vs.level wvecE wstkE wsortE ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat arE ∧
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlenE.toNat arE wvecE wstkE ∧
    ArenaPermEq h.arena_len.toNat vs.arena arE ∧
    (Eq (hE.At hp) ⋆ array (t := i32) h.arena arE ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec wvecE ⋆
      array (t := i32) h.watch_stk wstkE ⋆ array (t := i32) h.wsort wsortE ⋆ F hp hE ⋆ R) mE

private abbrev WLRankPost (F : BitVec 64 → FullHdr → Mem 64 → Prop) (F_cur : List (List Nat))
    (hp : BitVec 64) (h hL : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (wlenL : BitVec 64) (wvecL wstkL wsortL : List (BitVec 32)) (p sz0 : Nat)
    (mR : Mem 64) : Prop :=
  ∃ arR : List (BitVec 32),
    WatchLargeOk hL arR vs.values vs.level wvecL wstkL wsortL ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat arR ∧
    WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlenL.toNat arR wvecL wstkL ∧
    ArenaPermEq h.arena_len.toNat vs.arena arR ∧
    p ∈ arenaClauseRefs arR h.arena_len.toNat ∧
    arenaClauseSize arR p = sz0 ∧
    arenaClauseGarb arR p = false ∧
    (Eq (hL.At hp) ⋆ array (t := i32) h.arena arR ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec wvecL ⋆
      array (t := i32) h.watch_stk wstkL ⋆ array (t := i32) h.wsort wsortL ⋆ F hp hL ⋆ R) mR

private theorem wl_mem_to_arrSet {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {hp : BitVec 64} {h hL : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {ar wvec wstk wsort : List (BitVec 32)} {m : Mem 64} (hcfg : h.CfgEq hL)
    (hm : (Eq (hL.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ F hp hL ⋆ R) m) :
    (Eq (hL.At hp) ⋆ ArrSet hL watchLargeArrs
      { vs with arena := ar, watch_vec := wvec, watch_stk := wstk, wsort := wsort } ⋆
      F hp hL ⋆ R) m := by
  rw [← ArrSet.congr_hdr hcfg, wl_arrSet_eq]
  simpa only [sep_assoc] using hm

private theorem wl_mem_from_arrSet {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {hp : BitVec 64} {h hL : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {ar wvec wstk wsort : List (BitVec 32)} {m : Mem 64} (hcfg : h.CfgEq hL)
    (hm : (Eq (hL.At hp) ⋆ ArrSet hL watchLargeArrs
      { vs with arena := ar, watch_vec := wvec, watch_stk := wstk, wsort := wsort } ⋆
      F hp hL ⋆ R) m) :
    (Eq (hL.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ F hp hL ⋆ R) m := by
  rw [← ArrSet.congr_hdr hcfg, wl_arrSet_eq] at hm
  simpa only [sep_assoc] using hm

private theorem idx_add_mul4 (p : BitVec 64) (k : Nat) (hp : p.toNat + k < 2 ^ 61) :
    ((p + BitVec.ofNat 64 k) * 4#64).toNat / 4 = p.toNat + k := by
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat,
    show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem idx_add3_zext_mul4 (p : BitVec 64) (i : BitVec 32)
    (hp : p.toNat + 3 + i.toNat < 2 ^ 61) :
    ((p + 3#64 + i.setWidth 64) * 4#64).toNat / 4 = p.toNat + 3 + i.toNat := by
  have hi := bv32_setWidth64_toNat i
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_add, hi,
    show (3#64 : BitVec 64).toNat = 3 from rfl, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem wl_lit_lt_of_idx {F_cur : List (List Nat)} {h : FullHdr} {ar : List (BitVec 32)}
    {p k : Nat} (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hp : p ∈ arenaClauseRefs ar h.arena_len.toNat) (hng : arenaClauseGarb ar p = false)
    (hbd : p + 3 + arenaClauseSize ar p ≤ ar.length) (hk : k < arenaClauseSize ar p) :
    (ar[p + 3 + k]'(by omega)).toNat < 2 * h.cur_vars.toNat := by
  have hmem : (ar[p + 3 + k]'(by omega)).toNat ∈ arenaClauseLits ar p :=
    (arenaClauseLits_mem_iff hbd).mpr ⟨k, hk, by
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]⟩
  exact ha.lits_lt p hp hng _ hmem

private theorem wl_mk_rank {F : BitVec 64 → FullHdr → Mem 64 → Prop} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h hL : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {wlenL wuL : BitVec 64} {ar wvec wstk wsort : List (BitVec 32)} {m : Mem 64} {p k idx : Nat}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hhL : hL = (h.set_wlen wlenL).set_wusable wuL)
    (hok : WatchLargeOk hL ar vs.values vs.level wvec wstk wsort)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hp_mem : p ∈ arenaClauseRefs ar h.arena_len.toNat) (hng : arenaClauseGarb ar p = false)
    (hk : k < arenaClauseSize ar p) (hidx : idx = p + 3 + k) (hlt : idx < ar.length)
    (hm : (Eq (hL.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ F hp hL ⋆ R) m)
    (hK : ∀ r : BitVec 64, Q (r, ()) m) :
    litRankSpec (h.values, h.level, ar[idx]'hlt, ()) m Q X := by
  have hL_al : hL.arena_len = h.arena_len := by rw [hhL]; rfl
  have hL_ac : hL.arena_cap = h.arena_cap := by rw [hhL]; rfl
  have hL_mv : hL.max_vars = h.max_vars := by rw [hhL]; rfl
  have hL_cv : hL.cur_vars = h.cur_vars := by rw [hhL]; rfl
  have hbd : p + 3 + arenaClauseSize ar p ≤ ar.length := by
    have := (ha.refs_wf p hp_mem).2.2.1; have := (ha.refs_wf p hp_mem).2.2.2.1
    have := hok.arena_len_le; have := hok.ar_len; rw [hL_al, hL_ac] at *; omega
  have hl_lt := wl_lit_lt_of_idx ha hp_mem hng hbd hk
  have hcv_le := hok.cur_vars_le; have hvl := hok.vals_len; have hll := hok.lvl_len
  simp only [hL_cv, hL_mv] at hcv_le hvl hll
  refine ⟨vs.values, vs.level,
    Eq (hL.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.watch_vec wvec ⋆
    array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort wsort ⋆ F hp hL ⋆ R,
    by subst hidx; omega, by subst hidx; omega, by framecalc, hK⟩

private theorem wl_rank_swap_step {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F_cur : List (List Nat)}
    {hp : BitVec 64} {h hL : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {wlenL wuL : BitVec 64} {ar wvec wstk wsort : List (BitVec 32)} {m : Mem 64}
    {p sz0 a b ia ib : Nat} (hhL : hL = (h.set_wlen wlenL).set_wusable wuL)
    (hok : WatchLargeOk hL ar vs.values vs.level wvec wstk wsort)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hw : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlenL.toNat ar wvec wstk)
    (hperm : ArenaPermEq h.arena_len.toNat vs.arena ar)
    (hp_mem : p ∈ arenaClauseRefs ar h.arena_len.toNat)
    (hsz : arenaClauseSize ar p = sz0) (hng : arenaClauseGarb ar p = false)
    (ha_lt : a < arenaClauseSize ar p) (hb_lt : b < arenaClauseSize ar p)
    (hia : ia = p + 3 + a) (hib : ib = p + 3 + b)
    (hbd_a : ia < ar.length) (hbd_b : ib < ar.length)
    (hm : (Eq (hL.At hp) ⋆
      array (t := i32) h.arena ((ar.set ia (ar[ib]'hbd_b)).set ib (ar[ia]'hbd_a)) ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.level vs.level ⋆
      array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
      array (t := i32) h.wsort wsort ⋆ F hp hL ⋆ R) m) :
    WLRankPost F F_cur hp h hL vs R wlenL wvec wstk wsort p sz0 m := by
  have hL_cv : hL.cur_vars = h.cur_vars := by rw [hhL]; rfl
  have hL_al : hL.arena_len = h.arena_len := by rw [hhL]; rfl
  have hL_wl : hL.wlen = wlenL := by rw [hhL]; rfl
  obtain ⟨hok', ha', hw', hperm', hp', hsz', hng'⟩ :=
    wl_swap_pres (h := hL) hok (by rwa [hL_cv, hL_al]) (by rwa [hL_cv, hL_al, hL_wl])
      (by rwa [hL_al]) (by rwa [hL_al]) ha_lt hb_lt
  simp only [hL_cv, hL_al, hL_wl] at ha' hw' hperm' hp'
  refine ⟨_, hok', ha', hw', hperm', hp', hsz'.trans hsz, hng'.trans hng, ?_⟩
  subst hia; subst hib; exact hm

private theorem wl_oom_exit {F : BitVec 64 → FullHdr → Mem 64 → Prop} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h h1 : FullHdr} {vs vs1 : ArrVals} {R : Mem 64 → Prop}
    {wlen1 wu1 : BitVec 64} {ar1 wvec1 wstk1 wsort1 : List (BitVec 32)} {m : Mem 64}
    {Q : Tup Val [] → Mem 64 → Prop}
    (hF : ∀ hp h h', DenseHdrFrame h h' → h'.trail_end = h.trail_end →
      h'.propagated = h.propagated → F hp h = F hp h')
    (h1_eq : h1 = (h.set_wlen wlen1).set_wusable wu1)
    (hvs1 : vs1 = { vs with arena := ar1, watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 })
    (hok1 : WatchLargeOk h1 ar1 vs.values vs.level wvec1 wstk1 wsort1)
    (ha1 : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar1)
    (hw1 : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen1.toNat ar1 wvec1 wstk1)
    (hperm1 : ArenaPermEq h.arena_len.toNat vs.arena ar1)
    (hm : (Eq ((h1.set_oom 1#64).At hp) ⋆ ArrSet h1 watchLargeArrs vs1 ⋆ F hp h1 ⋆ R) m)
    (hQ : ∀ (oom' wlen' wusable' : BitVec 64) (ar' wvec' wstk' wsort' : List (BitVec 32)) m',
      let h' := ((h.set_oom oom').set_wlen wlen').set_wusable wusable'
      let vs' := { vs with arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
      WatchLargeOk h' ar' vs.values vs.level wvec' wstk' wsort' →
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat ar' wvec' wstk' →
      ArenaPermEq h.arena_len.toNat vs.arena ar' →
      (Eq (h'.At hp) ⋆ ArrSet h' watchLargeArrs vs' ⋆ F hp h' ⋆ R) m' → Q () m') :
    Q () m := by
  have hoom_eq : h1.set_oom 1#64 = ((h.set_oom 1#64).set_wlen wlen1).set_wusable wu1 := by
    rw [h1_eq, wl_set_oom_comm]
  refine hQ 1#64 wlen1 wu1 ar1 wvec1 wstk1 wsort1 m (by rw [← hoom_eq]; exact { hok1 with })
    ha1 hw1 hperm1 ?_
  rw [← hoom_eq, ← hvs1, ← ArrSet.congr_hdr (h := h1) (h' := h1.set_oom 1#64) rfl,
    ← hF hp h1 (h1.set_oom 1#64) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl]
  exact hm

private theorem wl_push_pre {F : BitVec 64 → FullHdr → Mem 64 → Prop} {F_cur : List (List Nat)}
    {hp p : BitVec 64} {h h1 : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {wlen1 wu1 : BitVec 64} {arS wvec1 wstk1 wsort1 : List (BitVec 32)} {m : Mem 64}
    {lit w0 : BitVec 32} {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (h1_eq : h1 = (h.set_wlen wlen1).set_wusable wu1)
    (hok1 : WatchLargeOk h1 arS vs.values vs.level wvec1 wstk1 wsort1)
    (hw1 : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen1.toNat arS wvec1 wstk1)
    (hp32 : (p.setWidth 32).toNat = p.toNat) (hp_lt : p.toNat < 0x80000000)
    (hpS : p.toNat ∈ arenaClauseRefs arS h.arena_len.toNat)
    (hm : (Eq (h1.At hp) ⋆ ArrSet h1 watchLargeArrs
      { vs with arena := arS, watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 } ⋆
      F hp h1 ⋆ R) m)
    (hK : ∀ (ok : Bool) (wlen2 wu2 : BitVec 64) (wvec2 wstk2 wsort2 : List (BitVec 32))
      (m2 : Mem 64),
      let h2 := (h.set_wlen wlen2).set_wusable wu2
      WatchLargeOk h2 arS vs.values vs.level wvec2 wstk2 wsort2 →
      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen2.toNat arS wvec2 wstk2 →
      (Eq (h2.At hp) ⋆ ArrSet h2 watchLargeArrs
        { vs with arena := arS, watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2 } ⋆
        F hp h2 ⋆ R) m2 →
      Q (ok, ()) m2) :
    pushWatchSpecWith watchLargeArrs F
      (hp, lit, w0 &&& 0x7FFFFFFF#32, p.setWidth 32, 2#32, ()) m Q X := by
  have h1_cv : h1.cur_vars = h.cur_vars := by rw [h1_eq]; rfl
  have h1_al : h1.arena_len = h.arena_len := by rw [h1_eq]; rfl
  have h1_wl : h1.wlen = wlen1 := by rw [h1_eq]; rfl
  have hp32_ne : p.setWidth 32 ≠ 0xFFFFFFFF#32 := by
    intro heq; have : (p.setWidth 32).toNat = 0xFFFFFFFF := by rw [heq]; rfl
    rw [hp32] at this; omega
  let vs1 := { vs with arena := arS, watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 }
  refine ⟨h1, vs1, R, hok1.max_vars_lt, hok1.arena_cap_lt, hok1.wcap_lt, hok1.cur_vars_le,
    hok1.arena_len_le, hok1.wlen_le, wl_arrLensOk_of_ok hok1,
    (by rw [h1_cv, h1_wl]; exact hw1.layout), (fun h_c => by cases h_c),
    (fun _ => ⟨(bv32_mask_7fffffff_basic _).2, hp32_ne⟩), hm, ?_⟩
  intro ok2 wlen2 wu2 wvec2 wstk2 wsort2 m2 h2 _ hpost2 hm2
  have h2_eq : h2 = (h.set_wlen wlen2).set_wusable wu2 := by
    dsimp only [h2]; rw [h1_eq]; cases h; rfl
  have hw2 := wl_watchesInv_of_push (h := h1) (by rwa [h1_cv, h1_al, h1_wl]) hpost2
    (bv32_mask_7fffffff_basic _).1 (by rw [hp32]; omega) (by rw [h1_al, hp32]; exact hpS)
  rw [h1_cv, h1_al] at hw2
  have hok2 : WatchLargeOk ((h.set_wlen wlen2).set_wusable wu2) arS vs.values vs.level
      wvec2 wstk2 wsort2 := by
    rw [← h2_eq]
    exact { hok1 with wlen_le := hpost2.1, wvec_len := hpost2.2.1,
                      wstk_len := hpost2.2.2.1, wsort_len := hpost2.2.2.2.1 }
  exact hK ok2 wlen2 wu2 wvec2 wstk2 wsort2 m2 hok2 hw2 (by rw [← h2_eq]; exact hm2)

private abbrev wlPushClauseAst (hp arenaPtr p : BitVec 64) (J : Cont []) :
    Expr Val Cont [] :=
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 1, ()) } fun p_26 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64,
      args := (Arg.var p_26.fst, Arg.imm 4, ()) } fun p_27 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var arenaPtr, Arg.var p_27.fst, ()) } fun p_28 =>
  Expr.store (t := i32) (Arg.imm 2) (Arg.var p_28.fst)
    (Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 3, ()) } fun p_29 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64,
        args := (Arg.var p_29.fst, Arg.imm 4, ()) } fun p_30 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var arenaPtr, Arg.var p_30.fst, ()) } fun p_31 =>
    Expr.load i32 (Arg.var p_31.fst) fun ld_8 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 4, ()) } fun p_32 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64,
        args := (Arg.var p_32.fst, Arg.imm 4, ()) } fun p_33 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var arenaPtr, Arg.var p_33.fst, ()) } fun p_34 =>
    Expr.load i32 (Arg.var p_34.fst) fun ld =>
    Expr.group (fun (_ : Tup Cont [[]]) =>
      Blocks.cons (fun (_ : Tup Val []) =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var hp, Arg.imm 760, ()) } fun p =>
        Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret ()))
      Blocks.nil) fun (Js_3 : Tup Cont [[]]) =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.and i32,
        args := (Arg.var ld, Arg.imm 2147483647, ()) } fun p_35 =>
    Expr.let_
      { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p, ()) } fun p_36 =>
    Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch_impl"
      (Arg.var hp, Arg.var ld_8, Arg.var p_35.fst, Arg.var p_36.fst, Arg.imm 2, ())
      fun (p_37 : Tup Val [.bool]) =>
    Expr.jnz (Arg.var p_37.fst)
      (Expr.let_
        { sig := [i32, i32], code := OpCode.and i32,
          args := (Arg.var ld_8, Arg.imm 2147483647, ()) } fun p_38 =>
      Expr.let_
        { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p, ()) } fun p_39 =>
      Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch_impl"
        (Arg.var hp, Arg.var ld, Arg.var p_38.fst, Arg.var p_39.fst, Arg.imm 2, ())
        fun (p_40 : Tup Val [.bool]) =>
      Expr.jnz (Arg.var p_40.fst) (Expr.jump J ()) (Expr.jump Js_3.fst ()))
      (Expr.jump Js_3.fst ()))

private theorem wl_push_clause_wp (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', DenseHdrFrame h h' → h'.trail_end = h.trail_end →
      h'.propagated = h.propagated → F hp h = F hp h')
    (hPush : Γ.Has "kissat_push_watch_impl" (pushWatchSpecWith watchLargeArrs F))
    (Q : Post []) (X : XPost) (F_cur : List (List Nat)) (hp p : BitVec 64)
    (h hL : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (wlenL wuL : BitVec 64) (arR wvecL wstkL wsortL : List (BitVec 32))
    (J : Cont []) (mR : Mem 64)
    (hhL : hL = (h.set_wlen wlenL).set_wusable wuL)
    (hokR : WatchLargeOk hL arR vs.values vs.level wvecL wstkL wsortL)
    (haR : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat arR)
    (hwR : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlenL.toNat arR wvecL wstkL)
    (hpermR : ArenaPermEq h.arena_len.toNat vs.arena arR)
    (hpR : p.toNat ∈ arenaClauseRefs arR h.arena_len.toNat)
    (hmR : (Eq (hL.At hp) ⋆ array (t := i32) h.arena arR ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec wvecL ⋆
      array (t := i32) h.watch_stk wstkL ⋆ array (t := i32) h.wsort wsortL ⋆ F hp hL ⋆ R) mR)
    (hJ : ∀ m', WLBase F F_cur hp h vs R m' → J () m')
    (hQ : ∀ (oom' wlen' wusable' : BitVec 64) (ar' wvec' wstk' wsort' : List (BitVec 32)) m',
      let h' := ((h.set_oom oom').set_wlen wlen').set_wusable wusable'
      let vs' := { vs with arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
      WatchLargeOk h' ar' vs.values vs.level wvec' wstk' wsort' →
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' →
      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat ar' wvec' wstk' →
      ArenaPermEq h.arena_len.toNat vs.arena ar' →
      (Eq (h'.At hp) ⋆ ArrSet h' watchLargeArrs vs' ⋆ F hp h' ⋆ R) m' → Q () m') :
    wp Γ Q X (wlPushClauseAst hp h.arena p J) mR := by
  have hcfgL : h.CfgEq hL := by rw [hhL]; rfl
  have hL_al : hL.arena_len = h.arena_len := by rw [hhL]; rfl
  have hL_ac : hL.arena_cap = h.arena_cap := by rw [hhL]; rfl
  have hL_cv : hL.cur_vars = h.cur_vars := by rw [hhL]; rfl
  have hL_wl : hL.wlen = wlenL := by rw [hhL]; rfl
  have hac_lt := hokR.arena_cap_lt; have hal_le := hokR.arena_len_le
  rw [hL_ac] at hac_lt; rw [hL_al, hL_ac] at hal_le
  have hwf := haR.refs_wf p.toNat hpR
  have hac := hac_lt; unfold dimacsBound at hac
  have hidx1 : ((p + 1#64) * 4#64).toNat / 4 = p.toNat + 1 := idx_add_mul4 p 1 (by omega)
  have harR_len : arR.length = h.arena_cap.toNat := by rw [← hL_ac]; exact hokR.ar_len
  have hp32 : (p.setWidth 32).toNat = p.toNat := bv64_setWidth32_toNat (by omega)
  obtain ⟨hokS, haS, hwS, hpermS, hpS, _, _⟩ :=
    wl_set_search_pres (h := hL) hokR
      (by rwa [hL_cv, hL_al]) (by rwa [hL_cv, hL_al, hL_wl])
      (by rwa [hL_al]) (by rwa [hL_al])
  rw [hL_cv, hL_al] at haS hwS; rw [hL_wl] at hwS; rw [hL_al] at hpermS hpS
  let arS := arR.set (p.toNat + 1) 2#32
  unfold wlPushClauseAst
  sym =>
    fsteps_nogrp
    ftactic =>
      let vsS := { vs with arena := arS, watch_vec := wvecL, watch_stk := wstkL, wsort := wsortL }
      refine wp_join_group (ts := []) (fun _ mO =>
        ∃ hO wlenO wuO wvecO wstkO wsortO,
          hO = (h.set_wlen wlenO).set_wusable wuO ∧
          WatchLargeOk hO arS vs.values vs.level wvecO wstkO wsortO ∧
          WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlenO.toNat arS wvecO wstkO ∧
          (Eq (hO.At hp) ⋆ ArrSet hO watchLargeArrs
            { vsS with watch_vec := wvecO, watch_stk := wstkO, wsort := wsortO } ⋆
            F hp hO ⋆ R) mO) ?_ ?_
      · rintro _ ⟨⟩ mO ⟨hO, wlenO, wuO, wvecO, wstkO, wsortO, hhO, hokO, hwO, hmO⟩
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            exact wl_oom_exit hF hhO rfl hokO haS hwO hpermS (by framecalc) hQ
      · intro _ hOom
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_call_of_spec _ _ (hPush _ _ _ X ?_)
            refine wl_push_pre (R := R) hhL hokS hwS hp32 (by omega) hpS (by
              dsimp only [Arg.val]; refine wl_mem_to_arrSet hcfgL ?_
              rw [← hidx1]; framecalc) ?_
            intro ok1 wlen1 wu1 wvec1 wstk1 wsort1 m1 h1 hok1 hw1 hm1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_call_of_spec _ _ (hPush _ m1 _ X ?_)
                  refine wl_push_pre (R := R) (h1 := h1) rfl hok1 hw1 hp32 (by omega) hpS hm1 ?_
                  intro ok2 wlen2 wu2 wvec2 wstk2 wsort2 m2 h2 hok2 hw2 hm2
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact ⟨h2, wlen2, wu2, arS, wvec2, wstk2, wsort2, rfl, hok2,
                          haS, hw2, hpermS, wl_mem_from_arrSet rfl hm2⟩
                    · ftactic =>
                        exact ⟨h2, wlen2, wu2, wvec2, wstk2, wsort2, rfl, hok2, hw2, hm2⟩
              · ftactic =>
                  exact ⟨h1, wlen1, wu1, wvec1, wstk1, wsort1, rfl, hok1, hw1, hm1⟩

private abbrev wlRank1Ast (arenaPtr valsPtr lvlPtr p : BitVec 64) (szv ii : BitVec 32)
    (tail : Expr Val Cont []) : Expr Val Cont [] :=
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 3, ()) } fun p_1 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_1.fst, Arg.imm 4, ()) }
    fun p_2 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var arenaPtr, Arg.var p_2.fst, ()) } fun p_3 =>
  Expr.load i32 (Arg.var p_3.fst) fun ld3 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld3, ()) } fun p_4 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var valsPtr, Arg.var p_4.fst, ()) } fun p_5 =>
  Expr.load i8 (Arg.var p_5.fst) fun v3 =>
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_6 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var v3, ()) } fun p_7 =>
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_6.fst, ()) } fun p_8 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp .sge i32 Ty.bool rfl,
      args := (Arg.var p_7.fst, Arg.var p_8.fst, ()) } fun p_sie =>
  Expr.group
    (fun (_ : Tup Cont [[i32, i32]]) =>
      Blocks.cons
        (fun (p_10 : Tup Val [i32, i32]) =>
          Expr.group
            (fun (_ : Tup Cont [[]]) =>
              Blocks.cons (fun (_ : Tup Val []) => tail) Blocks.nil)
            fun (Js_s : Tup Cont [[]]) =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool rfl,
              args := (Arg.var p_10.snd.fst, Arg.imm 1, ()) } fun p_27 =>
          Expr.jnz (Arg.var p_27.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p, Arg.imm 4, ()) } fun p_28 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_28.fst, Arg.imm 4, ()) } fun p_29 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var arenaPtr, Arg.var p_29.fst, ()) } fun p_30 =>
            Expr.load i32 (Arg.var p_30.fst) fun ld_10 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p, Arg.imm 4, ()) } fun p_31 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_31.fst, Arg.imm 4, ()) } fun p_32 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var arenaPtr, Arg.var p_32.fst, ()) } fun p_33 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p, Arg.imm 3, ()) } fun p_34 =>
            Expr.let_
              { sig := [i32], code := OpCode.zext 32 64,
                args := (Arg.var p_10.snd.fst, ()) } fun p_35 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_34.fst, Arg.var p_35.fst, ()) } fun p_36 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_36.fst, Arg.imm 4, ()) } fun p_37 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var arenaPtr, Arg.var p_37.fst, ()) } fun p_38 =>
            Expr.load i32 (Arg.var p_38.fst) fun ld_11 =>
            Expr.store (Arg.var ld_11) (Arg.var p_33.fst)
              (Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p, Arg.imm 3, ()) } fun p_39 =>
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64,
                  args := (Arg.var p_10.snd.fst, ()) } fun p_a =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p_39.fst, Arg.var p_a.fst, ()) } fun p_b =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_b.fst, Arg.imm 4, ()) } fun p_c =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var arenaPtr, Arg.var p_c.fst, ()) } fun p_d =>
              Expr.store (Arg.var ld_10) (Arg.var p_d.fst) (Expr.jump Js_s.fst ())))
            (Expr.jump Js_s.fst ()))
        Blocks.nil) fun Js_out =>
  Expr.group
    (fun (_ : Tup Cont [[]]) =>
      Blocks.cons
        (fun (_ : Tup Val []) =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 4, ()) }
            fun p_1 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p_1.fst, Arg.imm 4, ()) } fun p_2 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var arenaPtr, Arg.var p_2.fst, ()) } fun p_3 =>
          Expr.load i32 (Arg.var p_3.fst) fun ld_9 =>
          Expr.call (as := [i64, i64, i32]) (bs := [i64]) "kissat_collect_lit_rank"
            (Arg.var valsPtr, Arg.var lvlPtr, Arg.var ld_9, ()) fun (p_r : Tup Val [i64]) =>
          Expr.group
            (fun (_ : Tup Cont [[i32, i32, i64]]) =>
              Blocks.cons
                (fun (p_e : Tup Val [i32, i32, i64]) =>
                  Expr.jump Js_out.fst (Arg.var p_e.fst, Arg.var p_e.snd.fst, ()))
                Blocks.nil) fun (Js_exit : Tup Cont [[i32, i32, i64]]) =>
          Expr.group
            (fun (Js_4 : Tup Cont [[i32, i32, i64]]) =>
              Blocks.cons
                (fun (p_4 : Tup Val [i32, i32, i64]) =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
                      args := (Arg.var p_4.fst, Arg.var szv, ()) } fun p_26 =>
                  Expr.jnz (Arg.var p_26.fst)
                    (Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p, Arg.imm 3, ()) } fun p_27 =>
                    Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var p_4.fst, ()) } fun p_28 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p_27.fst, Arg.var p_28.fst, ()) } fun p_29 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_29.fst, Arg.imm 4, ()) } fun p_30 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var arenaPtr, Arg.var p_30.fst, ()) } fun p_31 =>
                    Expr.load i32 (Arg.var p_31.fst) fun ld =>
                    Expr.group
                      (fun (_ : Tup Cont [[]]) =>
                        Blocks.cons
                          (fun (_ : Tup Val []) =>
                            Expr.call (as := [i64, i64, i32]) (bs := [i64])
                              "kissat_collect_lit_rank"
                              (Arg.var valsPtr, Arg.var lvlPtr, Arg.var ld, ())
                              fun (p_32 : Tup Val [i64]) =>
                            Expr.group
                              (fun (_ : Tup Cont [[i32, i64]]) =>
                                Blocks.cons
                                  (fun (p_33 : Tup Val [i32, i64]) =>
                                    Expr.let_
                                      { sig := [i32, i32], code := OpCode.add i32,
                                        args := (Arg.var p_4.fst, Arg.imm 1, ()) } fun p_n =>
                                    Expr.jump Js_4.fst (Arg.var p_n.fst, Arg.var p_33.fst,
                                      Arg.var p_33.snd.fst, ()))
                                  Blocks.nil) fun (Js : Tup Cont [[i32, i64]]) =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.cmp .ugt i64 Ty.bool rfl,
                                args := (Arg.var p_32.fst, Arg.var p_4.snd.snd.fst, ()) }
                              fun p_33 =>
                            Expr.jnz (Arg.var p_33.fst)
                              (Expr.jump Js.fst (Arg.var p_4.fst, Arg.var p_32.fst, ()))
                              (Expr.jump Js.fst
                                (Arg.var p_4.snd.fst, Arg.var p_4.snd.snd.fst, ())))
                          Blocks.nil) fun (Js_nb : Tup Cont [[]]) =>
                    Expr.jnz (Arg.var p_sie.fst)
                      (Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64,
                          args := (Arg.var ld, ()) } fun p_l =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var valsPtr, Arg.var p_l.fst, ()) } fun p_vl =>
                      Expr.load i8 (Arg.var p_vl.fst) fun vi =>
                      Expr.let_
                        { sig := [i32], code := OpCode.trunc 32 8,
                          args := (Arg.imm 0, ()) } fun p_z =>
                      Expr.let_
                        { sig := [i8], code := OpCode.sext 8 32,
                          args := (Arg.var vi, ()) } fun p_vi =>
                      Expr.let_
                        { sig := [i8], code := OpCode.sext 8 32,
                          args := (Arg.var p_z.fst, ()) } fun p_vz =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.cmp .sge i32 Ty.bool rfl,
                          args := (Arg.var p_vi.fst, Arg.var p_vz.fst, ()) } fun p_ge =>
                      Expr.jnz (Arg.var p_ge.fst)
                        (Expr.jump Js_exit.fst
                          (Arg.var p_4.fst, Arg.var p_4.fst, Arg.var p_4.snd.snd.fst, ()))
                        (Expr.jump Js_nb.fst ()))
                      (Expr.jump Js_nb.fst ()))
                    (Expr.jump Js_exit.fst
                      (Arg.var p_4.fst, Arg.var p_4.snd.fst, Arg.var p_4.snd.snd.fst, ())))
                Blocks.nil) fun Js =>
          Expr.jump Js.fst (Arg.imm 2, Arg.imm 1, Arg.var p_r.fst, ()))
        Blocks.nil) fun (Js_if : Tup Cont [[]]) =>
  Expr.jnz (Arg.var p_sie.fst)
    (Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 4, ()) } fun p_1 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_1.fst, Arg.imm 4, ()) }
      fun p_2 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var arenaPtr, Arg.var p_2.fst, ()) } fun p_3 =>
    Expr.load i32 (Arg.var p_3.fst) fun ld4 =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld4, ()) } fun p_4 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var valsPtr, Arg.var p_4.fst, ()) } fun p_5 =>
    Expr.load i8 (Arg.var p_5.fst) fun v4 =>
    Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_6 =>
    Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var v4, ()) } fun p_7 =>
    Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_6.fst, ()) } fun p_8 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp .slt i32 Ty.bool rfl,
        args := (Arg.var p_7.fst, Arg.var p_8.fst, ()) } fun p_lt =>
    Expr.jnz (Arg.var p_lt.fst) (Expr.jump Js_if.fst ())
      (Expr.jump Js_out.fst (Arg.var ii, Arg.imm 1, ())))
    (Expr.jump Js_if.fst ())

private theorem wl_rank1_wp (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hRank : Γ.Has "kissat_collect_lit_rank" litRankSpec)
    (Q : Post []) (X : XPost) (F_cur : List (List Nat)) (hp p : BitVec 64)
    (h hL : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (wlenL wuL : BitVec 64) (ar1 wvecL wstkL wsortL : List (BitVec 32))
    (szv ii : BitVec 32) (tail : Expr Val Cont []) (m2 : Mem 64)
    (hhL : hL = (h.set_wlen wlenL).set_wusable wuL)
    (hok1 : WatchLargeOk hL ar1 vs.values vs.level wvecL wstkL wsortL)
    (ha1 : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar1)
    (hw1 : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlenL.toNat ar1 wvecL wstkL)
    (hperm1 : ArenaPermEq h.arena_len.toNat vs.arena ar1)
    (hp1 : p.toNat ∈ arenaClauseRefs ar1 h.arena_len.toNat)
    (hsz1 : arenaClauseSize ar1 p.toNat = szv.toNat)
    (hng1 : arenaClauseGarb ar1 p.toNat = false)
    (hm1 : (Eq (hL.At hp) ⋆ array (t := i32) h.arena ar1 ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec wvecL ⋆
      array (t := i32) h.watch_stk wstkL ⋆ array (t := i32) h.wsort wsortL ⋆ F hp hL ⋆ R) m2)
    (hPostRank : ∀ m', WLRankPost F F_cur hp h hL vs R wlenL wvecL wstkL wsortL p.toNat
      szv.toNat m' → wp Γ Q X tail m') :
    wp Γ Q X (wlRank1Ast h.arena h.values h.level p szv ii tail) m2 := by
  have hL_al : hL.arena_len = h.arena_len := by rw [hhL]; rfl
  have hL_ac : hL.arena_cap = h.arena_cap := by rw [hhL]; rfl
  have hL_cv : hL.cur_vars = h.cur_vars := by rw [hhL]; rfl
  have hL_mv : hL.max_vars = h.max_vars := by rw [hhL]; rfl
  have hac_lt := hok1.arena_cap_lt; have hal_le := hok1.arena_len_le
  rw [hL_ac] at hac_lt; rw [hL_al, hL_ac] at hal_le
  have hpwf := ha1.refs_wf p.toNat hp1
  have hac := hac_lt; unfold dimacsBound at hac
  have hsz3 : 3 ≤ szv.toNat := by rw [← hsz1]; exact hpwf.2.1
  have har1_len : ar1.length = h.arena_cap.toNat := by rw [← hL_ac]; exact hok1.ar_len
  have hbd1 : p.toNat + 3 + arenaClauseSize ar1 p.toNat ≤ ar1.length := by omega
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := by
    simpa [hL_mv] using hok1.vals_len
  have hcv_le1 : h.cur_vars.toNat ≤ h.max_vars.toNat := by
    simpa [hL_cv, hL_mv] using hok1.cur_vars_le
  have hp3_idx : ((p + 3#64) * 4#64).toNat / 4 = p.toNat + 3 := idx_add_mul4 p 3 (by omega)
  have hp4_idx : ((p + 4#64) * 4#64).toNat / 4 = p.toNat + 4 := idx_add_mul4 p 4 (by omega)
  have hp3_lt : ((p + 3#64) * 4#64).toNat / 4 < ar1.length := by rw [hp3_idx]; omega
  have hp4_lt : ((p + 4#64) * 4#64).toNat / 4 < ar1.length := by rw [hp4_idx]; omega
  have hl0_lt : (ar1[p.toNat + 3]'(by omega)).toNat < 2 * h.cur_vars.toNat := by
    simpa using wl_lit_lt_of_idx ha1 hp1 hng1 hbd1 (k := 0) (by omega)
  have hl1_lt : (ar1[p.toNat + 4]'(by omega)).toNat < 2 * h.cur_vars.toNat := by
    simpa using wl_lit_lt_of_idx ha1 hp1 hng1 hbd1 (k := 1) (by omega)
  have hl0_vlt : ((ar1[((p + 3#64) * 4#64).toNat / 4]'hp3_lt).setWidth 64).toNat <
      vs.values.length := by
    rw [bv32_setWidth64_toNat]; simp only [hp3_idx]; omega
  have hl1_vlt : ((ar1[((p + 4#64) * 4#64).toNat / 4]'hp4_lt).setWidth 64).toNat <
      vs.values.length := by
    rw [bv32_setWidth64_toNat]; simp only [hp4_idx]; omega
  let PostR := WLRankPost F F_cur hp h hL vs R wlenL wvecL wstkL wsortL p.toNat szv.toNat
  unfold wlRank1Ast
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i32, i32])
        (fun (_, ib, ()) m' => m' = m2 ∧ ib.toNat < szv.toNat) ?_ ?_
      · rintro _ ⟨_, i1, ⟨⟩⟩ m' ⟨hm', hi1_lt⟩
        subst m'; rw [Blocks.get_here]; dsimp only
        refine wp_join_group (ts := []) (fun _ => PostR)
          (fun _ _ _ hP => by rw [Blocks.get_here]; exact hPostRank _ hP)
          fun _ _ => ?_
        sym =>
          fsteps_nogrp
          · ftactic =>
              have h3i1 := idx_add3_zext_mul4 p i1 (by omega)
              refine wl_rank_swap_step hhL hok1 ha1 hw1 hperm1 hp1 hsz1 hng1
                (a := 1) (b := i1.toNat) (ia := ((p + 4#64) * 4#64).toNat / 4)
                (ib := ((p + 3#64 + i1.setWidth 64) * 4#64).toNat / 4)
                (by omega) (by omega) hp4_idx h3i1
                (by rw [hp4_idx]; omega) (by rw [h3i1]; omega) ?_
              framecalc
          · ftactic => exact ⟨ar1, hok1, ha1, hw1, hperm1, hp1, hsz1, hng1, hm1⟩
      · intro _ hJout
        refine wp_join_group (ts := []) (fun _ m' => m' = m2) ?_ ?_
        · rintro _ ⟨⟩ m' hm'
          subst m'; rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_call_of_spec _ _ (hRank _ m2 _ X ?_)
              refine wl_mk_rank hhL hok1 ha1 hp1 hng1 (k := 1) (by omega) hp4_idx
                (by rw [hp4_idx]; omega) hm1 (fun r1 => ?_)
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group (ts := [i32, i32, i64])
                    (fun (_, ib, _, ()) m' => m' = m2 ∧ ib.toNat < szv.toNat) ?_ ?_
                  · rintro _ ⟨ia, ib, _, ⟨⟩⟩ m' ⟨hm', hib_lt⟩
                    subst m'; rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic => exact ⟨rfl, hib_lt⟩
                  · intro _ hExit
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_loop_inv (ts := [i32, i32, i64])
                          (fun (jj, ib, _, ()) m3 =>
                            m3 = m2 ∧ ib.toNat < szv.toNat ∧ jj.toNat ≤ szv.toNat)
                          (fun (jj, _, _, ()) _ => szv.toNat - jj.toNat) ?_ ?_
                        · intro _ hLp1
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine ⟨rfl, ?_, ?_⟩
                              · change 1 < szv.toNat; omega
                              · change 2 ≤ szv.toNat; omega
                        · rintro _ ⟨jj, i1, r1c, ⟨⟩⟩ m3 ⟨hm3, hi1_lt, hjj_le⟩ hLp1
                          subst m3; rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hjj_lt : jj.toNat < szv.toNat := by assumption
                                have hp3j := idx_add3_zext_mul4 p jj (by omega)
                                have hp3j_lt :
                                    ((p + 3#64 + jj.setWidth 64) * 4#64).toNat / 4 <
                                      ar1.length := by
                                  rw [hp3j]; omega
                                have hlj_lt :
                                    (ar1[p.toNat + 3 + jj.toNat]'(by omega)).toNat <
                                      2 * h.cur_vars.toNat := by
                                  simpa using wl_lit_lt_of_idx ha1 hp1 hng1 hbd1
                                    (k := jj.toNat) (by omega)
                                have hlj_vlt :
                                    ((ar1[((p + 3#64 + jj.setWidth 64) * 4#64).toNat / 4]'
                                      hp3j_lt).setWidth 64).toNat < vs.values.length := by
                                  rw [bv32_setWidth64_toNat]; simp only [hp3j]; omega
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_join_group (ts := [])
                                      (fun _ m' => m' = m2) ?_ ?_
                                    · rintro _ ⟨⟩ m' hm'
                                      subst m'; rw [Blocks.get_here]
                                      refine wp_call_of_spec _ _ (hRank _ m2 _ X ?_)
                                      refine wl_mk_rank hhL hok1 ha1 hp1 hng1 (k := jj.toNat)
                                        (by omega) hp3j (by rw [hp3j]; omega) hm1 (fun rk => ?_)
                                      have hnj : (jj + 1).toNat = jj.toNat + 1 := by
                                        have := szv.isLt; bv_omega
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine wp_join_group (ts := [i32, i64])
                                            (fun (ib, _, ()) m' =>
                                              m' = m2 ∧ ib.toNat < szv.toNat) ?_ ?_
                                          · rintro _ ⟨ib, _, ⟨⟩⟩ m' ⟨hm', hib_lt⟩
                                            subst m'; rw [Blocks.get_here]; dsimp only
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  change szv.toNat - (jj + 1).toNat <
                                                    szv.toNat - jj.toNat; omega
                                              · ftactic =>
                                                  exact ⟨rfl, hib_lt, by rw [hnj]; omega⟩
                                          · intro _ hUpd
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic => exact ⟨rfl, hjj_lt⟩
                                              · ftactic => exact ⟨rfl, hi1_lt⟩
                                    · intro _ hNoBrk
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact ⟨rfl, hjj_lt⟩
                                        · ftactic => rfl
                                        · ftactic => rfl
                            · ftactic => exact ⟨rfl, hi1_lt⟩
        · intro _ hIf1
          sym =>
            fsteps_nogrp
            · ftactic => rfl
            · ftactic => exact ⟨rfl, by change 1 < szv.toNat; omega⟩
            · ftactic => rfl

/-- Framed WP soundness proof for `kissat_watch_large_clauses`. -/
public theorem kissat_watch_large_clauses_wp_framed (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', DenseHdrFrame h h' → h'.trail_end = h.trail_end →
      h'.propagated = h.propagated → F hp h = F hp h')
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hRank : Γ.Has "kissat_collect_lit_rank" litRankSpec)
    (hPush : Γ.Has "kissat_push_watch_impl" (pushWatchSpecWith watchLargeArrs F)) :
    ∀ a m Q X, watchLargeSpecWith F a m Q X →
      Func.wp Γ kissat_watch_large_clauses_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F_cur, vs, R, hok0, ha0, hw0, hm0, hQ⟩
  have hmv_lt := hok0.max_vars_lt; have hac_lt := hok0.arena_cap_lt; have hwc_lt := hok0.wcap_lt
  have hcv_le := hok0.cur_vars_le; have hal_le := hok0.arena_len_le
  have hmx := hmv_lt; have hac := hac_lt; have hwc := hwc_lt
  unfold dimacsBound at hmx hac hwc
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (p, ()) ml =>
    ∃ (hL : FullHdr) (wlen' wusable' : BitVec 64) (ar' wvec' wstk' wsort' : List (BitVec 32)),
      hL = (h.set_wlen wlen').set_wusable wusable' ∧
      WatchLargeOk hL ar' vs.values vs.level wvec' wstk' wsort' ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' ∧
      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat ar' wvec' wstk' ∧
      ArenaPermEq h.arena_len.toNat vs.arena ar' ∧
      (p.toNat = h.arena_len.toNat ∨ p.toNat ∈ arenaClauseRefs ar' h.arena_len.toNat) ∧
      (Eq (hL.At hp) ⋆ array (t := i32) h.arena ar' ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec wvec' ⋆
        array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort' ⋆ F hp hL ⋆ R) ml
  unfold Func.wp kissat_watch_large_clauses_body
  rw [wl_arrSet_eq] at hm0
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64]) (fun _ mE => WLBase F F_cur hp h vs R mE) ?_ ?_
      · rintro _ ⟨_, ⟨⟩⟩ mE ⟨hE, wlenE, wuE, arE, wvecE, wstkE, wsortE,
          hhE, hokE, haE, hwE, hpermE, hmE⟩
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            subst hhE
            refine hQ h.oom wlenE wuE arE wvecE wstkE wsortE mE ?_ haE hwE hpermE ?_
            · rw [wl_set_oom_self]; exact hokE
            · rw [wl_set_oom_self]; exact wl_mem_to_arrSet rfl hmE
      · intro _ hExit
        refine wp_loop_inv (ts := [i64]) Inv (fun (p, ()) _ => h.arena_len.toNat - p.toNat) ?_ ?_
        · intro _ hLoop
          sym =>
            fsteps_nogrp
            ftactic =>
              have hmem0 : (0 : BitVec 64).toNat = h.arena_len.toNat ∨
                  (0 : BitVec 64).toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
                by_cases hz : h.arena_len.toNat = 0
                · exact Or.inl (by simp [hz])
                · exact Or.inr (arenaClauseRefs_zero_mem ha0 (by omega))
              refine ⟨h, h.wlen, h.wusable, vs.arena, vs.watch_vec, vs.watch_stk, vs.wsort,
                by cases h; rfl, hok0, ha0, hw0, arenaPermEq_refl _ _, hmem0, ?_⟩
              framecalc
        · rintro _ ⟨p, ⟨⟩⟩ ml ⟨hL, wlenL, wuL, arL, wvecL, wstkL, wsortL,
            hhL, hokL, haL, hwL, hpermL, hpL, hmL⟩ hLoop
          have hcfgL : h.CfgEq hL := by rw [hhL]; rfl
          have hL_al : hL.arena_len = h.arena_len := by rw [hhL]; rfl
          have hL_ac : hL.arena_cap = h.arena_cap := by rw [hhL]; rfl
          have hL_cv : hL.cur_vars = h.cur_vars := by rw [hhL]; rfl
          have hL_wl : hL.wlen = wlenL := by rw [hhL]; rfl
          have harL_len : arL.length = h.arena_cap.toNat := by rw [← hL_ac]; exact hokL.ar_len
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hp_lt : p.toNat < h.arena_len.toNat := by
                  have hlt : p.toNat < hL.arena_len.toNat := by assumption
                  rwa [hL_al] at hlt
                have hp_mem : p.toNat ∈ arenaClauseRefs arL h.arena_len.toNat :=
                  hpL.resolve_left (by omega)
                have hpwf := haL.refs_wf p.toNat hp_mem
                have hp_ar : p.toNat < arL.length := by omega
                have hp2_ar : p.toNat + 2 < arL.length := by omega
                have hidxp : (p * 4#64).toNat / 4 = p.toNat := by
                  simpa using idx_add_mul4 p 0 (by omega)
                have hidxp2 : ((p + 2#64) * 4#64).toNat / 4 = p.toNat + 2 :=
                  idx_add_mul4 p 2 (by omega)
                have hp32 : (p.setWidth 32).toNat = p.toNat := bv64_setWidth32_toNat (by omega)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_of_spec _ _ (hNext _ ml _ X ?_)
                    dsimp only [arenaNextSpec, vals, Arg.val]
                    refine ⟨hL, arL,
                      array (t := i8) h.values vs.values ⋆ array (t := i32) h.level vs.level ⋆
                      array (t := i32) h.watch_vec wvecL ⋆ array (t := i32) h.watch_stk wstkL ⋆
                      array (t := i32) h.wsort wsortL ⋆ F hp hL ⋆ R,
                      ⟨by rw [hL_al, hL_ac]; exact hal_le, by rw [hL_ac]; exact harL_len,
                        by rw [hL_ac]; omega⟩,
                      (by
                        rw [show hL.arena = h.arena from congrArg FullHdrCfg.arena hcfgL]
                        framecalc),
                      ?_⟩
                    have hnext_eq :
                        arenaNextOff arL hL.arena_len.toNat (p.setWidth 32).toNat =
                          arenaNextOff arL h.arena_len.toNat p.toNat := by rw [hp32, hL_al]
                    rw [hnext_eq]
                    let np32 := BitVec.ofNat 32 (arenaNextOff arL h.arena_len.toNat p.toNat)
                    have hnp_n : (np32.setWidth 64).toNat =
                        arenaNextOff arL h.arena_len.toNat p.toNat := by
                      dsimp only [np32]
                      rw [bv32_setWidth64_toNat, bv32_ofNat_toNat (by omega)]
                    have hnp_mem : (np32.setWidth 64).toNat = h.arena_len.toNat ∨
                        (np32.setWidth 64).toNat ∈ arenaClauseRefs arL h.arena_len.toNat := by
                      rw [hnp_n]; exact arenaClauseRefs_next_mem haL hp_mem
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_group (ts := [])
                          (fun _ mJ => WLBase F F_cur hp h vs R mJ) ?_ ?_
                        · rintro _ ⟨⟩ mJ ⟨hE, wlenE, wuE, arE, wvecE, wstkE, wsortE,
                            hhE, hokE, haE, hwE, hpermE, hmE⟩
                          rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hnl : ¬ arenaNextOff arL h.arena_len.toNat p.toNat %
                                    2 ^ 32 % 2 ^ 64 ≤ p.toNat := by assumption
                                have hmod : arenaNextOff arL h.arena_len.toNat p.toNat %
                                    2 ^ 32 % 2 ^ 64 =
                                    arenaNextOff arL h.arena_len.toNat p.toNat := by
                                  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                                rw [hmod] at hnl; rw [show (BitVec.setWidth 64 np32).toNat =
                                  arenaNextOff arL h.arena_len.toNat p.toNat from hnp_n]
                                omega
                            · ftactic =>
                                have hrefsE : arenaClauseRefs arE h.arena_len.toNat =
                                    arenaClauseRefs arL h.arena_len.toNat :=
                                  hpermE.1.trans hpermL.1.symm
                                exact ⟨hE, wlenE, wuE, arE, wvecE, wstkE, wsortE,
                                  hhE, hokE, haE, hwE, hpermE,
                                  hnp_mem.imp id (fun hm_r => hrefsE.symm ▸ hm_r), hmE⟩
                        · intro _ hSkip
                          have hbaseL : WLBase F F_cur hp h vs R ml :=
                            ⟨hL, wlenL, wuL, arL, wvecL, wstkL, wsortL, hhL, hokL, haL, hwL,
                              hpermL, hmL⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hgarb0 : (arL[p.toNat]'hp_ar &&& 0x00080000#32) = 0#32 := by
                                  have hg : (arL[(p * 4#64).toNat / 4]'
                                      (by rw [hidxp]; exact hp_ar) &&&
                                      0x00080000#32) = 0#32 := by assumption
                                  simpa only [hidxp] using hg
                                have hng : arenaClauseGarb arL p.toNat = false := by
                                  unfold arenaClauseGarb arenaHdr
                                  rw [List.getElem?_eq_getElem hp_ar, Option.getD_some,
                                    bne_eq_false_iff_eq]; exact hgarb0
                                let szv := arL[((p + 2#64) * 4#64).toNat / 4]'(by
                                  rw [hidxp2]; exact hp2_ar)
                                have hsz_eq : szv.toNat = arenaClauseSize arL p.toNat := by
                                  dsimp only [szv]; unfold arenaClauseSize
                                  rw [List.getElem?_eq_getElem hp2_ar, Option.getD_some]
                                  simp only [hidxp2]
                                have hsz3 : 3 ≤ szv.toNat := by rw [hsz_eq]; exact hpwf.2.1
                                let PostR := WLRankPost F F_cur hp h hL vs R wlenL wvecL wstkL
                                  wsortL p.toNat (arenaClauseSize arL p.toNat)
                                have hp3_idx : ((p + 3#64) * 4#64).toNat / 4 = p.toNat + 3 :=
                                  idx_add_mul4 p 3 (by omega)
                                refine wp_call_of_spec _ _ (hRank _ ml _ X ?_)
                                refine wl_mk_rank hhL hokL haL hp_mem hng (k := 0) (by omega)
                                  hp3_idx (by rw [hp3_idx]; omega) hmL (fun r0 => ?_)
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    refine wp_loop_inv (ts := [i32, i64, i32])
                                      (fun (ib, _, ii, ()) m1 =>
                                        m1 = ml ∧ ib.toNat < szv.toNat ∧ ii.toNat ≤ szv.toNat)
                                      (fun (_, _, ii, ()) _ => szv.toNat - ii.toNat) ?_ ?_
                                    · intro _ hR0
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine ⟨rfl, ?_, ?_⟩
                                          · change 0 < szv.toNat; omega
                                          · change 1 ≤ szv.toNat; omega
                                    · rintro _ ⟨i0, r0c, ii, ⟨⟩⟩ m1 ⟨rfl, hi0_lt, hii_le⟩ hR0
                                      rw [Blocks.get_here]; dsimp only
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hii_lt : ii.toNat < szv.toNat := by assumption
                                            have hp3i := idx_add3_zext_mul4 p ii (by omega)
                                            refine wp_call_of_spec _ _ (hRank _ m1 _ X ?_)
                                            refine wl_mk_rank hhL hokL haL hp_mem hng
                                              (k := ii.toNat) (by omega) hp3i
                                              (by rw [hp3i]; omega) hmL (fun rk => ?_)
                                            have hni : (ii + 1).toNat = ii.toNat + 1 := by
                                              have := szv.isLt; bv_omega
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                refine wp_join_group (ts := [i32, i64])
                                                  (fun (ib, _, ()) m' =>
                                                    m' = m1 ∧ ib.toNat < szv.toNat) ?_ ?_
                                                · rintro _ ⟨ib, _, ⟨⟩⟩ m' ⟨rfl, hib_lt⟩
                                                  rw [Blocks.get_here]; dsimp only
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        change szv.toNat - (ii + 1).toNat <
                                                          szv.toNat - ii.toNat; omega
                                                    · ftactic =>
                                                        exact ⟨rfl, hib_lt, by rw [hni]; omega⟩
                                                · intro _ hUpd
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic => exact ⟨rfl, hii_lt⟩
                                                    · ftactic => exact ⟨rfl, hi0_lt⟩
                                        · ftactic =>
                                            refine wp_join_group (ts := []) (fun _ => PostR) ?_ ?_
                                            · rintro _ ⟨⟩ m2
                                                ⟨ar1, hok1, ha1, hw1, hperm1, hp1, hsz1, hng1, hm1⟩
                                              rw [Blocks.get_here]
                                              exact wl_rank1_wp Γ F hRank Q X F_cur hp p
                                                h hL vs R wlenL wuL ar1 wvecL wstkL wsortL
                                                szv ii (wlPushClauseAst hp h.arena p _) m2
                                                hhL hok1 ha1 hw1 hperm1 hp1
                                                (hsz1.trans hsz_eq.symm) hng1 hm1
                                                (fun _ ⟨arR, hokR, haR, hwR, hpermR, hpR, _, _,
                                                    hmR⟩ =>
                                                  wl_push_clause_wp Γ F hF hPush Q X F_cur hp p
                                                    h hL vs R wlenL wuL arR wvecL wstkL wsortL _ _
                                                    hhL hokR haR hwR hpermR hpR hmR
                                                    (fun _ hm' => hSkip () _ hm') hQ)
                                            · intro _ hSw0
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have h3i0 := idx_add3_zext_mul4 p i0 (by omega)
                                                    refine wl_rank_swap_step hhL hokL haL hwL hpermL
                                                      hp_mem rfl hng (a := 0) (b := i0.toNat)
                                                      (ia := ((p + 3#64) * 4#64).toNat / 4)
                                                      (ib :=
                                                        ((p + 3#64 + i0.setWidth 64) * 4#64).toNat
                                                          / 4)
                                                      (by omega) (by omega) hp3_idx h3i0
                                                      (by rw [hp3_idx]; omega)
                                                      (by rw [h3i0]; omega) ?_
                                                    framecalc
                                                · ftactic =>
                                                    exact ⟨arL, hokL, haL, hwL, hpermL, hp_mem, rfl,
                                                      hng, hmL⟩
                            · ftactic => exact hbaseL
                            · ftactic => exact hbaseL
                            · ftactic => exact hbaseL
            · ftactic =>
                exact ⟨hL, wlenL, wuL, arL, wvecL, wstkL, wsortL, hhL, hokL, haL, hwL, hpermL, hmL⟩

/-- Unframed small-footprint WP soundness proof for `kissat_watch_large_clauses`. -/
public theorem kissat_watch_large_clauses_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hRank : Γ.Has "kissat_collect_lit_rank" litRankSpec)
    (hPush : Γ.Has "kissat_push_watch_impl" pushWatchSpec) :
    ∀ a m Q X, watchLargeClausesSpec a m Q X →
      Func.wp Γ kissat_watch_large_clauses_body a m Q X :=
  fun a m Q X hs =>
    kissat_watch_large_clauses_wp_framed Γ denseEmpFrame
      (fun hp h h' hf _ _ => denseEmpFrame_cfgEq hp h h' hf.cfg) hNext hRank
      (fun a' m' Q' X' hs' =>
        hPush a' m' Q' X'
          (pushWatchSpecWith_of_spec watchLargeArrs_nodup (by decide) a' m' Q' X' hs'))
      a m Q X (watchLargeClausesSpec_le_framed a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Dense
