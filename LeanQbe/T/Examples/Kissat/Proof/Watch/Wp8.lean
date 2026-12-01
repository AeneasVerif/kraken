/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Watch.Helpers
public import LeanQbe.T.Examples.Kissat.Proof.Watch.Wp5a
public import LeanQbe.T.Examples.Kissat.Src.Watch

import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics1
import LeanQbe.T.Examples.Kissat.Proof.Spec.MemBridges
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.C0HeadStep

/-! # Watch WP Proofs Part 8 (`OPT-B9a` Factor Watch Helpers)

Proves `Func.wp` for `kissat_factor_unwatch_large` (`Watch.Spec.fullFactorUnwatchSpec`) and
`kissat_factor_flush_large` (`Watch.Spec.fullFactorFlushLargeSpec`) using `CanonicalEnv`
(`Γ.Sat Spec.specs`). -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Watch

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.C0Step
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Watch
open LeanQbe.T.Examples.Kissat.Proof.Spec
open Kraken.Bedrock2.Test
open scoped FullArenaTactics

public section

/-! ## 1. `FactorWatchSliceOk` & `BinOnlySliceOk` Helpers -/

private theorem factorWatchSliceOk_relocate {F F' : List (List Nat)} {k k' : FullCoreState}
    {lit p p' rem : Nat} (hF : (cnfOfClauses F').Entails (cnfOfClauses F))
    (hvars : k.cur_vars ≤ k'.cur_vars)
    (hsub : ∀ r ∈ fullArenaClauseRefsCore k, r ∈ fullArenaClauseRefsCore k')
    (hwstk : ∀ idx < rem, k'.wstk[p' + idx]? = k.wstk[p + idx]?)
    (h : FactorWatchSliceOk F k lit p rem) : FactorWatchSliceOk F' k' lit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hp hflag hne hlt hent _ ih =>
    have h0 : k'.wstk[p']? = some w0 := by
      have := hwstk 0 (by omega); simp only [Nat.add_zero] at this; rw [this, hp]
    refine .bin h0 hflag hne (by omega) (Std.Sat.CNF.entails_clause_trans hF hent) (ih ?_)
    intro idx hi
    simpa [Nat.add_assoc, Nat.add_comm 1 idx] using hwstk (idx + 1) (by omega)
  | @occ p rem cref hp hflag hlt href _ ih =>
    have h0 : k'.wstk[p']? = some cref := by
      have := hwstk 0 (by omega); simp only [Nat.add_zero] at this; rw [this, hp]
    refine .occ h0 hflag hlt (hsub _ href) (ih ?_)
    intro idx hi
    simpa [Nat.add_assoc, Nat.add_comm 1 idx] using hwstk (idx + 1) (by omega)

private theorem factorWatchSliceOk_erase1 {F_cur : List (List Nat)} {k k' : FullCoreState}
    {lit p rem q0 : Nat} (hcur : k.cur_vars ≤ k'.cur_vars)
    (hare : ∀ r ∈ fullArenaClauseRefsCore k, r ∈ fullArenaClauseRefsCore k')
    (hslice : FactorWatchSliceOk F_cur k lit p rem) (hlo : p < q0) (hhi : q0 ≤ p + rem)
    (hpre : ∀ idx, p ≤ idx → idx < q0 - 1 → k'.wstk[idx]? = k.wstk[idx]?)
    (hmid : ∀ idx, q0 - 1 ≤ idx → idx < p + rem - 1 → k'.wstk[idx]? = k.wstk[idx + 1]?) :
    FactorWatchSliceOk F_cur k' lit p (rem - 1) := by
  induction hslice with
  | empty => omega
  | @bin p rem' w0 hp hflag hne hlt hent hrest ih =>
    by_cases heq : p = q0 - 1
    · refine factorWatchSliceOk_relocate (Std.Sat.CNF.entails_refl (cnfOfClauses F_cur))
        hcur hare ?_ hrest
      intro idx hidx
      have hm := hmid (p + idx) (by omega) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 idx] using hm
    · have hp_lt : p < q0 - 1 := by omega
      have hsub : rem' + 1 - 1 = (rem' - 1) + 1 := by omega
      rw [hsub]
      refine .bin (by rw [hpre p (Nat.le_refl _) hp_lt, hp]) hflag hne (by omega) hent
        (ih (by omega) (by omega) (fun idx h1 h2 => hpre idx (by omega) h2)
          (fun idx h1 h2 => hmid idx h1 (by omega)))
  | @occ p rem' cref hp hflag hlt href hrest ih =>
    by_cases heq : p = q0 - 1
    · refine factorWatchSliceOk_relocate (Std.Sat.CNF.entails_refl (cnfOfClauses F_cur))
        hcur hare ?_ hrest
      intro idx hidx
      have hm := hmid (p + idx) (by omega) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 idx] using hm
    · have hp_lt : p < q0 - 1 := by omega
      have hsub : rem' + 1 - 1 = (rem' - 1) + 1 := by omega
      rw [hsub]
      refine .occ (by rw [hpre p (Nat.le_refl _) hp_lt, hp]) hflag hlt (hare _ href)
        (ih (by omega) (by omega) (fun idx h1 h2 => hpre idx (by omega) h2)
          (fun idx h1 h2 => hmid idx h1 (by omega)))

/-- Binary-only watch slice (`bit 31 = 1` for every element); embeds into both `DenseWatchSliceOk`
and `FactorWatchSliceOk`. -/
private inductive BinOnlySliceOk (F_cur : List (List Nat)) (k : FullCoreState) (lit : Nat) :
    Nat → Nat → Prop where
  | empty {p} : BinOnlySliceOk F_cur k lit p 0
  | bin {p rem w0} :
      k.wstk[p]? = some w0 → (w0 &&& 0x80000000#32) ≠ 0#32 → w0 ≠ 0xFFFFFFFF#32 →
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * k.cur_vars →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) →
      BinOnlySliceOk F_cur k lit (p + 1) rem → BinOnlySliceOk F_cur k lit p (rem + 1)

private theorem binOnlySliceOk_relocate {F F' : List (List Nat)} {k k' : FullCoreState}
    {lit p p' rem : Nat} (hF : (cnfOfClauses F').Entails (cnfOfClauses F))
    (hvars : k.cur_vars ≤ k'.cur_vars)
    (hwstk : ∀ idx < rem, k'.wstk[p' + idx]? = k.wstk[p + idx]?)
    (h : BinOnlySliceOk F k lit p rem) : BinOnlySliceOk F' k' lit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hp hflag hne hlt hent _ ih =>
    have h0 : k'.wstk[p']? = some w0 := by
      have := hwstk 0 (by omega); simp only [Nat.add_zero] at this; rw [this, hp]
    refine .bin h0 hflag hne (by omega) (Std.Sat.CNF.entails_clause_trans hF hent) (ih ?_)
    intro idx hi
    simpa [Nat.add_assoc, Nat.add_comm 1 idx] using hwstk (idx + 1) (by omega)

private theorem binOnlySliceOk_append_bin {F_cur : List (List Nat)} {k k' : FullCoreState}
    {lit p n : Nat} {w0 : BitVec 32} (hvars : k.cur_vars ≤ k'.cur_vars)
    (hwstk : ∀ i < n, k'.wstk[p + i]? = k.wstk[p + i]?)
    (hpref : BinOnlySliceOk F_cur k lit p n)
    (hlast : k'.wstk[p + n]? = some w0) (hflag : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hne : w0 ≠ 0xFFFFFFFF#32) (hot : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * k'.cur_vars)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    BinOnlySliceOk F_cur k' lit p (n + 1) := by
  induction hpref with
  | empty =>
    rw [Nat.add_zero] at hlast
    exact .bin hlast hflag hne hot hent .empty
  | @bin p rem w1 hp hfl1 hne1 hlt1 hent1 _ ih =>
    have hp' : k'.wstk[p]? = some w1 := by
      have := hwstk 0 (by omega); simp only [Nat.add_zero] at this; rw [this, hp]
    refine .bin hp' hfl1 hne1 (by omega) hent1 (ih (fun i hi => ?_) ?_)
    · simpa [Nat.add_assoc, Nat.add_comm 1 i] using hwstk (i + 1) (by omega)
    · simpa [Nat.add_assoc, Nat.add_comm 1 rem] using hlast

private theorem binOnlySliceOk_toDense {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : BinOnlySliceOk F_cur k lit p rem) :
    DenseWatchSliceOk F_cur k lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hfl hne hlt hent _ ih => exact .bin hp hfl hne hlt hent ih

private theorem binOnlySliceOk_toFactor {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : BinOnlySliceOk F_cur k lit p rem) :
    FactorWatchSliceOk F_cur k lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hfl hne hlt hent _ ih => exact .bin hp hfl hne hlt hent ih

private theorem binOnlySliceOk_toBinFlush {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : BinOnlySliceOk F_cur k lit p rem) :
    Spec.BinFlushSliceOk F_cur k lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hfl hne hlt hent _ ih => exact .bin hp hfl hne hlt hent ih

private theorem binOnlySliceOk_ne_sentinel {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : BinOnlySliceOk F_cur k lit p rem) :
    ∀ idx < rem, k.wstk[p + idx]? ≠ some 0xFFFFFFFF#32 :=
  (binOnlySliceOk_toFactor h).ne_sentinel

private theorem binFlushSliceOk_step {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (hpos : 0 < rem) (h : Spec.BinFlushSliceOk F_cur k lit p rem) :
    ∃ w0, rem = (rem - 1) + 1 ∧ k.wstk[p]? = some w0 ∧
      Spec.BinFlushSliceOk F_cur k lit (p + 1) (rem - 1) ∧
      ((w0 &&& 0x80000000#32) ≠ 0#32 →
        w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * k.cur_vars ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) := by
  cases h with
  | empty => omega
  | @bin _ r' w0 hp hfl hne hlt hent rest =>
    exact ⟨w0, by omega, hp, by simpa using rest, fun _ => ⟨hne, hlt, hent⟩⟩
  | @nonbin _ r' w0 hp hfl rest =>
    exact ⟨w0, by omega, hp, by simpa using rest, fun hne => absurd hfl hne⟩

/-! ## 2. `kissat_factor_unwatch_large_wp` -/

private def FunwShiftInv (k0 : FullCoreState) (off sz q0 q : Nat)
    (wstk : List (BitVec 32)) : Prop :=
  off < q0 ∧ q0 ≤ q ∧ q ≤ off + sz ∧ wstk.length = k0.wstk.length ∧
  (∀ idx < q0 - 1, wstk[idx]? = k0.wstk[idx]?) ∧
  (∀ idx, q0 - 1 ≤ idx → idx + 1 < q → wstk[idx]? = k0.wstk[idx + 1]?) ∧
  (∀ idx, q ≤ idx → wstk[idx]? = k0.wstk[idx]?)

private theorem funw_shift_init (k0 : FullCoreState) {off sz q0 : Nat}
    (hlo : off < q0) (hhi : q0 ≤ off + sz) : FunwShiftInv k0 off sz q0 q0 k0.wstk :=
  ⟨hlo, Nat.le_refl _, hhi, rfl, fun _ _ => rfl, fun _ h1 h2 => by omega, fun _ _ => rfl⟩

private theorem funw_shift_step {k0 : FullCoreState} {off sz q0 q : Nat}
    {wstk : List (BitVec 32)} (h : FunwShiftInv k0 off sz q0 q wstk) (hlt : q < off + sz)
    (hq_lt : q < wstk.length) (hq1_lt : q - 1 < wstk.length) :
    FunwShiftInv k0 off sz q0 (q + 1) (wstk.set (q - 1) (wstk[q]'hq_lt)) := by
  rcases h with ⟨hlo, hqq0, hhi, hlen, hpre, hmid, hpost⟩
  refine ⟨hlo, by omega, by omega, by simp [hlen], ?_, ?_, ?_⟩
  · intro idx hidx; rw [List.getElem?_set_ne (by omega)]; exact hpre idx hidx
  · intro idx h1 h2
    by_cases hcur : idx = q - 1
    · subst hcur
      rw [List.getElem?_set_self hq1_lt]
      have hidx1 : (q - 1) + 1 = q := by omega
      rw [← List.getElem?_eq_getElem hq_lt, hidx1, hpost q (Nat.le_refl _)]
    · rw [List.getElem?_set_ne (Ne.symm hcur)]; exact hmid idx h1 (by omega)
  · intro idx hidx; rw [List.getElem?_set_ne (by omega)]; exact hpost idx (by omega)

private theorem funw_shift_post {c : FullCfg} {s : FullState} {lit : Val i32}
    {off sz q0 : Nat} {wstk1 : List (BitVec 32)} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post []}
    (hlen : s.LengthsOk c) (hlay : WatchStackLayout s.core) (hlit : lit.toNat < 2 * s.core.cur_vars)
    (hoff : fullWatchOffCore s.core lit.toNat = off)
    (hsz : fullWatchSizeCore s.core lit.toNat = sz)
    (hinv : FunwShiftInv s.core off sz q0 (off + sz) wstk1)
    (hm : (FullMem c { s with core := { s.core with
      wvec := s.core.wvec.set (2 * lit.toNat + 1) (BitVec.ofNat 32 (sz - 1)),
      wstk := wstk1.set (off + sz - 1) 0xFFFFFFFF#32,
      wusable := s.core.wusable + 1#64 } } ⋆ R) m)
    (hQ : ∀ wvec' wstk' wu' m',
      let s' : FullState :=
        { s with core := { s.core with wvec := wvec', wstk := wstk', wusable := wu' } }
      s'.LengthsOk c → WatchStackLayout s'.core →
      (∀ l < 2 * s.core.cur_vars, l ≠ lit.toNat →
        fullWatchOff s' l = fullWatchOff s l ∧
        fullWatchSize s' l = fullWatchSize s l ∧
        ∀ k < fullWatchSize s l,
          s'.core.wstk[fullWatchOff s' l + k]? = s.core.wstk[fullWatchOff s l + k]?) →
      (lit.toNat < 2 * s.core.cur_vars →
        fullWatchOff s' lit.toNat = fullWatchOff s lit.toNat ∧
        fullWatchSize s' lit.toNat ≤ fullWatchSize s lit.toNat ∧
        ∀ k < fullWatchSize s' lit.toNat,
          ∃ j < fullWatchSize s lit.toNat,
            s'.core.wstk[fullWatchOff s' lit.toNat + k]? =
              s.core.wstk[fullWatchOff s lit.toNat + j]?) →
      (∀ F_cur, FactorWatchesInv F_cur s.core → FactorWatchesInv F_cur s'.core) →
      (FullMem c s' ⋆ R) m' → Q () m') : Q () m := by
  rcases hinv with ⟨hlo, hqq0, hhi, hlen1, hpre, hmid, hpost⟩
  have hwv := hlen.core_ok.wvec_len; have hwl := hlen.core_ok.wstk_len_arr
  have hcv := hlen.core_ok.cur_vars_le; have hwle := hlen.core_ok.wlen_le
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hwv1 : 2 * lit.toNat + 1 < s.core.wvec.length := by omega
  have hsz_lt : sz - 1 < 2 ^ 32 := by
    have hlt32 : fullWatchSize s lit.toNat < 2 ^ 32 :=
      (s.core.wvec[2 * lit.toNat + 1]?.getD 0#32).isLt
    change fullWatchSizeCore s.core lit.toNat < 2 ^ 32 at hlt32
    rw [hsz] at hlt32; omega
  let wvec' := s.core.wvec.set (2 * lit.toNat + 1) (BitVec.ofNat 32 (sz - 1))
  let wstk' := wstk1.set (off + sz - 1) 0xFFFFFFFF#32
  let k' : FullCoreState :=
    { s.core with wvec := wvec', wstk := wstk', wusable := s.core.wusable + 1#64 }
  have hws_len' : wstk'.length = c.wcap := by simp [wstk', hlen1, hwl]
  have hwv_len' : wvec'.length = 4 * c.max_vars := by simp [wvec', hwv]
  have hlen' : FullState.LengthsOk c { s with core := k' } :=
    ⟨{ hlen.core_ok with wvec_len := hwv_len', wstk_len_arr := hws_len' }, hlen.scratch_ok⟩
  have hoff_eq : fullWatchOffCore k' lit.toNat = off := by
    dsimp only [fullWatchOffCore, k', wvec']
    rw [congrArg BitVec.toNat (wvec_set_size_off_self hwv1 _)]; exact hoff
  have hsz_eq : fullWatchSizeCore k' lit.toNat = sz - 1 := by
    dsimp only [fullWatchSizeCore, k', wvec']
    rw [wvec_set_size_sz_self hwv1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt]
  have hoth_wv : ∀ l < 2 * s.core.cur_vars, l ≠ lit.toNat →
      fullWatchOffCore k' l = fullWatchOff s l ∧
      fullWatchSizeCore k' l = fullWatchSize s l := by
    intro l _ hne
    have h := wvec_set_size_other (wvec := s.core.wvec) hne (BitVec.ofNat 32 (sz - 1))
    exact ⟨congrArg BitVec.toNat h.1, congrArg BitVec.toNat h.2⟩
  have hkeep : ∀ idx < c.wcap,
      (lit.toNat < 2 * s.core.cur_vars → idx < off ∨ off + sz ≤ idx) →
      wstk'[idx]? = s.core.wstk[idx]? := by
    intro idx _ hcond
    rcases hcond hlit with hlt_idx | hge_idx
    · rw [List.getElem?_set_ne (by omega)]; exact hpre idx (by omega)
    · rw [List.getElem?_set_ne (by omega)]; exact hpost idx (by omega)
  have hpre_slice : ∀ idx, off ≤ idx → idx < q0 - 1 → wstk'[idx]? = s.core.wstk[idx]? := by
    intro idx _ hi; rw [List.getElem?_set_ne (by omega)]; exact hpre idx hi
  have hmid_slice : ∀ idx, q0 - 1 ≤ idx → idx < off + sz - 1 →
      wstk'[idx]? = s.core.wstk[idx + 1]? := by
    intro idx h1 h2; rw [List.getElem?_set_ne (by omega)]; exact hmid idx h1 (by omega)
  have hother_fn : ∀ l < 2 * s.core.cur_vars, l ≠ lit.toNat →
      ∀ idx < fullWatchSizeCore s.core l,
        wstk'[fullWatchOffCore s.core l + idx]? =
          s.core.wstk[fullWatchOffCore s.core l + idx]? := by
    intro l hl hne idx hidx
    have hbd_l := hlay.bounds l hl
    have hd := hlay.disjoint l lit.toNat hl hlit hne (Nat.lt_of_le_of_lt (Nat.zero_le _) hidx)
      (by rw [hsz]; omega)
    rw [hoff, hsz] at hd
    rcases hd with hd | hd
    · exact hkeep _ (by omega) (fun _ => Or.inl (by omega))
    · exact hkeep _ (by omega) (fun _ => Or.inr (by omega))
  have hnosent : ∀ idx < fullWatchSizeCore s.core lit.toNat - 1,
      wstk'[fullWatchOffCore s.core lit.toNat + idx]? ≠ some 0xFFFFFFFF#32 := by
    intro idx hidx
    rw [hsz] at hidx; rw [hoff]
    by_cases hlt_q : off + idx < q0 - 1
    · rw [hpre_slice (off + idx) (Nat.le_add_right _ _) hlt_q, ← hoff]
      exact hlay.no_sentinel lit.toNat hlit idx (by rw [hsz]; omega)
    · rw [hmid_slice (off + idx) (by omega) (by omega)]
      rw [show off + idx + 1 = off + (idx + 1) by omega, ← hoff]
      exact hlay.no_sentinel lit.toNat hlit (idx + 1) (by rw [hsz]; omega)
  have hlay' : WatchStackLayout k' := by
    have hshr := watchStackLayout_shrink hlay hlen.core_ok hlit
      (by rw [hsz]; omega) hother_fn hnosent
      (nb' := s.core.num_binary) (wusable' := s.core.wusable + 1#64) (Nat.le_refl _)
    rw [hsz] at hshr; exact hshr
  refine hQ wvec' wstk' (s.core.wusable + 1#64) m hlen' hlay' (fun l hl hne => ?_)
    (fun _ => ?_) (fun F_cur hf => ?_) hm
  · obtain ⟨ho, hs⟩ := hoth_wv l hl hne
    refine ⟨ho, hs, fun k hk => ?_⟩
    change k'.wstk[fullWatchOffCore k' l + k]? = s.core.wstk[fullWatchOffCore s.core l + k]?
    rw [show fullWatchOffCore k' l = fullWatchOffCore s.core l from ho]
    exact hother_fn l hl hne k hk
  · change fullWatchOffCore k' lit.toNat = fullWatchOffCore s.core lit.toNat ∧
      fullWatchSizeCore k' lit.toNat ≤ fullWatchSizeCore s.core lit.toNat ∧
      ∀ k < fullWatchSizeCore k' lit.toNat, ∃ j < fullWatchSizeCore s.core lit.toNat,
        k'.wstk[fullWatchOffCore k' lit.toNat + k]? =
          s.core.wstk[fullWatchOffCore s.core lit.toNat + j]?
    refine ⟨hoff_eq.trans hoff.symm, by rw [hsz_eq, hsz]; omega, fun k hk => ?_⟩
    rw [hsz_eq] at hk
    rw [hoff_eq, hoff, hsz]
    by_cases hlt_q : off + k < q0 - 1
    · exact ⟨k, by omega, hpre_slice (off + k) (Nat.le_add_right _ _) hlt_q⟩
    · exact ⟨k + 1, by omega, by
        simpa [Nat.add_assoc] using hmid_slice (off + k) (by omega) (by omega)⟩
  · refine ⟨hlay', fun l hl => ?_⟩
    change FactorWatchSliceOk F_cur k' l (fullWatchOffCore k' l) (fullWatchSizeCore k' l)
    by_cases hll : l = lit.toNat
    · subst hll
      rw [hoff_eq, hsz_eq]
      refine factorWatchSliceOk_erase1 (k := s.core) (k' := k') (Nat.le_refl _) (fun _ r => r) ?_
        hlo hqq0 hpre_slice hmid_slice
      rw [← hoff, ← hsz]; exact hf.slices _ hl
    · obtain ⟨ho, hs⟩ := hoth_wv l hl hll
      change fullWatchOffCore k' l = fullWatchOffCore s.core l at ho
      change fullWatchSizeCore k' l = fullWatchSizeCore s.core l at hs
      rw [ho, hs]
      exact factorWatchSliceOk_relocate (k := s.core) (k' := k')
        (Std.Sat.CNF.entails_refl (cnfOfClauses F_cur))
        (Nat.le_refl _) (fun _ r => r) (hother_fn l hl hll) (hf.slices l hl)

private theorem funw_noop {c : FullCfg} {s : FullState} {lit : Val i32}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hlen : s.LengthsOk c) (hlay : WatchStackLayout s.core)
    (hm : (FullMem c s ⋆ R) m)
    (hQ : ∀ wvec' wstk' wu' m',
      let s' : FullState :=
        { s with core := { s.core with wvec := wvec', wstk := wstk', wusable := wu' } }
      s'.LengthsOk c → WatchStackLayout s'.core →
      (∀ l < 2 * s.core.cur_vars, l ≠ lit.toNat →
        fullWatchOff s' l = fullWatchOff s l ∧
        fullWatchSize s' l = fullWatchSize s l ∧
        ∀ k < fullWatchSize s l,
          s'.core.wstk[fullWatchOff s' l + k]? = s.core.wstk[fullWatchOff s l + k]?) →
      (lit.toNat < 2 * s.core.cur_vars →
        fullWatchOff s' lit.toNat = fullWatchOff s lit.toNat ∧
        fullWatchSize s' lit.toNat ≤ fullWatchSize s lit.toNat ∧
        ∀ k < fullWatchSize s' lit.toNat,
          ∃ j < fullWatchSize s lit.toNat,
            s'.core.wstk[fullWatchOff s' lit.toNat + k]? =
              s.core.wstk[fullWatchOff s lit.toNat + j]?) →
      (∀ F_cur, FactorWatchesInv F_cur s.core → FactorWatchesInv F_cur s'.core) →
      (FullMem c s' ⋆ R) m' → Q () m') : Q () m :=
  hQ s.core.wvec s.core.wstk s.core.wusable m hlen hlay
    (fun _ _ _ => ⟨rfl, rfl, fun _ _ => rfl⟩)
    (fun _ => ⟨rfl, Nat.le_refl _, fun k hk => ⟨k, hk, rfl⟩⟩)
    (fun _ h => h) hm

/-- Parametric `Env.Has` `Func.wp` proof for `kissat_factor_unwatch_large`
(`fullFactorUnwatchSpec`). -/
theorem kissat_factor_unwatch_large_wp (Γ : Env) (_hΓ : Γ.Sat Spec.specs)
    (a : Tup Val [i64, i32, i32]) (m : Mem 64) (Q : Post []) (X : XPost) :
    Spec.fullFactorUnwatchSpec a m Q X →
      Func.wp Γ kissat_factor_unwatch_large_body a m Q X := by
  rcases a with ⟨h, lit, cref, ⟨⟩⟩
  rintro ⟨c, s, R, rfl, hlen, hlay, hm, hQ⟩
  have hcv := hlen.core_ok.cur_vars_le; have hwv := hlen.core_ok.wvec_len
  have hwl := hlen.core_ok.wstk_len_arr; have hwle := hlen.core_ok.wlen_le
  have hmx := c.hmaxv; have hwc := c.hwcap; unfold dimacsBound at hmx hwc
  unfold Func.wp kissat_factor_unwatch_large_body
  c0_hsteps_nogrp
  · exact funw_noop hlen hlay hm hQ
  · exact funw_noop hlen hlay hm hQ
  · exact funw_noop hlen hlay hm hQ
  · have hlit : lit.toNat < 2 * s.core.cur_vars := by omega
    have hbounds := hlay.bounds lit.toNat hlit
    have hwv0 : 2 * lit.toNat < s.core.wvec.length := by omega
    have hwv1 : 2 * lit.toNat + 1 < s.core.wvec.length := by omega
    have hsh : (BitVec.setWidth 64 lit <<< 1).toNat = 2 * lit.toNat ∧
        (BitVec.setWidth 64 lit <<< 1 + 1).toNat = 2 * lit.toNat + 1 :=
      ⟨bv64_shl1_lit lit, bv64_shl1_add1_lit lit⟩
    have hmod_wv0 : (BitVec.setWidth 64 lit <<< 1).toNat < s.core.wvec.length := by
      rw [hsh.1]; exact hwv0
    have hmod_wv1 : (BitVec.setWidth 64 lit <<< 1 + 1).toNat < s.core.wvec.length := by
      rw [hsh.2]; exact hwv1
    let off := fullWatchOffCore s.core lit.toNat
    let sz := fullWatchSizeCore s.core lit.toNat
    have hoff_eq : (BitVec.setWidth 64
        (s.core.wvec[(BitVec.setWidth 64 lit <<< 1).toNat]'hmod_wv0)).toNat = off := by
      have hget := list_getElem_congr hmod_wv0 hsh.1
      rw [BitVec.toNat_setWidth, hget, Nat.mod_eq_of_lt (by omega)]
      unfold off fullWatchOffCore
      rw [List.getElem?_eq_getElem hwv0, Option.getD_some]
    have hsz_eq : (BitVec.setWidth 64
        (s.core.wvec[(BitVec.setWidth 64 lit <<< 1 + 1).toNat]'hmod_wv1)).toNat = sz := by
      have hget := list_getElem_congr hmod_wv1 hsh.2
      rw [BitVec.toNat_setWidth, hget, Nat.mod_eq_of_lt (by omega)]
      unfold sz fullWatchSizeCore
      rw [List.getElem?_eq_getElem hwv1, Option.getD_some]
    have hsz_wv : (s.core.wvec[2 * lit.toNat + 1]'hwv1).toNat = sz := by
      unfold sz fullWatchSizeCore
      rw [List.getElem?_eq_getElem hwv1, Option.getD_some]
    have hsz_pos : 0 < sz := by
      have hne_sz : sz ≠ 0 := fun hz => hc (BitVec.eq_of_toNat_eq (by
        have h1_64 : (1 : BitVec 64).toNat = 1 := rfl
        have hidx_eq : (2 * lit.toNat + (1 : BitVec 64).toNat) % 2 ^ 64 =
            2 * lit.toNat + 1 := by rw [h1_64, Nat.mod_eq_of_lt (by omega)]
        have hget := list_getElem_congr (by rw [hidx_eq]; exact hwv1) hidx_eq
        rw [BitVec.toNat_setWidth, hget, Nat.mod_eq_of_lt (by omega), hsz_wv, hz]; rfl))
      omega
    have h_end_sum :
        ((s.core.wvec[2 * lit.toNat]'hwv0).toNat +
          (s.core.wvec[2 * lit.toNat + 1]'hwv1).toNat) % 2 ^ 64 = off + sz := by
      have ho : (s.core.wvec[2 * lit.toNat]'hwv0).toNat = off := by
        unfold off fullWatchOffCore
        rw [List.getElem?_eq_getElem hwv0, Option.getD_some]
      rw [ho, hsz_wv, Nat.mod_eq_of_lt (by omega)]
    let InvOut : Nat × Bool → Mem 64 → Prop := fun st m1 =>
      (FullMem c s ⋆ R) m1 ∧ off ≤ st.1 ∧ st.1 ≤ off + sz ∧
      (st.2 = true → off < st.1)
    apply wp_join_state (fun st : Nat × Bool => (BitVec.ofNat 64 st.1, st.2, ())) InvOut
    · intro _ ⟨q0, removed⟩ m1 ⟨hm1, hq_ge, hq_le, hrem⟩
      dsimp only at hrem ⊢
      c0_hsplit
      · have hq_lo := hrem hc
        let InvShift : Nat × List (BitVec 32) → Mem 64 → Prop := fun st m2 =>
          FunwShiftInv s.core off sz q0 st.1 st.2 ∧
          (FullMem c { s with core := { s.core with wstk := st.2 } } ⋆ R) m2
        apply wp_while_state (fun st => (BitVec.ofNat 64 st.1, ()))
          (fun st => off + sz - st.1) InvShift
        · intro Js hJs
          c0_hstraight
          exact hJs (q0, s.core.wstk) m1 ⟨funw_shift_init s.core hq_lo hq_le, hm1⟩
        · intro Js ⟨q, wstk1⟩ m2 ⟨hinv1, hm2⟩ ih
          clear hm1
          dsimp only at hinv1 hm2 ih ⊢
          have hwlen1 : wstk1.length = s.core.wstk.length := hinv1.2.2.2.1
          have hq_le_cur : q ≤ off + sz := hinv1.2.2.1
          have hq_lo_cur : off < q := by have := hinv1.1; have := hinv1.2.1; omega
          have hq_bv : (BitVec.ofNat 64 q).toNat = q := Nat.mod_eq_of_lt (by omega)
          have h1_64 : (1 : BitVec 64).toNat = 1 := rfl
          c0_hsplit
          · have hlt_q : q < off + sz := by
              simp only [h1_64, Nat.mod_eq_of_lt (show q < 2 ^ 64 by omega),
                Nat.mod_eq_of_lt (show 2 * lit.toNat < 2 ^ 64 by omega),
                Nat.mod_eq_of_lt (show 2 * lit.toNat + 1 < 2 ^ 64 by omega),
                h_end_sum] at hc
              exact hc
            have hq_sub1 : (BitVec.ofNat 64 q - (1 : BitVec 64)).toNat = q - 1 := by
              rw [BitVec.toNat_sub, h1_64, hq_bv]; omega
            have hq_lt : q < wstk1.length := by omega
            have hq1_lt : q - 1 < wstk1.length := by omega
            c0_hsteps
            have hjump : BitVec.ofNat 64 q + 1 = BitVec.ofNat 64 (q + 1) := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, h1_64]; omega
            rw [hjump]
            have hm_next := ‹(FullMem c _ ⋆ R) _›
            simp only [hq_bv, hq_sub1] at hm_next
            exact ih (q + 1, wstk1.set (q - 1) (wstk1[q]'hq_lt)) _ (by omega)
              ⟨funw_shift_step hinv1 hlt_q hq_lt hq1_lt, hm_next⟩
          · have heq_q : q = off + sz := by
              simp only [h1_64, Nat.mod_eq_of_lt (show q < 2 ^ 64 by omega),
                Nat.mod_eq_of_lt (show 2 * lit.toNat < 2 ^ 64 by omega),
                Nat.mod_eq_of_lt (show 2 * lit.toNat + 1 < 2 ^ 64 by omega),
                h_end_sum] at hc
              omega
            subst heq_q
            have hsz_lt32 : sz < 2 ^ 32 :=
              hsz_wv ▸ (s.core.wvec[2 * lit.toNat + 1]'hwv1).isLt
            have h_os_lt : off + sz < 2 ^ 32 := by omega
            have hsz64 :
                (BitVec.setWidth 64 (s.core.wvec[2 * lit.toNat + 1]'hwv1)).toNat = sz := by
              rw [BitVec.toNat_setWidth, hsz_wv,
                Nat.mod_eq_of_lt (Nat.lt_trans hsz_lt32 (by decide))]
            have hsum64 :
                (BitVec.setWidth 64
                    (s.core.wvec[(BitVec.setWidth 64 lit <<< OfNat.ofNat 1).toNat]'hmod_wv0) +
                  BitVec.setWidth 64 (s.core.wvec[2 * lit.toNat + 1]'hwv1)).toNat =
                off + sz := by
              rw [BitVec.toNat_add, hoff_eq, hsz64,
                Nat.mod_eq_of_lt (Nat.lt_trans h_os_lt (by decide))]
            have hend_sub1 :
                (BitVec.setWidth 64
                    (s.core.wvec[(BitVec.setWidth 64 lit <<< OfNat.ofNat 1).toNat]'hmod_wv0) +
                  BitVec.setWidth 64 (s.core.wvec[2 * lit.toNat + 1]'hwv1) - 1).toNat =
                off + sz - 1 := by
              rw [bv64_sub1_nat (by rw [hsum64]; omega), hsum64]
            have hend_lt : off + sz - 1 < wstk1.length := by omega
            have hsh1 := hsh.2
            c0_hsteps
            have hsz_val :
                BitVec.setWidth 32
                    (BitVec.setWidth 64 (s.core.wvec[2 * lit.toNat + 1]'hwv1) - 1) =
                  BitVec.ofNat 32 (sz - 1) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_setWidth, bv64_sub1_nat (by rw [hsz64]; exact hsz_pos),
                hsz64, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (Nat.lt_trans (Nat.sub_lt hsz_pos (by decide)) hsz_lt32)]
            have hm_next := ‹(FullMem c _ ⋆ R) _›
            simp only [hsh1, hend_sub1, hsz_val] at hm_next
            exact funw_shift_post hlen hlay hlit rfl rfl hinv1 hm_next hQ
      · c0_hsteps; exact funw_noop hlen hlay hm1 hQ
    · intro J_out hJ_out
      let InvScan : Nat → Mem 64 → Prop := fun p m1 =>
        (FullMem c s ⋆ R) m1 ∧ off ≤ p ∧ p ≤ off + sz
      apply wp_while_state (fun p : Nat => (BitVec.ofNat 64 p, ()))
        (fun p => off + sz - p) InvScan
      · intro J hJ
        c0_hstraight
        have hoff_bv : BitVec.setWidth 64
            (s.core.wvec[(BitVec.setWidth 64 lit <<< 1).toNat]'hmod_wv0) =
            BitVec.ofNat 64 off := by
          apply BitVec.eq_of_toNat_eq
          rw [hoff_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hoff_bv]
        exact hJ off _ ⟨‹_›, Nat.le_refl _, by omega⟩
      · intro J p m1 ⟨hm1, hp_ge, hp_le⟩ ih
        dsimp only at ih ⊢
        have hp_bv : (BitVec.ofNat 64 p).toNat = p := Nat.mod_eq_of_lt (by omega)
        have h1_64 : (1 : BitVec 64).toNat = 1 := rfl
        c0_hsplit
        · have hlt_p : p < off + sz := by
            simp only [h1_64, Nat.mod_eq_of_lt (show p < 2 ^ 64 by omega),
              Nat.mod_eq_of_lt (show 2 * lit.toNat < 2 ^ 64 by omega),
              Nat.mod_eq_of_lt (show 2 * lit.toNat + 1 < 2 ^ 64 by omega),
              h_end_sum] at hc
            exact hc
          have hp_lt : p < s.core.wstk.length := by omega
          have hp1_bv : BitVec.ofNat 64 p + 1 = BitVec.ofNat 64 (p + 1) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, h1_64]; omega
          c0_hsteps
          c0_hsplit
          · c0_hsteps; rw [hp1_bv]
            exact hJ_out (p + 1, true) m1 ⟨hm1, by omega, by omega, fun _ => by omega⟩
          · c0_hsteps; rw [hp1_bv]
            exact ih (p + 1) m1 (by omega) ⟨hm1, by omega, by omega⟩
        · c0_hsteps
          exact hJ_out (p, false) m1 ⟨hm1, hp_ge, hp_le, fun h => Bool.noConfusion h⟩

/-! ## 3. `kissat_factor_flush_large_wp` -/

private theorem factor_flush_fin_slices {F_cur : List (List Nat)} {k : FullCoreState}
    (hlay : WatchStackLayout k)
    (hbin : ∀ l < 2 * k.cur_vars,
      BinOnlySliceOk F_cur k l (fullWatchOffCore k l) (fullWatchSizeCore k l)) :
    DenseWatchesInv F_cur k ∧ FactorWatchesInv F_cur k :=
  ⟨⟨hlay, fun l hl => binOnlySliceOk_toDense (hbin l hl)⟩,
   ⟨hlay, fun l hl => binOnlySliceOk_toFactor (hbin l hl)⟩⟩

private theorem factor_flush_shrink_inv {c : FullCfg} {F_cur : List (List Nat)}
    {sl : FullState} {l nsz : Nat} {wstk' : List (BitVec 32)} {wu' : BitVec 64}
    (hlen : sl.LengthsOk c) (hlay : WatchStackLayout sl.core)
    (hl : l < 2 * sl.core.cur_vars) (hnsz : nsz ≤ fullWatchSizeCore sl.core l)
    (hwl : wstk'.length = c.wcap)
    (hout : ∀ idx, idx < fullWatchOffCore sl.core l ∨
      fullWatchOffCore sl.core l + fullWatchSizeCore sl.core l ≤ idx →
      wstk'[idx]? = sl.core.wstk[idx]?)
    (hbefore : ∀ j < l,
      BinOnlySliceOk F_cur sl.core j (fullWatchOffCore sl.core j) (fullWatchSizeCore sl.core j))
    (hafter : ∀ j, l < j → j < 2 * sl.core.cur_vars →
      Spec.BinFlushSliceOk F_cur sl.core j (fullWatchOffCore sl.core j)
        (fullWatchSizeCore sl.core j))
    (hpref : BinOnlySliceOk F_cur { sl.core with wstk := wstk' } l
      (fullWatchOffCore sl.core l) nsz) :
    let wvec' := sl.core.wvec.set (2 * l + 1) (BitVec.ofNat 32 nsz)
    let sf : FullState :=
      { sl with core := { sl.core with wvec := wvec', wstk := wstk', wusable := wu' } }
    sf.LengthsOk c ∧ WatchStackLayout sf.core ∧
    (∀ j < l + 1,
      BinOnlySliceOk F_cur sf.core j (fullWatchOffCore sf.core j) (fullWatchSizeCore sf.core j)) ∧
    (∀ j, l + 1 ≤ j → j < 2 * sf.core.cur_vars →
      Spec.BinFlushSliceOk F_cur sf.core j (fullWatchOffCore sf.core j)
        (fullWatchSizeCore sf.core j)) := by
  intro wvec' sf
  have hcv := hlen.core_ok.cur_vars_le; have hwv := hlen.core_ok.wvec_len
  have hwlen_le := hlen.core_ok.wlen_le; have hbd_l := hlay.bounds l hl
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hwv1 : 2 * l + 1 < sl.core.wvec.length := by omega
  have hsz_lt : nsz < 2 ^ 32 := by
    have := (sl.core.wvec[2 * l + 1]?.getD 0#32).isLt
    change fullWatchSizeCore sl.core l < 2 ^ 32 at this; omega
  have hlen_f : sf.LengthsOk c :=
    ⟨{ hlen.core_ok with
        wvec_len := by dsimp only [sf, wvec']; simp [hwv]
        wstk_len_arr := hwl }, hlen.scratch_ok⟩
  have hoff_l : fullWatchOffCore sf.core l = fullWatchOffCore sl.core l :=
    congrArg BitVec.toNat (wvec_set_size_off_self hwv1 _)
  have hsz_l : fullWatchSizeCore sf.core l = nsz := by
    dsimp only [fullWatchSizeCore, sf, wvec']
    rw [wvec_set_size_sz_self hwv1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt]
  have hoth_wv : ∀ j, j ≠ l →
      fullWatchOffCore sf.core j = fullWatchOffCore sl.core j ∧
      fullWatchSizeCore sf.core j = fullWatchSizeCore sl.core j := by
    intro j hj
    have h := wvec_set_size_other (wvec := sl.core.wvec) hj (BitVec.ofNat 32 nsz)
    exact ⟨congrArg BitVec.toNat h.1, congrArg BitVec.toNat h.2⟩
  have hother : ∀ j < 2 * sl.core.cur_vars, j ≠ l →
      ∀ idx < fullWatchSizeCore sl.core j,
        wstk'[fullWatchOffCore sl.core j + idx]? =
          sl.core.wstk[fullWatchOffCore sl.core j + idx]? := by
    intro j hj hne idx hidx
    have hbd_j := hlay.bounds j hj
    by_cases hsz_l_pos : 0 < fullWatchSizeCore sl.core l
    · rcases hlay.disjoint j l hj hl hne (Nat.lt_of_le_of_lt (Nat.zero_le _) hidx) hsz_l_pos with
        hd | hd
      · exact hout _ (Or.inl (by omega))
      · exact hout _ (Or.inr (by omega))
    · have hsz_l_zero : fullWatchSizeCore sl.core l = 0 := by omega
      have : fullWatchOffCore sl.core j + idx < fullWatchOffCore sl.core l ∨
          fullWatchOffCore sl.core l + fullWatchSizeCore sl.core l ≤
          fullWatchOffCore sl.core j + idx := by omega
      exact hout _ this
  have hnosent : ∀ idx < fullWatchSizeCore sl.core l - (fullWatchSizeCore sl.core l - nsz),
      wstk'[fullWatchOffCore sl.core l + idx]? ≠ some 0xFFFFFFFF#32 := by
    intro idx hidx
    exact binOnlySliceOk_ne_sentinel hpref idx (by omega)
  have hlay_f : WatchStackLayout sf.core := by
    have hshr := watchStackLayout_shrink hlay hlen.core_ok hl
      (cnt := fullWatchSizeCore sl.core l - nsz) (by omega) hother hnosent
      (wlen' := sl.core.wlen) (wusable' := wu') (nb' := sl.core.num_binary) (Nat.le_refl _)
    have hdiff : fullWatchSizeCore sl.core l - (fullWatchSizeCore sl.core l - nsz) = nsz := by omega
    simpa [hdiff, sf, wvec'] using hshr
  refine ⟨hlen_f, hlay_f, fun j hj => ?_, fun j hj1 hj2 => ?_⟩
  · by_cases hjl : j = l
    · subst hjl; rw [hoff_l, hsz_l]
      exact binOnlySliceOk_relocate (k := { sl.core with wstk := wstk' }) (k' := sf.core)
        (Std.Sat.CNF.entails_refl (cnfOfClauses F_cur))
        (Nat.le_refl _) (fun _ _ => rfl) hpref
    · obtain ⟨ho, hs⟩ := hoth_wv j hjl
      change fullWatchOffCore sf.core j = fullWatchOffCore sl.core j at ho
      change fullWatchSizeCore sf.core j = fullWatchSizeCore sl.core j at hs
      rw [ho, hs]
      exact binOnlySliceOk_relocate (k := sl.core) (k' := sf.core)
        (Std.Sat.CNF.entails_refl (cnfOfClauses F_cur))
        (Nat.le_refl _) (fun idx hidx => hother j (by omega) hjl idx hidx) (hbefore j (by omega))
  · have hjl : j ≠ l := by omega
    obtain ⟨ho, hs⟩ := hoth_wv j hjl
    change fullWatchOffCore sf.core j = fullWatchOffCore sl.core j at ho
    change fullWatchSizeCore sf.core j = fullWatchSizeCore sl.core j at hs
    rw [ho, hs]
    exact Spec.BinFlushSliceOk.mono (k := sl.core) (k' := sf.core)
      (Std.Sat.CNF.entails_refl (cnfOfClauses F_cur))
      (Nat.le_refl _) (fun idx hi1 hi2 => by
        dsimp only [sf]
        have hidx_eq : fullWatchOffCore sl.core j + (idx - fullWatchOffCore sl.core j) = idx := by
          omega
        simpa [hidx_eq] using hother j (by omega) hjl (idx - fullWatchOffCore sl.core j) (by omega))
      (hafter j (by omega) hj2)

/-- Parametric `Env.Has` `Func.wp` proof for `kissat_factor_flush_large`
(`fullFactorFlushLargeSpec`). -/
theorem kissat_factor_flush_large_wp (Γ : Env)
    (hDefrag : Γ.Has "kissat_defrag_vectors" fullWstackDefragSpec) :
    ∀ a m Q X, Spec.fullFactorFlushLargeSpec a m Q X →
      Func.wp Γ kissat_factor_flush_large_body a m Q X := by
  rintro ⟨h, ⟨⟩⟩ m0 Q X ⟨c, F_cur, s0, R, rfl, hlen0, hbin0, hm0, hQ⟩
  have hmx := c.hmaxv; have hwc := c.hwcap; unfold dimacsBound at hmx hwc
  have hcv_le := hlen0.core_ok.cur_vars_le
  have hnl_eq : (BitVec.ofNat 64 s0.core.cur_vars <<< (1 : Nat)).toNat = 2 * s0.core.cur_vars := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  unfold Func.wp kissat_factor_flush_large_body
  c0_hsteps_nogrp
  refine wp_loop_group (ts := [i64])
    (fun rem (l, ()) ml => ∃ (wvec_l wstk_l : List (BitVec 32)) (wu_l : BitVec 64),
      let sl : FullState :=
        { s0 with core := { s0.core with wvec := wvec_l, wstk := wstk_l, wusable := wu_l } }
      l.toNat ≤ 2 * s0.core.cur_vars ∧ rem = 2 * s0.core.cur_vars - l.toNat ∧
      sl.LengthsOk c ∧ WatchStackLayout sl.core ∧
      (∀ j < l.toNat,
        BinOnlySliceOk F_cur sl.core j (fullWatchOffCore sl.core j) (fullWatchSizeCore sl.core j)) ∧
      (∀ j, l.toNat ≤ j → j < 2 * sl.core.cur_vars →
        Spec.BinFlushSliceOk F_cur sl.core j (fullWatchOffCore sl.core j)
          (fullWatchSizeCore sl.core j)) ∧
      (FullMem c sl ⋆ R) ml)
    ?_ ?_
  · rintro L rem ⟨l, ⟨⟩⟩ ml hL ⟨wvec_l, wstk_l, wu_l, hl_le, rfl, hlen_l, hlay_l, hbef, haft, hml⟩
    let sl : FullState :=
      { s0 with core := { s0.core with wvec := wvec_l, wstk := wstk_l, wusable := wu_l } }
    have hcv_sl : sl.core.cur_vars = s0.core.cur_vars := rfl
    have hl_nl_lt : ∀ h : l.toNat < (2 * (s0.core.cur_vars % 2 ^ 64)) % 2 ^ 64,
        l.toNat < 2 * sl.core.cur_vars := fun h => by
      rw [hcv_sl]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; exact h
    c0_hsplit
    · have hl_lt : l.toNat < 2 * sl.core.cur_vars := hl_nl_lt hc
      have hbd_l := hlay_l.bounds l.toNat hl_lt
      have hwlen_le := hlen_l.core_ok.wlen_le
      have hlv0 : (l <<< (1 : Nat)).toNat < sl.core.wvec.length := by
        rw [hlen_l.core_ok.wvec_len]; c0_bound
      have hlv1 : (l <<< (1 : Nat) + 1#64).toNat < sl.core.wvec.length := by
        rw [hlen_l.core_ok.wvec_len]; c0_bound
      have hl1 : (l + 1#64).toNat = l.toNat + 1 := by c0_bound
      c0_hsteps_nogrp
      let off_l := (sl.core.wvec[(l <<< (1 : Nat)).toNat]'hlv0).setWidth 64
      let sz_l := (sl.core.wvec[(l <<< (1 : Nat) + 1#64).toNat]'hlv1).setWidth 64
      have hoff_eq : off_l.toNat = fullWatchOffCore sl.core l.toNat := by
        unfold off_l fullWatchOffCore
        rw [List.getElem?_eq_getElem (by rw [hlen_l.core_ok.wvec_len]; omega), Option.getD_some,
          BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
        exact congrArg BitVec.toNat (list_getElem_congr (by omega) (by c0_bound))
      have hsz_eq : sz_l.toNat = fullWatchSizeCore sl.core l.toNat := by
        unfold sz_l fullWatchSizeCore
        rw [List.getElem?_eq_getElem (by rw [hlen_l.core_ok.wvec_len]; omega), Option.getD_some,
          BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
        exact congrArg BitVec.toNat (list_getElem_congr (by omega) (by c0_bound))
      have hos_le : off_l.toNat + sz_l.toNat ≤ c.wcap :=
        Nat.le_trans (by rw [hoff_eq, hsz_eq]; exact hbd_l) hwlen_le
      refine wp_join0 (P := fun mj => ∃ wvec_j wstk_j wu_j,
          let sj : FullState :=
            { s0 with core := { s0.core with wvec := wvec_j, wstk := wstk_j, wusable := wu_j } }
          sj.LengthsOk c ∧ WatchStackLayout sj.core ∧
          (∀ j < l.toNat + 1,
            BinOnlySliceOk F_cur sj.core j (fullWatchOffCore sj.core j)
              (fullWatchSizeCore sj.core j)) ∧
          (∀ j, l.toNat + 1 ≤ j → j < 2 * sj.core.cur_vars →
            Spec.BinFlushSliceOk F_cur sj.core j (fullWatchOffCore sj.core j)
              (fullWatchSizeCore sj.core j)) ∧
          (FullMem c sj ⋆ R) mj)
        (fun _ mj ⟨wvec_j, wstk_j, wu_j, hlen_j, hlay_j, hbef_j, haft_j, hmj⟩ => by
          c0_hsteps!
          exact hL (2 * s0.core.cur_vars - (l + 1#64).toNat) (l + 1#64, ()) mj (by omega)
            ⟨wvec_j, wstk_j, wu_j, by omega, rfl, hlen_j, hlay_j,
              by simpa [hl1] using hbef_j, by simpa [hl1] using haft_j, hmj⟩)
        (fun J hJ => by
          c0_hsplit
          · let end_l := off_l + sz_l
            have hend_eq : end_l.toNat = off_l.toNat + sz_l.toNat := by
              dsimp only [end_l]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
            have hsum_c0 :
                ((sl.core.wvec[2 * l.toNat % 2 ^ 64]'(by
                    rw [hlen_l.core_ok.wvec_len]; omega)).toNat +
                  (sl.core.wvec[(2 * l.toNat + BitVec.toNat (1 : BitVec 64)) % 2 ^ 64]'(by
                    rw [hlen_l.core_ok.wvec_len]; simp; omega)).toNat) % 2 ^ 64 = end_l.toNat := by
              have h1 : (sl.core.wvec[2 * l.toNat % 2 ^ 64]'(by
                  rw [hlen_l.core_ok.wvec_len]; omega)).toNat = off_l.toNat := by
                rw [hoff_eq]; unfold fullWatchOffCore
                rw [List.getElem?_eq_getElem (by rw [hlen_l.core_ok.wvec_len]; omega),
                  Option.getD_some]
                exact congrArg BitVec.toNat (list_getElem_congr (by
                  rw [hlen_l.core_ok.wvec_len]; omega) (by rw [Nat.mod_eq_of_lt (by omega)]))
              have h2 : (sl.core.wvec[(2 * l.toNat + BitVec.toNat (1 : BitVec 64)) % 2 ^ 64]'(by
                  rw [hlen_l.core_ok.wvec_len, show BitVec.toNat (1 : BitVec 64) = 1 from rfl]
                  omega)).toNat = sz_l.toNat := by
                rw [hsz_eq]; unfold fullWatchSizeCore
                rw [List.getElem?_eq_getElem (by rw [hlen_l.core_ok.wvec_len]; omega),
                  Option.getD_some]
                exact congrArg BitVec.toNat (list_getElem_congr (by
                  rw [hlen_l.core_ok.wvec_len, show BitVec.toNat (1 : BitVec 64) = 1 from rfl]
                  omega) (by c0_bound))
              rw [h1, h2, Nat.mod_eq_of_lt (by omega), hend_eq]
            c0_hsteps_nogrp
            refine wp_loop_group (ts := [i64, i64])
              (fun rem1 (p, q, ()) m1 => ∃ wstk1 : List (BitVec 32),
                let sp : FullState := { sl with core := { sl.core with wstk := wstk1 } }
                wstk1.length = c.wcap ∧
                off_l.toNat ≤ q.toNat ∧ q.toNat ≤ p.toNat ∧ p.toNat ≤ end_l.toNat ∧
                rem1 = end_l.toNat - p.toNat ∧
                (∀ idx, idx < off_l.toNat ∨ end_l.toNat ≤ idx →
                  wstk1[idx]? = sl.core.wstk[idx]?) ∧
                BinOnlySliceOk F_cur sp.core l.toNat off_l.toNat (q.toNat - off_l.toNat) ∧
                Spec.BinFlushSliceOk F_cur sp.core l.toNat p.toNat rem1 ∧
                (FullMem c sp ⋆ R) m1)
              ?_ ?_
            · rintro Lp rem1 ⟨p, q, ⟨⟩⟩ m1 hLp
                ⟨wstk1, hwl1, hq_ge, hq_le, hp_le, rfl, hout1, hpref1, hsuf1, hm1⟩
              let sp : FullState := { sl with core := { sl.core with wstk := wstk1 } }
              c0_hsplit
              · have hp_lt : p.toNat < end_l.toNat := by rw [hsum_c0] at hc; exact hc
                have hpw : p.toNat < wstk1.length := by omega
                have hqw : q.toNat < wstk1.length := by omega
                have hp1_nat : (p + 1#64).toNat = p.toNat + 1 := by c0_bound
                have hq1_nat : (q + 1#64).toNat = q.toNat + 1 := by c0_bound
                obtain ⟨w0, hr_eq, hwp, hrest, hbin_p⟩ := binFlushSliceOk_step (by omega) hsuf1
                have hw0_eq : wstk1[p.toNat]'hpw = w0 := by
                  dsimp only [sp] at hwp
                  rw [List.getElem?_eq_getElem hpw] at hwp; exact Option.some.inj hwp
                c0_hsteps_nogrp
                refine wp_join_state (ts := [i64]) (α := BitVec 64 × List (BitVec 32))
                  (fun x => (x.1, ()))
                  (fun x mj =>
                    let sj : FullState := { sl with core := { sl.core with wstk := x.2 } }
                    x.2.length = c.wcap ∧ off_l.toNat ≤ x.1.toNat ∧
                    x.1.toNat ≤ (p + 1#64).toNat ∧
                    (∀ idx, idx < off_l.toNat ∨ end_l.toNat ≤ idx →
                      x.2[idx]? = sl.core.wstk[idx]?) ∧
                    BinOnlySliceOk F_cur sj.core l.toNat off_l.toNat (x.1.toNat - off_l.toNat) ∧
                    Spec.BinFlushSliceOk F_cur sj.core l.toNat (p + 1#64).toNat
                      (end_l.toNat - (p + 1#64).toNat) ∧
                    (FullMem c sj ⋆ R) mj)
                  (fun _ ⟨qj, wj⟩ mj ⟨hwlj, hqgj, hqlj, houtj, hpj, hsj, hmj⟩ => by
                    c0_hsteps!
                    exact hLp (end_l.toNat - (p + 1#64).toNat) (p + 1#64, qj, ()) mj (by omega)
                      ⟨wj, hwlj, hqgj, hqlj, by omega, rfl, houtj, hpj, hsj, hmj⟩)
                  (fun Jb hJb => by
                    c0_hsplit
                    · c0_hsteps!
                      have hflag : (w0 &&& 0x80000000#32) ≠ 0#32 := by rw [← hw0_eq]; exact hc
                      obtain ⟨hne, hot_lt, hent_b⟩ := hbin_p hflag
                      let wstk2 := wstk1.set q.toNat (wstk1[p.toNat]'hpw)
                      let sp2 : FullState := { sl with core := { sl.core with wstk := wstk2 } }
                      have hpref2 : BinOnlySliceOk F_cur sp2.core l.toNat off_l.toNat
                          ((q + 1#64).toNat - off_l.toNat) := by
                        rw [hq1_nat, show q.toNat + 1 - off_l.toNat =
                          (q.toNat - off_l.toNat) + 1 by omega]
                        exact binOnlySliceOk_append_bin (k := sp.core) (Nat.le_refl _)
                          (fun i hi => List.getElem?_set_ne (by omega))
                          hpref1
                          (by change wstk2[off_l.toNat + (q.toNat - off_l.toNat)]? = some w0
                              rw [show off_l.toNat + (q.toNat - off_l.toNat) = q.toNat by omega]
                              simpa [wstk2, hw0_eq] using List.getElem?_set_self hqw)
                          hflag hne hot_lt hent_b
                      have hsuf2 : Spec.BinFlushSliceOk F_cur sp2.core l.toNat (p + 1#64).toNat
                          (end_l.toNat - (p + 1#64).toNat) := by
                        rw [hp1_nat,
                          show end_l.toNat - (p.toNat + 1) = end_l.toNat - p.toNat - 1 by omega]
                        exact Spec.BinFlushSliceOk.mono (k := sp.core) (k' := sp2.core)
                          (Std.Sat.CNF.entails_refl (cnfOfClauses F_cur))
                          (Nat.le_refl _) (fun idx hi1 _ => List.getElem?_set_ne (by omega)) hrest
                      exact hJb (q + 1#64, wstk2) m
                        ⟨by simp [wstk2, hwl1], by rw [hq1_nat]; omega,
                          by rw [hq1_nat, hp1_nat]; omega,
                          fun idx hidx => by
                            rw [List.getElem?_set_ne (by omega)]; exact hout1 idx hidx,
                          hpref2, hsuf2, hm⟩
                    · c0_hsteps!
                      exact hJb (q, wstk1) m1
                        ⟨hwl1, hq_ge, by dsimp only; rw [hp1_nat]; omega, hout1, hpref1,
                          by rw [hp1_nat, show end_l.toNat - (p.toNat + 1) =
                               end_l.toNat - p.toNat - 1 by omega]
                             exact hrest, hm1⟩)
              · c0_hsteps_nogrp
                refine wp_loop_group (ts := [i64])
                  (fun rem2 (cc, ()) m2 => ∃ wstk2 : List (BitVec 32),
                    let sc : FullState := { sl with core := { sl.core with wstk := wstk2 } }
                    wstk2.length = c.wcap ∧ q.toNat ≤ cc.toNat ∧ cc.toNat ≤ end_l.toNat ∧
                    rem2 = end_l.toNat - cc.toNat ∧
                    (∀ idx, idx < off_l.toNat ∨ end_l.toNat ≤ idx →
                      wstk2[idx]? = sl.core.wstk[idx]?) ∧
                    BinOnlySliceOk F_cur sc.core l.toNat off_l.toNat (q.toNat - off_l.toNat) ∧
                    (FullMem c sc ⋆ R) m2)
                  ?_ ?_
                · rintro Lc rem2 ⟨cc, ⟨⟩⟩ m2 hLc
                    ⟨wstk2, hwl2, hc_ge, hc_le, hrem2, hout2, hpref2, hm2⟩
                  let sc : FullState := { sl with core := { sl.core with wstk := wstk2 } }
                  c0_hsplit
                  · have hc_lt : cc.toNat < end_l.toNat := by rw [hsum_c0] at hc; exact hc
                    have hcw : cc.toNat < wstk2.length := by omega
                    have hc1_nat : (cc + 1#64).toNat = cc.toNat + 1 := by c0_bound
                    c0_hsteps!
                    let wstk3 := wstk2.set cc.toNat 0xFFFFFFFF#32
                    let sc3 : FullState := { sl with core := { sl.core with wstk := wstk3 } }
                    have hpref3 : BinOnlySliceOk F_cur sc3.core l.toNat off_l.toNat
                        (q.toNat - off_l.toNat) :=
                      binOnlySliceOk_relocate (k := sc.core)
                        (Std.Sat.CNF.entails_refl (cnfOfClauses F_cur))
                        (Nat.le_refl _) (fun idx hi => List.getElem?_set_ne (by omega)) hpref2
                    exact hLc (end_l.toNat - (cc + 1#64).toNat) (cc + 1#64, ()) _ (by omega)
                      ⟨wstk3, by simp [wstk3, hwl2], by omega, by omega, rfl,
                        fun idx hidx => by
                          rw [List.getElem?_set_ne (by omega)]; exact hout2 idx hidx,
                        hpref3, hm⟩
                  · have hwv_idx : (l <<< (1 : Nat) + 1#64).toNat < sl.core.wvec.length := hlv1
                    have hwv_idx_eq : (l <<< (1 : Nat) + 1#64).toNat = 2 * l.toNat + 1 := by
                      c0_bound
                    c0_hsteps!
                    let nsz := q.toNat - off_l.toNat
                    have hq_sub : ((q - off_l).setWidth 32) = BitVec.ofNat 32 nsz := by
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
                      have hq_sub_eq : (2 ^ 64 - off_l.toNat + q.toNat) % 2 ^ 64 = nsz := by
                        dsimp only [nsz]; omega
                      rw [hq_sub_eq]
                    have hshr := factor_flush_shrink_inv hlen_l hlay_l hl_lt (nsz := nsz)
                      (wu' := sc.core.wusable + (end_l - q))
                      (by rw [← hsz_eq]; dsimp only [nsz]; omega)
                      hwl2 (fun idx hidx => by
                        rw [← hoff_eq, ← hsz_eq, ← hend_eq] at hidx; exact hout2 idx hidx)
                      hbef (fun j hj1 hj2 => haft j (by omega) hj2)
                      (by simpa only [hoff_eq, nsz] using hpref2)
                    have hwv_set :
                        sl.core.wvec.set (l <<< OfNat.ofNat 1 + 1).toNat
                          (BitVec.setWidth 32
                            (q - BitVec.setWidth 64 wvec_l[(l <<< OfNat.ofNat 1).toNat])) =
                        wvec_l.set (2 * l.toNat + 1) (BitVec.ofNat 32 nsz) := by
                      change wvec_l.set (l <<< (1 : Nat) + 1#64).toNat
                          (BitVec.setWidth 32 (q - off_l)) =
                        wvec_l.set (2 * l.toNat + 1) (BitVec.ofNat 32 nsz)
                      rw [hwv_idx_eq, hq_sub]
                    have hwu_eq : sl.core.wusable +
                        (BitVec.setWidth 64 wvec_l[(l <<< OfNat.ofNat 1).toNat] +
                          BitVec.setWidth 64 wvec_l[(l <<< OfNat.ofNat 1 + 1).toNat] - q) =
                        sc.core.wusable + (end_l - q) := rfl
                    exact hJ m ⟨_, wstk2, sc.core.wusable + (end_l - q),
                      hshr.1, hshr.2.1, hshr.2.2.1, hshr.2.2.2,
                      by simpa only [hwv_set, hwu_eq] using hm⟩
                · intro Lc hLc; c0_hsteps!
                  exact hLc (end_l.toNat - q.toNat) (q, ()) m1
                    ⟨wstk1, hwl1, Nat.le_refl _, by omega, rfl, hout1, hpref1, hm1⟩
            · intro Lp hLp; c0_hsteps!
              exact hLp sz_l.toNat (off_l, off_l, ()) ml
                ⟨sl.core.wstk, hlen_l.core_ok.wstk_len_arr, Nat.le_refl _, Nat.le_refl _,
                  by omega, by omega, fun _ _ => rfl,
                  by rw [Nat.sub_self]; exact .empty,
                  by rw [hoff_eq, hsz_eq]; exact haft l.toNat (Nat.le_refl _) hl_lt, hml⟩
          · have hsz0 : fullWatchSizeCore sl.core l.toNat = 0 := by
              have hnot : ¬ 0 < (sl.core.wvec[(2 * l.toNat + (1 : BitVec 64).toNat) % 2 ^ 64]'(by
                  rw [hlen_l.core_ok.wvec_len]; c0_bound)).toNat := hc
              have heq_sz := congrArg BitVec.toNat (list_getElem_congr (by
                  rw [hlen_l.core_ok.wvec_len]; c0_bound) (by c0_bound :
                  (2 * l.toNat + (1 : BitVec 64).toNat) % 2 ^ 64 = 2 * l.toNat + 1))
              unfold fullWatchSizeCore
              rw [List.getElem?_eq_getElem (by rw [hlen_l.core_ok.wvec_len]; omega),
                Option.getD_some]
              dsimp only [sl] at heq_sz hnot ⊢
              rw [heq_sz] at hnot; omega
            c0_hsteps!
            refine hJ ml ⟨wvec_l, wstk_l, wu_l, hlen_l, hlay_l, fun j hj => ?_,
              fun j hj1 hj2 => haft j (by omega) hj2, hml⟩
            by_cases hjl : j = l.toNat
            · subst hjl; rw [hsz0]; exact .empty
            · exact hbef j (by omega))
    · have hl_eq : l.toNat = 2 * sl.core.cur_vars := by
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
        change ¬ l.toNat < 2 * s0.core.cur_vars at hc; omega
      have hbin_all : ∀ j < 2 * sl.core.cur_vars,
          BinOnlySliceOk F_cur sl.core j (fullWatchOffCore sl.core j)
            (fullWatchSizeCore sl.core j) :=
        fun j hj => hbef j (by omega)
      c0_hsteps_nogrp
      refine wp_join0 (P := fun mf => ∃ wvec_f wstk_f wlen_f wu_f wsort_f,
          let sf : FullState :=
            { s0 with
              core := { s0.core with
                wvec := wvec_f, wstk := wstk_f, wlen := wlen_f, wusable := wu_f }
              scratch := { s0.scratch with wsort := wsort_f } }
          sf.LengthsOk c ∧ DenseWatchesInv F_cur sf.core ∧ FactorWatchesInv F_cur sf.core ∧
          (FullMem c sf ⋆ R) mf)
        (fun _ mf ⟨wvec_f, wstk_f, wlen_f, wu_f, wsort_f, hlen_f, hd_f, hf_f, hmf⟩ => by
          c0_hsteps!
          exact hQ wvec_f wstk_f wlen_f wu_f wsort_f mf hlen_f hd_f hf_f hmf)
        (fun Jd hJd => by
          c0_hsplit
          · c0_hsteps_nogrp
            c0_hcall hDefrag
            refine ⟨c, sl, R, rfl, hlen_l, hlay_l, hml, ?_⟩
            intro wvec' wstk' wlen' wsort' m1 sd hlen_d hlay_d _ hslice_d hm1
            have hbin_d : ∀ j < 2 * sd.core.cur_vars,
                BinOnlySliceOk F_cur sd.core j (fullWatchOffCore sd.core j)
                  (fullWatchSizeCore sd.core j) := by
              intro j hj
              obtain ⟨hsz_j, hwk_j⟩ := hslice_d j hj
              change fullWatchSizeCore sd.core j = fullWatchSizeCore sl.core j at hsz_j
              rw [hsz_j]
              exact binOnlySliceOk_relocate (k := sl.core) (k' := sd.core)
                (Std.Sat.CNF.entails_refl (cnfOfClauses F_cur))
                (Nat.le_refl _) (fun idx hidx => hwk_j idx hidx) (hbin_all j hj)
            obtain ⟨hd_d, hf_d⟩ := factor_flush_fin_slices hlay_d hbin_d
            c0_hsteps!
            exact hJd m1 ⟨wvec', wstk', wlen', 0#64, wsort', hlen_d, hd_d, hf_d, hm1⟩
          · obtain ⟨hd_l, hf_l⟩ := factor_flush_fin_slices hlay_l hbin_all
            c0_hsteps!
            exact hJd ml ⟨wvec_l, wstk_l, s0.core.wlen, wu_l, s0.scratch.wsort,
              hlen_l, hd_l, hf_l, hml⟩)
  · intro L hL; c0_hsteps!
    exact hL (2 * s0.core.cur_vars) (0#64, ()) m0
      ⟨s0.core.wvec, s0.core.wstk, s0.core.wusable, Nat.zero_le _, by simp,
        hlen0, hbin0.layout, fun j hj => absurd hj (by simp),
        fun j _ hj => hbin0.slices j hj, hm0⟩

end

end LeanQbe.T.Examples.Kissat.Proof.Watch
