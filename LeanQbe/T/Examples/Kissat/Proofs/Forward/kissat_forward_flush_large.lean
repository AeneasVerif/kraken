/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Forward.kissat_forward_flush_large
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_factor_flush_large
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# WP Soundness Proof for `kissat_forward_flush_large` (`Proofs.Forward.kissat_forward_flush_large`)

Trivial forwarding proof: `Src.Forward.kissat_forward_flush_large_body` forwards directly to
`kissat_factor_flush_large`, whose universal binary-filter postcondition implies
`forwardFlushLargeSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Src.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private theorem fwd_bv32_and_msb_zero {x : BitVec 32} (hx : x.toNat < 0x80000000) :
    (x &&& 0x80000000#32) = 0#32 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_zero]
  by_cases h31 : i = 31
  · subst h31
    simp only [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_eq_of_lt hx]
    rfl
  · have hf : (0x80000000#32 : BitVec 32)[i] = false := by
      have h : ∀ j : Fin 32, j.val ≠ 31 →
          (0x80000000#32 : BitVec 32)[j.val]'j.isLt = false := by decide
      exact h ⟨i, hi⟩ h31
    simp [hf]

private theorem fwd_watchSliceOk_bin_mem {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit off sz k0 : Nat} {w0 : BitVec 32}
    (hs : WatchSliceOk F_cur cv alen ar wstk lit off sz) (hk0 : k0 < sz)
    (hw0 : wstk[off + k0]? = some w0) (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) :
    (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) := by
  induction hs generalizing k0 with
  | empty => omega
  | @bin p rem w1 hp _ _ hlt hent _ ih =>
    cases k0 with
    | zero =>
      simp only [Nat.add_zero] at hw0
      have heq := Option.some.inj (hw0.symm.trans hp)
      subst heq; exact ⟨hlt, hent⟩
    | succ k =>
      exact ih (k0 := k) (by omega)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0)
  | @large p rem w1 cref hp1 hp2 hnb1 hcref_lt _ _ ih =>
    match k0 with
    | 0 =>
      simp only [Nat.add_zero] at hw0
      have heq := Option.some.inj (hw0.symm.trans hp1)
      subst heq; exact absurd hnb1 hbin
    | 1 =>
      have heq := Option.some.inj (hw0.symm.trans hp2)
      have hnb2 : (cref &&& 0x80000000#32) = 0#32 := fwd_bv32_and_msb_zero hcref_lt
      rw [heq] at hbin; exact absurd hnb2 hbin
    | k + 2 =>
      exact ih (k0 := k) (by omega)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0)

private theorem fwd_denseWatchSliceOk_bin_mem {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit off sz k0 : Nat} {w0 : BitVec 32}
    (hs : DenseWatchSliceOk F_cur cv alen ar wstk lit off sz) (hk0 : k0 < sz)
    (hw0 : wstk[off + k0]? = some w0) (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) :
    (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) := by
  induction hs generalizing k0 with
  | empty => omega
  | @bin p rem w1 hp _ _ hlt hent _ ih =>
    cases k0 with
    | zero =>
      simp only [Nat.add_zero] at hw0
      have heq := Option.some.inj (hw0.symm.trans hp)
      subst heq; exact ⟨hlt, hent⟩
    | succ k =>
      exact ih (k0 := k) (by omega)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0)
  | @occ p rem w1 cref hp1 hp2 hnb1 _ hcref_lt _ _ ih =>
    match k0 with
    | 0 =>
      simp only [Nat.add_zero] at hw0
      have heq := Option.some.inj (hw0.symm.trans hp1)
      subst heq; exact absurd hnb1 hbin
    | 1 =>
      have heq := Option.some.inj (hw0.symm.trans hp2)
      have hnb2 : (cref &&& 0x80000000#32) = 0#32 := fwd_bv32_and_msb_zero hcref_lt
      rw [heq] at hbin; exact absurd hnb2 hbin
    | k + 2 =>
      exact ih (k0 := k) (by omega)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0)

private theorem fwd_watchSliceOk_of_forall {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit : Nat} :
    ∀ {off rem : Nat},
      (∀ k < rem, ∃ w0, wstk[off + k]? = some w0 ∧
        (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
        (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) →
      WatchSliceOk F_cur cv alen ar wstk lit off rem
  | _, 0, _ => .empty
  | off, rem + 1, h => by
    obtain ⟨w0, hp, hbin, hne, hlt, hent⟩ := h 0 (Nat.zero_lt_succ _)
    refine .bin (by simpa using hp) hbin hne hlt hent (fwd_watchSliceOk_of_forall fun k hk => ?_)
    have := h (k + 1) (Nat.succ_lt_succ hk)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private theorem fwd_denseWatchSliceOk_of_forall {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit : Nat} :
    ∀ {off rem : Nat},
      (∀ k < rem, ∃ w0, wstk[off + k]? = some w0 ∧
        (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
        (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) →
      DenseWatchSliceOk F_cur cv alen ar wstk lit off rem
  | _, 0, _ => .empty
  | off, rem + 1, h => by
    obtain ⟨w0, hp, hbin, hne, hlt, hent⟩ := h 0 (Nat.zero_lt_succ _)
    refine .bin (by simpa using hp) hbin hne hlt hent
      (fwd_denseWatchSliceOk_of_forall fun k hk => ?_)
    have := h (k + 1) (Nat.succ_lt_succ hk)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

/-- Canonical FrameCalc WP soundness proof for `kissat_forward_flush_large`. -/
public theorem kissat_forward_flush_large_wp (Γ : Env)
    (hFactorFlush : Γ.Has "kissat_factor_flush_large" factorFlushLargeSpec) :
    ∀ a m Q X, forwardFlushLargeSpec a m Q X →
      Func.wp Γ kissat_forward_flush_large_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, wvec, wstk, wsort, R, hok, hlay, hm, hQ⟩
  let vs : ArrVals :=
    (((ArrVals.empty.set .watch_vec wvec).set .watch_stk wstk).set .wsort wsort)
  have hb : WatchHdrBounds h :=
    { max_vars_lt := hok.max_vars_lt, wcap_lt := hok.wcap_lt,
      cur_vars_le := hok.cur_vars_le, wlen_le := hok.wlen_le }
  have hlen : ArrLensOk h watchPushArrs vs := by
    intro a ha
    simp only [watchPushArrs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact hok.wvec_len
    · exact hok.wstk_len
    · exact hok.wsort_len
  have hm_arr : (Eq (h.At hp) ⋆ ArrSet h watchPushArrs vs ⋆ R) m := by
    simp only [watchPushArrs, ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, vs, ArrVals.set]
    framecalc using hm
  unfold Func.wp kissat_forward_flush_large_body
  refine LeanQbe.T.wp_call_of_spec _ _
    (hFactorFlush (hp, ()) m Q X ⟨h, vs, R, hb, hlen, hlay, hm_arr, ?_⟩)
  intro wvec' wstk' wsort' wlen' wu' m' h' vs' hb' hlen' hlay' hfilt' hm'
  have hok' : FlushLargeOk ((h.set_wlen wlen').set_wusable wu') wvec' wstk' wsort' :=
    { max_vars_lt := hb'.max_vars_lt, wcap_lt := hb'.wcap_lt,
      cur_vars_le := hb'.cur_vars_le, wlen_le := hb'.wlen_le,
      wvec_len := hlen' .watch_vec (by decide),
      wstk_len := hlen' .watch_stk (by decide),
      wsort_len := hlen' .wsort (by decide) }
  have hnil' : ∀ l < 2 * h.cur_vars.toNat,
      Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l) = [] := by
    intro l hl
    refine arenaWatchLargePairs_eq_nil_of_bin fun k hk => ?_
    obtain ⟨w0, hw0, hbin, _, _⟩ := hfilt' l hl k hk
    simpa [hw0] using hbin
  have hmode' : ∀ (F_cur : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk →
      ModeWatchesInv F_cur h.cur_vars.toNat alen wlen'.toNat h.dense_mode ar wvec' wstk' := by
    intro F_cur alen ar hmw
    by_cases hdm : h.dense_mode = 0#64
    · simp only [ModeWatchesInv, hdm, ↓reduceIte] at hmw ⊢
      refine ⟨hlay', fun l hl => fwd_watchSliceOk_of_forall fun k hk => ?_⟩
      obtain ⟨w0, hw0, hbin, hne, k0, hk0, hw0_orig⟩ := hfilt' l hl k hk
      obtain ⟨hlt, hent⟩ := fwd_watchSliceOk_bin_mem (hmw.slices l hl) hk0 hw0_orig hbin
      exact ⟨w0, hw0, hbin, hne, hlt, hent⟩
    · simp only [ModeWatchesInv, hdm, ↓reduceIte] at hmw ⊢
      refine ⟨hlay', fun l hl => fwd_denseWatchSliceOk_of_forall fun k hk => ?_⟩
      obtain ⟨w0, hw0, hbin, hne, k0, hk0, hw0_orig⟩ := hfilt' l hl k hk
      obtain ⟨hlt, hent⟩ := fwd_denseWatchSliceOk_bin_mem (hmw.slices l hl) hk0 hw0_orig hbin
      exact ⟨w0, hw0, hbin, hne, hlt, hent⟩
  have hm_out : (Eq (((h.set_wlen wlen').set_wusable wu').At hp) ⋆
      array (t := i32) h.watch_vec wvec' ⋆ array (t := i32) h.watch_stk wstk' ⋆
      array (t := i32) h.wsort wsort' ⋆ R) m' := by
    dsimp only [h', vs', factorFlushHdr] at hm'
    simp only [watchPushArrs, ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, ArrVals.set] at hm'
    framecalc using hm'
  exact hQ wlen' wu' wvec' wstk' wsort' m' hok' hlay' hnil' hmode' hm_out

end LeanQbe.T.Examples.Kissat.Proofs.Forward
