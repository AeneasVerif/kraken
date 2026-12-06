/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_large_connected
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_factor_flush_large
public import LeanQbe.T.Examples.Kissat.Src.Collect
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Collect.FlushBinHelpers

/-!
# WP Soundness Proof for `kissat_flush_large_connected`
(`Proofs.Collect.kissat_flush_large_connected`)

Trivial forwarding proof: `Src.Collect.kissat_flush_large_connected_body` forwards to
`kissat_factor_flush_large`, whose universal binary-filter postcondition implies
`BinOnlyWatchesInv`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect

private theorem bv32_and_msb_zero {x : BitVec 32} (hx : x.toNat < 0x80000000) :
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

private theorem watchSliceOk_bin_mem {F_cur : List (List Nat)} {cv alen : Nat}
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
      have hnb2 : (cref &&& 0x80000000#32) = 0#32 := bv32_and_msb_zero hcref_lt
      rw [heq] at hbin; exact absurd hnb2 hbin
    | k + 2 =>
      exact ih (k0 := k) (by omega)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0)

private theorem denseWatchSliceOk_bin_mem {F_cur : List (List Nat)} {cv alen : Nat}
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
      have hnb2 : (cref &&& 0x80000000#32) = 0#32 := bv32_and_msb_zero hcref_lt
      rw [heq] at hbin; exact absurd hnb2 hbin
    | k + 2 =>
      exact ih (k0 := k) (by omega)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0)

private theorem binOnlyWatchSliceOk_of_forall {F_cur : List (List Nat)} {cv : Nat}
    {wstk : List (BitVec 32)} {lit : Nat} :
    ∀ {off rem : Nat},
      (∀ k < rem, ∃ w0, wstk[off + k]? = some w0 ∧
        (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
        (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) →
      BinOnlyWatchSliceOk F_cur cv wstk lit off rem
  | _, 0, _ => .empty
  | off, rem + 1, h => by
    obtain ⟨w0, hp, hbin, hne, hlt, hent⟩ := h 0 (Nat.zero_lt_succ _)
    refine .bin (by simpa using hp) hbin hne hlt hent (binOnlyWatchSliceOk_of_forall fun k hk => ?_)
    have := h (k + 1) (Nat.succ_lt_succ hk)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

public theorem kissat_flush_large_connected_wp (Γ : Env)
    (hFactorFlush : Γ.Has "kissat_factor_flush_large" factorFlushLargeSpec) :
    ∀ xs m Q X, flushLargeConnectedSpec xs m Q X →
      Func.wp Γ kissat_flush_large_connected_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, F_cur, alen, ar, vs, R, hb, hlen, hwat, hm0, hQ⟩
  unfold Func.wp kissat_flush_large_connected_body
  refine LeanQbe.T.wp_call_of_spec _ _
    (hFactorFlush (hp, ()) m0 Q X ⟨h, vs, R, hb, hlen, fb_modeWatchesInv_layout hwat, hm0, ?_⟩)
  intro wvec' wstk' wsort' wlen' wu' m' _ _ hb' hlen' hlay' hfilt' hm'
  refine hQ wvec' wstk' wsort' wlen' wu' m' hb' hlen' ⟨hlay', fun l hl => ?_⟩ hm'
  refine binOnlyWatchSliceOk_of_forall fun k hk => ?_
  obtain ⟨w0, hw0, hbin, hne, k0, hk0, hw0_orig⟩ := hfilt' l hl k hk
  have hmem : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [l, (w0 &&& 0x7FFFFFFF#32).toNat]) := by
    by_cases hdm : h.dense_mode = 0#64
    · simp only [ModeWatchesInv, hdm, ↓reduceIte] at hwat
      exact watchSliceOk_bin_mem (hwat.slices l hl) hk0 hw0_orig hbin
    · simp only [ModeWatchesInv, hdm, ↓reduceIte] at hwat
      exact denseWatchSliceOk_bin_mem (hwat.slices l hl) hk0 hw0_orig hbin
  exact ⟨w0, hw0, hbin, hne, hmem.1, hmem.2⟩

end LeanQbe.T.Examples.Kissat.Proofs.Collect
