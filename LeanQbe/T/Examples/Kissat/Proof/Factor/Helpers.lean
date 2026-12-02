/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Factor.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena1
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts4
import LeanQbe.T.Examples.Kissat.Proof.Clause.Helpers
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics1
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import Kraken.Mem
import Kraken.Separation

/-!
# Shared Proof Helpers for `Kissat.Proof.Factor`

Architecture-free (`0` legacy imports) BitVec, list, arena-block, dense-watch, and
`FidBvaMatrixInv` preservation helpers shared across `Proof/Factor/Wp*.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Factor

public section

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.C0Step LeanQbe.T.C0HeadStep
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Spec.FullBvaHeapHelpers
open LeanQbe.T.Examples.Kissat.Proof.Spec.FullBvaHeapScanHelpers
open LeanQbe.T.Examples.Kissat.Proof.Factor.Spec
open Kraken.Bedrock2.Test

/-! ## 1. BitVec & Arithmetic Helpers -/

theorem fid_bv64_32 (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (lt_trans (BitVec.isLt x) (by decide))

theorem fid_bv64_add1 {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

theorem fid_bv64_add2 {x : BitVec 64} (h : x.toNat + 2 < 2 ^ 64) :
    (x + 2#64).toNat = x.toNat + 2 := by
  rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt h]

theorem fid_bv32_add1 {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

theorem fid_bv64_trunc32 {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]

theorem fid_bv64_add3_u32 {p : BitVec 64} {k : BitVec 32}
    (h : p.toNat + 3 + k.toNat < 2 ^ 64) :
    (p + 3#64 + BitVec.setWidth 64 k).toNat = p.toNat + 3 + k.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_add, fid_bv64_32,
    show (3#64 : BitVec 64).toNat = 3 from rfl,
    Nat.mod_eq_of_lt (by omega : p.toNat + 3 < 2 ^ 64), Nat.mod_eq_of_lt h]

theorem fid_bv32_ne_sent {x : BitVec 32} (h : x.toNat < 2 ^ 31) : x ≠ 0xFFFFFFFF#32 :=
  fun he => by have := congrArg BitVec.toNat he; simp at this; omega

theorem fid_bv32_bin_flag_zero_of_lt {x : BitVec 32} (h : x.toNat < 2 ^ 31) :
    (x &&& 0x80000000#32) = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x80000000#32).toNat = 2 ^ 31 from rfl,
    show (0#32).toNat = 0 from rfl]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
  by_cases hk : k = 31
  · subst hk; simp [Nat.testBit_lt_two_pow h]
  · simp [Ne.symm hk]

theorem fid_bv32_garb_zero_of_and_480000 {x : BitVec 32}
    (h : (x &&& 0x00480000#32) = 0#32) : (x &&& 0x00080000#32) = 0#32 := by
  have h1 := congrArg (· &&& 0x00080000#32) h
  rw [BitVec.and_assoc, show (0x00480000#32 &&& 0x00080000#32) = 0x00080000#32 from rfl,
    BitVec.zero_and] at h1
  exact h1

theorem fid_bv32_garb_zero_of_and_02480000 {x : BitVec 32}
    (h : (x &&& 0x02480000#32) = 0#32) : (x &&& 0x00080000#32) = 0#32 := by
  have h1 := congrArg (· &&& 0x00080000#32) h
  rw [BitVec.and_assoc, show (0x02480000#32 &&& 0x00080000#32) = 0x00080000#32 from rfl,
    BitVec.zero_and] at h1
  exact h1

theorem fid_bv32_bvaq_zero_of_and_02480000 {x : BitVec 32}
    (h : (x &&& 0x02480000#32) = 0#32) : (x &&& 0x02000000#32) = 0#32 := by
  have h1 := congrArg (· &&& 0x02000000#32) h
  rw [BitVec.and_assoc, show (0x02480000#32 &&& 0x02000000#32) = 0x02000000#32 from rfl,
    BitVec.zero_and] at h1
  exact h1

theorem fid_bv32_and_7fff_lt (x : BitVec 32) :
    (x &&& (2147483647 : BitVec 32)).toNat < 2 ^ 31 := by
  rw [BitVec.toNat_and, show ((2147483647 : BitVec 32)).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

theorem bv32_sub1_ushr1 {p : BitVec 32} (h : 0 < p.toNat) :
    ((p - (1 : BitVec 32)) >>> (1 : BitVec 32)).toNat = (p.toNat - 1) / 2 := by
  simp [BitVec.toNat_ushiftRight, BitVec.toNat_sub, Nat.shiftRight_eq_div_pow]; omega

theorem bv32_shl1_add1 {p : BitVec 32} (h : p.toNat < 2 ^ 30) :
    ((p <<< (1 : BitVec 32)) + (1 : BitVec 32)).toNat = 2 * p.toNat + 1 := by
  simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem bv32_shl1_add2 {p : BitVec 32} (h : p.toNat < 2 ^ 30) :
    (((p <<< (1 : BitVec 32)) + (1 : BitVec 32)) + (1 : BitVec 32)).toNat = 2 * p.toNat + 2 := by
  simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem bv32_lshr1_nat (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 :=
  bv32_lshr_1 x

theorem s9_bv32_add1 {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 :=
  fid_bv32_add1 h

theorem s9_bv32_sub1 {x : BitVec 32} (h : 0 < x.toNat) :
    (x - 1#32).toNat = x.toNat - 1 := by
  have hle : (1#32 : BitVec 32).toNat ≤ x.toNat := h
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]; rfl

private theorem testBit_two_pow_pred : ∀ (n i : Nat), i < n →
    Nat.testBit (2 ^ n - 1) i = true
  | 0, _, hi => absurd hi (by omega)
  | n + 1, 0, _ => by
    rw [Nat.testBit_zero, decide_eq_true_eq, Nat.pow_succ]
    have := @Nat.one_le_two_pow n; omega
  | n + 1, i + 1, hi => by
    rw [Nat.testBit_succ]
    have hdiv : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by
      rw [Nat.pow_succ]; have := @Nat.one_le_two_pow n; omega
    rw [hdiv]; exact testBit_two_pow_pred n i (by omega)

theorem bv64_pack32_hi (hsz tl : BitVec 32) :
    BitVec.setWidth 32
      (((BitVec.setWidth 64 hsz <<< (32 : Nat)) ||| BitVec.setWidth 64 tl) >>> (32 : Nat)) =
    hsz := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 : ¬ (32 + i < 32) := by omega
  have h2 : 32 + i < 64 := by omega
  have h3 : i < 64 := by omega
  simp [hi, h1, h2, h3]

theorem bv64_pack32_lo (hsz tl : BitVec 32) :
    BitVec.setWidth 32
      (((BitVec.setWidth 64 hsz <<< (32 : Nat)) ||| BitVec.setWidth 64 tl) &&&
        (4294967295 : BitVec 64)) = tl := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 : i < 64 := by omega
  have htb : Nat.testBit 4294967295 i = true := testBit_two_pow_pred 32 i hi
  rw [show (4294967295 : BitVec 64) = BitVec.ofNat 64 4294967295 from rfl]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, h1, htb, decide_true,
    Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_or, Bool.and_true]

/-! ## 2. Arena, List, and Dense-Watch Helpers -/

theorem take_succ_filter_eq {l : List Nat} {i : Nat} {x : Nat} (hi : i < l.length) :
    (l.take (i + 1)).filter (· != x) =
      (l.take i).filter (· != x) ++ if l[i] != x then [l[i]] else [] := by
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.filter_cons, List.filter_nil]

theorem fullArenaClauseLitsCore_getElem {k : FullCoreState} {r j : Nat}
    (hj : j < fullArenaClauseSizeCore k r) (hb : r + 3 + j < k.arena.length) :
    (fullArenaClauseLitsCore k r)[j]? = some (k.arena[r + 3 + j]'hb).toNat := by
  unfold fullArenaClauseLitsCore
  rw [List.getElem?_map, List.getElem?_take_of_lt hj, List.getElem?_drop,
    List.getElem?_eq_getElem hb, Option.map_some]

theorem fullArenaClauseLitsCore_length {k : FullCoreState} {r : Nat}
    (hb : r + 3 + fullArenaClauseSizeCore k r ≤ k.arena.length) :
    (fullArenaClauseLitsCore k r).length = fullArenaClauseSizeCore k r := by
  unfold fullArenaClauseLitsCore; simp only [List.length_map, List.length_take, List.length_drop]
  omega

theorem fullArenaScanRefs_next_mem {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos r : Nat}, alen - pos ≤ fuel →
      r ∈ fullArenaScanRefs ar alen pos fuel →
      (fullArenaNextOff ar alen r = alen ∨ fullArenaNextOff ar alen r + 3 ≤ alen) →
      fullArenaNextOff ar alen r = alen ∨
        fullArenaNextOff ar alen r ∈ fullArenaScanRefs ar alen pos fuel
  | 0, _, _, _, hr, _ => by simp [fullArenaScanRefs] at hr
  | fuel + 1, pos, r, hfl, hr, hch => by
    unfold fullArenaScanRefs at hr ⊢
    split at hr
    · rename_i hle
      simp only [hle, ↓reduceIte, List.mem_cons] at hr ⊢
      have hnb := fullArenaNextOff_bounds (ar := ar) (alen := alen) (cref := pos) hle
      rcases hr with rfl | hrest
      · rcases hch with he | h3
        · exact Or.inl he
        · refine Or.inr (Or.inr ?_)
          cases fuel with
          | zero => omega
          | succ f' => simp [fullArenaScanRefs, h3]
      · rcases fullArenaScanRefs_next_mem (by omega) hrest hch with he | hm
        · exact Or.inl he
        · exact Or.inr (Or.inr hm)
    · simp at hr

theorem fullArenaClauseRefs_next_mem {c : FullCfg} {F_cur : List (List Nat)} {k : FullCoreState}
    (ha : FullArenaClausesInv c F_cur k) {r : Nat} (hr : r ∈ fullArenaClauseRefsCore k) :
    fullArenaNextOff k.arena k.arena_len r = k.arena_len ∨
      fullArenaNextOff k.arena k.arena_len r ∈ fullArenaClauseRefsCore k :=
  fullArenaScanRefs_next_mem (by omega) hr (ha.refs_wf r hr).2.2.2.2

theorem denseWatchSliceOk_step {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : DenseWatchSliceOk F_cur k lit p rem) (hpos : 0 < rem) :
    (∃ w0, k.wstk[p]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * k.cur_vars ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
      DenseWatchSliceOk F_cur k lit (p + 1) (rem - 1)) ∨
    (∃ w0 cr, 2 ≤ rem ∧ k.wstk[p]? = some w0 ∧ k.wstk[p + 1]? = some cr ∧
      (w0 &&& 0x80000000#32) = 0#32 ∧ 3 ≤ w0.toNat ∧ cr.toNat < 0x80000000 ∧
      cr.toNat ∈ fullArenaClauseRefsCore k ∧
      DenseWatchSliceOk F_cur k lit (p + 2) (rem - 2)) := by
  cases h with
  | empty => omega
  | @bin _ r w0 hp hf hne hlt hent hrest =>
    exact Or.inl ⟨w0, hp, hf, hne, hlt, hent, by simpa using hrest⟩
  | @occ _ r w0 cr hp hp1 hf hsz hlt hr hrest =>
    exact Or.inr ⟨w0, cr, by omega, hp, hp1, hf, hsz, hlt, hr, by simpa using hrest⟩

theorem bva_slice_bin_info {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : DenseWatchSliceOk F_cur k lit p rem)
    (hp_lt : 0 < rem) (hp_ws : p < k.wstk.length)
    (hflag : (k.wstk[p]'hp_ws &&& 0x80000000#32) ≠ 0#32) :
    let ot := k.wstk[p]'hp_ws &&& 0x7FFFFFFF#32
    ot.toNat < 2 * k.cur_vars ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, ot.toNat]) ∧
    DenseWatchSliceOk F_cur k lit (p + 1) (rem - 1) := by
  rcases denseWatchSliceOk_step h hp_lt with
    ⟨w0, hw0_some, _, _, hot_lt, hent, hrest⟩ | ⟨w0, _, _, hw0_some, _, hbin_eq, _, _, _, _⟩
  · have hw0_val : k.wstk[p]'hp_ws = w0 := by
      rw [List.getElem?_eq_getElem hp_ws] at hw0_some; exact Option.some.inj hw0_some
    rw [hw0_val]; exact ⟨hot_lt, hent, hrest⟩
  · have hw0_val : k.wstk[p]'hp_ws = w0 := by
      rw [List.getElem?_eq_getElem hp_ws] at hw0_some; exact Option.some.inj hw0_some
    exact absurd (hw0_val.symm ▸ hbin_eq) hflag

theorem bva_slice_occ_info {F_cur : List (List Nat)} {k : FullCoreState} {lit p rem : Nat}
    (h : DenseWatchSliceOk F_cur k lit p rem) (hp_lt : 0 < rem) (hp_ws : p < k.wstk.length)
    (hflag : (k.wstk[p]'hp_ws &&& 0x80000000#32) = 0#32) :
    2 ≤ rem ∧ DenseWatchSliceOk F_cur k lit (p + 2) (rem - 2) := by
  rcases denseWatchSliceOk_step h hp_lt with
    ⟨w0, hw0_some, hbin_ne, _, _, _, _⟩ | ⟨_, _, h2le, _, _, _, _, _, _, hrest⟩
  · have hw0_val : k.wstk[p]'hp_ws = w0 := by
      rw [List.getElem?_eq_getElem hp_ws] at hw0_some; exact Option.some.inj hw0_some
    exact absurd (hw0_val ▸ hflag) hbin_ne
  · exact ⟨h2le, hrest⟩

theorem fwd_slice_occ_info {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : DenseWatchSliceOk F_cur k lit p rem)
    (hp_lt : 0 < rem) (hp_ws : p < k.wstk.length) (hp1_ws : p + 1 < k.wstk.length)
    (hflag : (k.wstk[p]'hp_ws &&& 0x80000000#32) = 0#32) :
    2 ≤ rem ∧ (k.wstk[p + 1]'hp1_ws).toNat ∈ fullArenaClauseRefsCore k ∧
    DenseWatchSliceOk F_cur k lit (p + 2) (rem - 2) := by
  rcases denseWatchSliceOk_step h hp_lt with
    ⟨w0, hw0_some, hbin_ne, _, _, _, _⟩ | ⟨_, w1, h2le, _, hw1_some, _, _, _, hcr_mem, hrest⟩
  · have hw0_val : k.wstk[p]'hp_ws = w0 := by
      rw [List.getElem?_eq_getElem hp_ws] at hw0_some; exact Option.some.inj hw0_some
    exact absurd (hw0_val ▸ hflag) hbin_ne
  · have hw1_val : k.wstk[p + 1]'hp1_ws = w1 := by
      rw [List.getElem?_eq_getElem hp1_ws] at hw1_some; exact Option.some.inj hw1_some
    exact ⟨h2le, hw1_val ▸ hcr_mem, hrest⟩

theorem denseWatchSliceOk_relocate {F0 F1 : List (List Nat)} {k k' : FullCoreState}
    {lit p p' rem : Nat} (hF : (cnfOfClauses F1).Entails (cnfOfClauses F0))
    (hvars : k.cur_vars ≤ k'.cur_vars)
    (hsub : ∀ r ∈ fullArenaClauseRefsCore k, r ∈ fullArenaClauseRefsCore k')
    (hwstk : ∀ i < rem, k'.wstk[p' + i]? = k.wstk[p + i]?)
    (h : DenseWatchSliceOk F0 k lit p rem) : DenseWatchSliceOk F1 k' lit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hp hflag hne hlt hent _ ih =>
    refine .bin (by simpa using (hwstk 0 (by omega)).trans hp) hflag hne (by omega)
      (CNF.entails_clause_trans hF hent)
      (ih (p' := p' + 1) fun i hi => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hwstk (i + 1) (by omega))
  | @occ p rem w0 cref hp hp1 hflag hsz hlt href _ ih =>
    refine .occ (by simpa using (hwstk 0 (by omega)).trans hp)
      (by simpa using (hwstk 1 (by omega)).trans hp1) hflag hsz hlt (hsub _ href)
      (ih (p' := p' + 2) fun i hi => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hwstk (i + 2) (by omega))

theorem denseWatchSliceOk_append_occ {F_cur : List (List Nat)} {k k' : FullCoreState}
    {lit p p' rem : Nat} {w0 cref : BitVec 32}
    (hvars : k.cur_vars ≤ k'.cur_vars)
    (hsub : ∀ r ∈ fullArenaClauseRefsCore k, r ∈ fullArenaClauseRefsCore k')
    (hwstk : ∀ i < rem, k'.wstk[p' + i]? = k.wstk[p + i]?)
    (h : DenseWatchSliceOk F_cur k lit p rem)
    (hw0 : k'.wstk[p' + rem]? = some w0) (hw1 : k'.wstk[p' + rem + 1]? = some cref)
    (hflag : (w0 &&& 0x80000000#32) = 0#32) (hsz : 3 ≤ w0.toNat)
    (hlt : cref.toNat < 0x80000000) (href : cref.toNat ∈ fullArenaClauseRefsCore k') :
    DenseWatchSliceOk F_cur k' lit p' (rem + 2) := by
  induction h generalizing p' with
  | empty => exact .occ (by simpa using hw0) (by simpa using hw1) hflag hsz hlt href .empty
  | @bin p rem w hp hf hne hl he _ ih =>
    refine .bin (by simpa using (hwstk 0 (by omega)).trans hp) hf hne (by omega) he ?_
    exact ih (p' := p' + 1)
      (fun i hi => by simpa [show p' + 1 + i = p' + (i + 1) by omega,
        show p + 1 + i = p + (i + 1) by omega] using hwstk (i + 1) (by omega))
      (by simpa [show p' + 1 + rem = p' + (rem + 1) by omega] using hw0)
      (by simpa [show p' + 1 + rem + 1 = p' + (rem + 1) + 1 by omega] using hw1)
  | @occ p rem w cr hp hp1 hf hs hl hr _ ih =>
    refine .occ (by simpa using (hwstk 0 (by omega)).trans hp)
      (by simpa using (hwstk 1 (by omega)).trans hp1) hf hs hl (hsub _ hr) ?_
    exact ih (p' := p' + 2)
      (fun i hi => by simpa [show p' + 2 + i = p' + (i + 2) by omega,
        show p + 2 + i = p + (i + 2) by omega] using hwstk (i + 2) (by omega))
      (by simpa [show p' + 2 + rem = p' + (rem + 2) by omega] using hw0)
      (by simpa [show p' + 2 + rem + 1 = p' + (rem + 2) + 1 by omega] using hw1)

theorem fullWatchPush_preserves_denseWatchesInv {F_cur : List (List Nat)} {s s' : FullState}
    {lit w0 w1 : BitVec 32} {ok : Bool}
    (hw : DenseWatchesInv F_cur s.core) (hlay : WatchStackLayout s'.core)
    (hvars : s'.core.cur_vars = s.core.cur_vars)
    (hsub : ∀ r ∈ fullArenaClauseRefsCore s.core, r ∈ fullArenaClauseRefsCore s'.core)
    (hflag : (w0 &&& 0x80000000#32) = 0#32) (hsz : 3 ≤ w0.toNat)
    (hlt : w1.toNat < 0x80000000) (href : w1.toNat ∈ fullArenaClauseRefsCore s'.core)
    (hother : ∀ l < 2 * s.core.cur_vars, l ≠ lit.toNat →
      fullWatchSize s' l = fullWatchSize s l ∧
      ∀ i < fullWatchSize s l,
        s'.core.wstk[fullWatchOff s' l + i]? = s.core.wstk[fullWatchOff s l + i]?)
    (hok_true : ok = true →
      lit.toNat < 2 * s.core.cur_vars ∧
      fullWatchSize s' lit.toNat = fullWatchSize s lit.toNat + 2 ∧
      (∀ i < fullWatchSize s lit.toNat,
        s'.core.wstk[fullWatchOff s' lit.toNat + i]? =
          s.core.wstk[fullWatchOff s lit.toNat + i]?) ∧
      s'.core.wstk[fullWatchOff s' lit.toNat + fullWatchSize s lit.toNat]? = some w0 ∧
      s'.core.wstk[fullWatchOff s' lit.toNat + fullWatchSize s lit.toNat + 1]? = some w1)
    (hok_false : ok = false → lit.toNat < 2 * s.core.cur_vars →
      fullWatchSize s' lit.toNat = fullWatchSize s lit.toNat ∧
      ∀ i < fullWatchSize s lit.toNat,
        s'.core.wstk[fullWatchOff s' lit.toNat + i]? =
          s.core.wstk[fullWatchOff s lit.toNat + i]?) :
    DenseWatchesInv F_cur s'.core := by
  refine ⟨hlay, fun l hl => ?_⟩
  have hl0 : l < 2 * s.core.cur_vars := hvars ▸ hl
  have hent_refl : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
    rw [CNF.entails_def]; exact fun _ h => h
  by_cases hle : l = lit.toNat
  · subst hle
    cases ok with
    | false =>
      obtain ⟨hs, hslice⟩ := hok_false rfl hl0
      change DenseWatchSliceOk F_cur s'.core lit.toNat (fullWatchOff s' lit.toNat)
        (fullWatchSize s' lit.toNat)
      rw [hs]
      exact denseWatchSliceOk_relocate hent_refl (by omega) hsub hslice (hw.slices _ hl0)
    | true =>
      obtain ⟨_, hs, hpre, hw0, hw1⟩ := hok_true rfl
      change DenseWatchSliceOk F_cur s'.core lit.toNat (fullWatchOff s' lit.toNat)
        (fullWatchSize s' lit.toNat)
      rw [hs]
      exact denseWatchSliceOk_append_occ (by omega) hsub hpre (hw.slices _ hl0) hw0 hw1 hflag
        hsz hlt href
  · obtain ⟨hs, hslice⟩ := hother l hl0 hle
    change DenseWatchSliceOk F_cur s'.core l (fullWatchOff s' l) (fullWatchSize s' l)
    rw [hs]
    exact denseWatchSliceOk_relocate hent_refl (by omega) hsub hslice (hw.slices l hl0)

theorem m6_denseWatchesInv_of_w {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (h : FullDenseInvW c F0 F_cur s) : DenseWatchesInv F_cur s.core := by
  have := h.2.1.watches; unfold ModeWatchesInv at this; rwa [ite_eq_right h.2.2.2.2.2.2] at this

theorem m6_fullDenseInvW_of_watchPush_occ {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (h : FullDenseInvW c F0 F_cur s) {lit w0 w1 : BitVec 32} {ok : Bool}
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' : Nat} {wu' : BitVec 64}
    (hlen' : ({ s with
      core := { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
      scratch := { s.scratch with wsort := wsort' } } : FullState).LengthsOk c)
    (hlay' : WatchStackLayout
      { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' })
    (hflag : (w0 &&& 0x80000000#32) = 0#32) (hsz : 3 ≤ w0.toNat)
    (hlt : w1.toNat < 0x80000000) (href : w1.toNat ∈ fullArenaClauseRefs s)
    (hother : ∀ l < 2 * s.core.cur_vars, l ≠ lit.toNat →
      fullWatchSizeCore
        { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } l =
        fullWatchSize s l ∧
      ∀ i < fullWatchSize s l,
        wstk'[fullWatchOffCore
          { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } l + i]? =
        s.core.wstk[fullWatchOff s l + i]?)
    (hok_t : ok = true →
      lit.toNat < 2 * s.core.cur_vars ∧
      fullWatchSizeCore
        { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } lit.toNat =
        fullWatchSize s lit.toNat + 2 ∧
      (∀ i < fullWatchSize s lit.toNat,
        wstk'[fullWatchOffCore
          { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
          lit.toNat + i]? = s.core.wstk[fullWatchOff s lit.toNat + i]?) ∧
      wstk'[fullWatchOffCore
        { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
        lit.toNat + fullWatchSize s lit.toNat]? = some w0 ∧
      wstk'[fullWatchOffCore
        { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
        lit.toNat + fullWatchSize s lit.toNat + 1]? = some w1)
    (hok_f : ok = false → lit.toNat < 2 * s.core.cur_vars →
      fullWatchSizeCore
        { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } lit.toNat =
        fullWatchSize s lit.toNat ∧
      ∀ i < fullWatchSize s lit.toNat,
        wstk'[fullWatchOffCore
          { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
          lit.toNat + i]? = s.core.wstk[fullWatchOff s lit.toNat + i]?) :
    FullDenseInvW c F0 F_cur
      { s with
        core := { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
        scratch := { s.scratch with wsort := wsort' } } := by
  let s' : FullState :=
    { s with
      core := { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
      scratch := { s.scratch with wsort := wsort' } }
  have hdm := h.2.2.2.2.2.2
  have hdw : DenseWatchesInv F_cur s.core := m6_denseWatchesInv_of_w h
  have hdw' := fullWatchPush_preserves_denseWatchesInv (s := s) (s' := s') (ok := ok)
    hdw hlay' rfl (fun _ hr => hr) hflag hsz hlt href hother hok_t hok_f
  have hw' : FullWitnessInv c F0 F_cur s'.core :=
    { h.2.1 with
      arena := { h.2.1.arena with len_ok := h.2.1.arena.len_ok }
      watches := by unfold ModeWatchesInv; rw [ite_eq_right hdm]; exact hdw'
      bcp_ok := h.2.1.bcp_ok.with_wstk rfl rfl rfl rfl (fun hz => absurd hz hdm) }
  exact ⟨hlen', hw', h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, hdm⟩

/-! ## 3. Shared Dynamic-Matrix Congruence & State Mutators -/

theorem fidBvaRowEntryOk_congr {F_cur : List (List Nat)} {s s' : FullState}
    {fr : Nat} {w : BitVec 32} {res : List Nat} (hcv : s'.core.cur_vars = s.core.cur_vars)
    (har : s'.core.arena = s.core.arena) (hal : s'.core.arena_len = s.core.arena_len)
    (h : FidBvaRowEntryOk F_cur s fr w res) : FidBvaRowEntryOk F_cur s' fr w res := by
  unfold FidBvaRowEntryOk at h ⊢
  by_cases hbin : (w &&& 0x80000000#32) ≠ 0#32
  · rw [ite_eq_left hbin] at h ⊢; rwa [hcv]
  · rw [ite_eq_right hbin] at h ⊢
    simp only [fullArenaClauseRefs, fullArenaClauseGarb, fullArenaClauseSize,
      fullArenaClauseLits, fullArenaClauseRefsCore, fullArenaClauseGarbCore,
      fullArenaClauseSizeCore, fullArenaClauseLitsCore, fullArenaHdrCore, har, hal] at h ⊢
    exact h

theorem fidBvaMatrixInv_congr {c : FullCfg} {F_cur : List (List Nat)} {s s' : FullState}
    {step bump : Nat} (hcv : s'.core.cur_vars = s.core.cur_vars)
    (har : s'.core.arena = s.core.arena) (hal : s'.core.arena_len = s.core.arena_len)
    (hsb : s'.scratch.scratch_buf = s.scratch.scratch_buf)
    (h : FidBvaMatrixInv c F_cur s step bump) : FidBvaMatrixInv c F_cur s' step bump := by
  rcases h with ⟨hsc, hs1, hss, hb1, hb2, hrows⟩
  refine ⟨hsc, hs1, hss, hb1, hb2, fun r hr => ?_⟩
  rcases hrows r hr with ⟨hfr, hro1, hq2, hro2, hpo, hm⟩
  refine ⟨by rw [hsb, hcv]; exact hfr, by rw [hsb]; exact hro1, by rw [hsb]; exact hq2,
    by rw [hsb]; exact hro2, by intro hr0; rw [hsb]; exact hpo hr0, fun m hm_lt => ?_⟩
  rw [hsb] at hm_lt
  rcases hm m hm_lt with ⟨res, hres_lt, hres_nd, hok, hent, hpar⟩
  refine ⟨res, fun x hx => by rw [hcv]; exact hres_lt x hx, hres_nd, ?_, ?_, ?_⟩
  · rw [hsb]; exact fidBvaRowEntryOk_congr hcv har hal hok
  · intro t ht; rw [hsb]; exact hent t ht
  · intro hr0; rw [hsb]; obtain ⟨hpi, hpok⟩ := hpar hr0
    exact ⟨hpi, fidBvaRowEntryOk_congr hcv har hal hpok⟩

theorem fullDenseInvW_set_scr_arrs {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (h : FullDenseInvW c F0 F_cur s)
    {tm ws1 ws2 : List (BitVec 32)}
    (htm : tm.length = 2 * c.max_vars) (hws1 : ws1.length = 2 * c.max_vars)
    (hws2 : ws2.length = 2 * c.max_vars) :
    FullDenseInvW c F0 F_cur
      { s with
        scratch :=
          { s.scratch with tarjan_mark := tm, work_stk1 := ws1, work_stk2 := ws2 } } :=
  ⟨⟨h.1.core_ok, { h.1.scratch_ok with
      tarjan_mark_len := htm, work_stk1_len := hws1, work_stk2_len := hws2 }⟩,
   h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem fullDenseInvW_set_repr {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (h : FullDenseInvW c F0 F_cur s) {rp : List (BitVec 32)}
      (hrp : rp.length = 2 * c.max_vars) :
    FullDenseInvW c F0 F_cur { s with core := { s.core with repr := rp } } :=
  fullDenseInv_with_core_aux (tc' := s.core.tmp_cnt) (tl' := s.core.tmp_len) (sc' := s.scratch)
    h hrp h.1.core_ok.min_clr_len_arr h.1.core_ok.tmp_len_arr h.1.core_ok.flags_len
    h.1.core_ok.tmp_len_le h.1.scratch_ok rfl rfl

theorem fullDenseInvW_set_oom {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (h : FullDenseInvW c F0 F_cur s) (oom' : BitVec 64) :
    FullDenseInvW c F0 F_cur { s with core := { s.core with oom := oom' } } :=
  ⟨⟨{ h.1.core_ok with arena_len_le := h.1.core_ok.arena_len_le }, h.1.scratch_ok⟩,
   { h.2.1 with arena := { h.2.1.arena with len_ok := h.2.1.arena.len_ok }
                watches := h.2.1.watches.with_wstk rfl rfl rfl rfl rfl (fun _ hr => hr)
                bcp_ok := h.2.1.bcp_ok.with_eq rfl rfl rfl rfl rfl rfl
                  (fun hd => absurd hd h.2.2.2.2.2.2) },
   h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Bit-2 `lit_mark` restoration invariant over literals `ar[qw + 3 + lo ..< qw + 3 + hi)`. -/
@[expose] def LmBit2Inv (c : FullCfg) (ar : List (BitVec 32)) (lm0 : List (BitVec 8))
    (qw lo hi : Nat) (lm : List (BitVec 8)) : Prop :=
  lm.length = 2 * c.max_vars ∧
  ∀ l < 2 * c.max_vars, lm[l]? = lm0[l]? ∨
    (∃ k, lo ≤ k ∧ k < hi ∧ (ar[qw + 3 + k]?.getD 0#32).toNat = l ∧
      lm[l]? = some (lm0[l]?.getD 0#8 ||| 2#8))

theorem lmBit2Inv_init {c : FullCfg} {ar : List (BitVec 32)} {lm0 : List (BitVec 8)}
    {qw : Nat} (hlm0 : lm0.length = 2 * c.max_vars) : LmBit2Inv c ar lm0 qw 0 0 lm0 :=
  ⟨hlm0, fun _ _ => Or.inl rfl⟩

theorem lmBit2Inv_skip {c : FullCfg} {ar : List (BitVec 32)} {lm0 lm : List (BitVec 8)}
    {qw j : Nat} (h : LmBit2Inv c ar lm0 qw 0 j lm) : LmBit2Inv c ar lm0 qw 0 (j + 1) lm :=
  ⟨h.1, fun l hl => by
    rcases h.2 l hl with heq | ⟨k, h0, hk, har, hset⟩
    · exact Or.inl heq
    · exact Or.inr ⟨k, h0, by omega, har, hset⟩⟩

theorem lmBit2Inv_or2 {c : FullCfg} {ar : List (BitVec 32)} {lm0 lm : List (BitVec 8)}
    {qw j : Nat} (_hlm0 : lm0.length = 2 * c.max_vars) (h : LmBit2Inv c ar lm0 qw 0 j lm)
    (hj_ar : qw + 3 + j < ar.length)
    (hl_lt : (ar[qw + 3 + j]'hj_ar).toNat < 2 * c.max_vars) :
    let l := (ar[qw + 3 + j]'hj_ar).toNat
    LmBit2Inv c ar lm0 qw 0 (j + 1) (lm.set l ((lm[l]'(by rw [h.1]; exact hl_lt)) ||| 2#8)) := by
  obtain ⟨hlm, hall⟩ := h
  intro l
  refine ⟨by simp [hlm], fun i hi => ?_⟩
  by_cases hil : i = l
  · subst hil
    refine Or.inr ⟨j, Nat.zero_le _, by omega,
      by rw [List.getElem?_eq_getElem hj_ar, Option.getD_some], ?_⟩
    rw [List.getElem?_set_self (by omega)]
    rcases hall l hl_lt with heq | ⟨_, _, _, _, hset⟩
    · have : lm[l]'(by omega) = lm0[l]?.getD 0#8 := by
        rw [← heq, List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [this]
    · rw [List.getElem?_eq_getElem (by omega)] at hset
      rw [Option.some.inj hset, bv8_or2_idem]
  · rw [List.getElem?_set_ne (Ne.symm hil)]
    rcases hall i hi with heq | ⟨k, h0, hk, har, hset⟩
    · exact Or.inl heq
    · exact Or.inr ⟨k, h0, by omega, har, hset⟩

theorem lmBit2Inv_clear_step {c : FullCfg} {ar : List (BitVec 32)}
    {lm0 lm : List (BitVec 8)}
    {qw j csz : Nat} (hlm0 : lm0.length = 2 * c.max_vars)
    (hlm0_b1 : ∀ l < 2 * c.max_vars, (lm0[l]?.getD 0#8 &&& 2#8) = 0#8)
    (h : LmBit2Inv c ar lm0 qw j csz lm) (hj : j < csz) (hj_ar : qw + 3 + j < ar.length)
    (hl_lt : (ar[qw + 3 + j]'hj_ar).toNat < 2 * c.max_vars) :
    let cj := (ar[qw + 3 + j]'hj_ar).toNat
    LmBit2Inv c ar lm0 qw (j + 1) csz
      (lm.set cj ((lm[cj]'(by rw [h.1]; exact hl_lt)) &&& 0xFD#8)) := by
  obtain ⟨hlm, hall⟩ := h
  intro cj
  have hcj_eq : (ar[qw + 3 + j]?.getD 0#32).toNat = cj := by
    rw [List.getElem?_eq_getElem hj_ar, Option.getD_some]
  have hclr : ((lm[cj]'(by omega)) &&& 0xFD#8) = lm0[cj]?.getD 0#8 := by
    apply bv8_clear_bit1_eq_of_or2 (hlm0_b1 cj hl_lt)
    rcases hall cj hl_lt with heq | ⟨_, _, _, _, hset⟩
    · left; rw [← heq, List.getElem?_eq_getElem (by omega), Option.getD_some]
    · right; rw [List.getElem?_eq_getElem (by omega)] at hset; exact Option.some.inj hset
  refine ⟨by simp [hlm], fun i hi => ?_⟩
  by_cases hic : i = cj
  · subst hic; left
    rw [List.getElem?_set_self (by omega), hclr,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  · rw [List.getElem?_set_ne (Ne.symm hic)]
    rcases hall i hi with heq | ⟨k, hk1, hk2, har, hset⟩
    · exact Or.inl heq
    · have hkne : k ≠ j := fun h => by subst h; rw [hcj_eq] at har; exact hic har.symm
      exact Or.inr ⟨k, by omega, hk2, har, hset⟩

theorem lmBit2Inv_done {c : FullCfg} {ar : List (BitVec 32)} {lm0 lm : List (BitVec 8)}
    {qw csz : Nat} (hlm0 : lm0.length = 2 * c.max_vars)
    (h : LmBit2Inv c ar lm0 qw csz csz lm) : lm = lm0 := by
  apply list_eq_of_getElem?_eq (by rw [h.1, hlm0])
  intro i hi
  rcases h.2 i (by omega) with heq | ⟨k, hk1, hk2, _⟩
  · exact heq
  · omega

theorem lmBit2Inv_preserves_bit0 {c : FullCfg} {ar : List (BitVec 32)}
    {lm0 lm : List (BitVec 8)} {qw lo hi : Nat} (h : LmBit2Inv c ar lm0 qw lo hi lm)
    {l : Nat} (hl : l < 2 * c.max_vars) :
    (lm[l]?.getD 0#8 &&& 1#8) = (lm0[l]?.getD 0#8 &&& 1#8) := by
  rcases h.2 l hl with heq | ⟨_, _, _, _, hset⟩
  · rw [heq]
  · rw [hset, Option.getD_some, bv8_or2_and_bit0]

theorem lmBit2Inv_preserves_bit2 {c : FullCfg} {ar : List (BitVec 32)}
    {lm0 lm : List (BitVec 8)} {qw lo hi : Nat} (h : LmBit2Inv c ar lm0 qw lo hi lm)
    {l : Nat} (hl : l < 2 * c.max_vars) :
    (lm[l]?.getD 0#8 &&& 4#8) = (lm0[l]?.getD 0#8 &&& 4#8) := by
  rcases h.2 l hl with heq | ⟨_, _, _, _, hset⟩
  · rw [heq]
  · rw [hset, Option.getD_some, bv8_or2_and_bit2]

/-! ## 4. Factor-Local 1-Word Watch & `FullFactorInvW` Helpers (`OPT-B9a`) -/

theorem factorWatchSliceOk_step {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : FactorWatchSliceOk F_cur k lit p rem) (hpos : 0 < rem) :
    (∃ w0, k.wstk[p]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * k.cur_vars ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
      FactorWatchSliceOk F_cur k lit (p + 1) (rem - 1)) ∨
    (∃ cr, k.wstk[p]? = some cr ∧ (cr &&& 0x80000000#32) = 0#32 ∧ cr.toNat < 0x80000000 ∧
      cr.toNat ∈ fullArenaClauseRefsCore k ∧
      FactorWatchSliceOk F_cur k lit (p + 1) (rem - 1)) := by
  cases h with
  | empty => omega
  | @bin _ r w0 hp hf hne hlt hent hrest =>
    exact Or.inl ⟨w0, hp, hf, hne, hlt, hent, by simpa using hrest⟩
  | @occ _ r cr hp hf hlt hr hrest =>
    exact Or.inr ⟨cr, hp, hf, hlt, hr, by simpa using hrest⟩

theorem bva_factor_bin_info {F_cur : List (List Nat)} {k : FullCoreState}
    {lit p rem : Nat} (h : FactorWatchSliceOk F_cur k lit p rem)
    (hp_lt : 0 < rem) (hp_ws : p < k.wstk.length)
    (hflag : (k.wstk[p]'hp_ws &&& 0x80000000#32) ≠ 0#32) :
    let ot := k.wstk[p]'hp_ws &&& 0x7FFFFFFF#32
    ot.toNat < 2 * k.cur_vars ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, ot.toNat]) ∧
    FactorWatchSliceOk F_cur k lit (p + 1) (rem - 1) := by
  rcases factorWatchSliceOk_step h hp_lt with
    ⟨w0, hw0_some, _, _, hot_lt, hent, hrest⟩ | ⟨cr, hw0_some, hbin_eq, _, _, _⟩
  · have hw0_val : k.wstk[p]'hp_ws = w0 := by
      rw [List.getElem?_eq_getElem hp_ws] at hw0_some; exact Option.some.inj hw0_some
    rw [hw0_val]; exact ⟨hot_lt, hent, hrest⟩
  · have hw0_val : k.wstk[p]'hp_ws = cr := by
      rw [List.getElem?_eq_getElem hp_ws] at hw0_some; exact Option.some.inj hw0_some
    exact absurd (hw0_val.symm ▸ hbin_eq) hflag

theorem bva_factor_occ_info {F_cur : List (List Nat)} {k : FullCoreState} {lit p rem : Nat}
    (h : FactorWatchSliceOk F_cur k lit p rem) (hp_lt : 0 < rem) (hp_ws : p < k.wstk.length)
    (hflag : (k.wstk[p]'hp_ws &&& 0x80000000#32) = 0#32) :
    (k.wstk[p]'hp_ws).toNat ∈ fullArenaClauseRefsCore k ∧
    FactorWatchSliceOk F_cur k lit (p + 1) (rem - 1) := by
  rcases factorWatchSliceOk_step h hp_lt with
    ⟨w0, hw0_some, hbin_ne, _, _, _, _⟩ | ⟨cr, hw0_some, _, _, hcr_mem, hrest⟩
  · have hw0_val : k.wstk[p]'hp_ws = w0 := by
      rw [List.getElem?_eq_getElem hp_ws] at hw0_some; exact Option.some.inj hw0_some
    exact absurd (hw0_val ▸ hflag) hbin_ne
  · have hw0_val : k.wstk[p]'hp_ws = cr := by
      rw [List.getElem?_eq_getElem hp_ws] at hw0_some; exact Option.some.inj hw0_some
    exact ⟨hw0_val ▸ hcr_mem, hrest⟩

theorem factorWatchSliceOk_relocate {F0 F1 : List (List Nat)} {k k' : FullCoreState}
    {lit p p' rem : Nat} (hF : (cnfOfClauses F1).Entails (cnfOfClauses F0))
    (hvars : k.cur_vars ≤ k'.cur_vars)
    (hsub : ∀ r ∈ fullArenaClauseRefsCore k, r ∈ fullArenaClauseRefsCore k')
    (hwstk : ∀ i < rem, k'.wstk[p' + i]? = k.wstk[p + i]?)
    (h : FactorWatchSliceOk F0 k lit p rem) : FactorWatchSliceOk F1 k' lit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hp hflag hne hlt hent _ ih =>
    refine .bin (by simpa using (hwstk 0 (by omega)).trans hp) hflag hne (by omega)
      (CNF.entails_clause_trans hF hent)
      (ih (p' := p' + 1) fun i hi => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hwstk (i + 1) (by omega))
  | @occ p rem cref hp hflag hlt href _ ih =>
    refine .occ (by simpa using (hwstk 0 (by omega)).trans hp) hflag hlt (hsub _ href)
      (ih (p' := p' + 1) fun i hi => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hwstk (i + 1) (by omega))

theorem factorWatchSliceOk_append_occ {F_cur : List (List Nat)} {k k' : FullCoreState}
    {lit p p' rem : Nat} {cref : BitVec 32}
    (hvars : k.cur_vars ≤ k'.cur_vars)
    (hsub : ∀ r ∈ fullArenaClauseRefsCore k, r ∈ fullArenaClauseRefsCore k')
    (hwstk : ∀ i < rem, k'.wstk[p' + i]? = k.wstk[p + i]?)
    (h : FactorWatchSliceOk F_cur k lit p rem)
    (hw0 : k'.wstk[p' + rem]? = some cref) (hflag : (cref &&& 0x80000000#32) = 0#32)
    (hlt : cref.toNat < 0x80000000) (href : cref.toNat ∈ fullArenaClauseRefsCore k') :
    FactorWatchSliceOk F_cur k' lit p' (rem + 1) := by
  induction h generalizing p' with
  | empty => exact .occ (by simpa using hw0) hflag hlt href .empty
  | @bin p rem w hp hf hne hl he _ ih =>
    refine .bin (by simpa using (hwstk 0 (by omega)).trans hp) hf hne (by omega) he ?_
    exact ih (p' := p' + 1)
      (fun i hi => by simpa [show p' + 1 + i = p' + (i + 1) by omega,
        show p + 1 + i = p + (i + 1) by omega] using hwstk (i + 1) (by omega))
      (by simpa [show p' + 1 + rem = p' + (rem + 1) by omega] using hw0)
  | @occ p rem cr hp hf hl hr _ ih =>
    refine .occ (by simpa using (hwstk 0 (by omega)).trans hp) hf hl (hsub _ hr) ?_
    exact ih (p' := p' + 1)
      (fun i hi => by simpa [show p' + 1 + i = p' + (i + 1) by omega,
        show p + 1 + i = p + (i + 1) by omega] using hwstk (i + 1) (by omega))
      (by simpa [show p' + 1 + rem = p' + (rem + 1) by omega] using hw0)

theorem factorWatchSliceOk_append_bin {F_cur : List (List Nat)} {k k' : FullCoreState}
    {lit p p' rem : Nat} {w0 : BitVec 32}
    (hvars : k.cur_vars ≤ k'.cur_vars)
    (hsub : ∀ r ∈ fullArenaClauseRefsCore k, r ∈ fullArenaClauseRefsCore k')
    (hwstk : ∀ i < rem, k'.wstk[p' + i]? = k.wstk[p + i]?)
    (h : FactorWatchSliceOk F_cur k lit p rem)
    (hw0 : k'.wstk[p' + rem]? = some w0) (hflag : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hne : w0 ≠ 0xFFFFFFFF#32) (hot : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * k'.cur_vars)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    FactorWatchSliceOk F_cur k' lit p' (rem + 1) := by
  induction h generalizing p' with
  | empty => exact .bin (by simpa using hw0) hflag hne hot hent .empty
  | @bin p rem w hp hf hne1 hl he _ ih =>
    refine .bin (by simpa using (hwstk 0 (by omega)).trans hp) hf hne1 (by omega) he ?_
    exact ih (p' := p' + 1)
      (fun i hi => by simpa [show p' + 1 + i = p' + (i + 1) by omega,
        show p + 1 + i = p + (i + 1) by omega] using hwstk (i + 1) (by omega))
      (by simpa [show p' + 1 + rem = p' + (rem + 1) by omega] using hw0)
  | @occ p rem cr hp hf hl hr _ ih =>
    refine .occ (by simpa using (hwstk 0 (by omega)).trans hp) hf hl (hsub _ hr) ?_
    exact ih (p' := p' + 1)
      (fun i hi => by simpa [show p' + 1 + i = p' + (i + 1) by omega,
        show p + 1 + i = p + (i + 1) by omega] using hwstk (i + 1) (by omega))
      (by simpa [show p' + 1 + rem = p' + (rem + 1) by omega] using hw0)

theorem fullWatchPush_preserves_factorWatchesInv_occ {F_cur : List (List Nat)} {s s' : FullState}
    {lit cref : BitVec 32} {ok : Bool}
    (hw : FactorWatchesInv F_cur s.core) (hlay : WatchStackLayout s'.core)
    (hvars : s'.core.cur_vars = s.core.cur_vars)
    (hsub : ∀ r ∈ fullArenaClauseRefsCore s.core, r ∈ fullArenaClauseRefsCore s'.core)
    (hflag : (cref &&& 0x80000000#32) = 0#32) (hlt : cref.toNat < 0x80000000)
    (href : cref.toNat ∈ fullArenaClauseRefsCore s'.core)
    (hother : ∀ l < 2 * s.core.cur_vars, l ≠ lit.toNat →
      fullWatchSize s' l = fullWatchSize s l ∧
      ∀ i < fullWatchSize s l,
        s'.core.wstk[fullWatchOff s' l + i]? = s.core.wstk[fullWatchOff s l + i]?)
    (hok_true : ok = true →
      lit.toNat < 2 * s.core.cur_vars ∧
      fullWatchSize s' lit.toNat = fullWatchSize s lit.toNat + 1 ∧
      (∀ i < fullWatchSize s lit.toNat,
        s'.core.wstk[fullWatchOff s' lit.toNat + i]? =
          s.core.wstk[fullWatchOff s lit.toNat + i]?) ∧
      s'.core.wstk[fullWatchOff s' lit.toNat + fullWatchSize s lit.toNat]? = some cref)
    (hok_false : ok = false → lit.toNat < 2 * s.core.cur_vars →
      fullWatchSize s' lit.toNat = fullWatchSize s lit.toNat ∧
      ∀ i < fullWatchSize s lit.toNat,
        s'.core.wstk[fullWatchOff s' lit.toNat + i]? =
          s.core.wstk[fullWatchOff s lit.toNat + i]?) :
    FactorWatchesInv F_cur s'.core := by
  refine ⟨hlay, fun l hl => ?_⟩
  have hl0 : l < 2 * s.core.cur_vars := hvars ▸ hl
  have hent_refl : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) :=
    CNF.entails_refl (cnfOfClauses F_cur)
  by_cases hle : l = lit.toNat
  · subst hle
    cases ok with
    | false =>
      obtain ⟨hs, hslice⟩ := hok_false rfl hl0
      change FactorWatchSliceOk F_cur s'.core lit.toNat (fullWatchOff s' lit.toNat)
        (fullWatchSize s' lit.toNat)
      rw [hs]
      exact factorWatchSliceOk_relocate hent_refl (by omega) hsub hslice (hw.slices _ hl0)
    | true =>
      obtain ⟨_, hs, hpre, hw0⟩ := hok_true rfl
      change FactorWatchSliceOk F_cur s'.core lit.toNat (fullWatchOff s' lit.toNat)
        (fullWatchSize s' lit.toNat)
      rw [hs]
      exact factorWatchSliceOk_append_occ (by omega) hsub hpre (hw.slices _ hl0) hw0 hflag hlt href
  · obtain ⟨hs, hslice⟩ := hother l hl0 hle
    change FactorWatchSliceOk F_cur s'.core l (fullWatchOff s' l) (fullWatchSize s' l)
    rw [hs]
    exact factorWatchSliceOk_relocate hent_refl (by omega) hsub hslice (hw.slices l hl0)

theorem fullWatchPush_preserves_factorWatchesInv_bin {F_cur : List (List Nat)} {s s' : FullState}
    {lit w0 : BitVec 32} {ok : Bool}
    (hw : FactorWatchesInv F_cur s.core) (hlay : WatchStackLayout s'.core)
    (hvars : s'.core.cur_vars = s.core.cur_vars)
    (hsub : ∀ r ∈ fullArenaClauseRefsCore s.core, r ∈ fullArenaClauseRefsCore s'.core)
    (hbin : ok = true → (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * s'.core.cur_vars ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lit.toNat, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hother : ∀ l < 2 * s.core.cur_vars, l ≠ lit.toNat →
      fullWatchSize s' l = fullWatchSize s l ∧
      ∀ i < fullWatchSize s l,
        s'.core.wstk[fullWatchOff s' l + i]? = s.core.wstk[fullWatchOff s l + i]?)
    (hok_true : ok = true →
      lit.toNat < 2 * s.core.cur_vars ∧
      fullWatchSize s' lit.toNat = fullWatchSize s lit.toNat + 1 ∧
      (∀ i < fullWatchSize s lit.toNat,
        s'.core.wstk[fullWatchOff s' lit.toNat + i]? =
          s.core.wstk[fullWatchOff s lit.toNat + i]?) ∧
      s'.core.wstk[fullWatchOff s' lit.toNat + fullWatchSize s lit.toNat]? = some w0)
    (hok_false : ok = false → lit.toNat < 2 * s.core.cur_vars →
      fullWatchSize s' lit.toNat = fullWatchSize s lit.toNat ∧
      ∀ i < fullWatchSize s lit.toNat,
        s'.core.wstk[fullWatchOff s' lit.toNat + i]? =
          s.core.wstk[fullWatchOff s lit.toNat + i]?) :
    FactorWatchesInv F_cur s'.core := by
  refine ⟨hlay, fun l hl => ?_⟩
  have hl0 : l < 2 * s.core.cur_vars := hvars ▸ hl
  have hent_refl : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) :=
    CNF.entails_refl (cnfOfClauses F_cur)
  by_cases hle : l = lit.toNat
  · subst hle
    cases ok with
    | false =>
      obtain ⟨hs, hslice⟩ := hok_false rfl hl0
      change FactorWatchSliceOk F_cur s'.core lit.toNat (fullWatchOff s' lit.toNat)
        (fullWatchSize s' lit.toNat)
      rw [hs]
      exact factorWatchSliceOk_relocate hent_refl (by omega) hsub hslice (hw.slices _ hl0)
    | true =>
      obtain ⟨_, hs, hpre, hw0⟩ := hok_true rfl
      obtain ⟨hflag, hne, hot, hent⟩ := hbin rfl
      change FactorWatchSliceOk F_cur s'.core lit.toNat (fullWatchOff s' lit.toNat)
        (fullWatchSize s' lit.toNat)
      rw [hs]
      exact factorWatchSliceOk_append_bin (by omega) hsub hpre (hw.slices _ hl0) hw0
        hflag hne hot hent
  · obtain ⟨hs, hslice⟩ := hother l hl0 hle
    change FactorWatchSliceOk F_cur s'.core l (fullWatchOff s' l) (fullWatchSize s' l)
    rw [hs]
    exact factorWatchSliceOk_relocate hent_refl (by omega) hsub hslice (hw.slices l hl0)

private def zeroWatchesCore (c : FullCfg) (dm : BitVec 64) (k : FullCoreState) : FullCoreState :=
  { k with
    dense_mode := dm
    wvec := List.replicate (4 * c.max_vars) 0#32
    wstk := List.replicate c.wcap 0xFFFFFFFF#32
    wlen := 0 }

private theorem zeroWatches_lengthsOk {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (dm : BitVec 64) :
    ({ s with core := zeroWatchesCore c dm s.core } : FullState).LengthsOk c :=
  ⟨{ hlen.core_ok with
     wvec_len := by simp [zeroWatchesCore]
     wstk_len_arr := by simp [zeroWatchesCore]
     wlen_le := by simp [zeroWatchesCore] },
   hlen.scratch_ok⟩

private theorem zeroWatches_modeWatchesInv (c : FullCfg) (dm : BitVec 64)
    (F_cur : List (List Nat)) (k : FullCoreState) :
    ModeWatchesInv F_cur (zeroWatchesCore c dm k) := by
  have hsz_zero : ∀ l, fullWatchSizeCore (zeroWatchesCore c dm k) l = 0 := fun l => by
    unfold fullWatchSizeCore zeroWatchesCore
    by_cases hlt : 2 * l + 1 < 4 * c.max_vars
    · simp [hlt]
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl
  by_cases hc : dm = 0#64
  · simp only [ModeWatchesInv, zeroWatchesCore, hc, ↓reduceIte]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro l _; change fullWatchOffCore (zeroWatchesCore c 0#64 k) l +
        fullWatchSizeCore (zeroWatchesCore c 0#64 k) l ≤ 0
      have hz := hsz_zero l; rw [hc] at hz; rw [hz]
      unfold fullWatchOffCore zeroWatchesCore
      by_cases hlt : 2 * l < 4 * c.max_vars
      · simp [hlt]
      · rw [List.getElem?_eq_none (by simp; omega)]; simp
    · intro l _ hpos
      change 0 < fullWatchSizeCore (zeroWatchesCore c 0#64 k) l at hpos
      have hz := hsz_zero l; rw [hc] at hz; rw [hz] at hpos; omega
    · intro l1 _ _ _ _ hp1
      change 0 < fullWatchSizeCore (zeroWatchesCore c 0#64 k) l1 at hp1
      have hz := hsz_zero l1; rw [hc] at hz; rw [hz] at hp1; omega
    · intro l _ idx hidx
      change idx < fullWatchSizeCore (zeroWatchesCore c 0#64 k) l at hidx
      have hz := hsz_zero l; rw [hc] at hz; rw [hz] at hidx; omega
    · intro l _; change WatchSliceOk F_cur (zeroWatchesCore c 0#64 k) l _
        (fullWatchSizeCore (zeroWatchesCore c 0#64 k) l)
      have hz := hsz_zero l; rw [hc] at hz; rw [hz]; exact .empty
  · simp only [ModeWatchesInv, zeroWatchesCore, hc, ↓reduceIte]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro l _; change fullWatchOffCore (zeroWatchesCore c dm k) l +
        fullWatchSizeCore (zeroWatchesCore c dm k) l ≤ 0
      rw [hsz_zero]; unfold fullWatchOffCore zeroWatchesCore
      by_cases hlt : 2 * l < 4 * c.max_vars
      · simp [hlt]
      · rw [List.getElem?_eq_none (by simp; omega)]; simp
    · intro l _ hpos
      change 0 < fullWatchSizeCore (zeroWatchesCore c dm k) l at hpos
      rw [hsz_zero] at hpos; omega
    · intro l1 _ _ _ _ hp1
      change 0 < fullWatchSizeCore (zeroWatchesCore c dm k) l1 at hp1
      rw [hsz_zero] at hp1; omega
    · intro l _ idx hidx
      change idx < fullWatchSizeCore (zeroWatchesCore c dm k) l at hidx
      rw [hsz_zero] at hidx; omega
    · intro l _; change DenseWatchSliceOk F_cur (zeroWatchesCore c dm k) l _
        (fullWatchSizeCore (zeroWatchesCore c dm k) l)
      rw [hsz_zero]; exact .empty

private theorem stripWatches_modeWatchesInv (F_cur : List (List Nat)) (k : FullCoreState) :
    ModeWatchesInv F_cur k.stripWatches := by
  have hdm : k.stripWatches.dense_mode = 0#64 := rfl
  simp only [ModeWatchesInv, hdm, ↓reduceIte]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro l _; simp [fullWatchOffCore, fullWatchSizeCore, FullCoreState.stripWatches]
  · intro l _ hpos; simp [fullWatchSizeCore, FullCoreState.stripWatches] at hpos
  · intro l1 _ _ _ _ hp1; simp [fullWatchSizeCore, FullCoreState.stripWatches] at hp1
  · intro l _ idx hidx; simp [fullWatchSizeCore, FullCoreState.stripWatches] at hidx
  · intro l _; simp [fullWatchSizeCore, FullCoreState.stripWatches]; exact .empty

private theorem fullWitnessInv_stripWatches {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {k : FullCoreState} (hw : FullWitnessInv c F0 F_cur k) :
    FullWitnessInv c F0 F_cur k.stripWatches :=
  { hw with
    arena :=
      { len_ok := hw.arena.len_ok
        refs_wf := hw.arena.refs_wf
        entails := hw.arena.entails
        lits_lt := hw.arena.lits_lt
        shrk_term := hw.arena.shrk_term }
    watches := stripWatches_modeWatchesInv F_cur k
    bcp_ok :=
      ⟨hw.bcp_ok.srch_ok, fun _ l _ =>
        ⟨by simp [fullWatchOffCore, fullWatchSizeCore, FullCoreState.stripWatches, watchLargePairs],
         fun _ hmem => by
          simp [fullWatchOffCore, fullWatchSizeCore, FullCoreState.stripWatches,
            watchLargePairs] at hmem⟩⟩ }

private theorem fullFactorWitnessInv_toZero {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {k : FullCoreState} (dm : BitVec 64)
    (hw : FullFactorWitnessInv c F0 F_cur k) :
    FullWitnessInv c F0 F_cur (zeroWatchesCore c dm k) :=
  { hw.base with
    arena := { hw.base.arena with len_ok := hw.base.arena.len_ok }
    watches := zeroWatches_modeWatchesInv c dm F_cur k
    bcp_ok :=
      ⟨hw.base.bcp_ok.srch_ok, fun _ l _ => by
        have h0 : ∀ idx, ((List.replicate (4 * c.max_vars) 0#32)[idx]?.getD 0#32).toNat = 0 :=
          fun idx => by
            by_cases h : idx < 4 * c.max_vars
            · rw [List.getElem?_eq_getElem (by
                  simp; omega), List.getElem_replicate, Option.getD_some]; rfl
            · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none]; rfl
        have hsz0 : fullWatchSizeCore (zeroWatchesCore c dm k) l = 0 := by
          unfold fullWatchSizeCore zeroWatchesCore; exact h0 (2 * l + 1)
        rw [hsz0]
        exact ⟨List.nodup_nil, fun _ h => by cases h⟩⟩ }

theorem factorArena {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {k : FullCoreState} (hw : FullFactorWitnessInv c F0 F_cur k) :
    FullArenaClausesInv c F_cur k :=
  { len_ok := hw.base.arena.len_ok
    refs_wf := hw.base.arena.refs_wf
    entails := hw.base.arena.entails
    lits_lt := hw.base.arena.lits_lt
    shrk_term := hw.base.arena.shrk_term }

theorem fullFactorWitnessInv_mono {c : FullCfg} {F0 : CNF Nat} {F F' : List (List Nat)}
    {k : FullCoreState} (hF : (cnfOfClauses F').Entails (cnfOfClauses F))
    (hs : ExtUnsatSound F0 k.cur_vars F') (hw : FullFactorWitnessInv c F0 F k) :
    FullFactorWitnessInv c F0 F' k :=
  ⟨hw.base.replace_extSound hs hF, hw.watches.mono hF⟩

theorem fullFactorWitnessInv_with_watches {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {k : FullCoreState} (hw : FullFactorWitnessInv c F0 F_cur k)
    {flags' wvec' wstk' : List (BitVec 32)} {wlen' : Nat}
    {wusable' fred' ni' nr' nb' oom' : BitVec 64}
    (hwat : FactorWatchesInv F_cur
      { k with flags := flags', wvec := wvec', wstk := wstk', wlen := wlen',
               wusable := wusable', first_reducible := fred', num_irred := ni',
               num_redundant := nr', num_binary := nb', oom := oom' }) :
    FullFactorWitnessInv c F0 F_cur
      { k with flags := flags', wvec := wvec', wstk := wstk', wlen := wlen',
               wusable := wusable', first_reducible := fred', num_irred := ni',
               num_redundant := nr', num_binary := nb', oom := oom' } :=
  ⟨Clause.fullWitnessInv_with_watches_meta hw.base (wvec' := []) (wstk' := []) (wlen' := 0)
      (stripWatches_modeWatchesInv F_cur
        { k with flags := flags', wusable := wusable', first_reducible := fred',
                 num_irred := ni', num_redundant := nr', num_binary := nb', oom := oom' })
      ⟨hw.base.bcp_ok.srch_ok, fun _ l _ =>
        ⟨by simp [fullWatchOffCore, fullWatchSizeCore, watchLargePairs],
         fun _ hmem => by
           simp [fullWatchOffCore, fullWatchSizeCore, watchLargePairs] at hmem⟩⟩, hwat⟩

theorem fullFactorWitnessInv_with_litMark {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {k : FullCoreState} (hw : FullFactorWitnessInv c F0 F_cur k) (lm' : List (BitVec 8)) :
    FullFactorWitnessInv c F0 F_cur { k with lit_mark := lm' } :=
  ⟨fullWitnessInv_with_litMark hw.base lm', hw.watches.with_wstk rfl rfl rfl rfl (fun _ h => h)⟩

theorem fullFactorWitnessInv_mark_ph_bva_q {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {k : FullCoreState} (hlen : k.LengthsOk c) (hw : FullFactorWitnessInv c F0 F_cur k)
    (hl0 : k.cur_level = 0) {cref : Nat} (href : cref ∈ fullArenaClauseRefsCore k) :
    let k' : FullCoreState :=
      { k with arena := k.arena.set cref (fullArenaHdrCore k cref ||| 0x02000000#32) }
    k'.LengthsOk c ∧ fullArenaClauseRefsCore k' = fullArenaClauseRefsCore k ∧
    FullFactorWitnessInv c F0 F_cur k' ∧
    (∀ r ∈ fullArenaClauseRefsCore k,
      fullArenaClauseGarbCore k' r = fullArenaClauseGarbCore k r ∧
      fullArenaClauseSizeCore k' r = fullArenaClauseSizeCore k r ∧
      fullArenaClauseLitsCore k' r = fullArenaClauseLitsCore k r) := by
  let k0 := zeroWatchesCore c 0#64 k
  have hlen0 : k0.LengthsOk c :=
    { hlen with
      wvec_len := by simp [k0, zeroWatchesCore]
      wstk_len_arr := by simp [k0, zeroWatchesCore]
      wlen_le := by simp [k0, zeroWatchesCore] }
  have hm := fullWitnessInv_set_hdr_bit20 hlen0 (fullFactorWitnessInv_toZero 0#64 hw) hl0 href
    (fullArenaHdrCore k cref ||| 0x02000000#32)
    (by rw [BitVec.and_or_distrib_right, show (0x02000000#32 &&& 0x00080000#32) = 0#32 from rfl,
          BitVec.or_zero]; rfl)
    (by rw [BitVec.and_or_distrib_right, show (0x02000000#32 &&& 0x00800000#32) = 0#32 from rfl,
          BitVec.or_zero]; rfl)
  dsimp only [k0] at hm
  have hrefs : fullArenaClauseRefsCore
      { k with arena := k.arena.set cref (fullArenaHdrCore k cref ||| 0x02000000#32) } =
      fullArenaClauseRefsCore k := by
    simpa [fullArenaClauseRefsCore, zeroWatchesCore] using hm.2.1
  refine ⟨{ hlen with arena_len_arr := by simp [hlen.arena_len_arr] }, hrefs, ⟨?_, ?_⟩, hm.2.2.2⟩
  · exact Clause.fullWitnessInv_with_watches_meta hm.2.2.1 (wvec' := []) (wstk' := []) (wlen' := 0)
      (stripWatches_modeWatchesInv F_cur _)
      ⟨hm.2.2.1.bcp_ok.srch_ok, fun _ l _ =>
        ⟨by simp [fullWatchOffCore, fullWatchSizeCore, watchLargePairs],
         fun _ hmem => by simp [fullWatchOffCore, fullWatchSizeCore, watchLargePairs] at hmem⟩⟩
  · exact hw.watches.with_wstk rfl rfl rfl rfl (fun _ hr => hrefs ▸ hr)

theorem fullFactorWitnessInv_with_core_aux {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {k : FullCoreState} (hw : FullFactorWitnessInv c F0 F_cur k)
    {repr' min_clr' tmp' flags' : List (BitVec 32)} {tc' tl' : Nat} :
    FullFactorWitnessInv c F0 F_cur
      { k with repr := repr', min_clr := min_clr', tmp := tmp', flags := flags',
               tmp_cnt := tc', tmp_len := tl' } :=
  ⟨fullWitnessInv_with_core_aux hw.base,
   hw.watches.with_wstk rfl rfl rfl rfl (fun _ h => h)⟩

theorem fullFactorWitnessInv_set_inconsistent {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {k : FullCoreState} (hw : FullFactorWitnessInv c F0 F_cur k)
    (hu : (cnfOfClauses F_cur).Unsat) :
    FullFactorWitnessInv c F0 F_cur { k with inconsistent := 1#64 } :=
  ⟨FullBvaFwdHelpers.fullWitnessInv_set_inconsistent hw.base hu,
   hw.watches.with_wstk rfl rfl rfl rfl (fun _ h => h)⟩

theorem fullFactorWitnessInv_assignLevel0 {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} (hlen : s.LengthsOk c)
    (hw : FullFactorWitnessInv c F0 F_cur s.core) (hcl0 : s.core.cur_level = 0)
    {lit : BitVec 32} (hlt : lit.toNat < 2 * s.core.cur_vars)
    (hun : s.core.vals[lit.toNat]?.getD 0#8 = 0#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (flags' : List (BitVec 32)) (unass' unfl' : BitVec 64) :
    FullFactorWitnessInv c F0 F_cur
      { s.core with
        vals := (s.core.vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
        flags := flags'
        lvl := s.core.lvl.set (lit.toNat / 2) 0#32
        rsns := s.core.rsns.set (lit.toNat / 2) 0xFFFFFFFF#32
        trl := s.core.trl.set s.core.trail_end lit
        trail_pos := s.core.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 s.core.trail_end)
        trail_end := s.core.trail_end + 1
        unassigned := unass'
        unflushed := unfl' } := by
  have hzw := Clause.assignLevel0_preserves_fullWitness (zeroWatches_lengthsOk hlen 0#64)
    (fullFactorWitnessInv_toZero 0#64 hw) hcl0 hlt hun hent flags' unass' unfl'
  have hw_base := Clause.fullWitnessInv_with_watches_meta hzw (wvec' := []) (wstk' := [])
    (wlen' := 0) (stripWatches_modeWatchesInv F_cur _)
    ⟨hzw.bcp_ok.srch_ok, fun _ l _ =>
      ⟨by simp [fullWatchOffCore, fullWatchSizeCore, watchLargePairs],
       fun _ hmem => by simp [fullWatchOffCore, fullWatchSizeCore, watchLargePairs] at hmem⟩⟩
  exact ⟨hw_base, hw.watches.with_wstk rfl rfl rfl rfl (fun _ h => h)⟩

theorem m6_factorWatchesInv_of_w {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (h : FullFactorInvW c F0 F_cur s) : FactorWatchesInv F_cur s.core :=
  h.2.1.watches

theorem m6_fullFactorInvW_of_watchPush_bin {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (h : FullFactorInvW c F0 F_cur s) {lit w0 : BitVec 32} {ok : Bool}
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' : Nat} {wu' : BitVec 64}
    (hlen' : ({ s with
      core := { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
      scratch := { s.scratch with wsort := wsort' } } : FullState).LengthsOk c)
    (hlay' : WatchStackLayout
      { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' })
    (hbin : ok = true → (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * s.core.cur_vars ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [lit.toNat, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hother : ∀ l < 2 * s.core.cur_vars, l ≠ lit.toNat →
      fullWatchSizeCore
        { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } l =
        fullWatchSize s l ∧
      ∀ i < fullWatchSize s l,
        wstk'[fullWatchOffCore
          { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } l + i]? =
        s.core.wstk[fullWatchOff s l + i]?)
    (hok_t : ok = true →
      lit.toNat < 2 * s.core.cur_vars ∧
      fullWatchSizeCore
        { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } lit.toNat =
        fullWatchSize s lit.toNat + 1 ∧
      (∀ i < fullWatchSize s lit.toNat,
        wstk'[fullWatchOffCore
          { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
          lit.toNat + i]? = s.core.wstk[fullWatchOff s lit.toNat + i]?) ∧
      wstk'[fullWatchOffCore
        { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
        lit.toNat + fullWatchSize s lit.toNat]? = some w0)
    (hok_f : ok = false → lit.toNat < 2 * s.core.cur_vars →
      fullWatchSizeCore
        { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } lit.toNat =
        fullWatchSize s lit.toNat ∧
      ∀ i < fullWatchSize s lit.toNat,
        wstk'[fullWatchOffCore
          { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
          lit.toNat + i]? = s.core.wstk[fullWatchOff s lit.toNat + i]?) :
    FullFactorInvW c F0 F_cur
      { s with
        core := { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
        scratch := { s.scratch with wsort := wsort' } } := by
  let s' : FullState :=
    { s with
      core := { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
      scratch := { s.scratch with wsort := wsort' } }
  have hfw' := fullWatchPush_preserves_factorWatchesInv_bin (s' := s') h.2.1.watches hlay' rfl
    (fun _ hr => hr) hbin hother hok_t hok_f
  exact ⟨hlen', fullFactorWitnessInv_with_watches h.2.1 hfw',
    h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem fullFactorInvW_set_inconsistent {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (h : FullFactorInvW c F0 F_cur s) (hu : (cnfOfClauses F_cur).Unsat) :
    FullFactorInvW c F0 F_cur { s with core := { s.core with inconsistent := 1#64 } } :=
  ⟨⟨{ h.1.core_ok with arena_len_le := h.1.core_ok.arena_len_le }, h.1.scratch_ok⟩,
   fullFactorWitnessInv_set_inconsistent h.2.1 hu,
   h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem fullFactorInvW_assignLevel0 {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (h : FullFactorInvW c F0 F_cur s)
    {lit : BitVec 32} (hlt : lit.toNat < 2 * s.core.cur_vars)
    (hun : s.core.vals[lit.toNat]?.getD 0#8 = 0#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (flags' : List (BitVec 32)) (hfl : flags'.length = c.max_vars)
    (unass' unfl' : BitVec 64) (hte : s.core.trail_end + 1 ≤ s.core.cur_vars) :
    FullFactorInvW c F0 F_cur
      { s with core :=
        { s.core with
          vals := (s.core.vals.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
          flags := flags'
          lvl := s.core.lvl.set (lit.toNat / 2) 0#32
          rsns := s.core.rsns.set (lit.toNat / 2) 0xFFFFFFFF#32
          trl := s.core.trl.set s.core.trail_end lit
          trail_pos := s.core.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 s.core.trail_end)
          trail_end := s.core.trail_end + 1
          unassigned := unass'
          unflushed := unfl' } } := by
  have hcl := h.1.core_ok
  refine ⟨⟨{ hcl with
      vals_len := by simp [hcl.vals_len]
      flags_len := hfl
      lvl_len := by simp [hcl.lvl_len]
      rsns_len := by simp [hcl.rsns_len]
      trl_len := by simp [hcl.trl_len]
      trail_pos_len := by simp [hcl.trail_pos_len]
      propagated_le := by dsimp only; have := hcl.propagated_le; omega
      trail_end_le := by dsimp only; exact hte }, h.1.scratch_ok⟩,
    fullFactorWitnessInv_assignLevel0 h.1 h.2.1 h.2.2.2.2.2.1 hlt hun hent flags' unass' unfl',
    h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem m6_fullFactorInvW_of_watchPush_occ {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (h : FullFactorInvW c F0 F_cur s) {lit cref : BitVec 32} {ok : Bool}
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' : Nat} {wu' : BitVec 64}
    (hlen' : ({ s with
      core := { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
      scratch := { s.scratch with wsort := wsort' } } : FullState).LengthsOk c)
    (hlay' : WatchStackLayout
      { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' })
    (hflag : (cref &&& 0x80000000#32) = 0#32) (hlt : cref.toNat < 0x80000000)
    (href : cref.toNat ∈ fullArenaClauseRefs s)
    (hother : ∀ l < 2 * s.core.cur_vars, l ≠ lit.toNat →
      fullWatchSizeCore
        { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } l =
        fullWatchSize s l ∧
      ∀ i < fullWatchSize s l,
        wstk'[fullWatchOffCore
          { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } l + i]? =
        s.core.wstk[fullWatchOff s l + i]?)
    (hok_t : ok = true →
      lit.toNat < 2 * s.core.cur_vars ∧
      fullWatchSizeCore
        { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } lit.toNat =
        fullWatchSize s lit.toNat + 1 ∧
      (∀ i < fullWatchSize s lit.toNat,
        wstk'[fullWatchOffCore
          { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
          lit.toNat + i]? = s.core.wstk[fullWatchOff s lit.toNat + i]?) ∧
      wstk'[fullWatchOffCore
        { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
        lit.toNat + fullWatchSize s lit.toNat]? = some cref)
    (hok_f : ok = false → lit.toNat < 2 * s.core.cur_vars →
      fullWatchSizeCore
        { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } lit.toNat =
        fullWatchSize s lit.toNat ∧
      ∀ i < fullWatchSize s lit.toNat,
        wstk'[fullWatchOffCore
          { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
          lit.toNat + i]? = s.core.wstk[fullWatchOff s lit.toNat + i]?) :
    FullFactorInvW c F0 F_cur
      { s with
        core := { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
        scratch := { s.scratch with wsort := wsort' } } := by
  let s' : FullState :=
    { s with
      core := { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
      scratch := { s.scratch with wsort := wsort' } }
  have hfw' := fullWatchPush_preserves_factorWatchesInv_occ (s' := s') h.2.1.watches hlay' rfl
    (fun _ hr => hr) hflag hlt href hother hok_t hok_f
  exact ⟨hlen', fullFactorWitnessInv_with_watches h.2.1 hfw',
    h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem fullFactorInvW_of_dense_flush {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (h : FullDenseInvW c F0 F_cur s)
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' : Nat} {wu' : BitVec 64}
    (hlen' : ({ s with
      core := { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
      scratch := { s.scratch with wsort := wsort' } } : FullState).LengthsOk c)
    (hd' : DenseWatchesInv F_cur
      { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' })
    (hf' : FactorWatchesInv F_cur
      { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }) :
    FullFactorInvW c F0 F_cur
      { s with
        core := { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' }
        scratch := { s.scratch with wsort := wsort' } } := by
  have hm' : ModeWatchesInv F_cur
      { s.core with wvec := wvec', wstk := wstk', wlen := wlen', wusable := wu' } := by
    unfold ModeWatchesInv; dsimp only; rw [ite_eq_right h.2.2.2.2.2.2]; exact hd'
  exact ⟨hlen', (Clause.fullWitnessInv_with_watches_meta h.2.1 (wvec' := wvec') (wstk' := wstk')
     (wlen' := wlen') (wusable' := wu') hm'
     ⟨h.2.1.bcp_ok.srch_ok, fun hdm => absurd hdm h.2.2.2.2.2.2⟩).toFactor hf',
   h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem fullFactorInvW_set_scr_arrs {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (h : FullFactorInvW c F0 F_cur s)
    {tm ws1 ws2 : List (BitVec 32)}
    (htm : tm.length = 2 * c.max_vars) (hws1 : ws1.length = 2 * c.max_vars)
    (hws2 : ws2.length = 2 * c.max_vars) :
    FullFactorInvW c F0 F_cur
      { s with scratch := { s.scratch with tarjan_mark := tm, work_stk1 := ws1,
                                           work_stk2 := ws2 } } :=
  ⟨⟨h.1.core_ok, { h.1.scratch_ok with
      tarjan_mark_len := htm, work_stk1_len := hws1, work_stk2_len := hws2 }⟩,
   h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem fullFactorInvW_set_repr {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (h : FullFactorInvW c F0 F_cur s)
    {rp : List (BitVec 32)} (hrp : rp.length = 2 * c.max_vars) :
    FullFactorInvW c F0 F_cur { s with core := { s.core with repr := rp } } :=
  ⟨⟨{ h.1.core_ok with repr_len := hrp }, h.1.scratch_ok⟩,
   fullFactorWitnessInv_with_core_aux h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
   h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem fullFactorInvW_set_oom {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (h : FullFactorInvW c F0 F_cur s) (oom' : BitVec 64) :
    FullFactorInvW c F0 F_cur { s with core := { s.core with oom := oom' } } :=
  ⟨⟨{ h.1.core_ok with arena_len_le := h.1.core_ok.arena_len_le }, h.1.scratch_ok⟩,
   fullFactorWitnessInv_with_watches h.2.1
     (h.2.1.watches.with_wstk rfl rfl rfl rfl (fun _ hr => hr)),
   h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem fullFactorInvW_with_core_aux {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hinv : FullFactorInvW c F0 F_cur s)
    {repr' min_clr' tmp' flags' : List (BitVec 32)} {tc' tl' : Nat} {sc' : FullScratch}
    (hr : repr'.length = 2 * c.max_vars) (hmc : min_clr'.length = c.max_vars)
    (htmp : tmp'.length = c.max_vars) (hfl : flags'.length = c.max_vars)
    (htl : tl' ≤ c.max_vars) (hsc : sc'.LengthsOk c)
    (hll : sc'.last_learned = s.scratch.last_learned)
    (hext : sc'.extend_len = s.scratch.extend_len) :
    FullFactorInvW c F0 F_cur
      { core := { s.core with repr := repr', min_clr := min_clr', tmp := tmp', flags := flags',
                              tmp_cnt := tc', tmp_len := tl' }
        scratch := sc' } :=
  ⟨⟨{ hinv.1.core_ok with repr_len := hr, min_clr_len_arr := hmc, tmp_len_arr := htmp,
                          flags_len := hfl, tmp_len_le := htl }, hsc⟩,
   fullFactorWitnessInv_with_core_aux hinv.2.1, hinv.2.2.1, hinv.2.2.2.1,
   ⟨fun i hi => by dsimp only; rw [hll]; exact hinv.2.2.2.2.1.1 i hi,
    by dsimp only; rw [hext]; exact hinv.2.2.2.2.1.2⟩,
   hinv.2.2.2.2.2.1, hinv.2.2.2.2.2.2⟩

theorem fullFactorInvNoLm_with_core_aux {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hinv : FullFactorInvNoLm c F0 F_cur s)
    {repr' min_clr' tmp' flags' : List (BitVec 32)} {tc' tl' : Nat} {sc' : FullScratch}
    (hr : repr'.length = 2 * c.max_vars) (hmc : min_clr'.length = c.max_vars)
    (htmp : tmp'.length = c.max_vars) (hfl : flags'.length = c.max_vars)
    (htl : tl' ≤ c.max_vars) (hsc : sc'.LengthsOk c)
    (hll : sc'.last_learned = s.scratch.last_learned)
    (hext : sc'.extend_len = s.scratch.extend_len) :
    FullFactorInvNoLm c F0 F_cur
      { core := { s.core with repr := repr', min_clr := min_clr', tmp := tmp', flags := flags',
                              tmp_cnt := tc', tmp_len := tl' }
        scratch := sc' } :=
  ⟨⟨{ hinv.1.core_ok with repr_len := hr, min_clr_len_arr := hmc, tmp_len_arr := htmp,
                          flags_len := hfl, tmp_len_le := htl }, hsc⟩,
   fullFactorWitnessInv_with_core_aux hinv.2.1, hinv.2.2.1,
   ⟨fun i hi => by dsimp only; rw [hll]; exact hinv.2.2.2.1.1 i hi,
    by dsimp only; rw [hext]; exact hinv.2.2.2.1.2⟩,
   hinv.2.2.2.2.1, hinv.2.2.2.2.2⟩

theorem fullFactorInv_add_fresh_var_gen {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s s' : FullState} {L : List Nat} {Qs : List (List Nat)}
    (hlen : s.LengthsOk c) (hw : FullFactorWitnessInv c F0 F_cur s.core)
    (hmrk : FullLitMarksClear c s) (hnodup : FullArenaVarsNodup s)
    (hext : FullExtScratchOk c s) (hl0 : s.core.cur_level = 0) (hdm : s.core.dense_mode ≠ 0#64)
    (hcv_lt : s.core.cur_vars < c.max_vars)
    (hL : ∀ f ∈ L, f < 2 * s.core.cur_vars)
    (hQs : ∀ R ∈ Qs, ∀ q ∈ R, q < 2 * s.core.cur_vars)
    (hprod : ∀ f ∈ L, ∀ R ∈ Qs, (cnfOfClauses F_cur).EntailsClause (cnfClause (f :: R)))
    (hlen' : s'.LengthsOk c)
    {vals' mrk' flags' lvl' rsns' wvec' : _} {unass' : BitVec 64}
    (hcore' : s'.core =
      { s.core with
        cur_vars := s.core.cur_vars + 1, vals := vals', mrk := mrk', flags := flags',
        lvl := lvl', rsns := rsns', wvec := wvec', unassigned := unass' })
    (hv0 : vals'[2 * s.core.cur_vars]?.getD 1#8 = 0#8)
    (hv1 : vals'[2 * s.core.cur_vars + 1]?.getD 1#8 = 0#8)
    (hv_oth : ∀ l < 2 * c.max_vars, l / 2 ≠ s.core.cur_vars → vals'[l]? = s.core.vals[l]?)
    (hmrk_fv : mrk'[s.core.cur_vars]?.getD 1#8 = 0#8)
    (hmrk_oth : ∀ v < c.max_vars, v ≠ s.core.cur_vars → mrk'[v]? = s.core.mrk[v]?)
    (hlvl_oth : ∀ v < c.max_vars, v ≠ s.core.cur_vars → lvl'[v]? = s.core.lvl[v]?)
    (hrsns_oth : ∀ v < c.max_vars, v ≠ s.core.cur_vars → rsns'[v]? = s.core.rsns[v]?)
    (hwvec_0 : ∀ k < 4, wvec'[4 * s.core.cur_vars + k]?.getD 1#32 = 0#32)
    (hwvec_oth : ∀ i < 4 * c.max_vars, i / 4 ≠ s.core.cur_vars → wvec'[i]? = s.core.wvec[i]?)
    (hll' : s'.scratch.last_learned = s.scratch.last_learned)
    (hext' : s'.scratch.extend_len = s.scratch.extend_len) :
    let F_next := bvaExtendGen s.core.cur_vars L Qs F_cur
    FullFactorWitnessInv c F0 F_next s'.core ∧ FullFactorDenseInv c F0 s' := by
  intro F_next
  let s_zw : FullState := { s with core := zeroWatchesCore c 1#64 s.core }
  let s'_zw : FullState :=
    { s' with core := { s'.core with
        dense_mode := 1#64
        wvec := List.replicate (4 * c.max_vars) 0#32
        wstk := List.replicate c.wcap 0xFFFFFFFF#32
        wlen := 0 } }
  have hcore_zw : s'_zw.core =
      { s_zw.core with
        cur_vars := s_zw.core.cur_vars + 1, vals := vals', mrk := mrk', flags := flags',
        lvl := lvl', rsns := rsns', wvec := List.replicate (4 * c.max_vars) 0#32,
        unassigned := unass' } := by
    dsimp only [s'_zw, s_zw, zeroWatchesCore]; rw [hcore']
  have hwvec_z0 : ∀ k < 4,
      (List.replicate (4 * c.max_vars) 0#32)[4 * s_zw.core.cur_vars + k]?.getD 1#32 = 0#32 := by
    intro k hk
    have hcv_zw : s_zw.core.cur_vars = s.core.cur_vars := rfl
    rw [hcv_zw]
    rw [List.getElem?_eq_getElem (by simp; omega)]; simp
  have hwvec_zoth : ∀ i < 4 * c.max_vars, i / 4 ≠ s_zw.core.cur_vars →
      (List.replicate (4 * c.max_vars) 0#32)[i]? = s_zw.core.wvec[i]? := fun _ _ _ => rfl
  have ⟨hw_zw, hd_zw⟩ := fullDenseInv_add_fresh_var_gen (s := s_zw) (s' := s'_zw)
    (zeroWatches_lengthsOk hlen 1#64) (fullFactorWitnessInv_toZero 1#64 hw)
    hmrk hnodup hext hl0 (by simp [s_zw, zeroWatchesCore])
    hcv_lt hL hQs hprod
    ⟨{ hlen'.core_ok with
       wvec_len := by simp [s'_zw]
       wstk_len_arr := by simp [s'_zw]
       wlen_le := by simp [s'_zw] }, hlen'.scratch_ok⟩
    hcore_zw hv0 hv1 hv_oth hmrk_fv hmrk_oth hlvl_oth hrsns_oth hwvec_z0 hwvec_zoth hll' hext'
  have hbase_eq : s'_zw.core.stripWatches = s'.core.stripWatches := rfl
  have hbase' : FullWitnessInv c F0 F_next s'.core.stripWatches := by
    rw [← hbase_eq]
    exact fullWitnessInv_stripWatches (F_cur := F_next) hw_zw
  have hF_ent : (cnfOfClauses F_next).Entails (cnfOfClauses F_cur) :=
    bvaExtendGen_entails_orig s.core.cur_vars L Qs F_cur
  have hlay' : WatchStackLayout s'.core := by
    have hlo := hw.watches.layout
    let kf : FullCoreState :=
      { s.core with
        cur_vars := s.core.cur_vars + 1, vals := vals', mrk := mrk', flags := flags',
        lvl := lvl', rsns := rsns', wvec := wvec', unassigned := unass' }
    have hkf : s'.core = kf := hcore'
    have hwo_oth : ∀ l < 2 * s.core.cur_vars, fullWatchOffCore kf l = fullWatchOffCore s.core l :=
      fun l hl => by
        have hlt_mv := hlen.core_ok.cur_vars_le
        unfold fullWatchOffCore kf; rw [hwvec_oth (2 * l) (by omega) (by omega)]
    have hws_oth : ∀ l < 2 * s.core.cur_vars,
        fullWatchSizeCore kf l = fullWatchSizeCore s.core l := fun l hl => by
      have hlt_mv := hlen.core_ok.cur_vars_le
      unfold fullWatchSizeCore kf; rw [hwvec_oth (2 * l + 1) (by omega) (by omega)]
    have hnew_zero : ∀ l, l / 2 = s.core.cur_vars →
        fullWatchOffCore kf l = 0 ∧ fullWatchSizeCore kf l = 0 := fun l hnew => by
      have hk0 := hwvec_0 (2 * (l % 2)) (by omega)
      have hk1 := hwvec_0 (2 * (l % 2) + 1) (by omega)
      rw [show 4 * s.core.cur_vars + 2 * (l % 2) = 2 * l by omega] at hk0
      rw [show 4 * s.core.cur_vars + (2 * (l % 2) + 1) = 2 * l + 1 by omega] at hk1
      have hv0' : wvec'[2 * l]?.getD 0#32 = 0#32 := by
        cases hopt : wvec'[2 * l]? with
        | none => rfl
        | some v => simp [hopt] at hk0; exact hk0
      have hv1' : wvec'[2 * l + 1]?.getD 0#32 = 0#32 := by
        cases hopt : wvec'[2 * l + 1]? with
        | none => rfl
        | some v => simp [hopt] at hk1; exact hk1
      exact ⟨by unfold fullWatchOffCore kf; simp [hv0'],
        by unfold fullWatchSizeCore kf; simp [hv1']⟩
    refine ⟨fun l hl => ?_, fun l hl hpos => ?_, fun l1 l2 h1 h2 hne hp1 hp2 => ?_,
      fun l hl idx hidx => ?_⟩
    · rw [hkf] at hl ⊢; dsimp only [kf] at hl ⊢
      by_cases hnew : l / 2 = s.core.cur_vars
      · obtain ⟨h0, h1⟩ := hnew_zero l hnew; rw [h0, h1]; omega
      · rw [hwo_oth l (by omega), hws_oth l (by omega)]; exact hlo.bounds l (by omega)
    · rw [hkf] at hl hpos ⊢; dsimp only [kf] at hl
      have hne : l / 2 ≠ s.core.cur_vars := fun heq => by
        rw [(hnew_zero l heq).2] at hpos; omega
      rw [hws_oth l (by omega)] at hpos; rw [hwo_oth l (by omega)]
      exact hlo.pos_off l (by omega) hpos
    · rw [hkf] at h1 h2 hp1 hp2 ⊢; dsimp only [kf] at h1 h2
      have hne1 : l1 / 2 ≠ s.core.cur_vars := fun heq => by
        rw [(hnew_zero l1 heq).2] at hp1; omega
      have hne2 : l2 / 2 ≠ s.core.cur_vars := fun heq => by
        rw [(hnew_zero l2 heq).2] at hp2; omega
      rw [hwo_oth l1 (by omega), hws_oth l1 (by omega), hwo_oth l2 (by omega),
        hws_oth l2 (by omega)]
      rw [hws_oth l1 (by omega)] at hp1; rw [hws_oth l2 (by omega)] at hp2
      exact hlo.disjoint l1 l2 (by omega) (by omega) hne hp1 hp2
    · rw [hkf] at hl hidx ⊢; dsimp only [kf] at hl
      have hne : l / 2 ≠ s.core.cur_vars := fun heq => by
        rw [(hnew_zero l heq).2] at hidx; omega
      rw [hws_oth l (by omega)] at hidx; rw [hwo_oth l (by omega)]
      exact hlo.no_sentinel l (by omega) idx hidx
  have hwat' : FactorWatchesInv F_next s'.core := by
    refine ⟨hlay', fun l hl => ?_⟩
    by_cases hnew : l / 2 = s.core.cur_vars
    · have hws : fullWatchSizeCore s'.core l = 0 := by
        rw [hcore']; unfold fullWatchSizeCore
        have hk1 := hwvec_0 (2 * (l % 2) + 1) (by omega)
        rw [show 4 * s.core.cur_vars + (2 * (l % 2) + 1) = 2 * l + 1 by omega] at hk1
        have hv : wvec'[2 * l + 1]?.getD 0#32 = 0#32 := by
          cases hopt : wvec'[2 * l + 1]? with
          | none => rfl
          | some v => simp [hopt] at hk1; exact hk1
        simp [hv]
      rw [hws]; exact .empty
    · rw [hcore'] at hl; dsimp only at hl
      have hlt0 : l < 2 * s.core.cur_vars := by omega
      have hlt_mv := hlen.core_ok.cur_vars_le
      have hwo : fullWatchOffCore s'.core l = fullWatchOffCore s.core l := by
        rw [hcore']; unfold fullWatchOffCore; rw [hwvec_oth (2 * l) (by omega) (by omega)]
      have hws : fullWatchSizeCore s'.core l = fullWatchSizeCore s.core l := by
        rw [hcore']; unfold fullWatchSizeCore; rw [hwvec_oth (2 * l + 1) (by omega) (by omega)]
      rw [hwo, hws]
      exact (hw.watches.slices l hlt0).mono hF_ent (by rw [hcore']; dsimp only; omega)
        (fun _ hr => by rw [hcore']; exact hr) (fun _ _ _ => by rw [hcore'])
  have hfw' : FullFactorWitnessInv c F0 F_next s'.core := ⟨hbase', hwat'⟩
  exact ⟨hfw',
    ⟨⟨hlen', F_next, hfw'⟩, hd_zw.2.1, hd_zw.2.2.1, hd_zw.2.2.2.1,
     by rw [hcore']; exact hl0, by rw [hcore']; exact hdm⟩⟩

end

end LeanQbe.T.Examples.Kissat.Proof.Factor
