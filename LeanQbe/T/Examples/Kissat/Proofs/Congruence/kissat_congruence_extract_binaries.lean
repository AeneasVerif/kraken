/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.BinHelpers
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# WP Proof of `kissat_congruence_extract_binaries`
(`Proofs.Congruence.kissat_congruence_extract_binaries`)

Certifies `Src.Congruence.kissat_congruence_extract_binaries` against canonical
`Spec.Congruence.congExtractBinariesSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence LeanQbe.T.Examples.Kissat.Src.Congruence

/-! ## 0. Pure Bounds, Watch-Slice & Memory / `O(1)` Head-Step Micro-Kit -/

private theorem eb_func_wp {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (he : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X :=
  show wp Γ Q X (@fn Val Cont args) m from he.symm ▸ h

private theorem eb_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem eb_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]

private theorem eb_addr1 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx = b + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change idx.toNat = (BitVec.ofNat 64 (1 * n)).toNat
    rw [Nat.one_mul, BitVec.toNat_ofNat, ← hn, Nat.mod_eq_of_lt idx.isLt]

private theorem eb_add_lt {p d : BitVec 64} {cap : Nat} (hd : d.toNat < 6)
    (h6 : p.toNat + 6 ≤ cap) (hcap : cap < 2 ^ 30) :
    (p + d).toNat = p.toNat + d.toNat ∧ p.toNat + d.toNat < cap := by
  have hlt : p.toNat + d.toNat < cap := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd p.toNat) h6
  exact ⟨by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans hlt hcap)
    (by decide))], hlt⟩

private theorem eb_even_half_eq {n : Nat} (hev : n % 2 = 0) : 2 * (n / 2) = n := by
  have h := Nat.div_add_mod n 2; rw [hev, Nat.add_zero] at h; exact h

private theorem eb_even_step {bi np : BitVec 64} {cap : Nat} (hlt : bi.toNat < np.toNat)
    (hbi_ev : bi.toNat % 2 = 0) (hnp_ev : np.toNat % 2 = 0) (hnp_le : np.toNat ≤ cap)
    (hcap : cap < 2 ^ 30) :
    bi.toNat / 2 < np.toNat / 2 ∧ bi.toNat = 2 * (bi.toNat / 2) ∧ bi.toNat + 2 ≤ np.toNat ∧
    (bi + 1#64).toNat = bi.toNat + 1 ∧ (bi + 2#64).toNat = bi.toNat + 2 ∧
    bi.toNat < cap ∧ bi.toNat + 1 < cap ∧ (bi + 2#64).toNat % 2 = 0 ∧
    np.toNat - (bi + 2#64).toNat < np.toNat - bi.toNat := by
  have hbi2 := eb_even_half_eq hbi_ev
  have hnp2 := eb_even_half_eq hnp_ev
  have hdiv : bi.toNat / 2 < np.toNat / 2 :=
    match Nat.lt_or_ge (bi.toNat / 2) (np.toNat / 2) with
    | .inl h => h
    | .inr hge => absurd (Nat.lt_of_lt_of_le hlt (hbi2 ▸ hnp2 ▸ Nat.mul_le_mul_left 2 hge))
        (Nat.lt_irrefl _)
  have h2le : bi.toNat + 2 ≤ np.toNat := by
    have h := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hdiv)
    rw [Nat.mul_succ, hbi2, hnp2] at h; exact h
  have h2cap : bi.toNat + 2 ≤ cap := Nat.le_trans h2le hnp_le
  have h1lt : bi.toNat + 1 < cap := Nat.lt_of_succ_le h2cap
  have h0lt : bi.toNat < cap := Nat.lt_trans (Nat.lt_succ_self _) h1lt
  have hbi1 : (bi + 1#64).toNat = bi.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans h1lt hcap) (by decide))]
  have hbi2n : (bi + 2#64).toNat = bi.toNat + 2 := by
    rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt h2cap hcap) (by decide))]
  have hev2 : (bi + 2#64).toNat % 2 = 0 := by
    rw [hbi2n, Nat.add_mod, hbi_ev, Nat.mod_self]
  have hdec : np.toNat - (bi + 2#64).toNat < np.toNat - bi.toNat :=
    hbi2n.symm ▸ Nat.sub_lt_sub_left hlt (Nat.lt_add_of_pos_right (by decide : 0 < 2))
  exact ⟨hdiv, hbi2.symm, h2le, hbi1, hbi2n, h0lt, h1lt, hev2, hdec⟩

private theorem eb_watchSlice_binPrefix {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit : Nat} :
    ∀ {bn p rem : Nat}, bn ≤ rem →
      (∀ j < bn, (wstk[p + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32) →
      WatchSliceOk F_cur cv alen ar wstk lit p rem →
      (∀ k < bn, ∃ w0, wstk[p + k]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32 ∧
        w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) ∧
      WatchSliceOk F_cur cv alen ar wstk lit (p + bn) (rem - bn)
  | 0, _, _, _, _, hsl => ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), by
      rw [Nat.add_zero, Nat.sub_zero]; exact hsl⟩
  | bn + 1, p, _, hle, hbin, hsl => by
    have hb0 := hbin 0 (Nat.zero_lt_succ _)
    cases hsl with
    | empty => exact absurd hle (Nat.not_succ_le_zero bn)
    | large hw _ h0 _ _ _ =>
      rw [Nat.add_zero, hw, Option.getD_some] at hb0; exact absurd h0 hb0
    | bin hw hnf hne hlt hent hrest =>
      have ⟨hpref, htail⟩ := eb_watchSlice_binPrefix (Nat.le_of_succ_le_succ hle)
        (fun j hj => by
          rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hbin (j + 1) (Nat.succ_lt_succ hj)) hrest
      refine ⟨fun k hk => ?_, ?_⟩
      · cases k with
        | zero => exact ⟨_, Nat.add_zero p ▸ hw, hnf, hne, hlt, hent⟩
        | succ k' =>
          obtain ⟨w', hw', hprops⟩ := hpref k' (Nat.lt_of_succ_lt_succ hk)
          exact ⟨w', (Nat.add_right_comm p k' 1).symm ▸ hw', hprops⟩
      · rw [← Nat.add_assoc, Nat.add_right_comm p bn 1, Nat.add_sub_add_right]; exact htail

private theorem eb_denseWatchSlice_binPrefix {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit : Nat} :
    ∀ {bn p rem : Nat}, bn ≤ rem →
      (∀ j < bn, (wstk[p + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32) →
      DenseWatchSliceOk F_cur cv alen ar wstk lit p rem →
      (∀ k < bn, ∃ w0, wstk[p + k]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32 ∧
        w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) ∧
      DenseWatchSliceOk F_cur cv alen ar wstk lit (p + bn) (rem - bn)
  | 0, _, _, _, _, hsl => ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), by
      rw [Nat.add_zero, Nat.sub_zero]; exact hsl⟩
  | bn + 1, p, _, hle, hbin, hsl => by
    have hb0 := hbin 0 (Nat.zero_lt_succ _)
    cases hsl with
    | empty => exact absurd hle (Nat.not_succ_le_zero bn)
    | occ hw _ h0 _ _ _ _ =>
      rw [Nat.add_zero, hw, Option.getD_some] at hb0; exact absurd h0 hb0
    | bin hw hnf hne hlt hent hrest =>
      have ⟨hpref, htail⟩ := eb_denseWatchSlice_binPrefix (Nat.le_of_succ_le_succ hle)
        (fun j hj => by
          rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hbin (j + 1) (Nat.succ_lt_succ hj)) hrest
      refine ⟨fun k hk => ?_, ?_⟩
      · cases k with
        | zero => exact ⟨_, Nat.add_zero p ▸ hw, hnf, hne, hlt, hent⟩
        | succ k' =>
          obtain ⟨w', hw', hprops⟩ := hpref k' (Nat.lt_of_succ_lt_succ hk)
          exact ⟨w', (Nat.add_right_comm p k' 1).symm ▸ hw', hprops⟩
      · rw [← Nat.add_assoc, Nat.add_right_comm p bn 1, Nat.add_sub_add_right]; exact htail

private theorem eb_watchSlice_relocate {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit : Nat} :
    ∀ {p rem : Nat}, (∀ k < rem, wstk'[p + k]? = wstk[p + k]?) →
      WatchSliceOk F_cur cv alen ar wstk lit p rem →
      WatchSliceOk F_cur cv alen ar wstk' lit p rem := by
  intro p rem hcp hsl
  induction hsl with
  | empty => exact .empty
  | @bin p rem w0 hw hnf hne hlt hent _ ih =>
    exact .bin (Nat.add_zero p ▸ (hcp 0 (Nat.zero_lt_succ _)).trans (Nat.add_zero p ▸ hw))
      hnf hne hlt hent (ih fun k hk => by
        rw [Nat.add_assoc, Nat.add_comm 1 k]; exact hcp (k + 1) (Nat.succ_lt_succ hk))
  | @large p rem w0 cref hw hc h0 hlt href _ ih =>
    exact .large (Nat.add_zero p ▸ (hcp 0 (Nat.zero_lt_succ _)).trans (Nat.add_zero p ▸ hw))
      ((hcp 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).trans hc) h0 hlt href (ih fun k hk => by
        rw [Nat.add_assoc, Nat.add_comm 2 k]; exact hcp (k + 2) (Nat.add_lt_add_right hk 2))

private theorem eb_denseWatchSlice_relocate {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit : Nat} :
    ∀ {p rem : Nat}, (∀ k < rem, wstk'[p + k]? = wstk[p + k]?) →
      DenseWatchSliceOk F_cur cv alen ar wstk lit p rem →
      DenseWatchSliceOk F_cur cv alen ar wstk' lit p rem := by
  intro p rem hcp hsl
  induction hsl with
  | empty => exact .empty
  | @bin p rem w0 hw hnf hne hlt hent _ ih =>
    exact .bin (Nat.add_zero p ▸ (hcp 0 (Nat.zero_lt_succ _)).trans (Nat.add_zero p ▸ hw))
      hnf hne hlt hent (ih fun k hk => by
        rw [Nat.add_assoc, Nat.add_comm 1 k]; exact hcp (k + 1) (Nat.succ_lt_succ hk))
  | @occ p rem w0 cref hw hc h0 h3 hlt href _ ih =>
    exact .occ (Nat.add_zero p ▸ (hcp 0 (Nat.zero_lt_succ _)).trans (Nat.add_zero p ▸ hw))
      ((hcp 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).trans hc) h0 h3 hlt href (ih fun k hk => by
        rw [Nat.add_assoc, Nat.add_comm 2 k]; exact hcp (k + 2) (Nat.add_lt_add_right hk 2))

private theorem eb_watchSlice_prepend_bins {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk' : List (BitVec 32)} {lit : Nat} :
    ∀ {n p rem : Nat},
      (∀ j < n, ∃ w0, wstk'[p + j]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32 ∧
        w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) →
      WatchSliceOk F_cur cv alen ar wstk' lit (p + n) rem →
      WatchSliceOk F_cur cv alen ar wstk' lit p (rem + n)
  | 0, _, _, _, hsl => by rw [Nat.add_zero] at hsl ⊢; exact hsl
  | n + 1, p, rem, hbins, hsl => by
    obtain ⟨w0, hw0, hnf, hne, hlt, hent⟩ := hbins 0 (Nat.zero_lt_succ _)
    have hsl' := eb_watchSlice_prepend_bins (n := n) (p := p + 1) (rem := rem)
      (fun j hj => by
        rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hbins (j + 1) (Nat.succ_lt_succ hj))
      ((Nat.add_right_comm p n 1).symm ▸ hsl)
    exact (Nat.add_assoc rem n 1).symm ▸ .bin (Nat.add_zero p ▸ hw0) hnf hne hlt hent hsl'

private theorem eb_denseWatchSlice_prepend_bins {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk' : List (BitVec 32)} {lit : Nat} :
    ∀ {n p rem : Nat},
      (∀ j < n, ∃ w0, wstk'[p + j]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32 ∧
        w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) →
      DenseWatchSliceOk F_cur cv alen ar wstk' lit (p + n) rem →
      DenseWatchSliceOk F_cur cv alen ar wstk' lit p (rem + n)
  | 0, _, _, _, hsl => by rw [Nat.add_zero] at hsl ⊢; exact hsl
  | n + 1, p, rem, hbins, hsl => by
    obtain ⟨w0, hw0, hnf, hne, hlt, hent⟩ := hbins 0 (Nat.zero_lt_succ _)
    have hsl' := eb_denseWatchSlice_prepend_bins (n := n) (p := p + 1) (rem := rem)
      (fun j hj => by
        rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hbins (j + 1) (Nat.succ_lt_succ hj))
      ((Nat.add_right_comm p n 1).symm ▸ hsl)
    exact (Nat.add_assoc rem n 1).symm ▸ .bin (Nat.add_zero p ▸ hw0) hnf hne hlt hent hsl'

private theorem eb_modeWatchesInv_of_sortBinaryWatches {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {wstk' : List (BitVec 32)}
    (hwt : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk)
    (hlay' : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec wstk')
    (hsort : ∀ l < 2 * h.cur_vars.toNat,
      let off := watchOff vs.watch_vec l
      let sz := watchSize vs.watch_vec l
      ∃ bn ≤ sz,
        (∀ j < bn,
          (vs.watch_stk[off + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
          ∃ k < bn, wstk'[off + j]? = vs.watch_stk[off + k]?) ∧
        (∀ j, bn ≤ j → j < sz → wstk'[off + j]? = vs.watch_stk[off + j]?)) :
    ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec wstk' := by
  by_cases hd0 : h.dense_mode = 0#64
  · simp only [ModeWatchesInv, hd0, ↓reduceIte] at hwt ⊢
    refine ⟨hlay', fun l hl => ?_⟩
    obtain ⟨bn, hbn, hpref, htail⟩ := hsort l hl
    have ⟨hbins, hsl_tail⟩ := eb_watchSlice_binPrefix hbn (fun j hj => (hpref j hj).1)
      (hwt.slices l hl)
    have hsl_tail' := eb_watchSlice_relocate (wstk' := wstk') (fun k hk => by
      rw [Nat.add_assoc]
      exact htail (bn + k) (Nat.le_add_right bn k)
        (Nat.sub_add_cancel hbn ▸ Nat.add_comm bn k ▸ Nat.add_lt_add_right hk bn)) hsl_tail
    rw [← Nat.sub_add_cancel hbn]
    refine eb_watchSlice_prepend_bins (fun j hj => ?_) hsl_tail'
    obtain ⟨k, hk, heq⟩ := (hpref j hj).2; obtain ⟨w0, hw0, hprops⟩ := hbins k hk
    exact ⟨w0, heq.trans hw0, hprops⟩
  · simp only [ModeWatchesInv, hd0, ↓reduceIte] at hwt ⊢
    refine ⟨hlay', fun l hl => ?_⟩
    obtain ⟨bn, hbn, hpref, htail⟩ := hsort l hl
    have ⟨hbins, hsl_tail⟩ := eb_denseWatchSlice_binPrefix hbn (fun j hj => (hpref j hj).1)
      (hwt.slices l hl)
    have hsl_tail' := eb_denseWatchSlice_relocate (wstk' := wstk') (fun k hk => by
      rw [Nat.add_assoc]
      exact htail (bn + k) (Nat.le_add_right bn k)
        (Nat.sub_add_cancel hbn ▸ Nat.add_comm bn k ▸ Nat.add_lt_add_right hk bn)) hsl_tail
    rw [← Nat.sub_add_cancel hbn]
    refine eb_denseWatchSlice_prepend_bins (fun j hj => ?_) hsl_tail'
    obtain ⟨k, hk, heq⟩ := (hpref j hj).2; obtain ⟨w0, hw0, hprops⟩ := hbins k hk
    exact ⟨w0, heq.trans hw0, hprops⟩

private theorem eb_core_with_wstk {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {wstk' : List (BitVec 32)}
    (hc : CongDenseCore F0 F_cur h vs) (hlen : ArrLensOk h congExtractBinsArrs vs)
    (hwl : wstk'.length = h.wcap.toNat)
    (hlay' : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec wstk')
    (hsort : ∀ l < 2 * h.cur_vars.toNat,
      let off := watchOff vs.watch_vec l
      let sz := watchSize vs.watch_vec l
      ∃ bn ≤ sz,
        (∀ j < bn,
          (vs.watch_stk[off + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
          ∃ k < bn, wstk'[off + j]? = vs.watch_stk[off + k]?) ∧
        (∀ j, bn ≤ j → j < sz → wstk'[off + j]? = vs.watch_stk[off + j]?)) :
    ArrLensOk h congExtractBinsArrs (vs.set .watch_stk wstk') ∧
    CongDenseCore F0 F_cur h (vs.set .watch_stk wstk') := by
  have hwt' := eb_modeWatchesInv_of_sortBinaryWatches hc.witness.watches hlay' hsort
  exact ⟨cg_arrLensOk_set hlen (by change wstk'.length = h.wcap.toNat; exact hwl),
    { hc with witness :=
      { ext_sound := hc.witness.ext_sound, inconsistent_sound := hc.witness.inconsistent_sound,
        arena := hc.witness.arena, watches := hwt',
        cur_level_le := hc.witness.cur_level_le, trail_lits_lt := hc.witness.trail_lits_lt,
        trail_vars_nodup := hc.witness.trail_vars_nodup, vals_domain := hc.witness.vals_domain,
        vals_neg_iff := hc.witness.vals_neg_iff, trail_vals_true := hc.witness.trail_vals_true,
        vals_pos_on_trail := hc.witness.vals_pos_on_trail, vals_lvl_le := hc.witness.vals_lvl_le,
        dec_earliest := hc.witness.dec_earliest, levels_inhabited := hc.witness.levels_inhabited,
        vals_level0_sound := hc.witness.vals_level0_sound,
        trail_pos_inv := hc.witness.trail_pos_inv,
        vals_level0_rsn_none := hc.witness.vals_level0_rsn_none,
        frame_trail_lt := hc.witness.frame_trail_lt,
        frame_trail_mono := hc.witness.frame_trail_mono,
        frame_trail_before_lt := hc.witness.frame_trail_before_lt,
        reason_inv := hc.witness.reason_inv, reason_lit_mem := hc.witness.reason_lit_mem,
        srch_ok := hc.witness.srch_ok } }⟩

private theorem eb_carve_sep {H A B R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ (A ⋆ B) ⋆ R) m) : (H ⋆ A ⋆ (B ⋆ R)) m := by
  rw [← sep_assoc H A B, sep_assoc (H ⋆ A) B R] at hm; exact hm
private theorem eb_merge_sep {H A B R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ A ⋆ (B ⋆ R)) m) : (H ⋆ (A ⋆ B) ⋆ R) m := by
  rw [← sep_assoc (H ⋆ A) B R, sep_assoc H A B] at hm; exact hm
private theorem eb_carve_scr_left {H S A V Rest R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ (S ⋆ A ⋆ V ⋆ Rest) ⋆ R) m) : (S ⋆ (H ⋆ A ⋆ V ⋆ Rest ⋆ R)) m := by
  have h1 : H ⋆ (S ⋆ A ⋆ V ⋆ Rest) = S ⋆ (H ⋆ A ⋆ V ⋆ Rest) := by
    rw [sep_assoc S A V, sep_assoc S (A ⋆ V) Rest, ← sep_assoc H S (A ⋆ V ⋆ Rest), sep_comm H S,
      sep_assoc S H (A ⋆ V ⋆ Rest), ← sep_assoc H (A ⋆ V) Rest, ← sep_assoc H A V]
  rw [h1, sep_assoc] at hm; exact hm
private theorem eb_merge_scr_left {H S A V Rest R : Mem 64 → Prop} {m : Mem 64}
    (hm : (S ⋆ (H ⋆ A ⋆ V ⋆ Rest ⋆ R)) m) : (H ⋆ (S ⋆ A ⋆ V ⋆ Rest) ⋆ R) m := by
  have h1 : H ⋆ (S ⋆ A ⋆ V ⋆ Rest) = S ⋆ (H ⋆ A ⋆ V ⋆ Rest) := by
    rw [sep_assoc S A V, sep_assoc S (A ⋆ V) Rest, ← sep_assoc H S (A ⋆ V ⋆ Rest), sep_comm H S,
      sep_assoc S H (A ⋆ V ⋆ Rest), ← sep_assoc H (A ⋆ V) Rest, ← sep_assoc H A V]
  rw [h1, sep_assoc]; exact hm

private theorem eb_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem eb_ld_r {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, S m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  eb_ld_l (sep_comm P S ▸ hm) hl
private theorem eb_st_l {P P' S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ S) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem eb_st_r {P S S' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, S m1 → storeOk m1 t a ∧ S' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P ⋆ S') (storeMem m t a v) :=
  let ⟨h1, h2⟩ := eb_st_l (sep_comm P S ▸ hm) hs; ⟨h1, sep_comm S' P ▸ h2⟩
private theorem eb_arr_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    {m : Mem 64} (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P _ ▸ hm)
private theorem eb_hdr_ld_base {hp val : BitVec 64} {h : FullHdr} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h.At hp = m1) : loadVal m1 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes m1 := hh; rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem eb_hdr_st_base {hp v0 v : BitVec 64} {h h' : FullHdr} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hh : h.At hp = m1) : storeOk m1 i64 (hp + BitVec.ofNat 64 off) ∧
    Eq (h'.At hp) (storeMem m1 i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes m1 := hh; rw [hsp] at hm1
  have hr := store_cell64 v hm1; refine ⟨hr.1, ?_⟩; show bytes hp h'.toBytes _
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]; exact hr.2

section HeadKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
variable {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}

private theorem eb_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (hm : (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs vs ⋆ R) m) (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl
    (eb_ld_l hm fun h1 => eb_ld_l h1 fun h2 => eb_hdr_ld_base hoff hs h2) hk

private theorem eb_st_hdr {off : Nat} {h' : FullHdr} {v0 v : BitVec 64} {va : Arg Val i64}
    {k : Expr Val Cont rs} (hm : (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs vs ⋆ R) m)
    (hv : va.val = v) (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hcfg : h.CfgEq h')
    (hk : ∀ m', (Eq (h'.At hp) ⋆ ArrSet h' congExtractBinsArrs vs ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) va (.var p.1) k) m := by
  have hst := eb_st_l hm fun h1 => eb_st_l h1 fun h2 => eb_hdr_st_base hoff hs hupd h2
  refine head_wp_add rfl rfl <| head_wp_store hv rfl ⟨hst.1, ?_⟩ hk
  rw [← ArrSet.congr_hdr hcfg]; exact hst.2

private theorem eb_ld_arena {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hm : (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs vs ⋆ R) m) (hn : idx.toNat = n)
    (hi : n < vs.arena.length) (hk : wp Γ Q X (k (vs.arena[n]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.arena, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl
    (eb_addr4 hn ▸ eb_ld_l (eb_carve_scr_arena_vals h vs ▸ hm) fun h1 => eb_ld_r h1 fun h2 =>
      eb_ld_l h2 fun h3 => eb_ld_l h3 fun h4 => eb_arr_r (by decide) hi h4) hk

private theorem eb_ld_scr {base idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hm : (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs vs ⋆ R) m) (hb : h.scratch_buf = base)
    (hn : idx.toNat = n) (hi : n < vs.scratch_buf.length)
    (hk : wp Γ Q X (k (vs.scratch_buf[n]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl
    (hb ▸ eb_addr4 hn ▸ eb_ld_l (eb_carve_scr_arena_vals h vs ▸ hm) fun h1 => eb_ld_r h1 fun h2 =>
      eb_ld_l h2 fun h3 => eb_ld_l h3 fun h4 => loadVal_array (by decide) hi h4) hk

private theorem eb_st_scr {idx : BitVec 64} {n : Nat} {v : BitVec 32} {k : Expr Val Cont rs}
    (hm : (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs vs ⋆ R) m) (hn : idx.toNat = n)
    (hi : n < vs.scratch_buf.length)
    (hk : ∀ m', (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs
      (vs.set .scratch_buf (vs.scratch_buf.set n v)) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.scratch_buf, .var o.1, ())) fun p =>
      .store (t := i32) (.var v) (.var p.1) k) m := by
  have hst := eb_st_l (eb_carve_scr_arena_vals h vs ▸ hm) fun h1 => eb_st_r h1 fun h2 =>
    eb_st_l h2 fun h3 => eb_st_l h3 fun h4 => store_array (t := i32) v (by decide) hi h4
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_store rfl (eb_addr4 hn) ⟨hst.1, ?_⟩ hk
  rw [← eb_merge_scr h vs (vs.scratch_buf.set n v)]; exact hst.2

private theorem eb_chk_val0 {lit : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (hm : (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs vs ⋆ R) m)
    (hi : lit.toNat < vs.values.length)
    (hT : wp Γ Q X e₁ m) (hF : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var lit, ())) fun p0 =>
      .let_ (Op.mk (.add i64) (.var h.values, .var p0.1, ())) fun p1 =>
      .load i8 (.var p1.1) fun ld =>
      .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p2 =>
      .let_ (Op.mk (.sext 8 32) (.var ld, ())) fun p3 =>
      .let_ (Op.mk (.sext 8 32) (.var p2.1, ())) fun p4 =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p3.1, .var p4.1, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m := by
  have hld : loadVal m i8 (h.values + lit.setWidth 64) = some (vs.values[lit.toNat]'hi) :=
    eb_addr1 (eb_z64 lit) ▸ eb_ld_l (eb_carve_scr_arena_vals h vs ▸ hm) fun h1 =>
      eb_ld_r h1 fun h2 => eb_ld_l h2 fun h3 => eb_arr_r (t := i8) (by decide) hi h3
  exact head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_load rfl hld <|
    head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_eq rfl rfl <|
    head_wp_jnz rfl (fun _ => hT) (fun _ => hF)

private theorem eb_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl (fun ht => hT (beq_iff_eq.mp ht))
    (fun hf => hF fun heq => Bool.noConfusion ((beq_iff_eq.mpr heq).symm.trans hf))

private theorem eb_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl (fun ht => hT (bne_iff_ne.mp ht))
    (fun hf => hF (beq_iff_eq.mp (by
      cases hq : (va == vb)
      · rw [bne, hq] at hf; exact Bool.noConfusion hf
      · exact rfl)))

private theorem eb_jnz_ult {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont rs}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : ¬ va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (of_decide_eq_false hf))

private theorem eb_jnz_ule {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont rs}
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : ¬ va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule i64 .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (of_decide_eq_false hf))

end HeadKit

/-! ## 1. Callee Wrappers & Loop Invariants -/

private theorem eb_call_next {Γ : Env} {hp : BitVec 64} {cr : BitVec 32} {h : FullHdr}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {bs : List Ty} {Q : Post bs} {X : XPost}
    {k : Tup Val [i32] → Expr Val Cont bs} (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hok : ArenaOk h vs.arena) (hm : (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs vs ⋆ R) m)
    (hcont : wp Γ Q X (k (BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat cr.toNat), ()))
      m) :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
      (Arg.var hp, Arg.var cr, ()) k) m :=
  wp_call_of_spec _ _ <| hNext _ m _ X
    ⟨h, vs.arena, _, hok, eb_carve_sep (eb_carve_arena h vs ▸ hm), hcont⟩

private theorem eb_call_match {Γ : Env} {hp : BitVec 64} {x l k_lit : BitVec 32}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {bs : List Ty} {Q : Post bs} {X : XPost} {cont : Tup Val [.bool] → Expr Val Cont bs}
    (hMatch : Γ.Has "kissat_congruence_match_binary" congMatchBinarySpec)
    (hwb : WatchHdrBounds h) (hlen : ArrLensOk h congExtractBinsArrs vs)
    (hmw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk) (hx : x.toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs vs ⋆ R) m)
    (hcont : ∀ ok : Bool, (ok = true →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [x.toNat ^^^ 1, l.toNat]) ∨
      (cnfOfClauses F_cur).EntailsClause (cnfClause [x.toNat ^^^ 1, k_lit.toNat])) →
      wp Γ Q X (cont (ok, ())) m) :
    wp Γ Q X (.call (as := [i64, i32, i32, i32]) (bs := [.bool]) "kissat_congruence_match_binary"
      (Arg.var hp, Arg.var x, Arg.var l, Arg.var k_lit, ()) cont) m :=
  wp_call_of_spec _ _ <| hMatch _ m _ X ⟨F_cur, h, h.arena_len.toNat, vs.arena, vs, _, hwb,
    fun t ht => hlen t (congCountBinsArrs_sub_extractBins ht), hmw, hx,
    eb_carve_sep (eb_carve_countBins h vs ▸ hm), hcont⟩

private theorem eb_call_hasBin {Γ : Env} {hp : BitVec 64} {a b : BitVec 32}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {bs : List Ty} {Q : Post bs} {X : XPost} {cont : Tup Val [.bool] → Expr Val Cont bs}
    (hHasBin : Γ.Has "kissat_has_binary" hasBinarySpec) (hwb : WatchHdrBounds h)
    (hlen : ArrLensOk h congExtractBinsArrs vs)
    (hmw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs vs ⋆ R) m)
    (hcont : ∀ ok : Bool, (ok = true → a.toNat < 2 * h.cur_vars.toNat ∧
      b.toNat < 2 * h.cur_vars.toNat ∧ a ≠ b ∧ a ≠ b ^^^ 1#32 ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat])) →
      wp Γ Q X (cont (ok, ())) m) :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_has_binary"
      (Arg.var hp, Arg.var a, Arg.var b, ()) cont) m :=
  wp_call_of_spec _ _ <| hHasBin _ m _ X ⟨h, F_cur, h.arena_len.toNat, vs.arena, vs, _, hwb,
    fun t ht => hlen t (by revert t ht; decide), hmw,
    eb_carve_sep (eb_carve_watchBase h vs ▸ hm), hcont⟩

private theorem eb_call_addBin {Γ : Env} {hp : BitVec 64} {a b : BitVec 32}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {bs : List Ty} {Q : Post bs} {X : XPost} {cont : Tup Val [i64] → Expr Val Cont bs}
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hc : CongDenseCore F0 F_cur h vs) (hlen : ArrLensOk h congExtractBinsArrs vs)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs vs ⋆ R) m)
    (hcont : ∀ (r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' : BitVec 64)
      (vs' : ArrVals) (m' : Mem 64),
      let h' := addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
      AddBinPost F0 F_cur h h' vs vs' r → h.CfgEq h' → ArrLensOk h' congExtractBinsArrs vs' →
      CongDenseCore F0 F_cur h' vs' → h'.cur_vars = h.cur_vars → h'.fuel = h.fuel →
      h'.arena_len = h.arena_len → h'.tmp_len = h.tmp_len → h'.min_clr_len = h.min_clr_len →
      h'.extend_len = h.extend_len → h'.delayed_len = h.delayed_len → h'.d = h.d →
      vs'.arena = vs.arena → vs'.frame_trail = vs.frame_trail →
      vs'.work_stk1 = vs.work_stk1 → vs'.scratch_buf = vs.scratch_buf →
      (Eq (h'.At hp) ⋆ ArrSet h' congExtractBinsArrs vs' ⋆ R) m' → wp Γ Q X (cont (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause"
      (Arg.var hp, Arg.var a, Arg.var b, ()) cont) m := by
  refine wp_call_of_spec _ _ <| hAddBin _ m _ X
    ⟨F0, F_cur, h, vs, _, cg_addBinOk_of_core hc.bounds
      (fun t ht => hlen t (addBinArrs_sub_extractBins ht)) hc.witness hc.cur_level_zero,
      ⟨F_cur, h.arena_len.toNat, vs.arena, hc.witness.watches⟩, fun _ _ => hent,
      eb_carve_sep (eb_carve_addBin h vs ▸ hm),
      fun r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' vs' m' hp' hm_p => ?_⟩
  let h' := addBinHdr h te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
  obtain ⟨hcfg, hlen', hc', hcv, hfu, hal, htl, hmcl, hel, hdl, hd, har, hft, hws1, hscr⟩ :=
    eb_addBin_dense hc hlen hp'
  have hrem : ArrSet h' (congExtractBinsArrs.filter (· ∉ addBinArrs)) vs' =
      ArrSet h (congExtractBinsArrs.filter (· ∉ addBinArrs)) vs := by
    have hf : congExtractBinsArrs.filter (· ∉ addBinArrs) = [.arena, .work_stk1, .scratch_buf] :=
      by decide
    rw [hf]; simp only [ArrSet.cons, ArrSet.nil, arrset_simp, har, hws1, hscr]; rfl
  have hm_out : (Eq (h'.At hp) ⋆ ArrSet h' congExtractBinsArrs vs' ⋆ R) m' := by
    rw [eb_carve_addBin h' vs', hrem]; exact eb_merge_sep hm_p
  exact hcont r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' vs' m' hp'
    hcfg hlen' hc' hcv hfu hal htl hmcl hel hdl hd har hft hws1 hscr hm_out

private def EbPhase1Inv (F_cur : List (List Nat)) (hp : BitVec 64) (h : FullHdr) (vs0 : ArrVals)
    (R : Mem 64 → Prop) (npairs p : BitVec 64) (m : Mem 64) : Prop :=
  npairs.toNat ≤ h.scratch_cap.toNat ∧ npairs.toNat % 2 = 0 ∧ p.toNat ≤ h.arena_len.toNat ∧
  (p.toNat = h.arena_len.toNat ∨ p.toNat ∈ arenaClauseRefs vs0.arena h.arena_len.toNat) ∧
  ∃ scr : List (BitVec 32), scr.length = h.scratch_cap.toNat ∧
    (∀ j, 2 * j + 1 < npairs.toNat →
      (scr[2 * j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (scr[2 * j + 1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(scr[2 * j]?.getD 0#32).toNat, (scr[2 * j + 1]?.getD 0#32).toNat])) ∧
    (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs (vs0.set .scratch_buf scr) ⋆ R) m

private def EbExitState (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64) (h0 : FullHdr)
    (vs0 : ArrVals) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ h' : FullHdr, ∃ vs' : ArrVals,
    h0.CfgEq h' ∧ ArrLensOk h' congExtractBinsArrs vs' ∧ CongDenseCore F0 F_cur h' vs' ∧
    h'.cur_vars = h0.cur_vars ∧ h'.fuel = h0.fuel ∧ h'.arena_len = h0.arena_len ∧
    h'.tmp_len = h0.tmp_len ∧ h'.min_clr_len = h0.min_clr_len ∧
    h'.extend_len = h0.extend_len ∧ h'.delayed_len = h0.delayed_len ∧ h'.d = h0.d ∧
    vs'.arena = vs0.arena ∧ vs'.frame_trail = vs0.frame_trail ∧
    vs'.glue_used[23]? = vs0.glue_used[23]? ∧
    (Eq (h'.At hp) ⋆ ArrSet h' congExtractBinsArrs vs' ⋆ R) m

private def EbPhase2Inv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64) (h0 : FullHdr)
    (vs0 : ArrVals) (scr_end : List (BitVec 32)) (npairs : BitVec 64) (R : Mem 64 → Prop)
    (bi : BitVec 64) (m : Mem 64) : Prop :=
  bi.toNat ≤ npairs.toNat ∧ bi.toNat % 2 = 0 ∧
  ∃ h' : FullHdr, ∃ vs' : ArrVals,
    h0.CfgEq h' ∧ ArrLensOk h' congExtractBinsArrs vs' ∧ CongDenseCore F0 F_cur h' vs' ∧
    h'.cur_vars = h0.cur_vars ∧ h'.fuel = h0.fuel ∧ h'.arena_len = h0.arena_len ∧
    h'.tmp_len = h0.tmp_len ∧ h'.min_clr_len = h0.min_clr_len ∧
    h'.extend_len = h0.extend_len ∧ h'.delayed_len = h0.delayed_len ∧ h'.d = h0.d ∧
    vs'.arena = vs0.arena ∧ vs'.frame_trail = vs0.frame_trail ∧ vs'.scratch_buf = scr_end ∧
    vs'.glue_used[23]? = vs0.glue_used[23]? ∧
    (Eq (h'.At hp) ⋆ ArrSet h' congExtractBinsArrs vs' ⋆ R) m

/-! ## 2. Main `kissat_congruence_extract_binaries` WP Proof -/

/-- FrameCalc WP proof of `kissat_congruence_extract_binaries`. -/
public theorem kissat_congruence_extract_binaries_wp (Γ : Env)
    (hCountBins : Γ.Has "kissat_congruence_count_binaries" congCountBinsSpec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hMatch : Γ.Has "kissat_congruence_match_binary" congMatchBinarySpec)
    (hHasBin : Γ.Has "kissat_has_binary" hasBinarySpec)
    (hSortBin : Γ.Has "kissat_sort_binary_watches" sortBinaryWatchesSpec)
    (hSortLex : Γ.Has "kissat_congruence_sort_lex_pairs" congSortLexPairsSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec) :
    ∀ args m Q X, congExtractBinariesSpec args m Q X →
      Func.wp Γ kissat_congruence_extract_binaries_body args m Q X := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m0 Q X ⟨F0, F_cur, h, vs, R, hlen, hcore, hm0, hQ⟩
  have hsc30 : h.scratch_cap.toNat < 2 ^ 30 :=
    Nat.lt_of_lt_of_le hcore.caps.scratch_cap_lt (by decide)
  have hac30 : h.arena_cap.toNat < 2 ^ 30 :=
    Nat.lt_of_lt_of_le hcore.bounds.arena_cap_lt (by decide)
  have hcv_le := hcore.bounds.cur_vars_le; have hal_le := hcore.bounds.arena_len_le
  refine eb_func_wp rfl <| eb_ld_hdr hm0 (by decide) h.slice_inconsistent <|
    eb_jnz_ne rfl rfl (fun hinc => head_wp_ret rfl <| hQ 20#64 h vs m0 rfl hlen hcore rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl (Or.inr rfl)
      (fun _ => cg_unsat_of_inconsistent hcore.witness hinc) rfl hm0) (fun _ => ?_)
  refine wp_call_of_spec _ _ <| hCountBins _ m0 _ X
    ⟨h, vs, _, cg_watchHdrBounds_of_denseHdr hcore.bounds,
      fun t ht => hlen t (congCountBinsArrs_sub_extractBins ht),
      cg_watchBounds_of_dense hcore.bounds hcore.witness,
      eb_carve_sep (eb_carve_countBins h vs ▸ hm0), ?_⟩
  intro ws1' m1 hws1' hm1
  let vs1 := vs.set .work_stk1 ws1'
  have ⟨hlen1, hc1⟩ := eb_core_with_ws1 hcore hlen hws1'
  have hscr1l : vs1.scratch_buf.length = h.scratch_cap.toNat := hlen1 .scratch_buf (by decide)
  have har1l : vs1.arena.length = h.arena_cap.toNat := hlen1 .arena (by decide)
  have hvals1l : vs1.values.length = 2 * h.max_vars.toNat := hlen1 .values (by decide)
  have hm1_eb : (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs vs1 ⋆ R) m1 := by
    rw [← eb_merge_ws1 h vs ws1']; exact eb_merge_sep hm1
  have href0 : (0#64 : BitVec 64).toNat = h.arena_len.toNat ∨
      (0#64 : BitVec 64).toNat ∈ arenaClauseRefs vs1.arena h.arena_len.toNat :=
    match Nat.eq_zero_or_pos h.arena_len.toNat with
    | .inl h0 => Or.inl h0.symm
    | .inr hpos => Or.inr (cg_arenaClauseRefs_zero_mem hc1.witness.arena hpos)
  refine eb_ld_hdr hm1_eb (by decide) h.slice_arena_len <|
    eb_ld_hdr hm1_eb (by decide) h.slice_arena <| eb_ld_hdr hm1_eb (by decide) h.slice_values <|
    eb_ld_hdr hm1_eb (by decide) h.slice_scratch_buf <|
    eb_ld_hdr hm1_eb (by decide) h.slice_scratch_cap ?_
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun xs mp => EbPhase1Inv F_cur hp h vs1 R xs.1 xs.2.1 mp)
    (fun xs _ => h.arena_len.toNat - xs.2.1.toNat)
    (fun _ hJ1 => head_wp_jump rfl rfl (hJ1 _ _ ⟨Nat.zero_le _, by decide, Nat.zero_le _, href0,
      vs1.scratch_buf, hscr1l, fun _ h => absurd h (Nat.not_lt_zero _), by
        rw [show vs1.set .scratch_buf vs1.scratch_buf = vs1 by ext a <;> cases a <;> rfl]
        exact hm1_eb⟩)) ?_
  rintro _ ⟨npairs, p, ticks, ⟨⟩⟩ mp
    ⟨hnp_le, hnp_ev, hp_le, hp_ref, scr_l, hscrl_l, hpairs, hmp⟩ hJ1
  rw [Blocks.get_here]; dsimp only
  let vsl := vs1.set .scratch_buf scr_l
  have ⟨hlenl, hcl⟩ := eb_core_with_scr hc1 hlen1 hscrl_l
  refine wp_join_group (ts := []) (fun _ m' => mp = m') ?_ ?_
  · rintro _ _ m' rfl; rw [Blocks.get_here]
    have hlay_l : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vsl.watch_vec vsl.watch_stk := by
      have hwt := hcl.witness.watches
      by_cases hd0 : h.dense_mode = 0#64 <;>
        simp only [ModeWatchesInv, hd0, ↓reduceIte] at hwt <;> exact hwt.layout
    refine wp_call_of_spec _ _ <| hSortBin _ mp _ X
      ⟨h, vsl, _, cg_watchHdrBounds_of_denseHdr hcl.bounds,
        fun t ht => hlenl t (by revert t ht; decide), hlay_l,
        eb_carve_sep (eb_carve_watchBase h vsl ▸ hmp),
        fun wstk' m_w hwl' hlay' hsort hm_w => ?_⟩
    let vsw := vsl.set .watch_stk wstk'
    have ⟨hlenw, hcw⟩ := eb_core_with_wstk hcl hlenl hwl' hlay' hsort
    have hm_w' : (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs vsw ⋆ R) m_w := by
      have hrem : ArrSet h (congExtractBinsArrs.filter (· ∉ watchBaseArrs)) vsw =
          ArrSet h (congExtractBinsArrs.filter (· ∉ watchBaseArrs)) vsl :=
        ArrSet.congr_vals fun t ht => by
          have hne : t ≠ .watch_stk := fun he => absurd (he ▸ ht) (by decide)
          exact ArrVals.get_set_ne vsl hne wstk'
      rw [eb_carve_watchBase h vsw, hrem]; exact eb_merge_sep hm_w
    let P_lex : BitVec 32 → BitVec 32 → Prop := fun x y =>
      x.toNat < 2 * h.cur_vars.toNat ∧ y.toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [x.toNat, y.toNat])
    have hP_sym : ∀ x y, P_lex x y → P_lex y x := fun x y ⟨hx, hy, hent⟩ =>
      ⟨hy, hx, cg_entails_perm_clause (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
        exact hl.symm) hent⟩
    have hnp_half : (npairs >>> (1 : Nat)).toNat = npairs.toNat / 2 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have h2half : 2 * (npairs >>> (1 : Nat)).toNat = npairs.toNat :=
      hnp_half.symm ▸ eb_even_half_eq hnp_ev
    refine head_wp_sext rfl (by decide) <| head_wp_lshr_imm (c := 1) rfl (by decide) <|
      wp_call_of_spec _ _ <| hSortLex _ m_w _ X
      ⟨P_lex, scr_l, _, hP_sym, h2half.symm ▸ hscrl_l.symm ▸ hnp_le,
        hscrl_l.symm ▸ Nat.lt_trans hsc30 (by decide), fun j hj => hpairs j (by
          have h1 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt (hnp_half ▸ hj))
          rw [Nat.mul_succ, eb_even_half_eq hnp_ev] at h1; exact Nat.lt_of_succ_le h1),
        eb_carve_scr_left (eb_carve_scr_arena_vals h vsw ▸ hm_w'), ?_⟩
    intro scr_s m_s hscr_sl hpairs_s _ hm_s
    let vss := vsw.set .scratch_buf scr_s
    have ⟨hlens, hcs⟩ := eb_core_with_scr hcw hlenw (hscr_sl.trans hscrl_l)
    have hm_s' : (Eq (h.At hp) ⋆ ArrSet h congExtractBinsArrs vss ⋆ R) m_s := by
      rw [← eb_merge_scr h vsw scr_s]; exact eb_merge_scr_left hm_s
    refine wp_join_group (ts := [i64]) (fun _ mx => EbExitState F0 F_cur hp h vs R mx)
      (fun _ _ mx ⟨h', vs', hcfg', hlen', hc', hcv', hfu', hal', htl', hmcl', hel', hdl', hd',
        har', hft', hgu', hmx⟩ => by
        rw [Blocks.get_here]
        refine wp_join_group (ts := [i64]) (fun xs mr => Q xs mr)
          (fun _ xs mr hqr => by rw [Blocks.get_here]; exact head_wp_ret rfl hqr) ?_
        intro _ hRet
        exact eb_ld_hdr hmx (by decide) h'.slice_inconsistent <| eb_jnz_ne rfl rfl
          (fun hinc => head_wp_jump rfl rfl <| hRet _ _ <| hQ 20#64 h' vs' mx hcfg' hlen' hc'
            hcv' hfu' hal' htl' hmcl' hel' hdl' hd' har' hft' (Or.inr rfl)
            (fun _ => cg_unsat_of_inconsistent hc'.witness hinc) hgu' hmx)
          (fun _ => head_wp_jump rfl rfl <| hRet _ _ <| hQ 1#64 h' vs' mx hcfg' hlen' hc'
            hcv' hfu' hal' htl' hmcl' hel' hdl' hd' har' hft' (Or.inl rfl)
            (fun h20 => absurd h20 (by decide)) hgu' hmx)) ?_
    intro _ hJs
    refine wp_loop_inv (ts := [i64])
      (fun xs m2 => EbPhase2Inv F0 F_cur hp h vs scr_s npairs R xs.1 m2)
      (fun xs _ => npairs.toNat - xs.1.toNat)
      (fun _ hJ2 => head_wp_jump rfl rfl (hJ2 _ _ ⟨Nat.zero_le _, by decide, h, vss, rfl, hlens,
        hcs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm_s'⟩)) ?_
    rintro _ ⟨bi, ⟨⟩⟩ m2 ⟨_, hbi_ev, h', vs', hcfg', hlen', hc', hcv', hfu', hal', htl',
      hmcl', hel', hdl', hd', har', hft', hscr', hgu', hm2⟩ hJ2
    rw [Blocks.get_here]; dsimp only
    refine eb_jnz_ult (fun hbi_lt => ?_) (fun _ => head_wp_jump rfl rfl (hJs _ _ ⟨h', vs', hcfg',
      hlen', hc', hcv', hfu', hal', htl', hmcl', hel', hdl', hd', har', hft', hgu', hm2⟩))
    have hscr'l : vs'.scratch_buf.length = h.scratch_cap.toNat := by
      have hsc_eq : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg'
      rw [← hsc_eq]; exact hlen' .scratch_buf (by decide)
    obtain ⟨hdiv, h2k, h2le, hbi1, hbi2n, h0lt, h1lt, hev2, hdec2⟩ :=
      eb_even_step hbi_lt hbi_ev hnp_ev hnp_le hsc30
    have hscr_buf_eq : h'.scratch_buf = h.scratch_buf := congrArg FullHdrCfg.scratch_buf hcfg'
    have hbi0 : bi.toNat < vs'.scratch_buf.length := hscr'l.symm ▸ h0lt
    have hbi1l : bi.toNat + 1 < vs'.scratch_buf.length := hscr'l.symm ▸ h1lt
    refine eb_ld_scr hm2 hscr_buf_eq rfl hbi0 <| head_wp_add rfl rfl <|
      eb_ld_scr hm2 hscr_buf_eq hbi1 hbi1l <| head_wp_add rfl rfl ?_
    have hk_pair := hpairs_s (bi.toNat / 2) (hnp_half.symm ▸ hdiv)
    have hla_eq : vs'.scratch_buf[bi.toNat]'hbi0 = scr_s[2 * (bi.toNat / 2)]?.getD 0#32 := by
      rw [← h2k, ← hscr', List.getElem?_eq_getElem hbi0, Option.getD_some]
    have hlb_eq : vs'.scratch_buf[bi.toNat + 1]'hbi1l =
        scr_s[2 * (bi.toNat / 2) + 1]?.getD 0#32 := by
      rw [← h2k, ← hscr', List.getElem?_eq_getElem hbi1l, Option.getD_some]
    have hbin_ent : (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(vs'.scratch_buf[bi.toNat]'hbi0).toNat,
          (vs'.scratch_buf[bi.toNat + 1]'hbi1l).toNat]) :=
      hla_eq.symm ▸ hlb_eq.symm ▸ hk_pair.2.2
    refine wp_join_group (ts := [])
      (fun _ m2' => EbPhase2Inv F0 F_cur hp h vs scr_s npairs R (bi + 2#64) m2')
      (fun _ _ m2' hst => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ2 _ _ hdec2 hst))
      ?_
    intro _ hJs2
    refine eb_call_hasBin hHasBin (cg_watchHdrBounds_of_denseHdr hc'.bounds) hlen'
      hc'.witness.watches hm2 fun ok _ => head_wp_jnz rfl
      (fun _ => head_wp_jump rfl rfl (hJs2 () m2 ⟨hbi2n.symm ▸ h2le, hev2, h', vs', hcfg', hlen',
        hc', hcv', hfu', hal', htl', hmcl', hel', hdl', hd', har', hft', hscr', hgu', hm2⟩))
      (fun _ => ?_)
    refine eb_call_addBin hAddBin hc' hlen' hbin_ent hm2
      fun r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' vs'' m'' hp'' hcfg''
        hlen'' hc'' hcv'' hfu'' hal'' htl'' hmcl'' hel'' hdl'' hd'' har'' hft'' _ hscr'' hm'' => ?_
    have hgu'' : vs''.glue_used[23]? = vs.glue_used[23]? := hp''.glue_used_23_eq.trans hgu'
    refine eb_jnz_eq rfl rfl (fun hr20 => head_wp_ret rfl <| hQ 20#64 _ vs'' m''
      (FullHdr.CfgEq.trans hcfg' hcfg'') hlen'' hc'' (hcv''.trans hcv') (hfu''.trans hfu')
      (hal''.trans hal') (htl''.trans htl') (hmcl''.trans hmcl') (hel''.trans hel')
      (hdl''.trans hdl') (hd''.trans hd') (har''.trans har') (hft''.trans hft') (Or.inr rfl)
      (fun _ => (hp''.on_20 hr20).1) hgu'' hm'') (fun _ => eb_jnz_eq rfl rfl (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl (hJs2 () m'' ⟨hbi2n.symm ▸ h2le, hev2, _, vs'',
        FullHdr.CfgEq.trans hcfg' hcfg'', hlen'', hc'', hcv''.trans hcv', hfu''.trans hfu',
        hal''.trans hal', htl''.trans htl', hmcl''.trans hmcl', hel''.trans hel', hdl''.trans hdl',
        hd''.trans hd', har''.trans har', hft''.trans hft', hscr''.trans hscr', hgu'', hm''⟩)))
    obtain ⟨hcfg_r, hlen_r, hc_r⟩ := eb_set_oom_ant_dense hc'' hlen''
    let h_ab := addBinHdr h' te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl'
    let h_r := (h_ab.set_oom 1#64).set_ant_sz 1#64
    refine eb_st_hdr hm'' rfl (by decide) h_ab.slice_oom (h_ab.set_oom_toBytes 1#64) rfl
      fun m_o hm_o => eb_st_hdr hm_o rfl (by decide) (h_ab.set_oom 1#64).slice_ant_sz
        ((h_ab.set_oom 1#64).set_ant_sz_toBytes 1#64) rfl fun m_a hm_a =>
      head_wp_jump rfl rfl (hJs _ _ ⟨h_r, vs'', (hcfg'.trans hcfg'').trans hcfg_r, hlen_r, hc_r,
        hcv''.trans hcv', hfu''.trans hfu', hal''.trans hal', htl''.trans htl', hmcl''.trans hmcl',
        hel''.trans hel', hdl''.trans hdl', hd''.trans hd', har''.trans har', hft''.trans hft',
        hgu'', hm_a⟩)
  · intro _ hExit
    refine eb_jnz_ult (fun hp_lt => eb_jnz_ult (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl (hExit () mp rfl)))
      (fun _ => head_wp_jump rfl rfl (hExit () mp rfl))
    have hcr_mem : p.toNat ∈ arenaClauseRefs vsl.arena h.arena_len.toNat :=
      hp_ref.elim (fun heq => absurd heq (Nat.ne_of_lt hp_lt)) id
    have hwf := hcl.witness.arena.refs_wf p.toNat hcr_mem
    have hwf_ge : p.toNat + 6 ≤ arenaNextOff vsl.arena h.arena_len.toNat p.toNat :=
      Nat.le_trans (Nat.add_le_add_left hwf.2.1 (p.toNat + 3)) hwf.2.2.1
    have hwf_le : arenaNextOff vsl.arena h.arena_len.toNat p.toNat ≤ h.arena_len.toNat :=
      hwf.2.2.2.1
    have hp6_cap : p.toNat + 6 ≤ h.arena_cap.toNat :=
      Nat.le_trans hwf_ge (Nat.le_trans hwf_le hal_le)
    have hp0 : p.toNat < h.arena_cap.toNat := Nat.lt_of_lt_of_le hp_lt hal_le
    have ⟨hp2_n, hp2⟩ := eb_add_lt (p := p) (d := 2#64) (by decide) hp6_cap hac30
    have hvsl_ar_l : vsl.arena.length = h.arena_cap.toNat := har1l
    refine eb_ld_arena hmp rfl (har1l.symm ▸ hp0) <| head_wp_add rfl rfl <|
      eb_ld_arena hmp hp2_n (har1l.symm ▸ hp2) <| head_wp_trunc rfl (by decide) <|
      eb_call_next hNext (cg_arenaOk_of_dense hcl.bounds hvsl_ar_l) hmp <|
      head_wp_zext rfl (by decide) <| head_wp_add rfl rfl ?_
    have hp32_eq : (p.setWidth 32).toNat = p.toNat := by
      rw [BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans hp0 hac30) (by decide))]
    let np :=
      (BitVec.ofNat 32 (arenaNextOff vsl.arena h.arena_len.toNat (p.setWidth 32).toNat)).setWidth 64
    have hnp_nat : np.toNat = arenaNextOff vsl.arena h.arena_len.toNat p.toNat := by
      dsimp only [np]; rw [eb_z64, hp32_eq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans hwf_le hal_le) hac30)
          (by decide))]
    have hdec : h.arena_len.toNat - np.toNat < h.arena_len.toNat - p.toNat :=
      Nat.sub_lt_sub_left hp_lt (hnp_nat.symm ▸ Nat.lt_of_lt_of_le
        (Nat.lt_add_of_pos_right (by decide : 0 < 6)) hwf_ge)
    have hnp_ref : np.toNat = h.arena_len.toNat ∨
        np.toNat ∈ arenaClauseRefs vs1.arena h.arena_len.toNat :=
      hnp_nat.symm ▸ cg_arenaClauseRefs_next_or_end hcl.witness.arena hcr_mem
    have hstay : EbPhase1Inv F_cur hp h vs1 R npairs np mp :=
      ⟨hnp_le, hnp_ev, hnp_nat.symm ▸ hwf_le, hnp_ref, scr_l, hscrl_l, hpairs, hmp⟩
    refine wp_join_group (ts := [i64, i64]) (fun xs mn => EbPhase1Inv F_cur hp h vs1 R xs.1 np mn)
      (fun _ xs mn hmn => by
        rw [Blocks.get_here]
        exact head_wp_jump rfl rfl (hJ1 (xs.1, np, xs.2.1, ()) mn hdec hmn)) ?_
    intro _ hJnxt
    refine head_wp_or rfl rfl <| head_wp_and rfl rfl <| eb_jnz_eq rfl rfl (fun hhdr_eq =>
      eb_jnz_eq rfl rfl (fun hsz_eq => ?_) (fun _ => head_wp_jump rfl rfl (hJnxt _ _ hstay)))
      (fun _ => head_wp_jump rfl rfl (hJnxt _ _ hstay))
    have hhdr0 : (vsl.arena[p.toNat]?.getD 0#32 &&& (524288#32 ||| 4194304#32)) = 0#32 := by
      rw [List.getElem?_eq_getElem (har1l.symm ▸ hp0), Option.getD_some]; exact hhdr_eq
    have hsz3 : vsl.arena[p.toNat + 2]?.getD 0#32 = 3#32 := by
      rw [List.getElem?_eq_getElem (har1l.symm ▸ hp2), Option.getD_some]; exact hsz_eq
    have ⟨hp6_len, hcl3⟩ := eb_clause3_lits hcl hlenl hcr_mem hhdr0 hsz3
    have ⟨hl0_lt, hl1_lt, hl2_lt, hent3⟩ := hcl3 hp6_len
    have ⟨hp3_n, hp3⟩ := eb_add_lt (p := p) (d := 3#64) (by decide) hp6_cap hac30
    have ⟨hp4_n, hp4⟩ := eb_add_lt (p := p) (d := 4#64) (by decide) hp6_cap hac30
    have ⟨hp5_n, hp5⟩ := eb_add_lt (p := p) (d := 5#64) (by decide) hp6_cap hac30
    refine head_wp_add rfl rfl <| eb_ld_arena hmp hp3_n (har1l.symm ▸ hp3) <|
      head_wp_add rfl rfl <| eb_ld_arena hmp hp4_n (har1l.symm ▸ hp4) <|
      head_wp_add rfl rfl <| eb_ld_arena hmp hp5_n (har1l.symm ▸ hp5) ?_
    let l0 := vsl.arena[p.toNat + 3]'(har1l.symm ▸ hp3)
    let l1 := vsl.arena[p.toNat + 4]'(har1l.symm ▸ hp4)
    let l2 := vsl.arena[p.toNat + 5]'(har1l.symm ▸ hp5)
    have hv_lt : ∀ {l : BitVec 32}, l.toNat < 2 * h.cur_vars.toNat → l.toNat < vsl.values.length :=
      fun hl => hvals1l.symm ▸ Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv_le)
    refine wp_join_group (ts := [i64, i64]) (fun xs mn => EbPhase1Inv F_cur hp h vs1 R xs.1 np mn)
      (fun _ xs mn hmn => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJnxt xs mn hmn)) ?_
    intro _ hJs
    refine eb_chk_val0 hmp (hv_lt hl0_lt) (eb_chk_val0 hmp (hv_lt hl1_lt) (eb_chk_val0 hmp
      (hv_lt hl2_lt) ?_ (head_wp_jump rfl rfl (hJs _ _ hstay)))
      (head_wp_jump rfl rfl (hJs _ _ hstay))) (head_wp_jump rfl rfl (hJs _ _ hstay))
    refine wp_join_group (ts := [i32, i32, .bool])
      (fun xs ma => mp = ma ∧ (xs.2.2.1 = true → xs.1.toNat < 2 * h.cur_vars.toNat ∧
        xs.2.1.toNat < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [xs.1.toNat, xs.2.1.toNat]))) ?_ ?_
    · rintro _ ⟨ba, bb, found, ⟨⟩⟩ ma ⟨rfl, hfound⟩; rw [Blocks.get_here]; dsimp only
      refine wp_join_group (ts := [i64, i64]) (fun xs mn => EbPhase1Inv F_cur hp h vs1 R xs.1 np mn)
        (fun _ xs mn hmn => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs xs mn hmn)) ?_
      intro _ hJs1
      refine head_wp_jnz rfl (fun hc => ?_) (fun _ => head_wp_jump rfl rfl (hJs1 _ _ hstay))
      have ⟨hba, hbb, hbin_ent⟩ := hfound hc
      refine eb_call_hasBin hHasBin (cg_watchHdrBounds_of_denseHdr hcl.bounds) hlenl
        hcl.witness.watches hmp fun ok _ => head_wp_jnz rfl
        (fun _ => head_wp_jump rfl rfl (hJs1 _ _ hstay)) (fun _ => ?_)
      have hnp_p1 : (npairs + 1#64).toNat = npairs.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_le_of_lt hnp_le hsc30) 1)
            (by decide))]
      have hnp_p2 : (npairs + 2).toNat = npairs.toNat + 2 := by
        rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_le_of_lt hnp_le hsc30) 2)
            (by decide))]
      refine head_wp_add rfl rfl <| wp_join_group (ts := [i64])
        (fun xs mn => EbPhase1Inv F_cur hp h vs1 R xs.1 np mn)
        (fun _ xs mn hmn => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs1 _ _ hmn)) ?_
      intro _ hJsp
      refine head_wp_add rfl rfl <| eb_jnz_ule (fun hfit_r => ?_)
        (fun _ => head_wp_jump rfl rfl (hJsp _ _ hstay))
      have hfit : npairs.toNat + 2 ≤ h.scratch_cap.toNat := hnp_p2 ▸ hfit_r
      have hnp1 : npairs.toNat + 1 < scr_l.length := hscrl_l.symm ▸ Nat.lt_of_succ_le hfit
      have hnp0 : npairs.toNat < scr_l.length := Nat.lt_trans (Nat.lt_succ_self _) hnp1
      refine eb_st_scr hmp rfl hnp0 fun m1' hm1' => head_wp_add rfl rfl <|
        eb_st_scr hm1' hnp_p1 (List.length_set.symm ▸ hnp1) fun m2' hm2' =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl (hJsp _ _ ⟨hfit_r, by
          dsimp only [vals, Arg.val]; rw [hnp_p2, Nat.add_mod, hnp_ev, Nat.mod_self],
          hnp_nat.symm ▸ hwf_le, hnp_ref,
          (scr_l.set npairs.toNat ba).set (npairs.toNat + 1) bb,
          List.length_set.trans (List.length_set.trans hscrl_l),
          fun j hj => eb_pairs_push hscrl_l hfit hnp_ev hba hbb hbin_ent hpairs j
            (by dsimp only [vals, Arg.val] at hj; rw [hnp_p2] at hj; exact hj),
          by rw [show vs1.set .scratch_buf ((scr_l.set npairs.toNat ba).set (npairs.toNat + 1) bb) =
              (vsl.set .scratch_buf (scr_l.set npairs.toNat ba)).set .scratch_buf
                ((scr_l.set npairs.toNat ba).set (npairs.toNat + 1) bb) by
              ext a <;> cases a <;> rfl]
             exact hm2'⟩)
    · intro _ hJm
      refine eb_call_match hMatch (cg_watchHdrBounds_of_denseHdr hcl.bounds) hlenl
        hcl.witness.watches hl0_lt hmp fun ok1 hok1 => head_wp_jnz rfl
        (fun hc => head_wp_jump rfl rfl <| hJm _ _ ⟨rfl, fun _ =>
          ⟨hl1_lt, hl2_lt, eb_resolve_pair (eb_entails3_rot1 hent3) (hok1 hc)⟩⟩)
        (fun _ => wp_join_group (ts := [i32, i32, .bool])
          (fun xs ma => mp = ma ∧ (xs.2.2.1 = true → xs.1.toNat < 2 * h.cur_vars.toNat ∧
            xs.2.1.toNat < 2 * h.cur_vars.toNat ∧
            (cnfOfClauses F_cur).EntailsClause (cnfClause [xs.1.toNat, xs.2.1.toNat])))
          (fun _ xs ma h => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJm xs ma h))
          fun _ hJs2 => eb_call_match hMatch (cg_watchHdrBounds_of_denseHdr hcl.bounds) hlenl
            hcl.witness.watches hl1_lt hmp fun ok2 hok2 => head_wp_jnz rfl
            (fun hc => head_wp_jump rfl rfl <| hJs2 _ _ ⟨rfl, fun _ =>
              ⟨hl0_lt, hl2_lt, eb_resolve_pair (eb_entails3_swap23 hent3) (hok2 hc)⟩⟩)
            (fun _ => wp_join_group (ts := [i32, i32, .bool])
              (fun xs ma => mp = ma ∧ (xs.2.2.1 = true → xs.1.toNat < 2 * h.cur_vars.toNat ∧
                xs.2.1.toNat < 2 * h.cur_vars.toNat ∧
                (cnfOfClauses F_cur).EntailsClause (cnfClause [xs.1.toNat, xs.2.1.toNat])))
              (fun _ xs ma h => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs2 xs ma h))
              fun _ hJs3 => eb_call_match hMatch (cg_watchHdrBounds_of_denseHdr hcl.bounds) hlenl
                hcl.witness.watches hl2_lt hmp fun ok3 hok3 => head_wp_jnz rfl
                (fun hc => head_wp_jump rfl rfl <| hJs3 _ _ ⟨rfl, fun _ =>
                  ⟨hl0_lt, hl1_lt, eb_resolve_pair hent3 (hok3 hc)⟩⟩)
                (fun _ => head_wp_jump rfl rfl <| hJs3 _ _ ⟨rfl, fun hf => Bool.noConfusion hf⟩)))

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
