/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_simplify
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DepsV2
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SortHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Helpers and Sub-proofs for `kissat_vivify_simplify` (`Proofs.Vivify.SimplifyHelpers`)

Provides:
1. Pure BitVec, literal-filtering, level-0 entailment, arena compaction+mark-garbage,
   and shrink+glue-lowering invariant lemmas.
2. Reusable WP sub-proofs for unwatch pair, mark-garbage counter updates,
   `assign_unit` / `new_binary_clause_impl` calls, loops, and shrink+watch-push.

Zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`framecalc.check = true`, `framecalc.canonAddr = true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Pure BitVec, Entailment & Bounds Helpers -/

public theorem viv_bv8_sgt0_iff {v : BitVec 8}
    (hv : v = 0#8 ∨ v = 1#8 ∨ v = 255#8) :
    BitVec.slt 0#8 v ↔ v = 1#8 := by
  rcases hv with rfl | rfl | rfl <;> decide

public theorem viv_bv8_ne_one_of_not_sgt0 {v : BitVec 8}
    (hv : v = 0#8 ∨ v = 1#8 ∨ v = 255#8) (hns : ¬BitVec.slt 0#8 v) :
    v = 0#8 ∨ v = 255#8 := by
  rcases hv with rfl | rfl | rfl
  · left; rfl
  · exact False.elim (hns (by decide))
  · right; rfl

public theorem viv_bv32_garb_pres_shrk (hdr : BitVec 32) :
    (hdr ||| 524288#32) &&& 8388608#32 = hdr &&& 8388608#32 :=
  (viv_bv32_garb_bits hdr).2

private theorem viv_bv32_or_and_self (x b : BitVec 32) :
    ((x ||| b) &&& b) = b := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases x[i] <;> cases b[i] <;> rfl

public theorem viv_bv32_glue_shrk_bits (hdr nsz : BitVec 32) :
    let nh0 :=
      if hdr &&& 4194304#32 ≠ 0#32 ∧ hdr &&& 524287#32 ≥ nsz then
        (hdr &&& ~~~524287#32) ||| ((nsz - 1#32) &&& 524287#32)
      else hdr
    let nh1 := if nh0 &&& 8388608#32 = 0#32 then nh0 ||| 8388608#32 else nh0
    let mid := if hdr &&& 8388608#32 = 0#32 then hdr ||| 8388608#32 else hdr
    nh1 &&& 524288#32 = mid &&& 524288#32 ∧
      nh1 &&& 8388608#32 = mid &&& 8388608#32 ∧
      nh1 &&& 4194304#32 = mid &&& 4194304#32 ∧
      nh1 &&& 2097152#32 = mid &&& 2097152#32 ∧
      nh1 &&& 16777216#32 = mid &&& 16777216#32 ∧
      (nh0 &&& 8388608#32 = 0#32 ↔ hdr &&& 8388608#32 = 0#32) := by
  intro nh0 nh1 mid
  have hng_lt : ((nsz - 1#32) &&& 524287#32).toNat < 2 ^ 19 := by
    have : ((nsz - 1#32) &&& 524287#32).toNat ≤ (524287#32 : BitVec 32).toNat := by
      rw [BitVec.toNat_and]; exact Nat.and_le_right
    have h5 : (524287#32 : BitVec 32).toNat = 524287 := rfl
    omega
  have hgl := viv_bv32_set_glue_pres (hdr := hdr) hng_lt
  have hnh0_bits :
      nh0 &&& 524288#32 = hdr &&& 524288#32 ∧
      nh0 &&& 8388608#32 = hdr &&& 8388608#32 ∧
      nh0 &&& 4194304#32 = hdr &&& 4194304#32 ∧
      nh0 &&& 2097152#32 = hdr &&& 2097152#32 ∧
      nh0 &&& 16777216#32 = hdr &&& 16777216#32 := by
    dsimp only [nh0]
    split
    · exact hgl
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hdisj (x mask : BitVec 32) (hm : (8388608#32 &&& mask) = 0#32) :
      (if x &&& 8388608#32 = 0#32 then x ||| 8388608#32 else x) &&& mask = x &&& mask := by
    split
    · exact (viv_bv32_bit_disj x mask 8388608#32 hm).1
    · rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [nh1, mid]
    rw [hdisj nh0 524288#32 (by decide), hdisj hdr 524288#32 (by decide), hnh0_bits.1]
  · dsimp only [nh1, mid]
    rw [hnh0_bits.2.1]
    split
    · rw [viv_bv32_or_and_self, viv_bv32_or_and_self]
    · exact hnh0_bits.2.1
  · dsimp only [nh1, mid]
    rw [hdisj nh0 4194304#32 (by decide), hdisj hdr 4194304#32 (by decide), hnh0_bits.2.2.1]
  · dsimp only [nh1, mid]
    rw [hdisj nh0 2097152#32 (by decide), hdisj hdr 2097152#32 (by decide), hnh0_bits.2.2.2.1]
  · dsimp only [nh1, mid]
    rw [hdisj nh0 16777216#32 (by decide), hdisj hdr 16777216#32 (by decide), hnh0_bits.2.2.2.2]
  · rw [hnh0_bits.2.1]

public theorem viv_denseHdrBounds_of_same {h h' : FullHdr} (hb : DenseHdrBounds h)
    (hmv : h'.max_vars = h.max_vars) (hac : h'.arena_cap = h.arena_cap)
    (hwc : h'.wcap = h.wcap) (hcv : h'.cur_vars = h.cur_vars)
    (hal : h'.arena_len = h.arena_len) (hwl : h'.wlen = h.wlen)
    (hte : h'.trail_end = h.trail_end) (hpr : h'.propagated = h.propagated) :
    DenseHdrBounds h' :=
  { max_vars_lt := by rw [hmv]; exact hb.max_vars_lt
    arena_cap_lt := by rw [hac]; exact hb.arena_cap_lt
    wcap_lt := by rw [hwc]; exact hb.wcap_lt
    cur_vars_le := by rw [hcv, hmv]; exact hb.cur_vars_le
    arena_len_le := by rw [hal, hac]; exact hb.arena_len_le
    wlen_le := by rw [hwl, hwc]; exact hb.wlen_le
    trail_end_le := by rw [hte, hcv]; exact hb.trail_end_le
    propagated_le := by rw [hpr, hte]; exact hb.propagated_le }

public theorem viv_arrLensOk_set_meta {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hlen : ArrLensOk h as vs) {h' : FullHdr} (hcfg : h.CfgEq h') :
    ArrLensOk h' as vs :=
  viv_arrLensOk_of_cfgEq hcfg hlen

public theorem viv_arena_clause_bounds {F_cur : List (List Nat)} {cv al cref : Nat}
    {ar : List (BitVec 32)}
    (ha : ArenaClausesInv F_cur cv al ar) (hal : al ≤ ar.length) (hal_bd : al < 2 * dimacsBound)
    (hcv_le : cv < 2 * dimacsBound)
    (href : cref ∈ arenaClauseRefs ar al) (hgarb : arenaClauseGarb ar cref = false) :
    let old_sz := arenaClauseSize ar cref
    cref + 3 + old_sz ≤ al ∧
      3 ≤ old_sz ∧
      old_sz < 2 * dimacsBound ∧
      ar[cref + 2]?.getD 0#32 = BitVec.ofNat 32 old_sz ∧
      (BitVec.ofNat 32 cref).toNat = cref ∧
      BitVec.ofNat 32 cref ≠ 0xFFFFFFFF#32 ∧
      (∀ j < old_sz, (ar[cref + 3 + j]?.getD 0#32).toNat < 2 * cv) ∧
      (∀ j < old_sz, ar[cref + 3 + j]?.getD 0#32 ≠ 0xFFFFFFFF#32) ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar cref)) := by
  have hwf := ha.refs_wf cref href
  have hsz3 : 3 ≤ arenaClauseSize ar cref := hwf.2.1
  have hnxt : cref + 3 + arenaClauseSize ar cref ≤ al := Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
  have hbd : cref + 3 + arenaClauseSize ar cref ≤ ar.length := Nat.le_trans hnxt hal
  unfold dimacsBound at hal_bd hcv_le
  have hcref32 : (BitVec.ofNat 32 cref).toNat = cref := by grind (instances := 0)
  have hcref_ne : BitVec.ofNat 32 cref ≠ 0xFFFFFFFF#32 := by grind (instances := 0)
  have hsz_eq : ar[cref + 2]?.getD 0#32 = BitVec.ofNat 32 (arenaClauseSize ar cref) := by
    unfold arenaClauseSize
    have h2lt : cref + 2 < ar.length := by omega
    rw [List.getElem?_eq_getElem h2lt, Option.getD_some]
    apply BitVec.eq_of_toNat_eq
    have hsz_lt : (ar[cref + 2]'h2lt).toNat < 2 ^ 32 := (ar[cref + 2]'h2lt).isLt
    have : (BitVec.ofNat 32 (ar[cref + 2]'h2lt).toNat).toNat =
        (ar[cref + 2]'h2lt).toNat := by grind (instances := 0)
    exact this.symm
  have hlits_lt : ∀ j < arenaClauseSize ar cref, (ar[cref + 3 + j]?.getD 0#32).toNat < 2 * cv := by
    intro j hj
    exact ha.lits_lt cref href hgarb _
      ((arenaClauseLits_mem_iff hbd).mpr ⟨j, hj, rfl⟩)
  have hlits_ne : ∀ j < arenaClauseSize ar cref, ar[cref + 3 + j]?.getD 0#32 ≠ 0xFFFFFFFF#32 := by
    intro j hj
    have hlt := hlits_lt j hj
    intro heq
    have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl
    rw [heq, hff] at hlt
    omega
  exact ⟨hnxt, hsz3, by unfold dimacsBound at *; omega, hsz_eq, hcref32, hcref_ne, hlits_lt,
    hlits_ne, ha.entails cref href hgarb⟩

public theorem viv_val_false_entails_neg {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hcw : CoreWitnessInv F0 F_cur h vs)
    (hl0 : h.cur_level = 0#64) {q : Nat} (hq : q < 2 * h.cur_vars.toNat)
    (hvf : vs.values[q]?.getD 0#8 = 255#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [litNeg q]) := by
  have h1 := (hcw.vals_neg_iff q hq).mp hvf
  have hq1 : q ^^^ 1 < 2 * h.cur_vars.toNat := xor1_lt_two_mul hq
  have hle := hcw.vals_lvl_le (q ^^^ 1) hq1 h1
  rw [hl0] at hle
  have hlv0 : (vs.level[(q ^^^ 1) / 2]?.getD 0#32).toNat = 0 := by
    have : (0#64 : BitVec 64).toNat = 0 := rfl
    omega
  have hent := hcw.vals_level0_sound (q ^^^ 1) hq1 h1 hlv0
  have hln : litNeg q = q ^^^ 1 := rfl
  rwa [← hln] at hent

public theorem viv_entails_filtered_lvl0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hcw : CoreWitnessInv F0 F_cur h vs)
    (hl0 : h.cur_level = 0#64) (lits : List Nat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause lits))
    (hlt : ∀ q ∈ lits, q < 2 * h.cur_vars.toNat)
    (hne1 : ∀ q ∈ lits, vs.values[q]?.getD 0#8 ≠ 1#8) :
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause (lits.filter fun q => vs.values[q]?.getD 0#8 == 0#8)) := by
  refine entails_of_mem_or_false hent fun q hqin => ?_
  have hqlt := hlt q hqin
  have hdom := hcw.vals_domain q hqlt
  have hqne1 := hne1 q hqin
  rcases viv_bv8_ne_one_of_not_sgt0 hdom
      (fun hs => hqne1 ((viv_bv8_sgt0_iff hdom).mp hs)) with hv0 | hvf
  · left; exact List.mem_filter.mpr ⟨hqin, by simp [hv0]⟩
  · right; exact viv_val_false_entails_neg hcw hl0 hqlt hvf

public theorem viv_unsat_of_entails_nil {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hcw : CoreWitnessInv F0 F_cur h vs)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [])) :
    (cnfOfClauses F_cur).Unsat ∧ F0.Unsat := by
  have hunsat := unsat_of_entails_nil hent
  exact ⟨hunsat, hcw.ext_sound.2 hunsat⟩

public theorem viv_unsat_of_conflict_lvl0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hcw : CoreWitnessInv F0 F_cur h vs)
    (hl0 : h.cur_level = 0#64) (hcf : VivConflictOk F_cur h vs) :
    (cnfOfClauses F_cur).Unsat ∧ F0.Unsat := by
  have hnil : (cnfOfClauses F_cur).EntailsClause (cnfClause []) := by
    rcases hcf with ⟨_, hl0_lt, hl1_lt, hent, hv0, hv1⟩ | ⟨_, href, hng, hall⟩
    · refine entails_of_mem_or_false hent fun q hq => Or.inr ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact viv_val_false_entails_neg hcw hl0 hl0_lt hv0
      · exact viv_val_false_entails_neg hcw hl0 hl1_lt hv1
    · refine entails_of_mem_or_false (hcw.arena.entails _ href hng) fun q hq => Or.inr ?_
      exact viv_val_false_entails_neg hcw hl0 (hcw.arena.lits_lt _ href hng q hq) (hall q hq)
  exact viv_unsat_of_entails_nil hcw hnil

private theorem viv_binOnlySlice_of_ext {F_cur : List (List Nat)} {cv l : Nat}
    {wstk wstk' : List (BitVec 32)} {off off' sz sz' : Nat}
    (hs : BinOnlyWatchSliceOk F_cur cv wstk l off sz)
    (hsz_le : sz ≤ sz')
    (hpre : ∀ k < sz, wstk'[off' + k]? = wstk[off + k]?)
    (hnew : ∀ k, sz ≤ k → k < sz' →
      ∃ w0 : BitVec 32,
        wstk'[off' + k]? = some w0 ∧
        (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
        (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    BinOnlyWatchSliceOk F_cur cv wstk' l off' sz' := by
  have htail : ∀ rem base,
      (∀ k < rem, ∃ w0 : BitVec 32,
        wstk'[base + k]? = some w0 ∧
        (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
        (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l, (w0 &&& 0x7FFFFFFF#32).toNat])) →
      BinOnlyWatchSliceOk F_cur cv wstk' l base rem := by
    intro rem
    induction rem with
    | zero => intro _ _; exact BinOnlyWatchSliceOk.empty
    | succ r ih =>
      intro base hall
      obtain ⟨w0, hget, hb, hne, hlt, hent⟩ := hall 0 (Nat.zero_lt_succ r)
      rw [Nat.add_zero] at hget
      refine BinOnlyWatchSliceOk.bin hget hb hne hlt hent (ih (base + 1) fun k hk => ?_)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        hall (k + 1) (Nat.succ_lt_succ hk)
  have hgo : ∀ {p rem p' sz_rem},
      BinOnlyWatchSliceOk F_cur cv wstk l p rem →
      rem ≤ sz_rem →
      (∀ k < rem, wstk'[p' + k]? = wstk[p + k]?) →
      (∀ k, rem ≤ k → k < sz_rem →
        ∃ w0 : BitVec 32,
          wstk'[p' + k]? = some w0 ∧
          (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
          (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause [l, (w0 &&& 0x7FFFFFFF#32).toNat])) →
      BinOnlyWatchSliceOk F_cur cv wstk' l p' sz_rem := by
    intro p rem p' sz_rem hs0
    induction hs0 generalizing p' sz_rem with
    | empty =>
      intro _ _ hn
      exact htail sz_rem p' (fun k hk => hn k (Nat.zero_le k) hk)
    | @bin p r w0 hget hb hne hlt hent _ ih =>
      intro hle hp hn
      cases sz_rem with
      | zero => omega
      | succ sr =>
        have h0 := hp 0 (Nat.zero_lt_succ r)
        rw [Nat.add_zero, Nat.add_zero] at h0
        refine BinOnlyWatchSliceOk.bin (h0.trans hget) hb hne hlt hent
          (ih (by omega) (fun k hk => ?_) (fun k hk1 hk2 => ?_))
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            hp (k + 1) (Nat.succ_lt_succ hk)
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            hn (k + 1) (Nat.succ_le_succ hk1) (Nat.succ_lt_succ hk2)
  exact hgo hs hsz_le hpre hnew

public theorem viv_binOnlyWatchesInv_of_bin_extend {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hbin : BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hcv : h'.cur_vars = h.cur_vars)
    (hlay' : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk)
    (hext : WatchBinExtendOk F_cur h vs vs') :
    BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk := by
  refine ⟨hlay', fun l hl => ?_⟩
  rw [hcv] at hl ⊢
  obtain ⟨hsz, hpre, hnew⟩ := hext l hl
  exact viv_binOnlySlice_of_ext (hbin.slices l hl) hsz hpre hnew

public theorem viv_sublist_vars_nodup {xs ys : List Nat} (hsub : xs.Sublist ys)
    (hnd : (ys.map (· / 2)).Nodup) : (xs.map (· / 2)).Nodup :=
  (hsub.map (· / 2)).nodup hnd

/-! ## 2. Arena Compaction+MarkGarb, Shrink+Glue & Witness Preservation -/

public theorem viv_arena_compact_refs_eq {F_cur : List (List Nat)} {cv al cref : Nat}
    {ar0 ar1 : List (BitVec 32)}
    (ha : ArenaClausesInv F_cur cv al ar0) (href : cref ∈ arenaClauseRefs ar0 al)
    (hout1 : ∀ i, i < cref + 3 ∨ cref + 3 + arenaClauseSize ar0 cref ≤ i → ar1[i]? = ar0[i]?) :
    arenaClauseRefs ar1 al = arenaClauseRefs ar0 al := by
  refine arenaClauseRefs_congr fun r hr => ?_
  by_cases hrc : r = cref
  · subst hrc
    refine arenaNextOff_congr_block (hout1 r (Or.inl (by omega)))
      (hout1 (r + 2) (Or.inl (by omega))) fun k hk1 _ => hout1 k (Or.inr hk1)
  · have hwf_c := ha.refs_wf cref href
    have hwf_r := ha.refs_wf r hr
    have hdj := Forward.arenaRefs_disjoint href hr (Ne.symm hrc)
    refine arenaNextOff_congr_block
      (hout1 r (by rcases hdj with h1 | h2; exact Or.inr (by omega); exact Or.inl (by omega)))
      (hout1 (r + 2)
        (by rcases hdj with h1 | h2; exact Or.inr (by omega); exact Or.inl (by omega)))
      fun k hk1 hk2 =>
        hout1 k (by
          rcases hdj with h1 | h2
          · exact Or.inr (by omega)
          · exact Or.inl (by omega))

public theorem viv_arena_compact_mark_garb {F_cur : List (List Nat)} {cv al cref : Nat}
    {ar0 ar1 : List (BitVec 32)}
    (hal : al ≤ ar0.length) (ha : ArenaClausesInv F_cur cv al ar0)
    (hnd : ArenaVarsNodup al ar0) (href : cref ∈ arenaClauseRefs ar0 al)
    (hlen1 : ar1.length = ar0.length)
    (hout1 : ∀ i, i < cref + 3 ∨ cref + 3 + arenaClauseSize ar0 cref ≤ i → ar1[i]? = ar0[i]?) :
    let ar2 := ar1.set cref (arenaHdr ar0 cref ||| 524288#32)
    arenaClauseRefs ar2 al = arenaClauseRefs ar0 al ∧
      ArenaClausesInv F_cur cv al ar2 ∧
      ArenaVarsNodup al ar2 ∧
      (∀ r ∈ arenaClauseRefs ar0 al, r ≠ cref →
        arenaClauseLits ar2 r = arenaClauseLits ar0 r ∧
        arenaClauseGarb ar2 r = arenaClauseGarb ar0 r) := by
  intro ar2
  have hmg := arenaClausesInv_markGarb hal ha href
  let ar_g0 := ar0.set cref (arenaHdr ar0 cref ||| 524288#32)
  have hnd_g0 : ArenaVarsNodup al ar_g0 := Forward.arenaVarsNodup_markGarb hal ha hnd href
  have href_g0 : arenaClauseRefs ar_g0 al = arenaClauseRefs ar0 al := hmg.1
  have ha_g0 : ArenaClausesInv F_cur cv al ar_g0 := hmg.2.1
  have hwf0 := ha.refs_wf cref href
  have hcref_lt : cref < ar0.length := by omega
  have hc1 : cref < ar1.length := by omega
  have har2_len : ar2.length = ar_g0.length := by simp [ar2, ar_g0, hlen1]
  have hout2 : ∀ i, i < cref + 3 ∨ cref + 3 + arenaClauseSize ar0 cref ≤ i →
      ar2[i]? = ar_g0[i]? := by
    intro i hi
    by_cases hic : i = cref
    · rw [hic]
      dsimp only [ar2, ar_g0]
      rw [List.getElem?_set_self hc1, List.getElem?_set_self hcref_lt]
    · dsimp only [ar2, ar_g0]
      rw [List.getElem?_set_ne (Ne.symm hic), List.getElem?_set_ne (Ne.symm hic)]
      exact hout1 i hi
  have hsz_g0 : arenaClauseSize ar_g0 cref = arenaClauseSize ar0 cref := by
    unfold arenaClauseSize
    have h2 : ar_g0[cref + 2]? = ar0[cref + 2]? := by
      dsimp only [ar_g0]; rw [List.getElem?_set_ne (by omega)]
    rw [h2]
  have hnxt_g0_other : ∀ r ∈ arenaClauseRefs ar0 al, r ≠ cref →
      arenaNextOff ar_g0 al r = arenaNextOff ar0 al r := by
    intro r hr hrc
    have hwf_r := ha.refs_wf r hr
    rcases Forward.arenaRefs_disjoint href hr (Ne.symm hrc) with h1 | h2
    · refine arenaNextOff_congr_block
        (by dsimp only [ar_g0]; rw [List.getElem?_set_ne (Ne.symm hrc)])
        (by dsimp only [ar_g0]; rw [List.getElem?_set_ne (by omega)])
        fun m hm1 _ => by
          have : cref < m := by omega
          dsimp only [ar_g0]; rw [List.getElem?_set_ne (by omega)]
    · refine arenaNextOff_congr_block
        (by dsimp only [ar_g0]; rw [List.getElem?_set_ne (Ne.symm hrc)])
        (by dsimp only [ar_g0]; rw [List.getElem?_set_ne (by omega)])
        fun m _ hm2 => by
          have : m < cref := by omega
          dsimp only [ar_g0]; rw [List.getElem?_set_ne (by omega)]
  have hdisj : ∀ r ∈ arenaClauseRefs ar_g0 al,
      arenaNextOff ar2 al r = arenaNextOff ar_g0 al r := by
    intro r hr
    have hhr0 : r ∈ arenaClauseRefs ar0 al := by rwa [← href_g0]
    by_cases hrc : r = cref
    · rw [hrc]
      refine arenaNextOff_congr_block (hout2 cref (Or.inl (by omega)))
        (hout2 (cref + 2) (Or.inl (by omega))) fun k hk1 _ => ?_
      have hszk : (ar_g0[cref + 2]?.getD 0#32).toNat = arenaClauseSize ar0 cref := hsz_g0
      rw [hszk] at hk1
      exact hout2 k (Or.inr hk1)
    · have hdj := Forward.arenaRefs_disjoint href hhr0 (Ne.symm hrc)
      have hwf_g := ha_g0.refs_wf r hr
      have hwf_0 := ha.refs_wf r hhr0
      have hdisj_g0 : ∀ k, r ≤ k → k < arenaNextOff ar_g0 al r → ar2[k]? = ar_g0[k]? := by
        intro k hk1 hk2
        rw [hnxt_g0_other r hhr0 hrc] at hk2
        rcases hdj with h1 | h2
        · exact hout2 k (Or.inr (by omega))
        · exact hout2 k (Or.inl (by omega))
      exact arenaNextOff_congr_block
        (hdisj_g0 r (Nat.le_refl r)
          (by have := (arenaNextOff_bounds (ar := ar_g0) hwf_g.1).1; omega))
        (hdisj_g0 (r + 2) (by omega)
          (by have := (arenaNextOff_bounds (ar := ar_g0) hwf_g.1).1; omega))
        fun k hk1 hk2 => hdisj_g0 k (by omega) hk2
  have hrefs2 : arenaClauseRefs ar2 al = arenaClauseRefs ar0 al := by
    rw [arenaClauseRefs_congr hdisj, href_g0]
  have hgarb2_cref : arenaClauseGarb ar2 cref = true := by
    unfold arenaClauseGarb arenaHdr
    have hc2 : cref < ar2.length := by simp [ar2]; omega
    rw [List.getElem?_eq_getElem hc2, Option.getD_some]
    dsimp only [ar2]
    rw [List.getElem_set_self hc2]
    exact decide_eq_true (viv_bv32_garb_bits (arenaHdr ar0 cref)).1
  have hblock : ∀ r ∈ arenaClauseRefs ar0 al, r ≠ cref →
      ∀ k, r ≤ k → k < r + 3 + arenaClauseSize ar0 r → ar2[k]? = ar0[k]? := by
    intro r hr hrc k hk1 hk2
    have hwf_r := ha.refs_wf r hr
    rcases Forward.arenaRefs_disjoint href hr (Ne.symm hrc) with h1 | h2
    · have hk_ge : cref + 3 + arenaClauseSize ar0 cref ≤ k := by omega
      have hneq : k ≠ cref := by omega
      dsimp only [ar2]
      rw [List.getElem?_set_ne hneq.symm, hout1 k (Or.inr hk_ge)]
    · have hk_lt : k < cref := by omega
      have hneq : k ≠ cref := by omega
      dsimp only [ar2]
      rw [List.getElem?_set_ne hneq.symm, hout1 k (Or.inl (by omega))]
  have hother : ∀ r ∈ arenaClauseRefs ar0 al, r ≠ cref →
      arenaClauseSize ar2 r = arenaClauseSize ar0 r ∧
      arenaClauseGarb ar2 r = arenaClauseGarb ar0 r ∧
      arenaClauseLits ar2 r = arenaClauseLits ar0 r := by
    intro r hr hrc
    have hwf_r := ha.refs_wf r hr
    have hszr : arenaClauseSize ar2 r = arenaClauseSize ar0 r := by
      unfold arenaClauseSize
      rw [hblock r hr hrc (r + 2) (by omega) (by omega)]
    have hgr : arenaClauseGarb ar2 r = arenaClauseGarb ar0 r := by
      unfold arenaClauseGarb arenaHdr
      rw [hblock r hr hrc r (Nat.le_refl r) (by omega)]
    have hbd1 : r + 3 + arenaClauseSize ar0 r ≤ ar0.length := by
      have := hwf_r.2.2.1; have := hwf_r.2.2.2.1; omega
    have hbd2 : r + 3 + arenaClauseSize ar2 r ≤ ar2.length := by
      simp only [ar2, List.length_set]; rw [hszr, hlen1]; exact hbd1
    have hlr : arenaClauseLits ar2 r = arenaClauseLits ar0 r :=
      arenaClauseLits_eq_of_hold hbd1 hbd2 hszr fun j hj =>
        hblock r hr hrc (r + 3 + j) (by omega) (by omega)
    exact ⟨hszr, hgr, hlr⟩
  have ha2 : ArenaClausesInv F_cur cv al ar2 := by
    refine ⟨ha.len_ok, ?_, ?_, ?_, ?_⟩
    · intro r hr
      have hr0 : r ∈ arenaClauseRefs ar0 al := by rwa [← hrefs2]
      have hrg0 : r ∈ arenaClauseRefs ar_g0 al := by rwa [href_g0]
      have hnxt := hdisj r hrg0
      by_cases hrc : r = cref
      · have hwf_g := ha_g0.refs_wf r hrg0
        rw [hrc] at hnxt hwf_g ⊢
        have hsz2 : arenaClauseSize ar2 cref = arenaClauseSize ar0 cref := by
          unfold arenaClauseSize; rw [hout2 (cref + 2) (Or.inl (by omega))]
          dsimp only [ar_g0]; rw [List.getElem?_set_ne (by omega)]
        rw [hnxt, hsz2, ← hsz_g0]
        exact hwf_g
      · obtain ⟨hszr, _, _⟩ := hother r hr0 hrc
        have hdj_r := Forward.arenaRefs_disjoint href hr0 (Ne.symm hrc)
        have hwf_0 := ha.refs_wf r hr0
        have hrc2 : cref ≠ r + 2 := by
          rcases hdj_r with h1 | h2
          · have : cref + 3 ≤ arenaNextOff ar0 al cref := by omega
            omega
          · have := (arenaNextOff_bounds (ar := ar0) hwf_0.1).1
            omega
        have hwf_r := ha_g0.refs_wf r hrg0
        have hsz_g : arenaClauseSize ar_g0 r = arenaClauseSize ar0 r := by
          unfold arenaClauseSize; dsimp only [ar_g0]; rw [List.getElem?_set_ne hrc2]
        rw [hnxt, hszr, ← hsz_g]
        exact hwf_r
    · intro r hr hshrk
      have hr0 : r ∈ arenaClauseRefs ar0 al := by rwa [← hrefs2]
      have hrg0 : r ∈ arenaClauseRefs ar_g0 al := by rwa [href_g0]
      by_cases hrc : r = cref
      · subst hrc
        have hshrk_g0 : arenaHdr ar_g0 r &&& 8388608#32 ≠ 0#32 := by
          have : arenaHdr ar2 r = arenaHdr ar_g0 r := by
            unfold arenaHdr; rw [hout2 r (Or.inl (by omega))]
          rwa [← this]
        obtain ⟨t, ht1, ht2, hte⟩ := ha_g0.shrk_term r hrg0 hshrk_g0
        rw [hsz_g0] at ht1
        have hsz2 : arenaClauseSize ar2 r = arenaClauseSize ar0 r := by
          unfold arenaClauseSize; rw [hout2 (r + 2) (Or.inl (by omega))]
          dsimp only [ar_g0]; rw [List.getElem?_set_ne (by omega)]
        refine ⟨t, by omega, ht2, ?_⟩
        rw [hout2 t (Or.inr ht1)]
        exact hte
      · obtain ⟨hszr, _, _⟩ := hother r hr0 hrc
        have hdj_r := Forward.arenaRefs_disjoint href hr0 (Ne.symm hrc)
        have hwf_0 := ha.refs_wf r hr0
        have hrc2 : cref ≠ r + 2 := by
          rcases hdj_r with h1 | h2
          · omega
          · have := (arenaNextOff_bounds (ar := ar0) hwf_0.1).1
            omega
        have hh_g : arenaHdr ar_g0 r = arenaHdr ar0 r := by
          unfold arenaHdr; dsimp only [ar_g0]; rw [List.getElem?_set_ne (Ne.symm hrc)]
        have hh2 : arenaHdr ar2 r = arenaHdr ar0 r := by
          unfold arenaHdr; rw [hblock r hr0 hrc r (Nat.le_refl r) (by omega)]
        rw [hh2, ← hh_g] at hshrk
        obtain ⟨t, ht1, ht2, hte⟩ := ha_g0.shrk_term r hrg0 hshrk
        have hsz_g : arenaClauseSize ar_g0 r = arenaClauseSize ar0 r := by
          unfold arenaClauseSize; dsimp only [ar_g0]; rw [List.getElem?_set_ne hrc2]
        have hwf_r := ha_g0.refs_wf r hrg0
        obtain ⟨t0, ht0_1, ht0_le, hnxt_eq, hte0⟩ :=
          arenaNextOff_hits_sentinel hwf_r.1 hshrk ht1 ht2 hte
        have ht0_lt_nxt : t0 < arenaNextOff ar_g0 al r := by rw [hnxt_eq]; omega
        have hsz_eq_g : arenaClauseSize ar2 r = (ar_g0[r + 2]?.getD 0#32).toNat := by
          change arenaClauseSize ar2 r = arenaClauseSize ar_g0 r
          rw [hszr, hsz_g]
        refine ⟨t0, by rw [hsz_eq_g]; exact ht0_1, by omega, ?_⟩
        rw [hnxt_g0_other r hr0 hrc] at ht0_lt_nxt
        rcases hdj_r with h1 | h2
        · have ht_ge : cref + 3 + arenaClauseSize ar0 cref ≤ t0 := by omega
          rw [hout2 t0 (Or.inr ht_ge)]
          exact hte0
        · have ht_lt_c : t0 < cref := by omega
          rw [hout2 t0 (Or.inl (by omega))]
          exact hte0
    · intro r hr hgr l hl
      have hr0 : r ∈ arenaClauseRefs ar0 al := by rwa [← hrefs2]
      by_cases hrc : r = cref
      · subst hrc; rw [hgarb2_cref] at hgr; exact False.elim (by cases hgr)
      · obtain ⟨_, hgr2, hlr2⟩ := hother r hr0 hrc
        rw [hgr2] at hgr; rw [hlr2] at hl
        exact ha.lits_lt r hr0 hgr l hl
    · intro r hr hgr
      have hr0 : r ∈ arenaClauseRefs ar0 al := by rwa [← hrefs2]
      by_cases hrc : r = cref
      · subst hrc; rw [hgarb2_cref] at hgr; exact False.elim (by cases hgr)
      · obtain ⟨_, hgr2, hlr2⟩ := hother r hr0 hrc
        rw [hgr2] at hgr; rw [hlr2]
        exact ha.entails r hr0 hgr
  have hnd2 : ArenaVarsNodup al ar2 := by
    intro r hr hgr
    have hr0 : r ∈ arenaClauseRefs ar0 al := by rwa [← hrefs2]
    by_cases hrc : r = cref
    · subst hrc; rw [hgarb2_cref] at hgr; exact False.elim (by cases hgr)
    · obtain ⟨_, hgr2, hlr2⟩ := hother r hr0 hrc
      rw [hgr2] at hgr; rw [hlr2]
      exact hnd r hr0 hgr
  exact ⟨hrefs2, ha2, hnd2, fun r hr hrc =>
    let ⟨_, hg, hl⟩ := hother r hr hrc; ⟨hl, hg⟩⟩

public theorem viv_shrink_glue_inv {F_cur : List (List Nat)} {cv al cref nsz : Nat}
    {ar0 ar_final : List (BitVec 32)}
    (hal : al ≤ ar0.length) (hal_bd : al < 2 ^ 32) (hlen' : ar_final.length = ar0.length)
    (ha : ArenaClausesInv F_cur cv al ar0) (hnd : ArenaVarsNodup al ar0)
    (href : cref ∈ arenaClauseRefs ar0 al)
    (hnsz3 : 3 ≤ nsz) (hnsz_lt : nsz < arenaClauseSize ar0 cref)
    (nhdr : BitVec 32)
    (hhdr_eq : ar_final[cref]? = some nhdr)
    (hbits : let mid := if arenaHdr ar0 cref &&& 8388608#32 = 0#32
               then arenaHdr ar0 cref ||| 8388608#32 else arenaHdr ar0 cref
             nhdr &&& 524288#32 = mid &&& 524288#32 ∧
               nhdr &&& 8388608#32 = mid &&& 8388608#32 ∧
               nhdr &&& 4194304#32 = mid &&& 4194304#32 ∧
               nhdr &&& 2097152#32 = mid &&& 2097152#32 ∧
               nhdr &&& 16777216#32 = mid &&& 16777216#32)
    (hsz' : ar_final[cref + 2]? = some (BitVec.ofNat 32 nsz))
    (hshrk0 : arenaHdr ar0 cref &&& 8388608#32 = 0#32 →
      ar_final[cref + 3 + arenaClauseSize ar0 cref - 1]? = some 4294967295#32 ∧
      ∀ i, cref + 3 + nsz ≤ i → i < cref + 3 + arenaClauseSize ar0 cref - 1 →
        ar_final[i]?.getD 4294967295#32 ≠ 4294967295#32)
    (hshrk1 : arenaHdr ar0 cref &&& 8388608#32 ≠ 0#32 →
      ∀ i, cref + 3 + nsz ≤ i → i < cref + 3 + arenaClauseSize ar0 cref →
        ar_final[i]?.getD 4294967295#32 ≠ 4294967295#32)
    (hout : ∀ i, i < cref ∨ cref + 3 + arenaClauseSize ar0 cref ≤ i → ar_final[i]? = ar0[i]?)
    (hlits_lt : ∀ l ∈ arenaClauseLits ar_final cref, l < 2 * cv)
    (hlits_nd : (List.map (· / 2) (arenaClauseLits ar_final cref)).Nodup)
    (hlits_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar_final cref))) :
    ArenaClausesInv F_cur cv al ar_final ∧ ArenaVarsNodup al ar_final ∧
      arenaClauseRefs ar_final al = arenaClauseRefs ar0 al := by
  let mid := if arenaHdr ar0 cref &&& 8388608#32 = 0#32
    then arenaHdr ar0 cref ||| 8388608#32 else arenaHdr ar0 cref
  let ar_mid := ar_final.set cref mid
  have hwf := ha.refs_wf cref href
  have hcref_lt : cref < ar_final.length := by omega
  have hmid_len : ar_mid.length = ar0.length := by simp [ar_mid, hlen']
  have hfinal_eq : ar_final = ar_mid.set cref nhdr := by
    apply List.ext_getElem (by simp [ar_mid])
    intro i hi _
    have hc_mid : cref < ar_mid.length := by simp [ar_mid]; omega
    by_cases hic : i = cref
    · subst hic
      have hc_m2 : i < (ar_mid.set i nhdr).length := by simp [ar_mid]; omega
      rw [List.getElem_set_self hc_m2]
      rw [List.getElem?_eq_getElem hcref_lt] at hhdr_eq
      exact Option.some.inj hhdr_eq
    · dsimp only [ar_mid]
      rw [List.getElem_set_ne (Ne.symm hic), List.getElem_set_ne (Ne.symm hic)]
  have hsz_mid : arenaClauseSize ar_mid cref = arenaClauseSize ar_final cref := by
    unfold arenaClauseSize
    dsimp only [ar_mid]
    rw [List.getElem?_set_ne (by omega)]
  have hsz_val : arenaClauseSize ar_final cref = nsz := by
    unfold arenaClauseSize
    rw [hsz', Option.getD_some]
    have hlt_al : nsz < al := by
      have : cref + 3 + arenaClauseSize ar0 cref ≤ al :=
        Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
      omega
    have hnsz_u32 : nsz < 2 ^ 32 := by omega
    grind (instances := 0)
  have hbd_f : cref + 3 + arenaClauseSize ar_final cref ≤ ar_final.length := by
    rw [hsz_val]; have := Nat.le_trans hwf.2.2.1 hwf.2.2.2.1; omega
  have hbd_m : cref + 3 + arenaClauseSize ar_mid cref ≤ ar_mid.length := by
    rw [hsz_mid]; simp only [ar_mid, List.length_set]; exact hbd_f
  have hlits_eq : arenaClauseLits ar_mid cref = arenaClauseLits ar_final cref :=
    arenaClauseLits_eq_of_hold hbd_f hbd_m hsz_mid fun j _ => by
      dsimp only [ar_mid]; rw [List.getElem?_set_ne (by omega)]
  have hmid_shr := Forward.arenaClausesInv_shrink hal hmid_len ha hnd href hnsz3 hnsz_lt
    (by dsimp only [ar_mid]; rw [List.getElem?_set_self hcref_lt])
    (by dsimp only [ar_mid]; rw [List.getElem?_set_ne (by omega), hsz'])
    (fun h0 => by
      obtain ⟨hlast, hmid⟩ := hshrk0 h0
      refine ⟨?_, fun i hi1 hi2 => ?_⟩
      · dsimp only [ar_mid]; rw [List.getElem?_set_ne (by omega), hlast]
      · dsimp only [ar_mid]; rw [List.getElem?_set_ne (by omega)]
        exact hmid i hi1 hi2)
    (fun h1 i hi1 hi2 => by
      dsimp only [ar_mid]; rw [List.getElem?_set_ne (by omega)]
      exact hshrk1 h1 i hi1 hi2)
    (fun i hi => by dsimp only [ar_mid]; rw [List.getElem?_set_ne (by omega)]; exact hout i hi)
    (by rw [hlits_eq]; exact hlits_lt)
    (by rw [hlits_eq]; exact hlits_nd)
    (by rw [hlits_eq]; exact hlits_ent)
  have href_mid : cref ∈ arenaClauseRefs ar_mid al := by rw [hmid_shr.2.2]; exact href
  have hhdr_mid : arenaHdr ar_mid cref = mid := by
    unfold arenaHdr
    have hc_mid : cref < ar_mid.length := by simp [ar_mid]; omega
    rw [List.getElem?_eq_getElem hc_mid, Option.getD_some]
    dsimp only [ar_mid]
    rw [List.getElem_set_self hc_mid]
  have hal_mid : al ≤ ar_mid.length := by rw [hmid_len]; exact hal
  have hgl := viv_arena_hdr_update_glue_pres (v := nhdr) hal_mid hmid_shr.1
    hmid_shr.2.1 href_mid (by simp [ar_mid]; omega)
    (by rw [hhdr_mid]; exact hbits.1)
    (by rw [hhdr_mid]; exact hbits.2.1)
    (by rw [hhdr_mid]; exact hbits.2.2.1)
    (by rw [hhdr_mid]; exact hbits.2.2.2.1)
    (by rw [hhdr_mid]; exact hbits.2.2.2.2)
  rw [← hfinal_eq] at hgl
  exact ⟨hgl.1, hgl.2.1, hgl.2.2.1.trans hmid_shr.2.2⟩

/-! ## 3. Generic Witness Updates, Unwatch & Push-Watch WP Call Helpers -/

public theorem viv_bv8_sext32_sgt0_iff {v : BitVec 8}
    (hv : v = 0#8 ∨ v = 1#8 ∨ v = 255#8) :
    BitVec.slt 0#32 (BitVec.signExtend 32 v) ↔ v = 1#8 := by
  rcases hv with rfl | rfl | rfl <;> decide

public theorem viv_bv8_ne_one_of_not_sext32_sgt0 {v : BitVec 8}
    (hv : v = 0#8 ∨ v = 1#8 ∨ v = 255#8)
    (hns : ¬BitVec.slt 0#32 (BitVec.signExtend 32 v)) :
    v = 0#8 ∨ v = 255#8 := by
  rcases hv with rfl | rfl | rfl
  · left; rfl
  · exact False.elim (hns (by decide))
  · right; rfl

public theorem viv_nonactive_of_lvl0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {cref : Nat}
    (hcw : CoreWitnessInv F0 F_cur h vs) (hl0 : h.cur_level = 0#64) :
    NonActiveReason h vs cref := by
  intro idx hidx rsn hne _
  have hle := hcw.lvl_le idx hidx
  have h0 : h.cur_level.toNat = 0 := by rw [hl0]; rfl
  have hlv0 : (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by omega
  have hrn := hcw.level0_rsn_none idx hidx hlv0
  exact False.elim (hne hrn)

public theorem viv_cw_update_arena_watches {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} {cref : Nat}
    (hcw : CoreWitnessInv F0 F_cur h vs)
    (hnonact : NonActiveReason h vs cref)
    (hcv : h'.cur_vars = h.cur_vars) (_hal : h'.arena_len = h.arena_len)
    (hcl : h'.cur_level = h.cur_level) (hte : h'.trail_end = h.trail_end)
    (hinc : h'.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat)
    (hva : vs'.values = vs.values) (hlv : vs'.level = vs.level) (hrs : vs'.reason = vs.reason)
    (htr : vs'.trail = vs.trail) (htp : vs'.trail_pos = vs.trail_pos)
    (hft : vs'.frame_trail = vs.frame_trail)
    (hrefs : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (hother : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r ≠ cref →
      arenaClauseLits vs'.arena r = arenaClauseLits vs.arena r ∧
      arenaClauseGarb vs'.arena r = arenaClauseGarb vs.arena r)
    (ha' : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena)
    (hwat' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk)
    (hsrch' : arenaLargeSrchOk (arenaClauseRefs vs'.arena h'.arena_len.toNat) vs'.arena) :
    CoreWitnessInv F0 F_cur h' vs' := by
  refine
    { ext_sound := by rw [hcv]; exact hcw.ext_sound
      inconsistent_sound := hinc
      arena := ha'
      watches := hwat'
      srch_ok := hsrch'
      cur_level_le := by rw [hcl, hte]; exact hcw.cur_level_le
      trail_lits_lt := by rw [hte, hcv, htr]; exact hcw.trail_lits_lt
      trail_vars_nodup := by rw [hte, htr]; exact hcw.trail_vars_nodup
      vals_domain := by rw [hcv, hva]; exact hcw.vals_domain
      vals_neg_iff := by rw [hcv, hva]; exact hcw.vals_neg_iff
      trail_vals_true := by rw [hte, hva, htr]; exact hcw.trail_vals_true
      vals_pos_on_trail := by rw [hcv, hva, hlv, hte, htr]; exact hcw.vals_pos_on_trail
      vals_lvl_le := by rw [hcv, hva, hlv, hcl]; exact hcw.vals_lvl_le
      dec_earliest := by rw [hte, hlv, hrs, htr]; exact hcw.dec_earliest
      levels_inhabited := by rw [hcl, hte, hlv, htr]; exact hcw.levels_inhabited
      vals_level0_sound := by rw [hcv, hva, hlv]; exact hcw.vals_level0_sound
      trail_pos_inv := by rw [hte, htp, htr]; exact hcw.trail_pos_inv
      vals_level0_rsn_none := by rw [hcv, hva, hlv, hrs]; exact hcw.vals_level0_rsn_none
      frame_trail_lt := by rw [hcl, hte, hft]; exact hcw.frame_trail_lt
      frame_trail_mono := by rw [hcl, hft]; exact hcw.frame_trail_mono
      frame_trail_before_lt := by rw [hcl, hft, hlv, htr]; exact hcw.frame_trail_before_lt
      reason_inv := ?_
      reason_lit_mem := ?_ }
  · intro idx hidx
    rw [hte] at hidx
    have hna := hnonact idx hidx
    have hri := hcw.reason_inv idx hidx
    dsimp only at hna hri ⊢
    simp only [htr, hrs]
    intro hrn
    by_cases hbin : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
        4294967295#32) &&& 2147483648#32 ≠ 0#32
    · have hri' := hri hrn
      simp only [eq_true hbin, ite_true] at hri' ⊢
      rw [hcv, hlv, hva]
      exact hri'
    · have hri' := hri hrn
      simp only [eq_false hbin, ite_false] at hri' ⊢
      rcases hri' with ⟨href_r, hgb_r, hlits_r⟩
      have hbin_eq : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32 &&& 0x80000000#32) = 0#32 := by
        simpa using hbin
      have hne_c : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
          4294967295#32).toNat ≠ cref := hna hrn hbin_eq
      obtain ⟨hl_eq, hg_eq⟩ := hother _ href_r hne_c
      refine ⟨by rw [hrefs]; exact href_r, by rw [hg_eq]; exact hgb_r, fun q hq => ?_⟩
      rw [hl_eq] at hq
      rcases hlits_r q hq with rfl | ⟨hl0, hff⟩ | ⟨k, hk1, hk2, hk3⟩
      · left; rfl
      · right; left; rw [hlv, hva]; exact ⟨hl0, hff⟩
      · right; right; exact ⟨k, hk1, hk2, by rw [hlv]; exact hk3⟩
  · intro idx hidx
    rw [hte] at hidx
    have hna := hnonact idx hidx
    have hri := hcw.reason_inv idx hidx
    have hlm := hcw.reason_lit_mem idx hidx
    dsimp only at hna hri hlm ⊢
    simp only [htr, hrs]
    intro hrn hbin
    have hri' := hri hrn
    simp only [hbin, ne_eq, not_true_eq_false, ↓reduceIte] at hri'
    have hne_c : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
        4294967295#32).toNat ≠ cref := hna hrn hbin
    rw [(hother _ hri'.1 hne_c).1]
    exact hlm hrn hbin

public theorem viv_unwatch_one_wp {Γ : Env}
    (hUnw : Γ.Has "kissat_unwatch_large" unwatchLargeSpec)
    {as : List ArrayFieldTag} (has_nd : as.Nodup) (hsub : [.watch_vec, .watch_stk] ⊆ as)
    {hp : BitVec 64} {lit cref : BitVec 32} {τs : List Ty}
    {K : Tup Val [] → Expr Val Cont τs}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post τs} {X : XPost}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h as vs)
    (hmw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk)
    (hm : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m)
    (hK : ∀ wus' wv' ws' m',
      h.CfgEq (h.set_wusable wus') →
      DenseHdrBounds (h.set_wusable wus') →
      ArrLensOk (h.set_wusable wus') as { vs with watch_vec := wv', watch_stk := ws' } →
      ModeWatchesInv F_cur (h.set_wusable wus').cur_vars.toNat
        (h.set_wusable wus').arena_len.toNat (h.set_wusable wus').wlen.toNat
        (h.set_wusable wus').dense_mode vs.arena wv' ws' →
      (h.dense_mode = 0#64 →
        ∀ (F_w : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          alen < 2 ^ 30 →
          WatchesInv F_w h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec vs.watch_stk →
          ∀ l < 2 * h.cur_vars.toNat,
            (arenaWatchLargePairs ws' (watchOff wv' l) (watchSize wv' l)).Sublist
              (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
                (watchSize vs.watch_vec l))) →
      (lit.toNat < 2 * h.cur_vars.toNat → (cref &&& 0xC0000000#32) = 0#32 →
        h.dense_mode = 0#64 →
        ∀ (F_w : List (List Nat)) (alen : Nat) (ar : List (BitVec 32)),
          alen < 2 ^ 30 →
          WatchesInv F_w h.cur_vars.toNat alen h.wlen.toNat ar vs.watch_vec vs.watch_stk →
          ((arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec lit.toNat)
            (watchSize vs.watch_vec lit.toNat)).map (·.2.toNat)).Nodup →
          ∀ pr ∈ arenaWatchLargePairs ws' (watchOff wv' lit.toNat)
            (watchSize wv' lit.toNat), pr.2 ≠ cref) →
      (Eq ((h.set_wusable wus').At hp) ⋆
        ArrSet (h.set_wusable wus') as { vs with watch_vec := wv', watch_stk := ws' } ⋆ R) m' →
      wp Γ Q X (K PUnit.unit) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_unwatch_large"
      (Arg.var hp, Arg.var lit, Arg.var cref, PUnit.unit) K) m := by
  refine wp_call_of_spec _ _ (unwatchLargeArrSetSpec_of_spec has_nd hsub hUnw
    (hp, lit, cref, PUnit.unit) m _ X ?_)
  refine ⟨h, vs, R, hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le, hlen, ?_, hm, ?_⟩
  · by_cases hdm : h.dense_mode = 0#64
    · simp only [ModeWatchesInv, hdm, ↓reduceIte] at hmw; exact hmw.layout
    · simp only [ModeWatchesInv, hdm, ↓reduceIte] at hmw; exact hmw.layout
  · intro wus' wv' ws' m' _ _ hwv' hws' hlay' hmw_fn hsub_fn habs_fn hm'
    let h' := h.set_wusable wus'
    let vs' := { vs with watch_vec := wv', watch_stk := ws' }
    have hcfg : h.CfgEq h' := by rfl
    have hb' : DenseHdrBounds h' := viv_denseHdrBounds_of_same hb rfl rfl rfl rfl rfl rfl rfl rfl
    have hlen' : ArrLensOk h' as vs' := by
      intro tag htag
      have hlen_t := hlen tag htag
      rcases tag with _ | _ <;> simp only [arrset_simp, FullHdr.set_wusable,
        vs', h'] at *
      all_goals try exact hlen_t
      · exact hwv'
      · exact hws'
    exact hK wus' wv' ws' m' hcfg hb' hlen' (hmw_fn F_cur h.arena_len.toNat vs.arena hmw)
      hsub_fn habs_fn hm'

public theorem viv_push_watch_one_wp {Γ : Env}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {as : List ArrayFieldTag} (has_nd : as.Nodup)
    (hsub : [.watch_vec, .watch_stk, .wsort] ⊆ as)
    {hp : BitVec 64} {lit w0 cref : BitVec 32} {τs : List Ty}
    {K : Tup Val [Ty.bool] → Expr Val Cont τs}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post τs} {X : XPost}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h as vs)
    (hw0_ne : w0 ≠ 0xFFFFFFFF#32) (hw0_flag : (w0 &&& 0x80000000#32) = 0#32)
    (hcref_ne : cref ≠ 0xFFFFFFFF#32) (hcref_lt : cref.toNat < 0x80000000)
    (hcref_mem : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hw : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk)
    (hm : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m)
    (hK : ∀ (ok : Bool) wlen' wus' wv' ws' wso' m',
      h.CfgEq ((h.set_wlen wlen').set_wusable wus') →
      DenseHdrBounds ((h.set_wlen wlen').set_wusable wus') →
      ArrLensOk ((h.set_wlen wlen').set_wusable wus') as
        { vs with watch_vec := wv', watch_stk := ws', wsort := wso' } →
      WatchesInv F_cur ((h.set_wlen wlen').set_wusable wus').cur_vars.toNat
        ((h.set_wlen wlen').set_wusable wus').arena_len.toNat
        ((h.set_wlen wlen').set_wusable wus').wlen.toNat vs.arena wv' ws' →
      Dense.PushWatchPost h vs.watch_vec vs.watch_stk lit w0 cref 2#32 ok wlen' wv' ws' wso' →
      (Eq (((h.set_wlen wlen').set_wusable wus').At hp) ⋆
        ArrSet ((h.set_wlen wlen').set_wusable wus') as
          { vs with watch_vec := wv', watch_stk := ws', wsort := wso' } ⋆ R) m' →
      wp Γ Q X (K (ok, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [Ty.bool]) "kissat_push_watch"
      (Arg.var hp, Arg.var lit, Arg.var w0, Arg.var cref, Arg.imm 2, PUnit.unit) K) m := by
  refine wp_call_of_spec _ _ (viv_pushWatchArrSetSpec_of_spec has_nd hsub hPush
    (hp, lit, w0, cref, 2#32, PUnit.unit) m _ X ?_)
  have hm_emp : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ denseEmpFrame hp h ⋆ R) m := by
    simpa only [denseEmpFrame, sep_emp] using hm
  refine ⟨h, vs, R, hb.max_vars_lt, hb.arena_cap_lt, hb.wcap_lt,
    hb.cur_vars_le, hb.arena_len_le, hb.wlen_le, hlen, hw.layout,
    fun h1 => False.elim (by simp at h1), fun _ => ⟨hw0_ne, hcref_ne⟩, hm_emp, ?_⟩
  intro ok wlen' wus' wv' ws' wso' m' _ _ hpw hm'
  simp only [denseEmpFrame, sep_emp] at hm'
  let h' := (h.set_wlen wlen').set_wusable wus'
  let vs' := { vs with watch_vec := wv', watch_stk := ws', wsort := wso' }
  have hcfg : h.CfgEq h' := by rfl
  have hwlen'_le : wlen'.toNat ≤ h.wcap.toNat := hpw.1
  have hb' : DenseHdrBounds h' :=
    viv_denseHdrBounds_of_same hb rfl rfl rfl rfl rfl rfl rfl rfl
      |> fun hb0 => { hb0 with wlen_le := hwlen'_le }
  have hwv'_len : wv'.length = 4 * h.max_vars.toNat := hpw.2.1
  have hws'_len : ws'.length = h.wcap.toNat := hpw.2.2.1
  have hwso'_len : wso'.length = 2 * h.max_vars.toNat := hpw.2.2.2.1
  have hlen' : ArrLensOk h' as vs' := by
    intro tag htag
    have hlen_t := hlen tag htag
    rcases tag with _ | _ <;> simp only [arrset_simp, FullHdr.set_wlen, FullHdr.set_wusable,
      vs', h'] at *
    all_goals try exact hlen_t
    · exact hwv'_len
    · exact hws'_len
    · exact hwso'_len
  have hwat' := viv_watchesInv_of_push hw hpw hw0_flag hcref_lt hcref_mem
  exact hK ok wlen' wus' wv' ws' wso' m' hcfg hb' hlen' hwat' hpw hm'

public theorem viv_arrLensOk_set_arena {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    {ar' : List (BitVec 32)}
    (hlen : ArrLensOk h as vs) (har' : ar'.length = h.arena_cap.toNat) :
    ArrLensOk h as { vs with arena := ar' } := by
  intro tag htag
  by_cases ha : tag = .arena
  · subst ha; exact har'
  · have ht := hlen tag htag
    rcases tag with _ | _ <;> first | exact False.elim (ha rfl) | exact ht

/-! ## 4. Shared Sub-Proofs for Clause Calls & Counter Updates -/

@[expose] public def VivSimpPostCond (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (cref : BitVec 32) (hp : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [i64])
    (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64) : Prop :=
  h0.CfgEq h' → DenseHdrBounds h' → ArrLensOk h' vivSimplifyArrs vs' →
  CoreWitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
  h'.cur_level = 0#64 → h'.dense_mode = 0#64 →
  h'.cur_vars = h0.cur_vars → h'.arena_len = h0.arena_len →
  h'.first_reducible = h0.first_reducible →
  h'.probing = h0.probing → h'.fuel = h0.fuel →
  h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
  h'.extend_len = h0.extend_len →
  (r = 0#64 → h'.oom = h0.oom) →
  (r = 2#64 → h'.oom ≠ 0#64) →
  (BinOnlyWatchesInv F_cur h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk →
    BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk) →
  arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
  (∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs'.get a = vs0.get a) →
  vs'.glue_used[23]? = vs0.glue_used[23]? →
  (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 20#64) →
  (r = 20#64 → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
  (r = 0#64 → cref.toNat ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat ∧
    arenaClauseGarb vs'.arena cref.toNat = false) →
  (Eq (h'.At hp) ⋆ ArrSet h' vivSimplifyArrs vs' ⋆ R) m' →
  Q (r, PUnit.unit) m'

public theorem viv_clauseTrailOk_set_arena {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs) (ar : List (BitVec 32)) :
    ClauseTrailOk F0 F_cur h { vs with arena := ar } :=
  { ext_sound := ht.ext_sound
    inconsistent_sound := ht.inconsistent_sound
    cur_level_le := ht.cur_level_le
    trail_lits_lt := ht.trail_lits_lt
    trail_vars_nodup := ht.trail_vars_nodup
    vals_domain := ht.vals_domain
    vals_neg_iff := ht.vals_neg_iff
    trail_vals_true := ht.trail_vals_true
    vals_pos_on_trail := ht.vals_pos_on_trail
    vals_lvl_le := ht.vals_lvl_le
    dec_earliest := ht.dec_earliest
    levels_inhabited := ht.levels_inhabited
    vals_level0_sound := ht.vals_level0_sound
    trail_pos_inv := ht.trail_pos_inv
    vals_level0_rsn_none := ht.vals_level0_rsn_none
    frame_trail_lt := ht.frame_trail_lt
    frame_trail_mono := ht.frame_trail_mono
    frame_trail_before_lt := ht.frame_trail_before_lt }

public theorem viv_modeWatchesInv_with_refs {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar ar' wvec wstk : List (BitVec 32)}
    (hmw : ModeWatchesInv F_cur cv al wl dm ar wvec wstk)
    (hdm : dm = 0#64)
    (hrefs : arenaClauseRefs ar' al = arenaClauseRefs ar al) :
    ModeWatchesInv F_cur cv al wl dm ar' wvec wstk := by
  simp only [ModeWatchesInv, hdm, ↓reduceIte] at hmw ⊢
  exact Clause.watchesInv_of_refs_subset hmw (fun r hr => by rw [hrefs]; exact hr)

@[expose] public noncomputable def vivDecrFieldExpr
    {rs : List Ty} (hp : BitVec 64) (off : BitVec 64)
    (J : Cont []) : Expr Val Cont rs :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump J PUnit.unit) Blocks.nil)
    fun Js =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64
        args := (Arg.var hp, Arg.imm off, PUnit.unit) } fun p =>
    Expr.load i64 (Arg.var p.fst) fun ld =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide)
        args := (Arg.var ld, Arg.imm 0, PUnit.unit) } fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64
          args := (Arg.var hp, Arg.imm off, PUnit.unit) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.sub i64
           args := (Arg.var ld, Arg.imm 1, PUnit.unit) } fun p =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64
           args := (Arg.var hp, Arg.imm off, PUnit.unit) } fun p_1 =>
       Expr.store (Arg.var p.fst) (Arg.var p_1.fst) (Expr.jump Js.fst PUnit.unit))
      (Expr.jump Js.fst PUnit.unit)

@[expose] public noncomputable def vivDecrRedIrredExpr
    {rs : List Ty} (hp : BitVec 64) (hdr : BitVec 32)
    (J : Cont []) : Expr Val Cont rs :=
  Expr.let_
    { sig := [i32, i32], code := OpCode.and i32
      args := (Arg.var hdr, Arg.imm 4194304, PUnit.unit) } fun p =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide)
      args := (Arg.var p.fst, Arg.imm 0, PUnit.unit) } fun p =>
  Expr.jnz (Arg.var p.fst) (vivDecrFieldExpr hp 496#64 J) (vivDecrFieldExpr hp 488#64 J)

public theorem viv_decr_red_irred_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {hdr : BitVec 32}
    {h : FullHdr} {R : Mem 64 → Prop} {m : Mem 64} {J : Cont []}
    (hm : (Eq (h.At hp) ⋆ R) m)
    (hJ : ∀ (ni nr : BitVec 64) m',
      (hdr &&& 4194304#32 ≠ 0#32 → ni = h.num_irred ∧
        nr = if (0#64 : BitVec 64) < h.num_redundant
          then h.num_redundant - 1#64 else h.num_redundant) →
      (hdr &&& 4194304#32 = 0#32 → nr = h.num_redundant ∧
        ni = if (0#64 : BitVec 64) < h.num_irred
          then h.num_irred - 1#64 else h.num_irred) →
      (Eq (((h.set_num_irred ni).set_num_redundant nr).At hp) ⋆ R) m' →
      J PUnit.unit m') :
    wp Γ Q X (vivDecrRedIrredExpr hp hdr J) m := by
  have hnr_id : h.set_num_redundant h.num_redundant = h := by
    cases h; rfl
  have hni_id : h.set_num_irred h.num_irred = h := by
    cases h; rfl
  unfold vivDecrRedIrredExpr vivDecrFieldExpr
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join0 (fun m' =>
          ∃ nr, nr = (if (0#64 : BitVec 64) < h.num_redundant
            then h.num_redundant - 1#64 else h.num_redundant) ∧
            (Eq ((h.set_num_redundant nr).At hp) ⋆ R) m')
          (fun J1 m' ⟨nr, hnr, hm'⟩ => by
            sym =>
              fsteps_nogrp
              ftactic =>
                rw [← hni_id] at hm'
                have hred : hdr &&& 4194304#32 ≠ 0#32 := by grind (instances := 0)
                exact hJ h.num_irred nr m' (fun _ => ⟨rfl, hnr⟩)
                  (fun h0 => False.elim (hred h0)) hm')
          (fun J1 hJ1 => by
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact ⟨h.num_redundant - 1#64,
                    by simp [show (0#64 : BitVec 64) < h.num_redundant by grind (instances := 0)],
                    by framecalc⟩
              · ftactic =>
                  refine ⟨h.num_redundant,
                    by simp [show ¬((0#64 : BitVec 64) < h.num_redundant) by
                      grind (instances := 0)],
                    ?_⟩
                  rw [hnr_id]; exact hm)
    · ftactic =>
        refine wp_join0 (fun m' =>
          ∃ ni, ni = (if (0#64 : BitVec 64) < h.num_irred
            then h.num_irred - 1#64 else h.num_irred) ∧
            (Eq ((h.set_num_irred ni).At hp) ⋆ R) m')
          (fun J1 m' ⟨ni, hni, hm'⟩ => by
            sym =>
              fsteps_nogrp
              ftactic =>
                have hnr_comm : (h.set_num_irred ni).set_num_redundant h.num_redundant =
                    h.set_num_irred ni := by
                  cases h; rfl
                rw [← hnr_comm] at hm'
                have hnred : hdr &&& 4194304#32 = 0#32 := by grind (instances := 0)
                exact hJ ni h.num_redundant m' (fun h1 => False.elim (h1 hnred))
                  (fun _ => ⟨rfl, hni⟩) hm')
          (fun J1 hJ1 => by
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact ⟨h.num_irred - 1#64,
                    by simp [show (0#64 : BitVec 64) < h.num_irred by grind (instances := 0)],
                    by framecalc⟩
              · ftactic =>
                  refine ⟨h.num_irred,
                    by simp [show ¬((0#64 : BitVec 64) < h.num_irred) by grind (instances := 0)],
                    ?_⟩
                  rw [hni_id]; exact hm)

public theorem viv_assign_unit_call_wp {Γ : Env}
    (hUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec)
    {as : List ArrayFieldTag} (has_nd : as.Nodup) (hsub : assignUnitArrs ⊆ as)
    {hp : BitVec 64} {lit : BitVec 32} {τs : List Ty}
    {K : Tup Val [Ty.bool] → Expr Val Cont τs}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post τs} {X : XPost}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h as vs)
    (hcw : CoreWitnessInv F0 F_cur h vs) (_hl0 : h.cur_level = 0#64)
    (hlit_lt : lit.toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m)
    (hK : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) m',
      h.CfgEq h' →
      DenseHdrBounds h' →
      ArrLensOk h' as vs' →
      CoreWitnessInv F0 F_cur h' vs' →
      h'.cur_level = 0#64 →
      h'.dense_mode = h.dense_mode →
      h'.cur_vars = h.cur_vars →
      h'.arena_len = h.arena_len →
      h'.first_reducible = h.first_reducible →
      h'.probing = h.probing →
      h'.fuel = h.fuel →
      h'.tmp_len = h.tmp_len →
      h'.min_clr_len = h.min_clr_len →
      h'.extend_len = h.extend_len →
      h'.oom = h.oom →
      (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
      (BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk →
        BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk) →
      vs'.arena = vs.arena →
      vs'.glue_used = vs.glue_used →
      (∀ a : ArrayFieldTag, a ∉ as → vs'.get a = vs.get a) →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' as vs' ⋆ R) m' →
      wp Γ Q X (K (ok, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := [Ty.bool]) "kissat_assign_unit"
      (Arg.var hp, Arg.var lit, PUnit.unit) K) m := by
  have hm_c := viv_carve hsub has_nd (by decide) hm
  refine wp_call_of_spec _ _ (hUnit (hp, lit, PUnit.unit) m _ X ?_)
  have hlen_au := viv_arrLensOk_subset hsub hlen
  have hct := Clause.coreWitnessInv_toClauseTrailOk hcw
  have hauok : AssignUnitOk F0 F_cur h vs :=
    ⟨hb.max_vars_lt, hb.cur_vars_le, hb.trail_end_le, hb.propagated_le,
      h.cur_level.isLt, hlen_au, hct⟩
  refine ⟨F0, F_cur, h, vs, _, hauok, fun _ => hent, hm_c, ?_⟩
  intro ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs_au m' h' hpost hm'
  have hcfg : h.CfgEq h' := by rfl
  have hok' := hpost.ok_post
  have hb' : DenseHdrBounds h' :=
    { max_vars_lt := by exact hb.max_vars_lt
      arena_cap_lt := by exact hb.arena_cap_lt
      wcap_lt := by exact hb.wcap_lt
      cur_vars_le := hok'.cur_vars_le
      arena_len_le := by exact hb.arena_len_le
      wlen_le := by exact hb.wlen_le
      trail_end_le := hok'.trail_end_le
      propagated_le := hok'.propagated_le }
  have hlen' : ArrLensOk h' as vs_au := viv_arrLensOk_merge hcfg hlen hok'.arr_lens hpost.unowned_eq
  have har_eq : vs_au.arena = vs.arena := hpost.unowned_eq .arena (by decide)
  have hwv_eq : vs_au.watch_vec = vs.watch_vec := hpost.unowned_eq .watch_vec (by decide)
  have hws_eq : vs_au.watch_stk = vs.watch_stk := hpost.unowned_eq .watch_stk (by decide)
  have har_inv : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs_au.arena := by
    rw [har_eq]; exact hcw.arena
  have hmw_inv : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs_au.arena vs_au.watch_vec vs_au.watch_stk := by
    rw [har_eq, hwv_eq, hws_eq]; exact hcw.watches
  have hcw' := Forward.coreWitnessInv_of_clauseTrailOk_lvl0 hok'.trail_ok hpost.cur_level_zero
    har_inv hmw_inv (har_eq ▸ hcw.srch_ok)
  have hdw' : DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs_au := by
    intro hdw hdm l hl
    rw [hwv_eq, hws_eq, har_eq]
    have ⟨hnd, hall⟩ := hdw hdm l hl
    exact ⟨hnd, fun pr hmem => hall pr hmem⟩
  have hbin' : BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk →
      BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs_au.watch_vec vs_au.watch_stk := by
    intro hbin; rw [hwv_eq, hws_eq]; exact hbin
  have hgu_eq : vs_au.glue_used = vs.glue_used := hpost.unowned_eq .glue_used (by decide)
  have hm_m := viv_merge hsub has_nd (by decide) hcfg hpost.unowned_eq hm'
  exact hK ok h' vs_au m' hcfg hb' hlen' hcw' hpost.cur_level_zero rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl hdw' hbin' har_eq hgu_eq
    (fun a ha => hpost.unowned_eq a (fun hm => ha (hsub hm)))
    (hpost.on_false_lt hlit_lt) hm_m

public theorem viv_add_bin_call_wp {Γ : Env}
    (hBin : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec)
    {as : List ArrayFieldTag} (has_nd : as.Nodup) (hsub : addBinArrs ⊆ as)
    {hp : BitVec 64} {l0 l1 : BitVec 32} {τs : List Ty}
    {K : Tup Val [i64] → Expr Val Cont τs}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {ar_orig : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post τs} {X : XPost}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h as vs)
    (hct : ClauseTrailOk F0 F_cur h vs) (hl0 : h.cur_level = 0#64) (hdm : h.dense_mode = 0#64)
    (hmw0 : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      ar_orig vs.watch_vec vs.watch_stk)
    (_hl0_lt : l0.toNat < 2 * h.cur_vars.toNat) (_hl1_lt : l1.toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ R) m)
    (hK : ∀ (br : BitVec 64) (h' : FullHdr) (vs' : ArrVals) m',
      h.CfgEq h' →
      DenseHdrBounds h' →
      ArrLensOk h' as vs' →
      ClauseTrailOk F0 F_cur h' vs' →
      h'.cur_level = 0#64 →
      h'.dense_mode = 0#64 →
      h'.cur_vars = h.cur_vars →
      h'.arena_len = h.arena_len →
      h'.first_reducible = h.first_reducible →
      h'.probing = h.probing →
      h'.fuel = h.fuel →
      h'.tmp_len = h.tmp_len →
      h'.min_clr_len = h.min_clr_len →
      h'.extend_len = h.extend_len →
      (DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs') →
      (BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk →
        BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk) →
      (∀ l < 2 * h.cur_vars.toNat,
        arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
          (watchSize vs'.watch_vec l) =
        arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
          (watchSize vs.watch_vec l)) →
      vs'.arena = vs.arena →
      ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
        ar_orig vs'.watch_vec vs'.watch_stk →
      (∀ a : ArrayFieldTag, a ∉ as → vs'.get a = vs.get a) →
      vs'.glue_used[23]? = vs.glue_used[23]? →
      (br = 0#64 ∨ br = 1#64 ∨ br = 2#64 ∨ br = 20#64) →
      (br = 20#64 → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (br = 2#64 → h'.oom ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' as vs' ⋆ R) m' →
      wp Γ Q X (K (br, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause_impl"
      (Arg.var hp, Arg.var l0, Arg.var l1, PUnit.unit) K) m := by
  have hm_c := viv_carve hsub has_nd (by decide) hm
  refine wp_call_of_spec _ _ (hBin (hp, l0, l1, PUnit.unit) m _ X ?_)
  have hlen_ab := viv_arrLensOk_subset hsub hlen
  have hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk := by
    simp only [ModeWatchesInv, hdm, ↓reduceIte] at hmw0; exact hmw0.layout
  have habok : AddBinOk F0 F_cur h vs :=
    ⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le,
      hb.trail_end_le, hb.propagated_le, hl0, hlen_ab, hct, hlay⟩
  refine ⟨F0, F_cur, h, vs, _, habok, ⟨F_cur, h.arena_len.toNat, ar_orig, hmw0⟩,
    fun _ _ => hent, hm_c, ?_⟩
  intro r te' unass' unfl' wlen' wu' nb' oom' inc' qsi' qss' qf' ql' hl' vs_ab m' h' hpost hm'
  have hcfg : h.CfgEq h' := by rfl
  have hok' := hpost.ok
  have hb' : DenseHdrBounds h' :=
    { max_vars_lt := hb.max_vars_lt
      arena_cap_lt := hb.arena_cap_lt
      wcap_lt := hb.wcap_lt
      cur_vars_le := hok'.cur_vars_le
      arena_len_le := hb.arena_len_le
      wlen_le := hok'.wlen_le
      trail_end_le := hok'.trail_end_le
      propagated_le := hok'.propagated_le }
  have hlen' : ArrLensOk h' as vs_ab := viv_arrLensOk_merge hcfg hlen hok'.arr_lens hpost.unowned_eq
  have har_eq : vs_ab.arena = vs.arena := hpost.unowned_eq .arena (by decide)
  have hmw' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode ar_orig vs_ab.watch_vec vs_ab.watch_stk := by
    have hext := Forward.modeWatchesInv_of_bin_extend (vs := { vs with arena := ar_orig })
      (vs' := vs_ab) (h := h) (wl' := h'.wlen.toNat) hmw0 hok'.layout hpost.watch_ext
    exact hext
  have hwat_orig : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      ar_orig vs.watch_vec vs.watch_stk := by
    simp only [ModeWatchesInv, hdm, ↓reduceIte] at hmw0; exact hmw0
  have hpairs_eq : ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairs vs_ab.watch_stk (watchOff vs_ab.watch_vec l)
        (watchSize vs_ab.watch_vec l) =
      arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
        (watchSize vs.watch_vec l) :=
    viv_largePairs_of_bin_extend hwat_orig hpost.watch_ext
  have hdw' : DenseWatchLargeOk h vs → DenseWatchLargeOk h' vs_ab := by
    intro hdw hdm' l hl
    have h0 := hdw hdm l hl
    rw [hpairs_eq l hl, har_eq]
    exact ⟨h0.1, fun pr hmem =>
      let ⟨p1, p2, p3⟩ := h0.2 pr hmem
      ⟨p1, p2, fun ho' hng => p3 (hpost.oom_zero ho') hng⟩⟩
  have hbin' : BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk →
      BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs_ab.watch_vec vs_ab.watch_stk :=
    fun hbin => viv_binOnlyWatchesInv_of_bin_extend hbin rfl hok'.layout hpost.watch_ext
  have hm_m := viv_merge hsub has_nd (by decide) hcfg hpost.unowned_eq hm'
  exact hK r h' vs_ab m' hcfg hb' hlen' hok'.trail_ok hok'.cur_level_zero hdm rfl rfl rfl rfl rfl
    rfl rfl rfl hdw' hbin' hpairs_eq har_eq hmw'
    (fun a ha => hpost.unowned_eq a (fun hm => ha (hsub hm)))
    hpost.glue_used_23_eq hpost.ret hpost.on_20 hpost.on_2 hm_m

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
