/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_reduce_purge
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_mark_reason_clauses
public import LeanQbe.T.Examples.Kissat.Proofs.Reduce.Deps
public import LeanQbe.T.Examples.Kissat.Src.Reduce
import LeanQbe.T.Examples.Kissat.Proofs.Reduce.InvHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Reduce.CallHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_reduce_purge` (`Proofs.Reduce.kissat_reduce_purge`)

FrameCalc WP soundness proof of `Src.Reduce.kissat_reduce_purge_body` against
`Spec.Reduce.reducePurgeSpec` over the `21`-array footprint `reducePurgeArrays`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Reduce

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Src.Reduce

/-! ## Local Loop & Join Invariants -/

private abbrev PurgeJoinInv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) :
    (FullHdr × List (BitVec 64) × ArrVals) → Mem 64 → Prop :=
  fun (h, ext, vs) m =>
    PurgeSt F0 F_cur hp h0 vs0 R h ext vs m ∧ (h0.oom = 0#64 → h.oom = 0#64)

private abbrev PurgeBtInv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (ext0 : List (BitVec 64)) (vs0 : ArrVals) (R : Mem 64 → Prop) :
    (FullHdr × ArrVals) → Mem 64 → Prop :=
  fun (h, vs) m =>
    PurgeSt F0 F_cur hp h0 vs0 R h ext0 vs m ∧ h.cur_level = 0#64 ∧ h.oom = h0.oom

private abbrev PurgeMarkInv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 h3 : FullHdr) (ext3 : List (BitVec 64)) (vs0 vs3 : ArrVals) (R : Mem 64 → Prop) :
    (BitVec 64 × FullHdr × ArrVals) → Mem 64 → Prop :=
  fun (p, hL, vsL) mL =>
    p.toNat ≤ h3.arena_len.toNat ∧
    (p.toNat = h3.arena_len.toNat ∨ p.toNat ∈ arenaClauseRefs h3 vs3.arena) ∧
    hL.arena_len = h3.arena_len ∧
    PurgeSt F0 F_cur hp h0 vs0 R hL ext3 vsL mL ∧
    (h0.oom = 0#64 → hL.oom = 0#64) ∧
    ReasonsMarked hL vsL ∧
    arenaClauseRefs hL vsL.arena = arenaClauseRefs h3 vs3.arena

private abbrev PurgeMarkPost (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (ext3 : List (BitVec 64)) (vs0 : ArrVals) (R : Mem 64 → Prop) :
    (BitVec 64 × FullHdr × ArrVals) → Mem 64 → Prop :=
  fun (_, h4, vs4) m4 =>
    PurgeSt F0 F_cur hp h0 vs0 R h4 ext3 vs4 m4 ∧
    (h0.oom = 0#64 → h4.oom = 0#64) ∧
    ReasonsMarked h4 vs4

private abbrev PurgeSweepInv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) :
    (FullHdr × List (BitVec 64) × ArrVals) → Mem 64 → Prop :=
  fun (hL, extL, vsL) mL =>
    PurgeSt F0 F_cur hp h0 vs0 R hL extL vsL mL ∧
    (h0.oom = 0#64 → hL.oom = 0#64) ∧
    (0 < hL.cur_level.toNat → ReasonsMarked hL vsL)

/-! ## Main WP Proof (`kissat_reduce_purge_wp`) -/

/-- FrameCalc WP soundness proof for `kissat_reduce_purge` against `reducePurgeSpec`. -/
public theorem kissat_reduce_purge_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" backtrackSpec)
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec)
    (hMark : Γ.Has "kissat_mark_reason_clauses" markReasonsSpec)
    (hSweep : Γ.Has "kissat_sparse_collect" sparseCollectSpec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec) :
    ∀ xs m Q X, reducePurgeSpec xs m Q X →
      Func.wp Γ kissat_reduce_purge_body xs m Q X := by
  rintro ⟨(hp : BitVec 64), ⟨⟩⟩ m Q X ⟨F0, F_cur, h0, ext0, vs0, R, hinv0, hm0, hQ⟩
  have hst0 := purgeSt_refl hinv0 hm0
  have finish : ∀ {r h ext vs m'},
      PurgeSt F0 F_cur hp h0 vs0 R h ext vs m' →
      (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      (r = 1#64 → h0.oom = 0#64 → h.oom = 0#64) → Q (r, ()) m' :=
    fun hst hr hu hoom => hQ _ _ _ _ _ (purgeSt_toPost hst hr hu hoom) hst.mem
  unfold Func.wp kissat_reduce_purge_body
  refine wp_join_state0 (PurgeJoinInv F0 F_cur hp h0 vs0 R) ?_ ?_
  · rintro _ ⟨h2, ext2, vs2⟩ m2 ⟨hst2, hoom2⟩
    rw [Blocks.get_here]; dsimp only
    refine purge_call_mark_reasons hMark hst2 fun vs3 m3 hst3 hrm3' => ?_
    have hrm3 : ReasonsMarked h2 vs3 := hrm3' rfl
    have hm3 : (Eq (h2.At hp) ⋆ array64 (hp - 2304#64) ext2 ⋆
        ArrSet h2 reducePurgeArrays vs3 ⋆ R) m3 := by
      have hm := hst3.mem; unfold ReducePurgeMem at hm; framecalc
    sym =>
      fsteps_nogrp
      ftactic =>
        clear hm3
        refine wp_join_state1 (fun st => st.1)
          (PurgeMarkPost F0 F_cur hp h0 ext2 vs0 R) ?_ ?_
        · rintro _ ⟨_, h4, vs4⟩ m4 ⟨hst4, hoom4, hrm4⟩
          rw [Blocks.get_here]
          refine wp_join_state0 (PurgeJoinInv F0 F_cur hp h0 vs0 R) ?_ ?_
          · rintro _ ⟨h5, ext5, vs5⟩ m5 ⟨hst5, hoom5⟩
            rw [Blocks.get_here]
            exact finish hst5 (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun _ => hoom5)
          · intro _ hJsw
            refine wp_while_state0 (fun st => h0.max_vars.toNat - st.1.trail_end.toNat)
              (PurgeSweepInv F0 F_cur hp h0 vs0 R) ?_ ?_
            · intro _ hLsw
              exact hLsw ⟨h4, ext2, vs4⟩ m4 ⟨hst4, hoom4, fun _ => hrm4⟩
            · rintro _ ⟨hL, extL, vsL⟩ mL ⟨hstL, hoomL, hrmL⟩ hLsw
              rw [Blocks.get_here]; dsimp only
              refine wp_jnz_true rfl ?_
              refine purge_call_sparse_collect hSweep hstL hrmL
                fun sr hA vsA mA hstA hdomA hoomA hsr1 hsr2 => ?_
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact finish hstA (Or.inr (Or.inr rfl)) (fun _ => hsr2 ‹_›)
                      (fun h => by cases h)
                · ftactic =>
                    exact finish hstA (Or.inl rfl) (fun h => by cases h) (fun h => by cases h)
                · ftactic =>
                    exact hJsw ⟨hA, extL, vsA⟩ mA ⟨hstA, fun _ => hoomA (Or.inl ‹_›)⟩
                · ftactic =>
                    have hsr_eq1 : sr = 1#64 := by
                      rcases hdomA with rfl | rfl | rfl | rfl <;> first | rfl | contradiction
                    obtain ⟨hcl0A, hte_ltA⟩ := hsr1 hsr_eq1
                    have hoomA0 : hA.oom = 0#64 := hoomA (Or.inr hsr_eq1)
                    refine purge_call_propagate0 hProp hstA hcl0A
                      fun pr hB extB vsB mB hstB hcl0B hte_leB hdomB h0B h1B => ?_
                    have hmB := hstB.mem
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact finish hstB (Or.inr (Or.inr rfl)) (fun _ => h1B ‹_›)
                            (fun h => by cases h)
                      · ftactic =>
                          exact finish hstB (Or.inl rfl) (fun h => by cases h)
                            (fun h => by cases h)
                      · ftactic =>
                          have hmxB : hB.max_vars = h0.max_vars :=
                            congrArg FullHdrCfg.max_vars hstB.cfg_eq
                          have hte_bd : hB.trail_end.toNat ≤ h0.max_vars.toNat := by
                            have := hstB.invW.lengths.trail_end_le
                            have := hstB.invW.lengths.cur_vars_le; rw [hmxB] at this; omega
                          refine hLsw ⟨hB.set_unflushed 0#64, extB, vsB⟩ _
                            (by change h0.max_vars.toNat - hB.trail_end.toNat <
                                  h0.max_vars.toNat - hL.trail_end.toNat; omega)
                            ⟨purgeSt_with_unflushed hstB 0#64 (by
                               unfold ReducePurgeMem
                               have hcfgU : hB.CfgEq (hB.set_unflushed 0#64) := by cases hB; rfl
                               rw [← ArrSet.congr_hdr hcfgU]; framecalc),
                             fun _ => by
                               change hB.oom = 0#64; exact h0B ‹_› hoomA0,
                             fun hpos => by
                               change 0 < hB.cur_level.toNat at hpos
                               rw [hcl0B] at hpos; simp at hpos⟩
        · intro _ hJmk
          refine wp_while_state1 (fun st => st.1) (fun st => h2.arena_len.toNat - st.1.toNat)
            (PurgeMarkInv F0 F_cur hp h0 h2 ext2 vs0 vs3 R) ?_ ?_
          · intro _ hLmk
            refine hLmk ⟨0#64, h2, vs3⟩ m3 ⟨Nat.zero_le _, ?_, rfl, hst3, hoom2, hrm3, rfl⟩
            by_cases hz : h2.arena_len.toNat = 0
            · exact Or.inl hz.symm
            · exact Or.inr (arenaClauseRefs_zero_mem hst3.invW.core.arena (Nat.pos_of_ne_zero hz))
          · rintro _ ⟨p, hL, vsL⟩ mL ⟨hp_le, hp_mem, halenL, hstL, hoomL, hrmL, hrefsL⟩ hLmk
            rw [Blocks.get_here]; dsimp only
            have hcfgL := hstL.cfg_eq
            have har_ptrL : hL.arena = h2.arena := by
              have h1 := congrArg FullHdrCfg.arena hstL.cfg_eq
              have h2p := congrArg FullHdrCfg.arena hst3.cfg_eq
              exact h1.trans h2p.symm
            have hmL_ext := reducePurgeMem_extract_arena hstL.mem
            rw [har_ptrL] at hmL_ext
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hp_lt : p.toNat < hL.arena_len.toNat := by bv_omega
                  have har_cap := hstL.invW.lengths.arena_cap_lt
                  unfold dimacsBound at har_cap
                  have halL := hstL.invW.lengths.arena_len_le
                  have haarL := hstL.invW.lengths.arena_len_arr
                  have hp_in : p.toNat ∈ arenaClauseRefs hL vsL.arena := by
                    rw [hrefsL]; exact hp_mem.resolve_left (by rw [← halenL]; omega)
                  have hp_wf := hstL.invW.core.arena.refs_wf p.toNat hp_in
                  have hp_lt32 : p.toNat < 2 ^ 32 := by omega
                  have hp_arr : p.toNat < vsL.arena.length := by omega
                  have hp4 : (p * 4#64).toNat / 4 = p.toNat := by bv_omega
                  have hp_trunc : (p.setWidth 32).toNat = p.toNat := by
                    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hp_lt32
                  have hnb := arenaNextOff_bounds (ar := vsL.arena) (alen := hL.arena_len.toNat)
                    (cref := p.toNat) hp_wf.1
                  have hnxt_mem := arenaClauseRefs_next_mem hstL.invW.core.arena hp_in
                  let n32 := BitVec.ofNat 32 (arenaNextOff vsL.arena hL.arena_len.toNat
                    (p.setWidth 32).toNat)
                  have hn_eq : (n32.setWidth 64).toNat =
                      arenaNextOff vsL.arena hL.arena_len.toNat p.toNat := by
                    dsimp only [n32]
                    rw [hp_trunc, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      c0_hcall hNext
                      refine ⟨hL, vsL.arena,
                        array64 (hp - 2304#64) ext2 ⋆
                          ArrSet hL (reducePurgeArrays.erase .arena) vsL ⋆ R,
                        arenaOk_of_purge hstL.invW.lengths,
                        by rw [har_ptrL]; framecalc, ?_⟩
                      dsimp only [Arg.val]
                      refine wp_join_state0 (fun st : FullHdr × ArrVals => fun mM =>
                        st.1.arena_len = h2.arena_len ∧
                        PurgeSt F0 F_cur hp h0 vs0 R st.1 ext2 st.2 mM ∧
                        (h0.oom = 0#64 → st.1.oom = 0#64) ∧
                        ReasonsMarked st.1 st.2 ∧
                        arenaClauseRefs st.1 st.2.arena = arenaClauseRefs h2 vs3.arena) ?_ ?_
                      · rintro _ ⟨hM, vsM⟩ mM ⟨halenM, hstM, hoomM, hrmM, hrefsM⟩
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have hlt_pn : p.toNat < (n32.setWidth 64).toNat := by
                              rw [hn_eq]; exact hnb.1
                            have hle_na : (n32.setWidth 64).toNat ≤ h2.arena_len.toNat := by
                              rw [hn_eq, ← halenL]; exact hnb.2
                            refine hLmk ⟨n32.setWidth 64, hM, vsM⟩ mM
                              (by change h2.arena_len.toNat - (n32.setWidth 64).toNat <
                                    h2.arena_len.toNat - p.toNat; omega)
                              ⟨hle_na, ?_, halenM, hstM, hoomM, hrmM, hrefsM⟩
                            rw [hn_eq, ← halenL, ← hrefsL]; exact hnxt_mem
                      · intro _ hJif
                        have hcur_eq : vsL.arena[p.toNat]'hp_arr = arenaHdr vsL.arena p.toNat := by
                          unfold arenaHdr
                          rw [List.getElem?_eq_getElem hp_arr, Option.getD_some]
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hidx_eq : p.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = p.toNat := by
                                bv_omega
                              have hnr : (arenaHdr vsL.arena p.toNat &&& 0x00200000#32) = 0#32 := by
                                apply bv32_norsn_of_and_280000
                                have hc0 : vsL.arena[p.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4] &&&
                                    (524288#32 ||| 2097152#32) = 0#32 := by assumption
                                have hmask : (524288#32 ||| 2097152#32) = 0x00280000#32 := by decide
                                simp only [hmask, hidx_eq, hcur_eq] at hc0; exact hc0
                              rename_i pk hpk hpk_len _ mG' hmG
                              have hpk' : pk = vsL.arena.set p.toNat
                                  (arenaHdr vsL.arena p.toNat ||| 0x00080000#32) := by
                                simpa only [hp4, hcur_eq] using hpk
                              have hpk2 : ((p + 2#64) * 4#64).toNat / 4 < pk.length := by
                                rw [hpk_len]; bv_omega
                              let ag' := hL.arena_garbage + 3#64 +
                                BitVec.setWidth 64 (pk[((p + 2#64) * 4#64).toNat / 4]'hpk2)
                              have hcfgG : hL.CfgEq (hL.set_arena_garbage ag') := by cases hL; rfl
                              have hmG' : (Eq ((hL.set_arena_garbage ag').At hp) ⋆
                                  array (t := i32) hL.arena (vsL.arena.set p.toNat
                                    (arenaHdr vsL.arena p.toNat ||| 0x00080000#32)) ⋆
                                  (array64 (hp - 2304#64) ext2 ⋆
                                    ArrSet hL (reducePurgeArrays.erase .arena) vsL ⋆ R)) mG' := by
                                rw [← hpk', har_ptrL]; framecalc
                              have hmG_ins := reducePurgeMem_insert_arena hcfgG hmG'
                              obtain ⟨hstG, hrmG, hrefsG⟩ :=
                                purgeSt_mark_garb hstL hrmL hp_in hnr ag' hmG_ins
                              exact hJif ⟨_, _⟩ mG'
                                ⟨by change hL.arena_len = h2.arena_len; exact halenL,
                                 hstG, fun h => by change hL.oom = 0#64; exact hoomL h,
                                 hrmG, hrefsG.trans hrefsL⟩
                          · ftactic =>
                              exact hJif ⟨hL, vsL⟩ mL ⟨halenL, hstL, hoomL, hrmL, hrefsL⟩
                          · ftactic =>
                              exact hJif ⟨hL, vsL⟩ mL ⟨halenL, hstL, hoomL, hrmL, hrefsL⟩
              · ftactic =>
                  exact hJmk ⟨p, hL, vsL⟩ mL ⟨hstL, hoomL, hrmL⟩
  · intro _ hJunf
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_join_state0 (PurgeBtInv F0 F_cur hp h0 ext0 vs0 R) ?_ ?_
          · rintro _ ⟨h1, vs1⟩ m1 ⟨hst1, hcl0_1, hoom1⟩
            rw [Blocks.get_here]; dsimp only
            refine purge_call_propagate0 hProp hst1 hcl0_1
              fun pr h2 ext2 vs2 m2 hst2 _ _ hdom2 h02 h12 => ?_
            have hm2 := hst2.mem
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact finish hst2 (Or.inr (Or.inr rfl)) (fun _ => h12 ‹_›) (fun h => by cases h)
              · ftactic =>
                  exact finish hst2 (Or.inl rfl) (fun h => by cases h) (fun h => by cases h)
              · ftactic =>
                  exact hJunf ⟨h2.set_unflushed 0#64, ext2, vs2⟩ _
                    ⟨purgeSt_with_unflushed hst2 0#64 (by
                       unfold ReducePurgeMem
                       have hcfgU : h2.CfgEq (h2.set_unflushed 0#64) := by cases h2; rfl
                       rw [← ArrSet.congr_hdr hcfgU]; framecalc),
                     fun ho0 => by change h2.oom = 0#64; exact h02 ‹_› (hoom1.trans ho0)⟩
          · intro _ hJbt
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact purge_call_backtrack0 hBt hst0 fun h1 vs1 m1 hst1 hcl0_1 hoom1 =>
                    hJbt ⟨h1, vs1⟩ m1 ⟨hst1, hcl0_1, hoom1⟩
              · ftactic =>
                  have hcl0_0 : h0.cur_level = 0#64 := by bv_omega
                  exact hJbt ⟨h0, vs0⟩ m ⟨hst0, hcl0_0, rfl⟩
      · ftactic =>
          exact hJunf ⟨h0, ext0, vs0⟩ m ⟨hst0, id⟩

end LeanQbe.T.Examples.Kissat.Proofs.Reduce
