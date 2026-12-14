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
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_reduce_purge` (`Proofs.Reduce.kissat_reduce_purge`)

FrameCalc WP soundness proof of `Src.Reduce.kissat_reduce_purge_body` against
`Spec.Reduce.reducePurgeSpec` over the `21`-array footprint `reducePurgeArrays`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Reduce

open Std.Internal.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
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

private abbrev PurgeMark1Inv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 h3 : FullHdr) (ext3 : List (BitVec 64)) (vs0 vs3 : ArrVals) (R : Mem 64 → Prop) :
    (BitVec 64 × BitVec 64 × FullHdr × ArrVals) → Mem 64 → Prop :=
  fun (_, p, hL, vsL) mL =>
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

private abbrev PurgeMark1Post (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (ext3 : List (BitVec 64)) (vs0 : ArrVals) (R : Mem 64 → Prop) :
    (BitVec 64 × BitVec 64 × FullHdr × ArrVals) → Mem 64 → Prop :=
  fun (_, _, h4, vs4) m4 =>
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

private theorem purge_after_dec_mark {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp p ag' : BitVec 64} {h0 h2 h3 hL hD : FullHdr} {ext2 : List (BitVec 64)}
    {vs0 vs3 vsL : ArrVals} {R : Mem 64 → Prop} {mD mG' : Mem 64} {pk : List (BitVec 32)}
    (hp4 : (p * 4#64).toNat / 4 = p.toNat) (hp_arr : p.toNat < vsL.arena.length)
    (hcur_eq : vsL.arena[p.toNat]'hp_arr = arenaHdr vsL.arena p.toNat)
    (hpk : pk = vsL.arena.set ((p * 4#64).toNat / 4)
      (vsL.arena[(p * 4#64).toNat / 4]'(by rw [hp4]; exact hp_arr) ||| 524288#32))
    (har_ptrD : hD.arena = h2.arena) (halD : hD.arena_len = hL.arena_len)
    (halenL : hL.arena_len = h3.arena_len)
    (hrefsD : arenaClauseRefs hD vsL.arena = arenaClauseRefs hL vsL.arena)
    (hrefsL : arenaClauseRefs hL vsL.arena = arenaClauseRefs h3 vs3.arena)
    (hp_in : p.toNat ∈ arenaClauseRefs hL vsL.arena)
    (hnr : (arenaHdr vsL.arena p.toNat &&& 0x00200000#32) = 0#32)
    (hoomL : h0.oom = 0#64 → hL.oom = 0#64) (hoomD : hD.oom = hL.oom)
    (hstD : PurgeSt F0 F_cur hp h0 vs0 R hD ext2 vsL mD) (hrmD : ReasonsMarked hD vsL)
    (hmG : (Eq ((hD.set_arena_garbage ag').At hp) ⋆ array (t := i32) h2.arena pk ⋆
      (array64 (hp - 2304#64) ext2 ⋆ ArrSet hD (reducePurgeArrays.erase .arena) vsL ⋆ R)) mG') :
    let h' := hD.set_arena_garbage ag'
    let vs' := vsL.set .arena (vsL.arena.set p.toNat (arenaHdr vsL.arena p.toNat ||| 0x00080000#32))
    h'.arena_len = h3.arena_len ∧ PurgeSt F0 F_cur hp h0 vs0 R h' ext2 vs' mG' ∧
    (h0.oom = 0#64 → h'.oom = 0#64) ∧ ReasonsMarked h' vs' ∧
    arenaClauseRefs h' vs'.arena = arenaClauseRefs h3 vs3.arena := by
  have hpk' : pk = vsL.arena.set p.toNat (arenaHdr vsL.arena p.toNat ||| 0x00080000#32) := by
    simpa only [hp4, hcur_eq] using hpk
  have hcfgG : hD.CfgEq (hD.set_arena_garbage ag') := by cases hD; rfl
  have hmG' : (Eq ((hD.set_arena_garbage ag').At hp) ⋆
      array (t := i32) hD.arena
        (vsL.arena.set p.toNat (arenaHdr vsL.arena p.toNat ||| 0x00080000#32)) ⋆
      (array64 (hp - 2304#64) ext2 ⋆
        ArrSet hD (reducePurgeArrays.erase .arena) vsL ⋆ R)) mG' := by
    rw [← hpk', har_ptrD]; exact hmG
  have hmG_ins := reducePurgeMem_insert_arena hcfgG hmG'
  have hp_inD : p.toNat ∈ arenaClauseRefs hD vsL.arena := by rw [hrefsD]; exact hp_in
  obtain ⟨hstG, hrmG, hrefsG⟩ := purgeSt_mark_garb hstD hrmD hp_inD hnr ag' hmG_ins
  exact ⟨by change hD.arena_len = h3.arena_len; exact halD.trans halenL, hstG,
    fun h => by change hD.oom = 0#64; exact hoomD ▸ hoomL h, hrmG,
    hrefsG.trans (hrefsD.trans hrefsL)⟩

/-! ## Main WP Proof (`kissat_reduce_purge_wp`) -/

/-- FrameCalc WP soundness proof for `kissat_reduce_purge` against `reducePurgeSpec`. -/
public theorem kissat_reduce_purge_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" backtrackSpec)
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec)
    (hMark : Γ.Has "kissat_mark_reason_clauses" markReasonsSpec)
    (hSweep : Γ.Has "kissat_sparse_collect" sparseCollectSpec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec) :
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
      have hm := hst3.mem; framecalc
    sym =>
      fsteps_nogrp
      ftactic =>
        clear hm3
        refine wp_join_state (fun st : BitVec 64 × BitVec 64 × FullHdr × ArrVals =>
            (st.1, st.2.1, ())) (PurgeMark1Post F0 F_cur hp h0 ext2 vs0 R) ?_ ?_
        · rintro _ ⟨_, _, h4, vs4⟩ m4 ⟨hst4, hoom4, hrm4⟩
          rw [Blocks.get_here]; dsimp only
          refine wp_join_state1 (t := i64) (fun st => st.1)
            (PurgeMarkPost F0 F_cur hp h0 ext2 vs0 R) ?_ ?_
          · rintro _ ⟨_, h5, vs5⟩ m5 ⟨hst5, hoom5, hrm5⟩
            rw [Blocks.get_here]
            refine wp_join_state0 (PurgeJoinInv F0 F_cur hp h0 vs0 R) ?_ ?_
            · rintro _ ⟨h6, ext6, vs6⟩ m6 ⟨hst6, hoom6⟩
              rw [Blocks.get_here]
              exact finish hst6 (Or.inr (Or.inl rfl)) (fun h => by cases h) (fun _ => hoom6)
            · intro _ hJsw
              refine wp_while_state0
                (fun st =>
                  (if st.1.cur_level == 0#64 then 0 else 1) * (2 * h0.cur_vars.toNat + 1) +
                    (2 * h0.cur_vars.toNat -
                      assignedLitCount (2 * h0.cur_vars.toNat) st.2.2.values))
                (PurgeSweepInv F0 F_cur hp h0 vs0 R) ?_ ?_
              · intro _ hLsw
                exact hLsw ⟨h5, ext2, vs5⟩ m5 ⟨hst5, hoom5, fun _ => hrm5⟩
              · rintro _ ⟨hL, extL, vsL⟩ mL ⟨hstL, hoomL, hrmL⟩ hLsw
                rw [Blocks.get_here]; dsimp only
                refine wp_jnz_true rfl ?_
                refine purge_call_sparse_collect hSweep hstL hrmL
                  fun sr hA vsA mA hstA hdomA hoomA hvpA hsr1 hsr2 => ?_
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
                      obtain ⟨hcl0A, l_u, hl_u_lt, hv_u1, hv_u0⟩ := hsr1 hsr_eq1
                      have hoomA0 : hA.oom = 0#64 := hoomA (Or.inr hsr_eq1)
                      refine purge_call_propagate0 hProp hstA hcl0A
                        fun pr hB extB vsB mB hstB hcl0B hvpB hdomB h0B h1B => ?_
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
                            have hcntB_le :=
                              assignedLitCount_le (2 * h0.cur_vars.toNat) vsB.values
                            refine hLsw ⟨hB.set_unflushed 0#64, extB, vsB⟩ _
                              (by
                                have hclU : (hB.set_unflushed 0#64).cur_level = 0#64 := hcl0B
                                by_cases hclL0 : hL.cur_level = 0#64
                                · have hvpA' : ∀ l < 2 * h0.cur_vars.toNat,
                                      vsL.values[l]?.getD 0#8 ≠ 0#8 →
                                      vsA.values[l]? = vsL.values[l]? := by
                                    simpa [hstL.cur_vars_eq] using hvpA hclL0
                                  have hvpB' : ∀ l < 2 * h0.cur_vars.toNat,
                                      vsA.values[l]?.getD 0#8 ≠ 0#8 →
                                      vsB.values[l]? = vsA.values[l]? := by
                                    simpa [hstA.cur_vars_eq] using hvpB
                                  have hl_u_lt0 : l_u < 2 * h0.cur_vars.toNat := by
                                    simpa [hstA.cur_vars_eq] using hl_u_lt
                                  have hlt_A := assignedLitCount_lt hvpA' hl_u_lt0 (hv_u0 hclL0)
                                    (by rw [hv_u1]; decide)
                                  have hle_B := assignedLitCount_mono hvpB'
                                  simp only [hclL0, hclU, beq_self_eq_true, ↓reduceIte,
                                    Nat.zero_mul, Nat.zero_add]
                                  change 2 * h0.cur_vars.toNat -
                                      assignedLitCount (2 * h0.cur_vars.toNat) vsB.values <
                                    2 * h0.cur_vars.toNat -
                                      assignedLitCount (2 * h0.cur_vars.toNat) vsL.values
                                  omega
                                · have hneL : (hL.cur_level == 0#64) = false :=
                                    beq_false_of_ne hclL0
                                  simp only [hclU, beq_self_eq_true, ↓reduceIte, Nat.zero_mul,
                                    Nat.zero_add, hneL, Bool.false_eq_true, Nat.one_mul]
                                  change 2 * h0.cur_vars.toNat -
                                      assignedLitCount (2 * h0.cur_vars.toNat) vsB.values <
                                    2 * h0.cur_vars.toNat + 1 +
                                      (2 * h0.cur_vars.toNat -
                                        assignedLitCount (2 * h0.cur_vars.toNat) vsL.values)
                                  omega)
                              ⟨purgeSt_with_unflushed hstB 0#64 (by
                                 unfold ReducePurgeMem
                                 have hcfgU : hB.CfgEq (hB.set_unflushed 0#64) := by cases hB; rfl
                                 rw [← ArrSet.congr_hdr hcfgU]; framecalc),
                               fun _ => by
                                 change hB.oom = 0#64; exact h0B ‹_› hoomA0,
                               fun hpos => by
                                 change 0 < hB.cur_level.toNat at hpos
                                 rw [hcl0B] at hpos; simp at hpos⟩
          · intro _ hJmk2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_join_state1 (t := i64) (fun st => st.1)
                    (PurgeMarkPost F0 F_cur hp h0 ext2 vs0 R) ?_ ?_
                  · rintro _ ⟨_, h5, vs5⟩ m5 ⟨hst5, hoom5, hrm5⟩
                    rw [Blocks.get_here]
                    exact hJmk2 ⟨_, h5, vs5⟩ m5 ⟨hst5, hoom5, hrm5⟩
                  · intro _ hJmk2'
                    refine wp_while_state1 (t := i64) (fun st => st.1)
                      (fun st => h4.arena_len.toNat - st.1.toNat)
                      (PurgeMarkInv F0 F_cur hp h0 h4 ext2 vs0 vs4 R) ?_ ?_
                    · intro _ hL2
                      refine hL2 ⟨0#64, h4, vs4⟩ m4 ⟨Nat.zero_le _, ?_, rfl, hst4, hoom4, hrm4, rfl⟩
                      by_cases hz : h4.arena_len.toNat = 0
                      · exact Or.inl hz.symm
                      · exact Or.inr (arenaClauseRefs_zero_mem hst4.invW.core.arena
                          (Nat.pos_of_ne_zero hz))
                    · rintro _ ⟨p2, hL2, vsL2⟩ mL2
                        ⟨hp_le, hp_mem, halenL, hstL, hoomL, hrmL, hrefsL⟩ hL2s
                      rw [Blocks.get_here]; dsimp only
                      have har_ptrL : hL2.arena = h2.arena :=
                        (congrArg FullHdrCfg.arena hstL.cfg_eq).trans
                          (congrArg FullHdrCfg.arena hst3.cfg_eq).symm
                      have hmL_ext := reducePurgeMem_extract_arena hstL.mem
                      rw [har_ptrL] at hmL_ext
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hp_lt : p2.toNat < hL2.arena_len.toNat := by bv_omega
                            have har_cap := hstL.invW.lengths.arena_cap_lt
                            unfold dimacsBound at har_cap
                            have halL := hstL.invW.lengths.arena_len_le
                            have haarL := hstL.invW.lengths.arena_len_arr
                            have hp_in : p2.toNat ∈ arenaClauseRefs hL2 vsL2.arena := by
                              rw [hrefsL]; exact hp_mem.resolve_left (by rw [← halenL]; omega)
                            have hp_wf := hstL.invW.core.arena.refs_wf p2.toNat hp_in
                            have hp_lt32 : p2.toNat < 2 ^ 32 := by omega
                            have hp_arr : p2.toNat < vsL2.arena.length := by omega
                            have hp4 : (p2 * 4#64).toNat / 4 = p2.toNat := by bv_omega
                            have hp_trunc : (p2.setWidth 32).toNat = p2.toNat := by
                              rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hp_lt32
                            have hnb := arenaNextOff_bounds (ar := vsL2.arena)
                              (alen := hL2.arena_len.toNat) (cref := p2.toNat) hp_wf.1
                            have hnxt_mem := arenaClauseRefs_next_mem hstL.invW.core.arena hp_in
                            let n32 := BitVec.ofNat 32 (arenaNextOff vsL2.arena hL2.arena_len.toNat
                              (p2.setWidth 32).toNat)
                            have hn_eq : (n32.setWidth 64).toNat =
                                arenaNextOff vsL2.arena hL2.arena_len.toNat p2.toNat := by
                              dsimp only [n32]
                              rw [hp_trunc, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_call_of_spec _ _ ?_
                                dsimp only [LeanQbe.T.vals, Arg.val]
                                apply hNext
                                refine ⟨hL2, vsL2.arena,
                                  array64 (hp - 2304#64) ext2 ⋆
                                    ArrSet hL2 (reducePurgeArrays.erase .arena) vsL2 ⋆ R,
                                  arenaOk_of_purge hstL.invW.lengths,
                                  by rw [har_ptrL]; framecalc, ?_⟩
                                dsimp only [Arg.val]
                                refine wp_join_state0 (fun st : FullHdr × ArrVals => fun mM =>
                                  st.1.arena_len = h4.arena_len ∧
                                  PurgeSt F0 F_cur hp h0 vs0 R st.1 ext2 st.2 mM ∧
                                  (h0.oom = 0#64 → st.1.oom = 0#64) ∧
                                  ReasonsMarked st.1 st.2 ∧
                                  arenaClauseRefs st.1 st.2.arena = arenaClauseRefs h4 vs4.arena)
                                  ?_ ?_
                                · rintro _ ⟨hM, vsM⟩ mM ⟨halenM, hstM, hoomM, hrmM, hrefsM⟩
                                  rw [Blocks.get_here]
                                  have hlt_pn : p2.toNat < (n32.setWidth 64).toNat := by
                                    rw [hn_eq]; exact hnb.1
                                  have hle_na : (n32.setWidth 64).toNat ≤ h4.arena_len.toNat := by
                                    rw [hn_eq, ← halenL]; exact hnb.2
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine hL2s ⟨n32.setWidth 64, hM, vsM⟩ mM
                                        (by change h4.arena_len.toNat -
                                              (n32.setWidth 64).toNat <
                                              h4.arena_len.toNat - p2.toNat; omega)
                                        ⟨hle_na, ?_, halenM, hstM, hoomM, hrmM, hrefsM⟩
                                      rw [hn_eq, ← halenL, ← hrefsL]; exact hnxt_mem
                                · intro _ hJif
                                  have hcur_eq :
                                      vsL2.arena[p2.toNat]'hp_arr = arenaHdr vsL2.arena p2.toNat :=
                                    by unfold arenaHdr
                                       rw [List.getElem?_eq_getElem hp_arr, Option.getD_some]
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hidx_eq : p2.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                            p2.toNat := by bv_omega
                                        have hnr :
                                            (arenaHdr vsL2.arena p2.toNat &&& 0x00200000#32) =
                                              0#32 := by
                                          apply bv32_norsn_of_and_280000
                                          have hc0 :
                                              vsL2.arena[p2.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4] &&&
                                                (524288#32 ||| 2097152#32) = 0#32 := by assumption
                                          have hmask : (524288#32 ||| 2097152#32) =
                                              0x00280000#32 := by decide
                                          simp only [hmask, hidx_eq, hcur_eq] at hc0; exact hc0
                                        refine purge_call_dec_clause_count hDec hstL hrmL
                                          fun hD mD hstD hrmD hrefsD harD halD ht1D hagD hoomD =>
                                            ?_
                                        have har_ptrD : hD.arena = h2.arena := harD.trans har_ptrL
                                        have hmD_ext := reducePurgeMem_extract_arena hstD.mem
                                        rw [har_ptrD] at hmD_ext
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            rename_i pk hpk hpk_len _ mG' hmG
                                            have hpk2 :
                                                ((p2 + 2#64) * 4#64).toNat / 4 < pk.length := by
                                              rw [hpk_len]; bv_omega
                                            let ag' := hD.arena_garbage + 3#64 +
                                              BitVec.setWidth 64
                                                (pk[((p2 + 2#64) * 4#64).toNat / 4]'hpk2)
                                            exact hJif ⟨_, _⟩ mG'
                                              (purge_after_dec_mark hp4 hp_arr hcur_eq hpk har_ptrD
                                                halD halenL hrefsD hrefsL hp_in hnr hoomL hoomD
                                                hstD hrmD (by framecalc))
                                    · ftactic =>
                                        exact hJif ⟨hL2, vsL2⟩ mL2
                                          ⟨halenL, hstL, hoomL, hrmL, hrefsL⟩
                                    · ftactic =>
                                        exact hJif ⟨hL2, vsL2⟩ mL2
                                          ⟨halenL, hstL, hoomL, hrmL, hrefsL⟩
                        · ftactic =>
                            exact hJmk2' ⟨p2, hL2, vsL2⟩ mL2 ⟨hstL, hoomL, hrmL⟩
              · ftactic =>
                  exact hJmk2 ⟨_, h4, vs4⟩ m4 ⟨hst4, hoom4, hrm4⟩
        · intro _ hJmk1
          refine wp_while_state (fun st : BitVec 64 × BitVec 64 × FullHdr × ArrVals =>
              (st.1, st.2.1, ())) (fun st => h2.arena_len.toNat - st.2.1.toNat)
            (PurgeMark1Inv F0 F_cur hp h0 h2 ext2 vs0 vs3 R)
            ?_ ?_
          · intro _ hLmk
            refine hLmk ⟨0#64, 0#64, h2, vs3⟩ m3 ⟨Nat.zero_le _, ?_, rfl, hst3, hoom2, hrm3, rfl⟩
            by_cases hz : h2.arena_len.toNat = 0
            · exact Or.inl hz.symm
            · exact Or.inr (arenaClauseRefs_zero_mem hst3.invW.core.arena (Nat.pos_of_ne_zero hz))
          · rintro _ ⟨freed1, p, hL, vsL⟩ mL
              ⟨hp_le, hp_mem, halenL, hstL, hoomL, hrmL, hrefsL⟩ hLmk
            rw [Blocks.get_here]; dsimp only
            have har_ptrL : hL.arena = h2.arena :=
              (congrArg FullHdrCfg.arena hstL.cfg_eq).trans
                (congrArg FullHdrCfg.arena hst3.cfg_eq).symm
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
                      refine wp_call_of_spec _ _ ?_
                      dsimp only [LeanQbe.T.vals, Arg.val]
                      apply hNext
                      refine ⟨hL, vsL.arena,
                        array64 (hp - 2304#64) ext2 ⋆
                          ArrSet hL (reducePurgeArrays.erase .arena) vsL ⋆ R,
                        arenaOk_of_purge hstL.invW.lengths,
                        by rw [har_ptrL]; framecalc, ?_⟩
                      dsimp only [Arg.val]
                      refine wp_join_state1 (t := i64)
                        (fun st : BitVec 64 × FullHdr × ArrVals => st.1)
                        (fun st mM =>
                          st.2.1.arena_len = h2.arena_len ∧
                          PurgeSt F0 F_cur hp h0 vs0 R st.2.1 ext2 st.2.2 mM ∧
                          (h0.oom = 0#64 → st.2.1.oom = 0#64) ∧
                          ReasonsMarked st.2.1 st.2.2 ∧
                          arenaClauseRefs st.2.1 st.2.2.arena = arenaClauseRefs h2 vs3.arena) ?_ ?_
                      · rintro _ ⟨freed', hM, vsM⟩ mM ⟨halenM, hstM, hoomM, hrmM, hrefsM⟩
                        rw [Blocks.get_here]
                        have hlt_pn : p.toNat < (n32.setWidth 64).toNat := by
                          rw [hn_eq]; exact hnb.1
                        have hle_na : (n32.setWidth 64).toNat ≤ h2.arena_len.toNat := by
                          rw [hn_eq, ← halenL]; exact hnb.2
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine hLmk ⟨freed', n32.setWidth 64, hM, vsM⟩ mM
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
                              refine purge_call_dec_clause_count hDec hstL hrmL
                                fun hD mD hstD hrmD hrefsD harD halD ht1D hagD hoomD => ?_
                              have har_ptrD : hD.arena = h2.arena := harD.trans har_ptrL
                              have hmD_ext := reducePurgeMem_extract_arena hstD.mem
                              rw [har_ptrD] at hmD_ext
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rename_i pk hpk hpk_len _ mG' hmG
                                  let ag' := hD.arena_garbage + 3#64 +
                                    BitVec.setWidth 64
                                      (vsL.arena[((p + 2#64) * 4#64).toNat / 4]'(by bv_omega))
                                  exact hJif ⟨_, _, _⟩ mG'
                                    (purge_after_dec_mark hp4 hp_arr hcur_eq hpk har_ptrD
                                      halD halenL hrefsD hrefsL hp_in hnr hoomL hoomD
                                      hstD hrmD (by framecalc))
                          · ftactic =>
                              exact hJif ⟨freed1, hL, vsL⟩ mL ⟨halenL, hstL, hoomL, hrmL, hrefsL⟩
                          · ftactic =>
                              exact hJif ⟨freed1, hL, vsL⟩ mL ⟨halenL, hstL, hoomL, hrmL, hrefsL⟩
                          · ftactic =>
                              exact hJif ⟨freed1, hL, vsL⟩ mL ⟨halenL, hstL, hoomL, hrmL, hrefsL⟩
              · ftactic =>
                  exact hJmk1 ⟨freed1, p, hL, vsL⟩ mL ⟨hstL, hoomL, hrmL⟩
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
