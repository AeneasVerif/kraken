/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SortHelpers
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_schedule
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

/-!
# WP Soundness Proof for `kissat_vivify_sort_schedule`
(`Proofs.Vivify.kissat_vivify_sort_schedule`)

`set_option framecalc.check true`, `set_option framecalc.canonAddr true`,
`set_option framecalc.foldPk true`, zero `public section`, zero `Proof.*` imports, zero `FullMem`.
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
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

/-! ## 1. Subexpression Extractors and Memory Framing -/

private c0_subexpr! schedPartSub from kissat_vivify_sort_schedule_body at
  [to_jnz, jnzF, to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group]
private c0_subexpr! schedAfterPartSub from kissat_vivify_sort_schedule_body at
  [to_jnz, jnzF, to_group, body 0]
private c0_subexpr! schedFillSub from schedAfterPartSub at [to_group, body 0]
private c0_subexpr! schedKnuthSub from schedFillSub at [to_group, body 0, to_jnz, jnzF]
private c0_subexpr! schedSiSub from schedKnuthSub at
  [to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzT]
private c0_subexpr! schedSjStepSub from schedSiSub at
  [to_group, body 0, to_jnz, jnzT, to_group, body 0, to_group, entry, to_group, body 0,
    to_jnz, jnzT, letSkip 1]

private def SchedRrInv (ar : List (BitVec 32)) (al bn : Nat) (rr : List (BitVec 32)) : Prop :=
  ∀ k < bn, (rr[k]?.getD 0#32).toNat ∈ arenaClauseRefs ar al

private abbrev SchedMem (h : FullHdr) (hp kPtr : BitVec 64)
    (ar cnt rrLo ks : List (BitVec 32)) (Rrest : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.tarjan_reach cnt ⋆
    array (t := i32) h.red_refs rrLo ⋆ array (t := i32) kPtr ks ⋆ Rrest) m

private abbrev SchedSt := BitVec 64 × List (BitVec 32) × List (BitVec 32)

private abbrev SchedOk (F_cur : List (List Nat)) (h : FullHdr) (bn : BitVec 64) (vs : ArrVals)
    (rrLoLen keysLen : Nat) : Prop :=
  h.arena_len.toNat ≤ vs.arena.length ∧ h.arena_len.toNat < 2 * dimacsBound ∧
  bn.toNat < 2 * 2 ^ 28 ∧ (h.cur_vars <<< 1#64).toNat ≤ vs.tarjan_reach.length ∧
  ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
  bn.toNat ≤ keysLen ∧ bn.toNat ≤ rrLoLen

section SchedFrame
variable {h : FullHdr} {hp kPtr : BitVec 64} {ar cnt rr ks : List (BitVec 32)}
  {R : Mem 64 → Prop} {m : Mem 64}

private theorem smem_ar (hm : SchedMem h hp kPtr ar cnt rr ks R m) :
    (array (t := i32) h.arena ar ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.tarjan_reach cnt ⋆
      array (t := i32) h.red_refs rr ⋆ array (t := i32) kPtr ks ⋆ R)) m := by
  dsimp only [SchedMem] at hm; framecalc using hm

private theorem smem_cnt (hm : SchedMem h hp kPtr ar cnt rr ks R m) :
    (array (t := i32) h.tarjan_reach cnt ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.red_refs rr ⋆ array (t := i32) kPtr ks ⋆ R)) m := by
  dsimp only [SchedMem] at hm; framecalc using hm

private theorem smem_rr (hm : SchedMem h hp kPtr ar cnt rr ks R m) :
    (array (t := i32) h.red_refs rr ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.tarjan_reach cnt ⋆ array (t := i32) kPtr ks ⋆ R)) m := by
  dsimp only [SchedMem] at hm; framecalc using hm

private theorem smem_ks (hm : SchedMem h hp kPtr ar cnt rr ks R m) :
    (array (t := i32) kPtr ks ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.tarjan_reach cnt ⋆ array (t := i32) h.red_refs rr ⋆ R)) m := by
  dsimp only [SchedMem] at hm; framecalc using hm

private theorem sof_ks (hm : (array (t := i32) kPtr ks ⋆ (Eq (h.At hp) ⋆
    array (t := i32) h.arena ar ⋆ array (t := i32) h.tarjan_reach cnt ⋆
    array (t := i32) h.red_refs rr ⋆ R)) m) : SchedMem h hp kPtr ar cnt rr ks R m := by
  dsimp only [SchedMem]; framecalc using hm

end SchedFrame

private theorem sched_load_viv_cmp {Γ : Env} {Q : Post []} {X : XPost}
    {base : BitVec 64} {cr : BitVec 32} {ar : List (BitVec 32)} {op : CmpOp}
    {R : Mem 64 → Prop} {m : Mem 64} {e₁ e₂ : Expr Val Cont []}
    (hm : (array (t := i32) base ar ⋆ R) m) (hi : cr.toNat < ar.length)
    (h1 : wp Γ Q X e₁ m) (h2 : wp Γ Q X e₂ m) :
    wp Γ Q X
      (.let_ { sig := [i32], code := .zext 32 64, args := (.var cr, ()) } fun p =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var p.1, .imm 4, ()) } fun p =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var base, .var p.1, ()) } fun p =>
       .load i32 (.var p.1) fun ld =>
       .let_ { sig := [i32, i32], code := .and i32, args := (.var ld, .imm 1048576, ()) } fun p =>
       .let_ { sig := [i32, i32], code := .cmp op i32 .bool rfl,
               args := (.var p.1, .imm 0, ()) } fun p => .jnz (.var p.1) e₁ e₂) m := by
  rw [wp_let_zext_eq]; refine ⟨by decide, ?_⟩
  rw [wp_let_mul_eq, wp_let_add_eq]; dsimp only
  have hmul : cr.setWidth 64 * 4 = BitVec.ofNat 64 (4 * cr.toNat) := by
    rw [bv_OfNat_eq, ← bv64_mul4_eq, bv32_zext64_toNat]
  refine wp_load_array (i := cr.toNat) (by decide) (congrArg (base + ·) hmul) hi hm ?_
  rw [wp_let_and_eq]; dsimp only; exact bv_cmp32_jnz h1 h2

/-! ## 2. Setup, Fallback Partition, and Key-Fill Sub-Proofs -/

private theorem sched_setup_keys {h : FullHdr} {hp kPtr bn : BitVec 64}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {useRr : Bool}
    (hrr_len : vs.red_refs.length = h.red_cap.toNat)
    (hsc_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hbn_le : bn.toNat ≤ h.red_cap.toNat)
    (hmem : SchedRrInv vs.arena h.arena_len.toNat bn.toNat vs.red_refs)
    (huT : useRr = true → bn.toNat ≤ h.red_cap.toNat / 2 ∧ kPtr = h.red_refs + bn * 4#64)
    (huF : useRr = false → bn.toNat ≤ h.scratch_cap.toNat ∧ kPtr = h.scratch_buf)
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.red_refs vs.red_refs ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf) ⋆ R) m)
    (hQ : ∀ (rr' scr' : List (BitVec 32)) (m' : Mem 64),
      rr'.length = h.red_cap.toNat → scr'.length = h.scratch_cap.toNat →
      (∀ k < bn.toNat, (rr'[k]?.getD 0#32).toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.red_refs rr' ⋆
        array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m') :
    ∃ (rrLo0 keys0 : List (BitVec 32)) (keysLen rrLoLen : Nat) (Rrest : Mem 64 → Prop),
      rrLo0.length = rrLoLen ∧ keys0.length = keysLen ∧
      bn.toNat ≤ keysLen ∧ bn.toNat ≤ rrLoLen ∧
      SchedRrInv vs.arena h.arena_len.toNat bn.toNat rrLo0 ∧
      SchedMem h hp kPtr vs.arena vs.tarjan_reach rrLo0 keys0 Rrest m ∧
      (∀ rrG ksG mg', rrG.length = rrLoLen → ksG.length = keysLen →
        SchedRrInv vs.arena h.arena_len.toNat bn.toNat rrG →
        SchedMem h hp kPtr vs.arena vs.tarjan_reach rrG ksG Rrest mg' → Q () mg') := by
  cases useRr
  · refine ⟨vs.red_refs, vs.scratch_buf, h.scratch_cap.toNat, h.red_cap.toNat, R,
      hrr_len, hsc_len, (huF rfl).1, hbn_le, hmem, ?_, ?_⟩
    · dsimp only [SchedMem]; rw [(huF rfl).2]; framecalc
    · intro rrG ksG mg' hrrG hksG hmemG hmG
      refine hQ rrG ksG mg' hrrG hksG hmemG ?_
      dsimp only [SchedMem] at hmG; rw [(huF rfl).2] at hmG; framecalc
  · have hmul : BitVec.ofNat 64 (4 * bn.toNat) = bn * 4#64 := bv64_mul4_eq bn
    have hsp := viv_array_i32_split_at h.red_refs vs.red_refs bn.toNat (by pruned_omega)
    refine ⟨vs.red_refs.take bn.toNat, vs.red_refs.drop bn.toNat,
      h.red_cap.toNat - bn.toNat, bn.toNat,
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R,
      by simp [hrr_len]; pruned_omega, by simp [hrr_len],
      by have := (huT rfl).1; pruned_omega, Nat.le_refl _, viv_rr_take_mem hmem, ?_, ?_⟩
    · dsimp only [SchedMem]; rw [(huT rfl).2, ← hmul]; rw [hsp] at hm; framecalc
    · intro rrG ksG mg' hrrG hksG hmemG hmG
      have hjoin := viv_array_i32_join h.red_refs rrG ksG
      have hmul' : BitVec.ofNat 64 (4 * rrG.length) = bn * 4#64 := by rw [hrrG]; exact hmul
      refine hQ (rrG ++ ksG) vs.scratch_buf mg' (by simp [hrrG, hksG]; pruned_omega) hsc_len
        (viv_rr_append_mem hrrG hmemG) ?_
      dsimp only [SchedMem] at hmG; rw [(huT rfl).2, ← hmul'] at hmG; rw [← hjoin]; framecalc

private theorem sched_part_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {hp bn : BitVec 64}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hal_le : h.arena_len.toNat ≤ vs.arena.length)
    (hal_bd : h.arena_len.toNat < 2 * dimacsBound)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hbn_le : bn.toNat ≤ h.red_cap.toNat) (hbn_gt1 : 1 < bn.toNat)
    (hrr_len : vs.red_refs.length = h.red_cap.toNat)
    (hsc_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hmem : SchedRrInv vs.arena h.arena_len.toNat bn.toNat vs.red_refs)
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.red_refs vs.red_refs ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf) ⋆ R) m)
    (hQ : ∀ (rr' scr' : List (BitVec 32)) (m' : Mem 64),
      rr'.length = h.red_cap.toNat → scr'.length = h.scratch_cap.toNat →
      (∀ k < bn.toNat, (rr'[k]?.getD 0#32).toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) →
      (Eq (h.At hp) ⋆ (array (t := i32) h.arena vs.arena ⋆
        array (t := i32) h.red_refs rr' ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
        array (t := i32) h.scratch_buf scr') ⋆ R) m' → Q () m') :
    wp Γ Q X (schedPartSub h.red_refs h.arena (bn - 1#64)) m := by
  dsimp only [schedPartSub]
  let PAr : List (BitVec 32) → Mem 64 → Prop := fun rr mp =>
    (array (t := i32) h.red_refs rr ⋆ (array (t := i32) h.arena vs.arena ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R))) mp
  let PInv : BitVec 64 × BitVec 64 × List (BitVec 32) → Mem 64 → Prop := fun (lo, hi, rr) mp =>
    lo.toNat ≤ bn.toNat ∧ hi.toNat < bn.toNat ∧ rr.length = h.red_cap.toNat ∧
    SchedRrInv vs.arena h.arena_len.toNat bn.toNat rr ∧ PAr rr mp
  refine wp_while_state (α := BitVec 64 × BitVec 64 × List (BitVec 32))
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.1.toNat - s.1.toNat) PInv ?_ ?_
  · intro _ hLp; rw [wp_jump]
    have hbn1 : (bn - 1#64).toNat = bn.toNat - 1 := by bv_arith
    exact hLp (0#64, bn - 1#64, vs.red_refs) m
      ⟨Nat.zero_le _, by rw [hbn1]; pruned_omega, hrr_len, hmem, by dsimp only [PAr]; framecalc⟩
  · rintro _ ⟨lo, hi, rr⟩ mp ⟨hlo_le, hhi_lt, hrr_l, hmem_p, hm_p⟩ hLp
    rw [Blocks.get_here]; dsimp only
    refine bv_jnz_ult (fun hlo_hi => ?_) (fun _ =>
      hQ rr vs.scratch_buf mp hrr_l hsc_len hmem_p (by dsimp only [PAr] at hm_p; framecalc))
    have hlo_rr : lo.toNat < rr.length := by pruned_omega
    have hhi_rr : hi.toNat < rr.length := by pruned_omega
    have hlcr_mem := viv_rr_get_mem (by pruned_omega) hlo_rr hmem_p
    have hlcr_bd := viv_sort_cref_bounds ha hal_le hal_bd hlcr_mem
    have hlo1 : (lo + 1#64).toNat = lo.toNat + 1 := by bv_arith
    have hhi1 : (hi - 1#64).toNat = hi.toNat - 1 := by bv_arith
    let SInv : BitVec 64 × BitVec 64 × List (BitVec 32) → Mem 64 → Prop := fun (lo', hi', rr') m2 =>
      hi'.toNat - lo'.toNat < hi.toNat - lo.toNat ∧ PInv (lo', hi', rr') m2
    refine bv_load_u32 hm_p hlo_rr ?_
    refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List (BitVec 32))
      (fun s => (s.1, s.2.1, ())) SInv
      (fun _ ⟨lo', hi', rr'⟩ m2 ⟨hd, hs⟩ => by
        rw [Blocks.get_here, wp_jump]; exact hLp (lo', hi', rr') m2 hd hs)
      fun _ hJ2 => ?_
    refine sched_load_viv_cmp (by dsimp only [PAr] at hm_p; framecalc using hm_p)
      hlcr_bd.2.2.1 ?_ ?_
    · rw [wp_let_add_eq, wp_jump]
      exact hJ2 (lo + 1#64, hi, rr) mp ⟨by rw [hlo1]; pruned_omega, by rw [hlo1]; pruned_omega,
        hhi_lt, hrr_l, hmem_p, hm_p⟩
    · have hhcr_mem := viv_rr_get_mem hhi_lt hhi_rr hmem_p
      have hhcr_bd := viv_sort_cref_bounds ha hal_le hal_bd hhcr_mem
      refine bv_load_u32 hm_p hhi_rr ?_
      refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List (BitVec 32))
        (fun s => (s.1, s.2.1, ())) SInv
        (fun _ ⟨lo', hi', rr'⟩ m3 hs => by
          rw [Blocks.get_here, wp_jump]; exact hJ2 (lo', hi', rr') m3 hs)
        fun _ hJ3 => ?_
      refine sched_load_viv_cmp (by dsimp only [PAr] at hm_p; framecalc using hm_p)
        hhcr_bd.2.2.1 ?_ ?_
      · rw [wp_let_sub_eq, wp_jump]
        exact hJ3 (lo, hi - 1#64, rr) mp ⟨by rw [hhi1]; pruned_omega, hlo_le,
          by rw [hhi1]; pruned_omega, hrr_l, hmem_p, hm_p⟩
      · have hmem' := viv_rr_swap_mem (by pruned_omega) hhi_lt hlo_rr hhi_rr hmem_p
        refine bv_store_u32 hm_p hlo_rr fun m1 hm1 => ?_
        refine bv_store_u32 hm1 (by simp [hhi_rr]) fun m2 hm2 => ?_
        rw [wp_let_add_eq, wp_let_sub_eq, wp_jump]
        exact hJ3 (lo + 1#64, hi - 1#64, (rr.set lo.toNat (rr[hi.toNat]'hhi_rr)).set hi.toNat
          (rr[lo.toNat]'hlo_rr)) m2 ⟨by rw [hlo1, hhi1]; pruned_omega,
            by rw [hlo1]; pruned_omega, by rw [hhi1]; pruned_omega, by simp [hrr_l], hmem', hm2⟩

private theorem sched_fill_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {hp kPtr bn : BitVec 64} {vs : ArrVals}
    {rrLoLen keysLen : Nat} {Rrest : Mem 64 → Prop} {rrLo0 keys0 : List (BitVec 32)} {m : Mem 64}
    (hok : SchedOk F_cur h bn vs rrLoLen keysLen)
    (hrr0_l : rrLo0.length = rrLoLen) (hkeys0_len : keys0.length = keysLen)
    (hmem_lo0 : SchedRrInv vs.arena h.arena_len.toNat bn.toNat rrLo0)
    (hm_k : SchedMem h hp kPtr vs.arena vs.tarjan_reach rrLo0 keys0 Rrest m)
    (hafter : ∀ keys mbi, keys.length = keysLen →
      SchedMem h hp kPtr vs.arena vs.tarjan_reach rrLo0 keys Rrest mbi →
      wp Γ Q X (schedKnuthSub bn h.red_refs h.arena h.tarjan_reach
        (h.cur_vars <<< 1#64) kPtr) mbi) :
    wp Γ Q X (schedFillSub bn h.red_refs h.arena h.tarjan_reach (h.cur_vars <<< 1#64) kPtr) m := by
  obtain ⟨hal_le, hal_bd, hbn_db, hnlits, ha, hbn_keys, hbn_rrLo⟩ := hok
  dsimp only [schedFillSub]
  refine wp_while_state1 (α := BitVec 64 × List (BitVec 32)) (fun s => s.1)
    (fun s => bn.toNat - s.1.toNat)
    (fun (bi, keys) mbi => bi.toNat ≤ bn.toNat ∧ keys.length = keysLen ∧
      SchedMem h hp kPtr vs.arena vs.tarjan_reach rrLo0 keys Rrest mbi) ?_ ?_
  · intro _ hLbi; rw [wp_jump]; exact hLbi (0#64, keys0) m ⟨Nat.zero_le _, hkeys0_len, hm_k⟩
  · rintro _ ⟨bi, keys⟩ mbi ⟨hbi_le, hkeys_l, hm_bi⟩ hLbi
    rw [Blocks.get_here]; dsimp only
    refine bv_jnz_ult (fun hbi_lt => ?_) (fun _ => hafter keys mbi hkeys_l hm_bi)
    have hbi_rr : bi.toNat < rrLo0.length := by pruned_omega
    have hcr_mem := viv_rr_get_mem hbi_lt hbi_rr hmem_lo0
    have hcr_bd := viv_sort_cref_bounds ha hal_le hal_bd hcr_mem
    have hbi1 : (bi + 1#64).toNat = bi.toNat + 1 := bv64_add1_toNat (by pruned_omega)
    have hcr2 : (rrLo0[bi.toNat]'hbi_rr).toNat + 2 < vs.arena.length := by pruned_omega
    refine bv_load_u32 (smem_rr hm_bi) hbi_rr ?_
    refine bv_load_ar_off (off := 2) (smem_ar hm_bi) (by decide) hcr2 ?_
    refine wp_while_state (α := BitVec 32 × BitVec 32 × BitVec 32)
      (fun s => (s.1, s.2.1, s.2.2, ()))
      (fun s => (vs.arena[(rrLo0[bi.toNat]'hbi_rr).toNat + 2]'hcr2).toNat - s.2.2.toNat)
      (fun s mj => s.2.2.toNat ≤ (vs.arena[(rrLo0[bi.toNat]'hbi_rr).toNat + 2]'hcr2).toNat ∧
        mj = mbi)
      (fun _ hLj => by rw [wp_jump]; exact hLj (0xFFFFFFFF#32, 0#32, 0#32) mbi ⟨Nat.zero_le _, rfl⟩)
      fun _ ⟨k0, d0, j⟩ mj ⟨hj_le, hmj⟩ hLj => ?_
    subst mj; rw [Blocks.get_here]; dsimp only
    refine bv_jnz_ult (fun hj_lt => ?_) (fun _ => ?_)
    · have hj1 : (j + 1#32).toNat = j.toNat + 1 := by bv_arith
      refine bv_load_ar3_j (smem_ar hm_bi) (by pruned_omega) ?_
      refine bv_tarjan_join _ (smem_cnt hm_bi) hnlits _ fun dl => ?_
      refine wp_join_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
        (fun s => (s.1, s.2, ())) (fun _ mk => mk = mbi)
        (fun _ ⟨k0', d0'⟩ mk hmk => by
          subst mk; rw [Blocks.get_here]; dsimp only; rw [wp_let_add_eq, wp_jump]
          exact hLj (k0', d0', j + 1#32) mbi (by dsimp only; rw [hj1]; pruned_omega)
            ⟨by rw [hj1]; pruned_omega, rfl⟩)
        fun Jk hJk => ?_
      have h1 : ∀ a b, wp Γ Q X (.jump Jk (.var a, .var b, ())) mbi :=
        fun a b => by rw [wp_jump]; exact hJk (a, b) mbi rfl
      exact bv_cmp32_jnz (h1 _ dl) (bv_cmp32_jnz (h1 _ dl)
        (bv_cmp32_jnz (bv_cmp32_jnz (h1 _ dl) (h1 k0 d0)) (h1 k0 d0)))
    · refine bv_store_u32 (smem_ks hm_bi) (by pruned_omega) fun m' hm' => ?_
      rw [wp_let_add_eq, wp_jump]
      exact hLbi (bi + 1#64, keys.set bi.toNat k0) m' (by dsimp only; rw [hbi1]; pruned_omega)
        ⟨by rw [hbi1]; pruned_omega, by simp [hkeys_l], sof_ks hm'⟩

/-! ## 3. Shell-Sort Loops (`sj_step`, `si`, Knuth) and Top-Level Theorem -/

private theorem sched_sj_step_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {hp kPtr bn : BitVec 64} {vs : ArrVals}
    {rrLoLen keysLen : Nat} {Rrest : Mem 64 → Prop}
    (hok : SchedOk F_cur h bn vs rrLoLen keysLen)
    {sj pj : BitVec 64} {cr sz dk0 : BitVec 32} {v0 : Bool}
    {rrJ ksJ : List (BitVec 32)} {mj : Mem 64} {B L : Cont [i64]}
    (hsj_lt : sj.toNat < bn.toNat) (hpj_lt : pj.toNat < bn.toNat)
    (hrrJ_l : rrJ.length = rrLoLen) (hksJ_l : ksJ.length = keysLen)
    (hmemJ : SchedRrInv vs.arena h.arena_len.toNat bn.toNat rrJ)
    (hmJ : SchedMem h hp kPtr vs.arena vs.tarjan_reach rrJ ksJ Rrest mj) (hkBk : B (sj, ()) mj)
    (hLshift : ∀ rr' ks' m'', rr'.length = rrLoLen → ks'.length = keysLen →
      SchedRrInv vs.arena h.arena_len.toNat bn.toNat rr' →
      SchedMem h hp kPtr vs.arena vs.tarjan_reach rr' ks' Rrest m'' → L (pj, ()) m'') :
    wp Γ Q X (schedSjStepSub h.red_refs h.arena h.tarjan_reach (h.cur_vars <<< 1#64) kPtr
      cr sz v0 dk0 (B, ()) (L, ()) sj pj) mj := by
  obtain ⟨hal_le, hal_bd, _, hnlits, ha, hbn_keys, hbn_rrLo⟩ := hok
  dsimp only [schedSjStepSub]
  have hpj_rr : pj.toNat < rrJ.length := by pruned_omega
  have hpj_ks : pj.toNat < ksJ.length := by pruned_omega
  have hpcr_mem := viv_rr_get_mem hpj_lt hpj_rr hmemJ
  have hpcr_bd := viv_sort_cref_bounds ha hal_le hal_bd hpcr_mem
  refine bv_load_u32 (smem_rr hmJ) hpj_rr ?_
  refine bv_load_u32 (smem_ks hmJ) hpj_ks ?_
  refine bv_load_ar_off (off := 2) (smem_ar hmJ) (by decide) (by pruned_omega) ?_
  refine bv_load_viv (smem_ar hmJ) (by pruned_omega) fun pv0 => ?_
  refine bv_tarjan_join _ (smem_cnt hmJ) hnlits _ fun dpk0 => ?_
  have hsj_rr : sj.toNat < rrJ.length := by pruned_omega
  have hsj_ks : sj.toNat < ksJ.length := by pruned_omega
  have hmemJ' := viv_rr_set_mem hmemJ hsj_rr hpcr_mem
  have hb : wp Γ Q X (.jump B (.var sj, ())) mj := by rw [wp_jump]; exact hkBk
  refine wp_join_state0 (α := Unit) (fun _ mk => mk = mj) ?_ ?_
  · intro _ _ mk hmk; subst mk; rw [Blocks.get_here]
    refine wp_join_state0 (α := Unit) (fun _ mk2 => mk2 = mj) ?_ ?_
    · intro _ _ mk2 hmk2; subst mk2; rw [Blocks.get_here]
      refine bv_store_u32 (smem_rr hmJ) hsj_rr fun m1 hm1 => ?_
      refine bv_store_u32 (by framecalc using hm1) hsj_ks fun m2 hm2 => ?_
      rw [wp_jump]
      exact hLshift (rrJ.set sj.toNat (rrJ[pj.toNat]'hpj_rr))
        (ksJ.set sj.toNat (ksJ[pj.toNat]'hpj_ks)) m2 (by simp [hrrJ_l]) (by simp [hksJ_l])
        hmemJ' (by dsimp only [SchedMem]; framecalc using hm2)
    · intro J2 hJ2
      rw [wp_let_ofBool_eq, wp_let_ofBool_eq]; dsimp only
      have h2 : wp Γ Q X (.jump J2 ()) mj := by rw [wp_jump]; exact hJ2 () mj rfl
      refine bv_cmp32_jnz (bv_cmp32_jnz hb ?_) h2
      refine wp_join_state0 (α := Unit) (fun _ mk3 => mk3 = mj)
        (fun _ _ mk3 hm3 => by subst hm3; rw [Blocks.get_here]; exact h2) fun J3 hJ3 => ?_
      have h3 : wp Γ Q X (.jump J3 ()) mj := by rw [wp_jump]; exact hJ3 () mj rfl
      exact bv_cmp32_jnz (bv_cmp32_jnz hb (bv_cmp32_jnz (bv_cmp32_jnz hb h3) h3)) h3
  · intro J0 hJ0
    have h0 : wp Γ Q X (.jump J0 ()) mj := by rw [wp_jump]; exact hJ0 () mj rfl
    exact bv_jnz_any h0 (bv_jnz_any hb h0)

private theorem sched_si_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {hp kPtr bn : BitVec 64} {vs : ArrVals}
    {rrLoLen keysLen : Nat} {Rrest : Mem 64 → Prop}
    (hok : SchedOk F_cur h bn vs rrLoLen keysLen)
    {gp : BitVec 64} {rrG ksG : List (BitVec 32)} {mg : Mem 64} {Jgap : Cont [i64]}
    (hgp_pos : 0 < gp.toNat) (hgp_le : gp.toNat ≤ bn.toNat)
    (hrrG_l : rrG.length = rrLoLen) (hksG_l : ksG.length = keysLen)
    (hmemG : SchedRrInv vs.arena h.arena_len.toNat bn.toNat rrG)
    (hmG : SchedMem h hp kPtr vs.arena vs.tarjan_reach rrG ksG Rrest mg)
    (hNext : ∀ rr' ks' m', rr'.length = rrLoLen → ks'.length = keysLen →
      SchedRrInv vs.arena h.arena_len.toNat bn.toNat rr' →
      SchedMem h hp kPtr vs.arena vs.tarjan_reach rr' ks' Rrest m' → Jgap (gp / 3#64, ()) m') :
    wp Γ Q X (schedSiSub bn h.red_refs h.arena h.tarjan_reach (h.cur_vars <<< 1#64)
      kPtr (Jgap, ()) gp) mg := by
  have ⟨hal_le, hal_bd, hbn_db, hnlits, ha, hbn_keys, hbn_rrLo⟩ := hok
  dsimp only [schedSiSub]
  let SiInv : SchedSt → Mem 64 → Prop := fun (si, rrS, ksS) ms =>
    gp.toNat ≤ si.toNat ∧ si.toNat ≤ bn.toNat ∧ rrS.length = rrLoLen ∧
    ksS.length = keysLen ∧ SchedRrInv vs.arena h.arena_len.toNat bn.toNat rrS ∧
    SchedMem h hp kPtr vs.arena vs.tarjan_reach rrS ksS Rrest ms
  refine wp_while_state1 (α := SchedSt) (fun s => s.1) (fun s => bn.toNat - s.1.toNat) SiInv ?_ ?_
  · intro _ hLsi; rw [wp_jump]
    exact hLsi (gp, rrG, ksG) mg ⟨Nat.le_refl _, hgp_le, hrrG_l, hksG_l, hmemG, hmG⟩
  · rintro _ ⟨si, rrS, ksS⟩ ms ⟨hgp_si, hsi_le, hrrS_l, hksS_l, hmemS, hmS⟩ hLsi
    rw [Blocks.get_here]; dsimp only
    refine bv_jnz_ult (fun hsi_lt => ?_) (fun _ => ?_)
    · have hsi_rr : si.toNat < rrS.length := by pruned_omega
      have hsi_ks : si.toNat < ksS.length := by pruned_omega
      have hcr_mem := viv_rr_get_mem hsi_lt hsi_rr hmemS
      have hcr_bd := viv_sort_cref_bounds ha hal_le hal_bd hcr_mem
      have hsi1 : (si + 1#64).toNat = si.toNat + 1 := bv64_add1_toNat (by pruned_omega)
      refine bv_load_u32 (smem_rr hmS) hsi_rr ?_
      refine bv_load_u32 (smem_ks hmS) hsi_ks ?_
      refine bv_load_ar_off (off := 2) (smem_ar hmS) (by decide) (by pruned_omega) ?_
      refine bv_load_viv (smem_ar hmS) (by pruned_omega) fun v0 => ?_
      refine bv_tarjan_join _ (smem_cnt hmS) hnlits _ fun dk0 => ?_
      let SjInv : SchedSt → Mem 64 → Prop := fun (sj, rrJ, ksJ) mj =>
        sj.toNat ≤ si.toNat ∧ rrJ.length = rrLoLen ∧ ksJ.length = keysLen ∧
        SchedRrInv vs.arena h.arena_len.toNat bn.toNat rrJ ∧
        SchedMem h hp kPtr vs.arena vs.tarjan_reach rrJ ksJ Rrest mj
      let BrkInv : SchedSt → Mem 64 → Prop := fun (sjF, rrF, ksF) mf =>
        sjF.toNat < bn.toNat ∧ rrF.length = rrLoLen ∧ ksF.length = keysLen ∧
        SchedRrInv vs.arena h.arena_len.toNat bn.toNat rrF ∧
        SchedMem h hp kPtr vs.arena vs.tarjan_reach rrF ksF Rrest mf
      refine wp_while_break_state (brkTs := [i64]) (lpTs := [i64]) (β := SchedSt) (α := SchedSt)
        (fun b => (b.1, ())) BrkInv (fun s => (s.1, ())) (fun s => s.1.toNat) SjInv ?_ ?_ ?_
      · rintro _ ⟨sjF, rrF, ksF⟩ mf ⟨hsjF_lt, hrrF_l, hksF_l, hmemF, hmF⟩
        rw [Blocks.get_here]; dsimp only
        have hsjF_rr : sjF.toNat < rrF.length := by pruned_omega
        have hsjF_ks : sjF.toNat < ksF.length := by pruned_omega
        have hmemF' := viv_rr_set_mem hmemF hsjF_rr hcr_mem
        refine bv_store_u32 (smem_rr hmF) hsjF_rr fun m1 hm1 => ?_
        refine bv_store_u32 (by framecalc using hm1) hsjF_ks fun m2 hm2 => ?_
        rw [wp_let_add_eq, wp_jump]
        exact hLsi (si + 1#64, rrF.set sjF.toNat (rrS[si.toNat]'hsi_rr),
          ksF.set sjF.toNat (ksS[si.toNat]'hsi_ks)) m2 (by dsimp only; rw [hsi1]; pruned_omega)
          ⟨by rw [hsi1]; pruned_omega, by rw [hsi1]; pruned_omega, by simp [hrrF_l],
            by simp [hksF_l], hmemF', by dsimp only [SchedMem]; framecalc using hm2⟩
      · rintro _ _ ⟨sj, rrJ, ksJ⟩ mj hBk hLsj ⟨hsj_le, hrrJ_l, hksJ_l, hmemJ, hmJ⟩
        rw [Blocks.get_here]; dsimp only
        refine bv_jnz_uge (fun hgp_sj => ?_) (fun _ => by
          rw [wp_jump]; exact hBk (sj, rrJ, ksJ) mj ⟨by pruned_omega, hrrJ_l, hksJ_l, hmemJ, hmJ⟩)
        have hpj_sub : (sj - gp).toNat = sj.toNat - gp.toNat := bv64_sub_toNat hgp_sj
        refine bv_sub_u64 ?_
        exact sched_sj_step_wp hok (by pruned_omega) (by rw [hpj_sub]; pruned_omega)
          hrrJ_l hksJ_l hmemJ hmJ
          (hBk (sj, rrJ, ksJ) mj ⟨by pruned_omega, hrrJ_l, hksJ_l, hmemJ, hmJ⟩)
          fun rr' ks' m'' h1 h2 h3 h4 =>
            hLsj (sj - gp, rr', ks') m'' (by dsimp only; rw [hpj_sub]; pruned_omega)
              ⟨by rw [hpj_sub]; pruned_omega, h1, h2, h3, h4⟩
      · intro _ _ _ hLsj; rw [wp_jump]
        exact hLsj (si, rrS, ksS) ms ⟨Nat.le_refl _, hrrS_l, hksS_l, hmemS, hmS⟩
    · rw [wp_let_udiv_eq]; dsimp only; refine ⟨by decide, ?_⟩
      rw [wp_jump]; exact hNext rrS ksS ms hrrS_l hksS_l hmemS hmS

private theorem sched_knuth_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {hp kPtr bn : BitVec 64} {vs : ArrVals}
    {rrLoLen keysLen : Nat} {Rrest : Mem 64 → Prop} {rrLo0 keys : List (BitVec 32)} {mbi : Mem 64}
    (hok : SchedOk F_cur h bn vs rrLoLen keysLen)
    (hbn_gt1 : 1 < bn.toNat) (hrr0_l : rrLo0.length = rrLoLen) (hkeys_l : keys.length = keysLen)
    (hmem0 : SchedRrInv vs.arena h.arena_len.toNat bn.toNat rrLo0)
    (hm_bi : SchedMem h hp kPtr vs.arena vs.tarjan_reach rrLo0 keys Rrest mbi)
    (hFin : ∀ rrG ksG mg, rrG.length = rrLoLen → ksG.length = keysLen →
      SchedRrInv vs.arena h.arena_len.toNat bn.toNat rrG →
      SchedMem h hp kPtr vs.arena vs.tarjan_reach rrG ksG Rrest mg → Q () mg) :
    wp Γ Q X (schedKnuthSub bn h.red_refs h.arena h.tarjan_reach
      (h.cur_vars <<< 1#64) kPtr) mbi := by
  have hbn_db := hok.2.2.1
  dsimp only [schedKnuthSub]
  rw [wp_let_udiv_eq]; dsimp only [Arg.val]; refine ⟨by decide, ?_⟩
  refine wp_while_state1 (α := BitVec 64) (fun g => g) (fun g => (bn / 3#64).toNat - g.toNat)
    (fun g mg => 1 ≤ g.toNat ∧ g.toNat ≤ bn.toNat ∧ mg = mbi) ?_ ?_
  · intro _ hLg; rw [wp_jump]; exact hLg 1#64 mbi ⟨by decide, by bv_arith, rfl⟩
  · rintro _ gap mg ⟨hgap_pos, hgap_le, hmg⟩ hLg
    subst mg; rw [Blocks.get_here]; dsimp only
    refine bv_jnz_ult (fun hgap_lt => ?_) (fun _ => ?_)
    · have hgap_lt' : gap.toNat < (bn / 3#64).toNat := by rwa [bv_OfNat_eq] at hgap_lt
      have hgap_mul : (gap * 3#64 + 1#64).toNat = gap.toNat * 3 + 1 :=
        bv64_knuth_step_toNat (by pruned_omega)
      have hgap_le' := viv_knuth_gap_le_bn (by unfold dimacsBound; pruned_omega) hgap_lt'
      rw [wp_let_mul_eq, wp_let_add_eq, wp_jump]
      exact hLg (gap * 3#64 + 1#64) mbi (by rw [hgap_mul]; pruned_omega)
        ⟨by rw [hgap_mul]; pruned_omega, hgap_le', rfl⟩
    · let GapInv : SchedSt → Mem 64 → Prop := fun (gp, rrG, ksG) mg =>
        gp.toNat ≤ bn.toNat ∧ rrG.length = rrLoLen ∧ ksG.length = keysLen ∧
        SchedRrInv vs.arena h.arena_len.toNat bn.toNat rrG ∧
        SchedMem h hp kPtr vs.arena vs.tarjan_reach rrG ksG Rrest mg
      refine wp_while_state1 (α := SchedSt) (fun s => s.1) (fun s => s.1.toNat) GapInv
        (fun _ hLgap => by
          rw [wp_jump]; exact hLgap (gap, rrLo0, keys) mbi ⟨hgap_le, hrr0_l, hkeys_l, hmem0, hm_bi⟩)
        fun _ ⟨gp, rrG, ksG⟩ mg ⟨hgp_le, hrrG_l, hksG_l, hmemG, hmG⟩ hLgap => ?_
      rw [Blocks.get_here]; dsimp only
      refine bv_jnz_ugt0 (fun hgp_pos => ?_) (hFin rrG ksG mg hrrG_l hksG_l hmemG hmG)
      have hdiv := viv_knuth_gap_div3 hgp_pos
      exact sched_si_wp hok hgp_pos hgp_le hrrG_l hksG_l hmemG hmG fun rr' ks' m' h1 h2 h3 h4 =>
        hLgap (gp / 3#64, rr', ks') m' (by dsimp only; pruned_omega)
          ⟨by pruned_omega, h1, h2, h3, h4⟩

private theorem sched_after_part_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {hp bn : BitVec 64}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hal_le : h.arena_len.toNat ≤ vs.arena.length)
    (hal_bd : h.arena_len.toNat < 2 * dimacsBound)
    (hbn_db : bn.toNat < 2 * 2 ^ 28) (hbn_le : bn.toNat ≤ h.red_cap.toNat)
    (hbn_gt1 : 1 < bn.toNat)
    (hrr_len : vs.red_refs.length = h.red_cap.toNat)
    (hsc_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hnlits : (h.cur_vars <<< 1#64).toNat ≤ vs.tarjan_reach.length)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hbound : bn.toNat ≤ h.red_cap.toNat / 2 ∨ bn.toNat ≤ h.scratch_cap.toNat)
    (hmem : SchedRrInv vs.arena h.arena_len.toNat bn.toNat vs.red_refs)
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.red_refs vs.red_refs ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf) ⋆ R) m)
    (hQ : ∀ (rr' scr' : List (BitVec 32)) (m' : Mem 64),
      rr'.length = h.red_cap.toNat → scr'.length = h.scratch_cap.toNat →
      (∀ k < bn.toNat, (rr'[k]?.getD 0#32).toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.red_refs rr' ⋆
        array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m') :
    wp Γ Q X (schedAfterPartSub hp bn h.red_cap h.red_refs h.arena) m := by
  dsimp only [schedAfterPartSub]
  have hhalf : (h.red_cap >>> (1 : Nat)).toNat = h.red_cap.toNat / 2 :=
    viv_bv64_ushr1_toNat h.red_cap
  let KeyInv : BitVec 64 × Bool → Mem 64 → Prop := fun (kPtr, useRr) mk =>
    mk = m ∧ (useRr = true → bn.toNat ≤ h.red_cap.toNat / 2 ∧ kPtr = h.red_refs + bn * 4#64) ∧
    (useRr = false → bn.toNat ≤ h.scratch_cap.toNat ∧ kPtr = h.scratch_buf)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state (ts := [i64]) (α := BitVec 64 × Bool) (fun s => (s.1, ())) KeyInv ?_ ?_
      · rintro _ ⟨kPtr, useRr⟩ mk ⟨hmk_eq, huT, huF⟩
        subst mk; rw [Blocks.get_here]; dsimp only
        obtain ⟨rrLo0, keys0, keysLen, rrLoLen, Rrest, hrrLo0_len, hkeys0_len,
            hbn_keys, hbn_rrLo, hmem_lo0, hm_k, hFin⟩ :=
          sched_setup_keys hrr_len hsc_len hbn_le hmem huT huF hm hQ
        have hok : SchedOk F_cur h bn vs rrLoLen keysLen :=
          ⟨hal_le, hal_bd, hbn_db, hnlits, ha, hbn_keys, hbn_rrLo⟩
        exact sched_fill_wp hok hrrLo0_len hkeys0_len hmem_lo0 hm_k fun keys mbi hkeys_l hm_bi =>
          sched_knuth_wp hok hbn_gt1 hrrLo0_len hkeys_l hmem_lo0 hm_bi hFin
      · intro _ hJk
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact hJk (h.red_refs + bn * 4#64, true) m
                ⟨rfl, fun _ => ⟨by rw [← hhalf]; bv_arith, rfl⟩, fun hf => Bool.noConfusion hf⟩
          · ftactic =>
              have hsc_bn : bn.toNat ≤ h.scratch_cap.toNat := by
                rcases hbound with h1 | h2
                · exfalso; have : ¬ (bn.toNat ≤ (h.red_cap >>> (1 : Nat)).toNat) := by bv_arith
                  pruned_omega
                · exact h2
              exact hJk (h.scratch_buf, false) m
                ⟨rfl, fun ht => Bool.noConfusion ht, fun _ => ⟨hsc_bn, rfl⟩⟩

/-- Canonical small-footprint WP soundness proof for `kissat_vivify_sort_schedule`. -/
public theorem kissat_vivify_sort_schedule_wp (Γ : Env) :
    ∀ a m Q X, vivSortScheduleSpec a m Q X →
      Func.wp Γ kissat_vivify_sort_schedule_body a m Q X := by
  rintro ⟨hp, bn, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, R, hmv_bd, hac_bd, hrc_bd, hsc_bd, hcv_le, hal_le, hlen, ha, hbn_le,
      hmem0, hm, hQ⟩
  have hal_bd : h.arena_len.toNat < 2 * dimacsBound := Nat.lt_of_le_of_lt hal_le hac_bd
  unfold dimacsBound at hmv_bd hac_bd hrc_bd hsc_bd
  have hmem : SchedRrInv vs.arena h.arena_len.toNat bn.toNat vs.red_refs := hmem0
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hrr_len : vs.red_refs.length = h.red_cap.toNat := hlen .red_refs (by decide)
  have htr_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hlen .tarjan_reach (by decide)
  have hsc_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have harr_eq : ArrSet h vivSortScheduleArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.red_refs vs.red_refs ⋆
        array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf) := by
    simp only [vivSortScheduleArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
  rw [harr_eq] at hm
  have hnlits : (h.cur_vars <<< 1#64).toNat ≤ vs.tarjan_reach.length := by
    have hshl : (h.cur_vars <<< 1#64).toNat = 2 * h.cur_vars.toNat := by bv_arith
    pruned_omega
  unfold Func.wp kissat_vivify_sort_schedule_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ vs.red_refs vs.scratch_buf m hrr_len hsc_len hmem0 (by rw [harr_eq]; exact hm)
    · ftactic =>
        have hbn_gt1 : 1 < bn.toNat := by bv_arith
        have hhalf : (h.red_cap >>> (1 : Nat)).toNat = h.red_cap.toNat / 2 :=
          viv_bv64_ushr1_toNat h.red_cap
        refine wp_join_state0 (α := Unit) (fun _ mf =>
          (bn.toNat ≤ h.red_cap.toNat / 2 ∨ bn.toNat ≤ h.scratch_cap.toNat) ∧ mf = m) ?_ ?_
        · rintro _ _ mf ⟨hbound, hmf_eq⟩
          subst mf; rw [Blocks.get_here]; dsimp only
          exact sched_after_part_wp (har_len ▸ hal_le) hal_bd (by pruned_omega) hbn_le hbn_gt1
            hrr_len hsc_len hnlits ha hbound hmem hm fun rr' scr' m' h1 h2 h3 h4 =>
              hQ rr' scr' m' h1 h2 h3 (by
                simp only [vivSortScheduleArrs, ArrSet.cons, ArrSet.nil, arrset_simp,
                  sep_emp, sep_assoc]
                framecalc using h4)
        · intro _ hJs
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact sched_part_wp (har_len ▸ hal_le) hal_bd ha hbn_le hbn_gt1 hrr_len hsc_len
                  hmem hm fun rr' scr' m' h1 h2 h3 h4 =>
                    hQ rr' scr' m' h1 h2 h3 (by
                      simp only [vivSortScheduleArrs, ArrSet.cons, ArrSet.nil, arrset_simp,
                        sep_emp, sep_assoc]
                      framecalc using h4)
            · ftactic =>
                refine hJs () m ⟨Or.inr ?_, rfl⟩
                have : ¬ (h.scratch_cap.toNat < bn.toNat) := by bv_arith
                pruned_omega
            · ftactic =>
                refine hJs () m ⟨Or.inl ?_, rfl⟩
                have : ¬ ((h.red_cap >>> (1 : Nat)).toNat < bn.toNat) := by bv_arith
                pruned_omega

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
