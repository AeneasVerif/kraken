/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_flush_elim_large_clauses`
(`Proofs.Collect.kissat_flush_elim_large_clauses`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect


open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC

open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem fe_hdr_nr (h : FullHdr) (ag ag1 nr nr' ni : BitVec 64) :
    ((((h.set_arena_garbage ag).set_num_redundant nr).set_num_irred ni).set_arena_garbage
      ag1).set_num_redundant nr' =
    ((h.set_arena_garbage ag1).set_num_redundant nr').set_num_irred ni := rfl

private theorem fe_hdr_ni (h : FullHdr) (ag ag1 nr ni ni' : BitVec 64) :
    ((((h.set_arena_garbage ag).set_num_redundant nr).set_num_irred ni).set_arena_garbage
      ag1).set_num_irred ni' =
    ((h.set_arena_garbage ag1).set_num_redundant nr).set_num_irred ni' := rfl

private theorem fe_hdr_ag (h : FullHdr) (ag ag1 nr ni : BitVec 64) :
    (((h.set_arena_garbage ag).set_num_redundant nr).set_num_irred ni).set_arena_garbage ag1 =
    ((h.set_arena_garbage ag1).set_num_redundant nr).set_num_irred ni := rfl

private theorem fe_hdr_self (h : FullHdr) :
    ((h.set_arena_garbage h.arena_garbage).set_num_redundant h.num_redundant).set_num_irred
      h.num_irred = h := by
  cases h; rfl

private def FeHdrBox (hp : BitVec 64) (h : FullHdr) (ag' nr' ni' : BitVec 64) : Mem 64 → Prop :=
  Eq (((h.set_arena_garbage ag').set_num_redundant nr').set_num_irred ni' |>.At hp)

private theorem feHdrBox_eq (hp : BitVec 64) (h : FullHdr) (ag' nr' ni' : BitVec 64) :
    FeHdrBox hp h ag' nr' ni' =
      Eq (((h.set_arena_garbage ag').set_num_redundant nr').set_num_irred ni' |>.At hp) := rfl

private abbrev FlushElimBoxMem (hp : BitVec 64) (h : FullHdr)
    (ag' nr' ni' : BitVec 64) (ar : List (BitVec 32))
    (vals : List (BitVec 8)) (fl : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  FeHdrBox hp h ag' nr' ni' ⋆
  array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
  array (t := i32) h.flags fl ⋆ R

private abbrev FlushElimMem (hp : BitVec 64) (h : FullHdr)
    (ag' nr' ni' : BitVec 64) (ar : List (BitVec 32))
    (vals : List (BitVec 8)) (fl : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (((h.set_arena_garbage ag').set_num_redundant nr').set_num_irred ni' |>.At hp) ⋆
  array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
  array (t := i32) h.flags fl ⋆ R

fc_unfold FlushElimMem
fc_unfold FlushElimBoxMem

private theorem flushElimBox_eq (hp : BitVec 64) (h : FullHdr)
    (ag' nr' ni' : BitVec 64) (ar : List (BitVec 32))
    (vals : List (BitVec 8)) (fl : List (BitVec 32))
    (R : Mem 64 → Prop) :
    FlushElimBoxMem hp h ag' nr' ni' ar vals fl R =
      FlushElimMem hp h ag' nr' ni' ar vals fl R := rfl

private theorem fe_mark_garb_pres {F_cur : List (List Nat)} {cv alen p : Nat}
    {ar : List (BitVec 32)}
    (ha : ArenaClausesInv F_cur cv alen ar)
    (hnd : ArenaVarsNodup alen ar)
    (hsrch : arenaLargeSrchOk (arenaClauseRefs ar alen) ar)
    (har_len : alen ≤ ar.length)
    (hp_mem : p ∈ arenaClauseRefs ar alen)
    (hp_lt : p < ar.length)
    (hp_ng : (ar[p]'hp_lt &&& 0x00080000#32) = 0#32) :
    let ar' := ar.set p ((ar[p]'hp_lt) ||| 0x00080000#32)
    ArenaClausesInv F_cur cv alen ar' ∧
    ArenaVarsNodup alen ar' ∧
    arenaClauseRefs ar' alen = arenaClauseRefs ar alen ∧
    arenaLargeSrchOk (arenaClauseRefs ar' alen) ar' ∧
    ∀ r ∈ arenaClauseRefs ar alen,
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      (arenaClauseGarb ar' r = false → arenaClauseGarb ar r = false) ∧
      (arenaClauseGarb ar' r = false → arenaClauseLits ar' r = arenaClauseLits ar r) := by
  intro ar'
  have hp_not_12 : ∀ r ∈ arenaClauseRefs ar alen, p ≠ r + 1 ∧ p ≠ r + 2 := fun r hr => by
    have hwf := ha.refs_wf r hr
    rcases Nat.lt_or_ge r p with hlt | hge
    · have hdisj := arenaScanRefs_disjoint hr hp_mem hlt
      unfold arenaClauseSize at hwf; constructor <;> omega
    · constructor <;> omega
  have hshrk_eq : ((ar[p]'hp_lt ||| 0x00080000#32) &&& 0x00800000#32) =
      (ar[p]'hp_lt &&& 0x00800000#32) := by
    rw [BitVec.and_or_distrib_right,
      show (0x00080000#32 &&& 0x00800000#32 : BitVec 32) = 0#32 from rfl, BitVec.or_zero]
  have hnxt : ∀ r, r ∈ arenaClauseRefs ar alen →
      arenaNextOff ar' alen r = arenaNextOff ar alen r := by
    intro r hr
    have hwf := ha.refs_wf r hr
    have ⟨hp1, hp2⟩ := hp_not_12 r hr
    unfold arenaNextOff
    have hr3 : ¬ (r + 3 > alen) := by omega
    simp only [hr3, ↓reduceIte]
    have hsz_e : ar'[r + 2]? = ar[r + 2]? := by dsimp only [ar']; rw [List.getElem?_set_ne hp2]
    simp only [hsz_e]
    split
    · rfl
    · have h0_sh : (ar'[r]?.getD 0#32 &&& 0x00800000#32) =
          (ar[r]?.getD 0#32 &&& 0x00800000#32) := by
        by_cases hrp : r = p
        · subst hrp; simp [ar', hp_lt, hshrk_eq]
        · dsimp only [ar']; rw [List.getElem?_set_ne (Ne.symm hrp)]
      rw [h0_sh]
      by_cases hsh : (ar[r]?.getD 0#32 &&& 0x00800000#32) = 0#32
      · simp [hsh]
      · simp only [hsh, ↓reduceIte, ne_eq, not_false_eq_true]
        obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hsh
        refine arenaSkipShrk_congr fun i hi1 hi2 => ?_
        have hip : i ≠ p := fun he => by
          subst he
          have hrp : r < i := by unfold arenaClauseSize at ht1; omega
          have hdisj := arenaScanRefs_disjoint hr hp_mem hrp
          have hnx_eq : arenaNextOff ar alen r =
              arenaSkipShrk ar alen (r + 3 + (ar[r + 2]?.getD 0#32).toNat)
                (alen - (r + 3 + (ar[r + 2]?.getD 0#32).toNat)) := by
            unfold arenaNextOff
            simp [show ¬ (r + 3 > alen) by omega,
              show ¬ (r + 3 + (ar[r + 2]?.getD 0#32).toNat > alen) by
                unfold arenaClauseSize at hwf; omega, hsh]
          omega
        dsimp only [ar']; rw [List.getElem?_set_ne (Ne.symm hip)]
  have hrefs : arenaClauseRefs ar' alen = arenaClauseRefs ar alen := arenaClauseRefs_congr hnxt
  have hp_garb : arenaClauseGarb ar' p = true := by
    unfold arenaClauseGarb arenaHdr ar'
    rw [List.getElem?_set_self hp_lt, Option.getD_some]
    rw [BitVec.and_or_distrib_right,
      show (0x00080000#32 &&& 0x00080000#32 : BitVec 32) = 0x00080000#32 from rfl, hp_ng,
      BitVec.zero_or]
    decide
  have hcl : ∀ r ∈ arenaClauseRefs ar alen,
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      (arenaClauseGarb ar' r = false → arenaClauseGarb ar r = false ∧
        arenaClauseLits ar' r = arenaClauseLits ar r ∧ r ≠ p) := fun r hr => by
    have hwf := ha.refs_wf r hr
    have ⟨_, hp2⟩ := hp_not_12 r hr
    have hsz : arenaClauseSize ar' r = arenaClauseSize ar r := by
      unfold arenaClauseSize; dsimp only [ar']; rw [List.getElem?_set_ne hp2]
    refine ⟨hsz, fun hng => ?_⟩
    have hrp : r ≠ p := fun he => by subst he; rw [hp_garb] at hng; cases hng
    have hgb : arenaClauseGarb ar' r = arenaClauseGarb ar r := by
      unfold arenaClauseGarb arenaHdr; dsimp only [ar']; rw [List.getElem?_set_ne (Ne.symm hrp)]
    refine ⟨hgb ▸ hng, ?_, hrp⟩
    refine arenaClauseLits_eq_of_hold
      (by unfold arenaClauseSize at hwf ⊢; omega)
      (by
        change r + 3 + arenaClauseSize ar' r ≤ ar'.length
        rw [hsz]; unfold arenaClauseSize at hwf ⊢; dsimp only [ar']; simp; omega)
      hsz fun j hj => by
        have hj' : j < arenaClauseSize ar r := hsz ▸ hj
        have hjp : p ≠ r + 3 + j := by
          rcases Nat.lt_or_ge p r with hpr | hpr
          · omega
          · have hlt : r < p := Nat.lt_of_le_of_ne hpr hrp
            have hdisj := arenaScanRefs_disjoint hr hp_mem hlt
            unfold arenaClauseSize at hwf hj'; omega
        dsimp only [ar']; rw [List.getElem?_set_ne hjp]
  have ha' : ArenaClausesInv F_cur cv alen ar' := by
    refine ⟨ha.len_ok, ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hrefs] at hr; have hwf := ha.refs_wf r hr
      rw [hnxt r hr, (hcl r hr).1]; exact hwf
    · intro r hr hsh; rw [hrefs] at hr
      have hsh0 : (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32 := by
        by_cases hrp : r = p
        · subst hrp; unfold arenaHdr at hsh ⊢; dsimp only [ar'] at hsh
          rw [List.getElem?_set_self hp_lt, Option.getD_some, hshrk_eq] at hsh
          rwa [List.getElem?_eq_getElem hp_lt, Option.getD_some]
        · unfold arenaHdr at hsh ⊢; dsimp only [ar'] at hsh
          rwa [List.getElem?_set_ne (Ne.symm hrp)] at hsh
      obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hsh0
      have htp : t ≠ p := fun he => by
        subst he
        rw [List.getElem?_eq_getElem hp_lt] at hsent
        have h1 := Option.some.inj hsent
        rw [h1] at hp_ng
        revert hp_ng; decide
      exact ⟨t, by rw [(hcl r hr).1]; exact ht1, ht2,
        by dsimp only [ar']; rwa [List.getElem?_set_ne (Ne.symm htp)]⟩
    · intro r hr hng l hl; rw [hrefs] at hr
      obtain ⟨hgb, hlits, _⟩ := (hcl r hr).2 hng
      rw [hlits] at hl; exact ha.lits_lt r hr hgb l hl
    · intro r hr hng; rw [hrefs] at hr
      obtain ⟨hgb, hlits, _⟩ := (hcl r hr).2 hng
      rw [hlits]; exact ha.entails r hr hgb
  have hnd' : ArenaVarsNodup alen ar' := fun r hr hng => by
    rw [hrefs] at hr; obtain ⟨hgb, hlits, _⟩ := (hcl r hr).2 hng
    rw [hlits]; exact hnd r hr hgb
  have hsrch' : arenaLargeSrchOk (arenaClauseRefs ar' alen) ar' := fun r hr hng => by
    rw [hrefs] at hr
    have ⟨hp1, hp2⟩ := hp_not_12 r hr
    have hrp : r ≠ p := fun he => by
      subst he
      change arenaClauseGarb ar' r = false at hng
      rw [hp_garb] at hng; cases hng
    have hwf := ha.refs_wf r hr
    have h0 : ar'[r]? = ar[r]? := by dsimp only [ar']; rw [List.getElem?_set_ne (Ne.symm hrp)]
    have h1 : ar'[r + 1]? = ar[r + 1]? := by dsimp only [ar']; rw [List.getElem?_set_ne hp1]
    have h2 : ar'[r + 2]? = ar[r + 2]? := by dsimp only [ar']; rw [List.getElem?_set_ne hp2]
    have hgb : (ar[r]?.getD 0#32 &&& 0x00080000#32 != 0#32) = false := by
      change (ar'[r]?.getD 0#32 &&& 0x00080000#32 != 0#32) = false at hng
      rw [h0] at hng; exact hng
    have hs := hsrch r hr hgb
    simpa [h0, h1, h2] using hs
  exact ⟨ha', hnd', hrefs, hsrch', fun r hr =>
    ⟨(hcl r hr).1, fun hng => ((hcl r hr).2 hng).1, fun hng => ((hcl r hr).2 hng).2.1⟩⟩

public theorem kissat_flush_elim_large_clauses_wp (Γ : Env)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec) :
    ∀ xs m Q X, flushElimLargeClausesSpec xs m Q X →
      Func.wp Γ kissat_flush_elim_large_clauses_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, F_cur, vs, R, hmv, hac, hcv, hal, hlen, ha0, hnd0, hsrch0, hm0, hQ⟩
  change BitVec 64 at hp
  dsimp only [Func.wp, kissat_flush_elim_large_clauses_body]
  have har0_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hval0_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hfl0_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hac_b : h.arena_cap.toNat < 2 ^ 30 := by unfold dimacsBound at hac; omega
  have hmv_b : h.max_vars.toNat < 2 ^ 30 := by unfold dimacsBound at hmv; omega
  have hm0_fe : FlushElimMem hp h h.arena_garbage h.num_redundant h.num_irred
      vs.arena vs.values vs.flags R m0 := by
    unfold FlushElimMem
    rw [fe_hdr_self h]
    simp only [collectFlushElimArrs, ArrSet.cons, ArrSet.nil, arrset_simp] at hm0; fperm hm0
  clear hm0
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state1 (t := i64)
        (α := Nat × List (BitVec 32) × BitVec 64 × BitVec 64 × BitVec 64)
        (fun st => BitVec.ofNat 64 st.1)
        (fun (p, ar, ag, nr, ni) mE =>
          ar.length = h.arena_cap.toNat ∧
          ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
          ArenaVarsNodup h.arena_len.toNat ar ∧
          arenaClauseRefs ar h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat ∧
          arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar ∧
          (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
            arenaClauseSize ar r = arenaClauseSize vs.arena r ∧
            (arenaClauseGarb ar r = false → arenaClauseGarb vs.arena r = false) ∧
            (arenaClauseGarb ar r = false → arenaClauseLits ar r = arenaClauseLits vs.arena r)) ∧
          FlushElimMem hp h ag nr ni ar vs.values vs.flags R mE) ?_ ?_
      · intro _ ⟨_p, ar, ag, nr, ni⟩ mE ⟨har_len, haL, hndL, hrefsL, hsrchL, hmetaL, hmL⟩
        rw [Blocks.get_here]
        sym =>
          fsteps
          ftactic =>
            let h' := ((h.set_arena_garbage ag).set_num_redundant nr).set_num_irred ni
            have hlen' : ArrLensOk h' collectFlushElimArrs (vs.set .arena ar) := by
              intro a ha
              have hc : h.CfgEq h' := rfl
              rw [expectedArrLen_congr_hdr hc]
              simp only [collectFlushElimArrs, List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl | rfl
              · exact har_len
              · exact hval0_len
              · exact hfl0_len
            have hm' : (Eq (h'.At hp) ⋆ ArrSet h' collectFlushElimArrs (vs.set .arena ar) ⋆ R)
                mE := by
              simp only [collectFlushElimArrs, ArrSet.cons, ArrSet.nil, arrset_simp]; fperm hmL
            exact hQ ag nr ni ar mE hlen' haL hndL hrefsL hsrchL hmetaL hm'
      · intro Jbrk hJbrk
        refine wp_while_state1 (t := i64)
          (α := Nat × List (BitVec 32) × BitVec 64 × BitVec 64 × BitVec 64)
          (fun st => BitVec.ofNat 64 st.1)
          (fun st => h.arena_len.toNat - st.1)
          (fun (p, ar, ag, nr, ni) mL =>
            p ≤ h.arena_len.toNat ∧
            (p = h.arena_len.toNat ∨ p ∈ arenaClauseRefs vs.arena h.arena_len.toNat) ∧
            ar.length = h.arena_cap.toNat ∧
            ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
            ArenaVarsNodup h.arena_len.toNat ar ∧
            arenaClauseRefs ar h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat ∧
            arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar ∧
            (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
              arenaClauseSize ar r = arenaClauseSize vs.arena r ∧
              (arenaClauseGarb ar r = false → arenaClauseGarb vs.arena r = false) ∧
              (arenaClauseGarb ar r = false → arenaClauseLits ar r = arenaClauseLits vs.arena r)) ∧
            FlushElimMem hp h ag nr ni ar vs.values vs.flags R mL) ?_ ?_
        · intro J0 hJ0
          sym =>
            fsteps
            ftactic =>
              refine hJ0 (0, vs.arena, h.arena_garbage, h.num_redundant, h.num_irred) m0
                ⟨Nat.zero_le _, ?_, har0_len, ha0, hnd0, rfl, hsrch0,
                  fun _ _ => ⟨rfl, id, fun _ => rfl⟩, hm0_fe⟩
              rcases ha0.len_ok with h0 | h3
              · exact Or.inl h0.symm
              · exact Or.inr (arenaClauseRefs_zero_mem ha0 (by omega))
        · intro J0 ⟨p, ar, ag, nr, ni⟩ mL
            ⟨hp_le, hp_pos, har_len, haL, hndL, hrefsL, hsrchL, hmetaL, hmL⟩ ih
          dsimp only; rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hp_lt : p < h.arena_len.toNat := by bv_omega
                have hp_mem : p ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
                  rcases hp_pos with rfl | hm; omega; exact hm
                have hp_memL : p ∈ arenaClauseRefs ar h.arena_len.toNat := hrefsL ▸ hp_mem
                have hwfL := haL.refs_wf p hp_memL
                have hp2_lt : p + 2 < h.arena_cap.toNat := by omega
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    have hmL_carve :
                        (Eq (((h.set_arena_garbage ag).set_num_redundant nr).set_num_irred ni |>.At
                          hp) ⋆ array (t := i32) h.arena ar ⋆
                        (array (t := i8) h.values vs.values ⋆
                          array (t := i32) h.flags vs.flags ⋆ R)) mL := by
                      fperm hmL
                    let hCur := ((h.set_arena_garbage ag).set_num_redundant nr).set_num_irred ni
                    have hok_ar : ArenaOk hCur ar :=
                      { len_le := hal, cap := har_len, cap_lt := by
                          have hc : hCur.arena_cap = h.arena_cap := rfl
                          rw [hc]; exact Nat.lt_trans hac_b (by decide) }
                    have htr : (BitVec.setWidth 32 (BitVec.ofNat 64 p), ()).fst =
                        BitVec.ofNat 32 p := by
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : p < 2 ^ 64)]
                    rw [htr]
                    refine LeanQbe.T.wp_call_of_spec _ _
                      (hNext (hp, BitVec.ofNat 32 p, ()) mL _ X
                        ⟨hCur, ar, array (t := i8) h.values vs.values ⋆
                          array (t := i32) h.flags vs.flags ⋆ R, hok_ar, hmL_carve, ?_⟩)
                    · clear hmL_carve
                      dsimp only
                      have hp_to32 : (BitVec.ofNat 32 p).toNat = p := bv32_ofNat_toNat (by omega)
                      have hal_cur : hCur.arena_len.toNat = h.arena_len.toNat := by cases h; rfl
                      rw [hp_to32, hal_cur]
                      let np := arenaNextOff ar h.arena_len.toNat p
                      have hnp_b : np < 2 ^ 32 := by omega
                      have hnp_ext : BitVec.setWidth 64 (BitVec.ofNat 32 np) =
                          BitVec.ofNat 64 np := by
                        apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnp_b,
                          Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega)]
                      have hnp_pos : np = h.arena_len.toNat ∨
                          np ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
                        rw [← hrefsL]; exact arenaClauseRefs_next_mem haL hp_memL
                      have hnp_dec : h.arena_len.toNat - np < h.arena_len.toNat - p := by
                        have := hwfL.2.2.1; unfold arenaClauseSize at this; omega
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_state (ts := [])
                            (α := List (BitVec 32) × BitVec 64 × BitVec 64 × BitVec 64)
                            (fun _ => ())
                            (fun (ar', ag', nr', ni') mB =>
                              ar'.length = h.arena_cap.toNat ∧
                              ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' ∧
                              ArenaVarsNodup h.arena_len.toNat ar' ∧
                              arenaClauseRefs ar' h.arena_len.toNat =
                                arenaClauseRefs vs.arena h.arena_len.toNat ∧
                              arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' ∧
                              (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
                                arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
                                (arenaClauseGarb ar' r = false →
                                  arenaClauseGarb vs.arena r = false) ∧
                                (arenaClauseGarb ar' r = false →
                                  arenaClauseLits ar' r = arenaClauseLits vs.arena r)) ∧
                              FlushElimMem hp h ag' nr' ni' ar' vs.values vs.flags R mB) ?_ ?_
                          · intro _ ⟨ar', ag', nr', ni'⟩ mB
                              ⟨har'_len, ha', hnd', hrefs', hsrch', hmeta', hmB⟩
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rw [hnp_ext]
                                  exact ih (np, ar', ag', nr', ni') mB hnp_dec
                                    ⟨hwfL.2.2.2.1, hnp_pos, har'_len, ha', hnd', hrefs', hsrch',
                                      hmeta', hmB⟩
                          · intro Jif hJif
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hsz_ge3 : 3 ≤ (ar[p + 2]'(by omega)).toNat := by
                                    have := hwfL.2.1; unfold arenaClauseSize at this
                                    simpa [List.getElem?_eq_getElem (by omega : p + 2 < ar.length)]
                                      using this
                                  have hp_bd : p + 3 + (ar[p + 2]'(by omega)).toNat ≤
                                      h.arena_len.toNat := by
                                    have := hwfL.2.2.1; have := hwfL.2.2.2.1
                                    unfold arenaClauseSize at this
                                    have h2 : (ar[p + 2]'(by omega)).toNat = arenaClauseSize ar p :=
                                      by
                                        unfold arenaClauseSize
                                        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                                    omega
                                  have hgarb_eq : (ar[p]'(by omega) &&& 0x00080000#32) = 0#32 := by
                                    first | assumption | bv_omega
                                  refine wp_join_state (ts := [.bool, i32]) (α := Bool × BitVec 32)
                                    (fun (b, kv) => (b, kv, ())) (fun _ mD => mD = mL) ?_ ?_
                                  · intro _ ⟨drop, kv⟩ mD hmD
                                    have hmD_fe : FlushElimMem hp h ag nr ni ar vs.values
                                        vs.flags R mD := hmD ▸ hmL
                                    clear hmL
                                    dsimp only; rw [Blocks.get_here]; dsimp only
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine wp_join0 (fun m => ∃ ar' ag' nr' ni',
                                          ar'.length = h.arena_cap.toNat ∧
                                          ArenaClausesInv F_cur h.cur_vars.toNat
                                            h.arena_len.toNat ar' ∧
                                          ArenaVarsNodup h.arena_len.toNat ar' ∧
                                          arenaClauseRefs ar' h.arena_len.toNat =
                                            arenaClauseRefs vs.arena h.arena_len.toNat ∧
                                          arenaLargeSrchOk
                                            (arenaClauseRefs ar' h.arena_len.toNat) ar' ∧
                                          (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
                                            arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
                                            (arenaClauseGarb ar' r = false →
                                              arenaClauseGarb vs.arena r = false) ∧
                                            (arenaClauseGarb ar' r = false →
                                              arenaClauseLits ar' r =
                                              arenaClauseLits vs.arena r)) ∧
                                          FlushElimMem hp h ag' nr' ni' ar' vs.values vs.flags
                                            R m) ?_ ?_
                                        · intro Js2 m2
                                            ⟨ar', ag', nr', ni', har', ha', hnd', hrefs', hsrch',
                                              hmeta', hm2⟩
                                          rw [Blocks.get_here]
                                          sym =>
                                            fsteps
                                            ftactic =>
                                              exact hJif (ar', ag', nr', ni') m2
                                                ⟨har', ha', hnd', hrefs', hsrch', hmeta', hm2⟩
                                        · intro Js2 hJs2
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                let ar1 := ar.set p
                                                  ((ar[p]'(by omega)) ||| 0x00080000#32)
                                                obtain ⟨ha1, hnd1, hrefs1, hsrch1, hmeta1⟩ :=
                                                  fe_mark_garb_pres haL hndL hsrchL (by omega)
                                                    hp_memL (by omega) hgarb_eq
                                                have hrefs1' :
                                                    arenaClauseRefs ar1 h.arena_len.toNat =
                                                    arenaClauseRefs vs.arena h.arena_len.toNat :=
                                                  hrefs1.trans hrefsL
                                                have hmeta1' : ∀ r ∈ arenaClauseRefs vs.arena
                                                    h.arena_len.toNat,
                                                    arenaClauseSize ar1 r =
                                                      arenaClauseSize vs.arena r ∧
                                                    (arenaClauseGarb ar1 r = false →
                                                      arenaClauseGarb vs.arena r = false) ∧
                                                    (arenaClauseGarb ar1 r = false →
                                                      arenaClauseLits ar1 r =
                                                      arenaClauseLits vs.arena r) :=
                                                  fun r hr =>
                                                    have h1 := hmeta1 r (hrefsL ▸ hr)
                                                    have h0 := hmetaL r hr
                                                    ⟨h1.1.trans h0.1,
                                                      fun hng => h0.2.1 (h1.2.1 hng),
                                                      fun hng => (h1.2.2 hng).trans
                                                        (h0.2.2 (h1.2.1 hng))⟩
                                                let ag1 := ag + 3 +
                                                  BitVec.setWidth 64 (ar[p + 2]'(by omega))
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    rename_i hm_s; fold_pk at hm_s
                                                    refine wp_join0 (fun m => ∃ nr' ni',
                                                      FlushElimMem hp h ag1 nr' ni' ar1 vs.values
                                                        vs.flags R m) ?_ ?_
                                                    · intro _ mX ⟨nr', ni', hmX⟩
                                                      rw [Blocks.get_here]
                                                      sym =>
                                                        fsteps
                                                        ftactic =>
                                                          exact ⟨ar1, ag1, nr', ni',
                                                            by simp [ar1, har_len], ha1, hnd1,
                                                            hrefs1', hsrch1, hmeta1', hmX⟩
                                                    · intro _ _
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic =>
                                                            refine wp_join0 (fun m => ∃ nr',
                                                              FlushElimMem hp h ag1 nr' ni ar1
                                                                vs.values vs.flags R m) ?_ ?_
                                                            · intro _ mY ⟨nr', hmY⟩
                                                              rw [Blocks.get_here]
                                                              sym =>
                                                                fsteps
                                                                ftactic => exact ⟨nr', ni, hmY⟩
                                                            · intro _ _
                                                              sym =>
                                                                fsteps_nogrp
                                                                · ftactic =>
                                                                    rename_i hm_t; fold_pk at hm_t
                                                                    exact ⟨nr - 1, by
                                                                      rw [fe_hdr_nr] at hm_t
                                                                      fperm hm_t⟩
                                                                · ftactic =>
                                                                    exact ⟨nr, by
                                                                      rw [fe_hdr_ag] at hm_s
                                                                      fperm hm_s⟩
                                                        · ftactic =>
                                                            refine wp_join0 (fun m => ∃ ni',
                                                              FlushElimMem hp h ag1 nr ni' ar1
                                                                vs.values vs.flags R m) ?_ ?_
                                                            · intro _ mY ⟨ni', hmY⟩
                                                              rw [Blocks.get_here]
                                                              sym =>
                                                                fsteps
                                                                ftactic => exact ⟨nr, ni', hmY⟩
                                                            · intro _ _
                                                              sym =>
                                                                fsteps_nogrp
                                                                · ftactic =>
                                                                    rename_i hm_t; fold_pk at hm_t
                                                                    exact ⟨ni - 1, by
                                                                      rw [fe_hdr_ni] at hm_t
                                                                      fperm hm_t⟩
                                                                · ftactic =>
                                                                    exact ⟨ni, by
                                                                      rw [fe_hdr_ag] at hm_s
                                                                      fperm hm_s⟩
                                            · ftactic =>
                                                exact ⟨ar, ag, nr, ni, har_len, haL, hndL, hrefsL,
                                                  hsrchL, hmetaL, hmD_fe⟩
                                  · intro Jdrop hJdrop
                                    rw [← feHdrBox_eq] at hmL
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine wp_while_state1 (t := i32) (α := Nat)
                                          (fun k => BitVec.ofNat 32 k)
                                          (fun k => (ar[p + 2]'(by omega)).toNat - k)
                                          (fun k mK => k ≤ (ar[p + 2]'(by omega)).toNat ∧ mK = mL)
                                          ?_ ?_
                                        · intro Jk hJk
                                          sym =>
                                            fsteps
                                            ftactic => exact ⟨Nat.zero_le _, rfl⟩
                                        · intro Jk k mK ⟨hk_le, hmK⟩ ihk
                                          dsimp only; rw [Blocks.get_here]; dsimp only
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hk_lt : k < (ar[p + 2]'(by omega)).toNat := by
                                                  bv_omega
                                                have hsz_lt :
                                                    (ar[p + 2]'(by omega)).toNat < 2 ^ 32 :=
                                                  BitVec.isLt _
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    refine wp_join0 (fun m => m = mK) ?_ ?_
                                                    · intro Js2 _ hm2
                                                      rw [Blocks.get_here]
                                                      sym =>
                                                        fsteps
                                                        · ftactic =>
                                                            have hk_to : (BitVec.ofNat 32 k).toNat =
                                                                k := bv32_ofNat_toNat (by omega)
                                                            first | omega | bv_omega
                                                        · ftactic =>
                                                            have hk_to : (BitVec.ofNat 32 k).toNat =
                                                                k := bv32_ofNat_toNat (by omega)
                                                            exact ⟨by first | omega | bv_omega,
                                                              hm2.trans hmK⟩
                                                    · intro Js2 hJs2
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic =>
                                                            exact hJdrop (true, BitVec.ofNat 32 k)
                                                              mK hmK
                                                        · ftactic =>
                                                            exact hJdrop (true, BitVec.ofNat 32 k)
                                                              mK hmK
                                                        · ftactic => rfl
                                                        · ftactic => rfl
                                            · ftactic =>
                                                exact hJdrop (false, BitVec.ofNat 32 k) mK hmK
                              · ftactic =>
                                  exact hJif (ar, ag, nr, ni) mL
                                    ⟨har_len, haL, hndL, hrefsL, hsrchL, hmetaL, hmL⟩
                              · ftactic =>
                                  exact hJif (ar, ag, nr, ni) mL
                                    ⟨har_len, haL, hndL, hrefsL, hsrchL, hmetaL, hmL⟩
                              · ftactic =>
                                  exact hJif (ar, ag, nr, ni) mL
                                    ⟨har_len, haL, hndL, hrefsL, hsrchL, hmetaL, hmL⟩
            · ftactic =>
                exact hJbrk (p, ar, ag, nr, ni) mL
                  ⟨har_len, haL, hndL, hrefsL, hsrchL, hmetaL, hmL⟩

end LeanQbe.T.Examples.Kissat.Proofs.Collect
