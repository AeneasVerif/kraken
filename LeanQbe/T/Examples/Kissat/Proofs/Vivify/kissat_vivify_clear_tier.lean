/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_tier_match
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_clear_tier
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_vivify_clear_tier`
(`Proofs.Vivify.kissat_vivify_clear_tier`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify

private theorem clear_tier_arrSet_eq (h : FullHdr) (vs : ArrVals) (ar : List (BitVec 32)) :
    ArrSet h vivClearTierArrs { vs with arena := ar } = array (t := i32) h.arena ar := by
  simp only [vivClearTierArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp]

private theorem clear_tier_pres_from_bit20 (x : BitVec 32) :
    let v := x &&& ~~~1048576#32
    (v &&& 0x00080000#32) = (x &&& 0x00080000#32) ∧
    (v &&& 0x00800000#32) = (x &&& 0x00800000#32) ∧
    (v &&& 0x00400000#32) = (x &&& 0x00400000#32) ∧
    (v &&& 0x00200000#32) = (x &&& 0x00200000#32) ∧
    (v &&& 0x0007FFFF#32) = (x &&& 0x0007FFFF#32) :=
  ⟨(viv_bv32_bit_disj x 0x00080000#32 1048576#32 (by decide)).2,
   (viv_bv32_bit_disj x 0x00800000#32 1048576#32 (by decide)).2,
   (viv_bv32_bit_disj x 0x00400000#32 1048576#32 (by decide)).2,
   (viv_bv32_bit_disj x 0x00200000#32 1048576#32 (by decide)).2,
   (viv_bv32_bit_disj x 0x0007FFFF#32 1048576#32 (by decide)).2⟩

/-- WP soundness proof for `kissat_vivify_clear_tier` against `vivClearTierSpec`. -/
public theorem kissat_vivify_clear_tier_wp (Γ : Env)
    (hMatch : Γ.Has "kissat_vivify_tier_match" vivTierMatchSpec)
    (hNext : Γ.Has "kissat_arena_next" Arena.arenaNextSpec) :
    ∀ a m Q X, vivClearTierSpec a m Q X →
      Func.wp Γ kissat_vivify_clear_tier_body a m Q X := by
  rintro ⟨hp, tier_mode, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, R, hmv, hac, hcv, hal, hlen, ha, hnd, hm, hQ⟩
  have hMatchArr := vivTierMatchArrSetSpec_of_spec vivClearTierArrs hMatch
  have hNextArr := arenaNextArrSetSpec_of_spec vivClearTierArrs_nodup
    (by decide : .arena ∈ vivClearTierArrs) hNext
  unfold dimacsBound at hmv hac
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  rw [show vs = { vs with arena := vs.arena } from by cases vs; rfl,
    clear_tier_arrSet_eq] at hm
  let Inv : BitVec 64 × List (BitVec 32) → Mem 64 → Prop := fun (q, ar) m1 =>
    (q.toNat = h.arena_len.toNat ∨ q.toNat ∈ arenaClauseRefs ar h.arena_len.toNat) ∧
    ar.length = h.arena_cap.toNat ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
    ArenaVarsNodup h.arena_len.toNat ar ∧
    VivArenaVivPres h.arena_len.toNat vs.arena ar ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ R) m1
  unfold Func.wp kissat_vivify_clear_tier_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (α := BitVec 64 × List (BitVec 32)) (fun st => st.1)
        (fun st => h.arena_len.toNat - st.1.toNat) Inv
        (fun _ hLoop => by
          sym =>
            fsteps_nogrp
            ftactic =>
              refine hLoop (0#64, vs.arena) m ⟨?_, har_len, ha, hnd,
                viv_arenaVivPres_refl _ _, hm⟩
              by_cases h0 : h.arena_len.toNat = 0
              · exact Or.inl (by simp [h0])
              · exact Or.inr (Dense.arenaClauseRefs_zero_mem ha (Nat.pos_of_ne_zero h0)))
        (fun _ (q, ar) m1 ⟨hq_in, har1_len, ha1, hnd1, hpres1, hm1⟩ hLoop => by
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hq_lt : q.toNat < h.arena_len.toNat := by grind (instances := 0)
                have hq_mem : q.toNat ∈ arenaClauseRefs ar h.arena_len.toNat :=
                  hq_in.resolve_left (by omega)
                have hwf := ha1.refs_wf q.toNat hq_mem
                have hq_len : q.toNat < ar.length := by omega
                let JoinIf := fun (ar1 : List (BitVec 32)) (m2 : Mem 64) =>
                  ar1.length = h.arena_cap.toNat ∧
                  ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar1 ∧
                  ArenaVarsNodup h.arena_len.toNat ar1 ∧
                  VivArenaVivPres h.arena_len.toNat vs.arena ar1 ∧
                  q.toNat ∈ arenaClauseRefs ar1 h.arena_len.toNat ∧
                  (Eq (h.At hp) ⋆ array (t := i32) h.arena ar1 ⋆ R) m2
                refine wp_join_group (ts := [])
                  (fun () m2 => ∃ ar2, JoinIf ar2 m2)
                  (fun _ () m2 ⟨ar2, har2_len, ha2, hnd2, hpres2, hq2_mem, hm2⟩ => by
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rw [← clear_tier_arrSet_eq h vs ar2] at hm2
                        have hok2 : ArenaOk h { vs with arena := ar2 }.arena :=
                          ⟨hal, har2_len, by omega⟩
                        refine wp_call_of_spec _ _
                          (hNextArr (hp, q.truncate 32, ()) m2 _ X
                            ⟨h, { vs with arena := ar2 }, R, hok2, hm2, ?_⟩)
                        dsimp only [Arg.val]
                        rw [clear_tier_arrSet_eq h vs ar2] at hm2
                        have hq32 : (q.truncate 32).toNat = q.toNat := by grind (instances := 0)
                        have hwf2 := ha2.refs_wf q.toNat hq2_mem
                        have hnxt_b := Dense.arenaNextOff_bounds (ar := ar2)
                          (alen := h.arena_len.toNat) (cref := q.toNat) hwf2.1
                        have hnxt_lt32 : arenaNextOff ar2 h.arena_len.toNat q.toNat < 2 ^ 32 := by
                          omega
                        have hnxt_mem := Dense.arenaClauseRefs_next_mem ha2 hq2_mem
                        let q' := (BitVec.ofNat 32
                          (arenaNextOff ar2 h.arena_len.toNat (q.truncate 32).toNat)).setWidth 64
                        have hq'_eq : q'.toNat = arenaNextOff ar2 h.arena_len.toNat q.toNat := by
                          dsimp only [q']
                          rw [hq32]
                          grind (instances := 0)
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine hLoop (q', ar2) m2 (by grind (instances := 0))
                              ⟨by rcases hnxt_mem with hdone | hmore
                                  · exact Or.inl (hq'_eq.trans hdone)
                                  · exact Or.inr (hq'_eq ▸ hmore),
                                har2_len, ha2, hnd2, hpres2, hm2⟩)
                  (fun _ hJ => by
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine wp_join_group (ts := [])
                            (fun () m2 => ∃ ar2, JoinIf ar2 m2)
                            (fun _ () m2 hm2 => by
                              rw [Blocks.get_here]; dsimp only
                              exact hJ () m2 hm2)
                            (fun _ hJ2 => by
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rw [← clear_tier_arrSet_eq h vs ar] at hm1
                                  refine wp_call_of_spec _ _
                                    (hMatchArr (hp, ar[q.toNat]'hq_len, tier_mode, ()) m1 _ X
                                      ⟨h, { vs with arena := ar }, R, hm1, fun r => ?_⟩)
                                  dsimp only
                                  rw [clear_tier_arrSet_eq h vs ar] at hm1
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        rename_i pk hpk _ _
                                        let hdr := ar[q.toNat]'hq_len
                                        let v := hdr &&& ~~~1048576#32
                                        have hbits := clear_tier_pres_from_bit20 hdr
                                        have hhdr_eq : arenaHdr ar q.toNat = hdr := by
                                          unfold arenaHdr
                                          rw [List.getElem?_eq_getElem hq_len, Option.getD_some]
                                        have hu := viv_arena_hdr_update_viv_pres (v := v)
                                          (by omega) ha1 hnd1 hq_mem hq_len
                                          (by rw [hhdr_eq]; exact hbits.1)
                                          (by rw [hhdr_eq]; exact hbits.2.1)
                                          (by rw [hhdr_eq]; exact hbits.2.2.1)
                                          (by rw [hhdr_eq]; exact hbits.2.2.2.1)
                                          (by rw [hhdr_eq]; exact hbits.2.2.2.2)
                                        refine ⟨ar.set q.toNat v,
                                          by simp [har1_len], hu.1, hu.2.1,
                                          viv_arenaVivPres_trans hpres1 hu.2.2,
                                          by rw [hu.2.2.1]; exact hq_mem, ?_⟩
                                        dsimp only [v, hdr]
                                        rw [← hpk]
                                        framecalc
                                    · ftactic =>
                                        exact ⟨ar, har1_len, ha1, hnd1, hpres1, hq_mem, hm1⟩)
                      · ftactic =>
                          exact ⟨ar, har1_len, ha1, hnd1, hpres1, hq_mem, hm1⟩)
            · ftactic =>
                rw [← clear_tier_arrSet_eq h vs ar] at hm1
                exact hQ ar m1 har1_len ha1 hnd1 hpres1 hm1)

end LeanQbe.T.Examples.Kissat.Proofs.Vivify