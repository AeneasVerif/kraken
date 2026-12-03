/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_tier_match
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_collect
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_vivify_collect`
(`Proofs.Vivify.kissat_vivify_collect`)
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

private theorem collect_arrSet_eq (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (ar rr : List (BitVec 32)) (R : Mem 64 → Prop) :
    (Eq (h.At hp) ⋆ ArrSet h vivCollectArrs { vs with arena := ar, red_refs := rr } ⋆ R) =
    (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.red_refs rr ⋆ R) := by
  simp only [vivCollectArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

private theorem collect_pres_from_bit20 (x : BitVec 32) :
    let v := x ||| 1048576#32
    (v &&& 0x00080000#32) = (x &&& 0x00080000#32) ∧
    (v &&& 0x00800000#32) = (x &&& 0x00800000#32) ∧
    (v &&& 0x00400000#32) = (x &&& 0x00400000#32) ∧
    (v &&& 0x00200000#32) = (x &&& 0x00200000#32) ∧
    (v &&& 0x0007FFFF#32) = (x &&& 0x0007FFFF#32) :=
  ⟨(viv_bv32_bit_disj x 0x00080000#32 1048576#32 (by decide)).1,
   (viv_bv32_bit_disj x 0x00800000#32 1048576#32 (by decide)).1,
   (viv_bv32_bit_disj x 0x00400000#32 1048576#32 (by decide)).1,
   (viv_bv32_bit_disj x 0x00200000#32 1048576#32 (by decide)).1,
   (viv_bv32_bit_disj x 0x0007FFFF#32 1048576#32 (by decide)).1⟩

/-- WP soundness proof for `kissat_vivify_collect` against `vivCollectSpec`. -/
public theorem kissat_vivify_collect_wp (Γ : Env)
    (hMatch : Γ.Has "kissat_vivify_tier_match" vivTierMatchSpec)
    (hNext : Γ.Has "kissat_arena_next" Arena.arenaNextSpec) :
    ∀ a m Q X, vivCollectSpec a m Q X →
      Func.wp Γ kissat_vivify_collect_body a m Q X := by
  rintro ⟨hp, tier_mode, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, R, hmv, hac, hrc, hcv, hal, hlen, ha, hnd, hm, hQ⟩
  have hMatchArr := vivTierMatchArrSetSpec_of_spec vivCollectArrs hMatch
  have hNextArr := arenaNextArrSetSpec_of_spec vivCollectArrs_nodup
    (by decide : .arena ∈ vivCollectArrs) hNext
  unfold dimacsBound at hmv hac hrc
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hrr_len : vs.red_refs.length = h.red_cap.toNat := hlen .red_refs (by decide)
  rw [show vs = { vs with arena := vs.arena, red_refs := vs.red_refs } from by cases vs; rfl,
    collect_arrSet_eq hp h vs vs.arena vs.red_refs R] at hm
  let Inv1 : BitVec 64 × Bool × BitVec 64 × List (BitVec 32) → Mem 64 → Prop :=
    fun (bn, _any_prio, pass, rr) m1 =>
      pass.toNat ≤ 2 ∧
      bn.toNat ≤ h.red_cap.toNat ∧
      rr.length = h.red_cap.toNat ∧
      (∀ k < bn.toNat, (rr[k]?.getD 0#32).toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.red_refs rr ⋆ R) m1
  let Inv2 : BitVec 64 × Bool × BitVec 64 × List (BitVec 32) → Mem 64 → Prop :=
    fun (bn, _any_prio, p, rr) m2 =>
      (p.toNat = h.arena_len.toNat ∨ p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) ∧
      bn.toNat ≤ h.red_cap.toNat ∧
      rr.length = h.red_cap.toNat ∧
      (∀ k < bn.toNat, (rr[k]?.getD 0#32).toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.red_refs rr ⋆ R) m2
  unfold Func.wp kissat_vivify_collect_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (ts := [i64, .bool, i64])
        (fun (bn, any_prio, pass, _) => (bn, any_prio, pass, ()))
        (fun (_, _, pass, _) => 2 - pass.toNat)
        Inv1
        (fun _ hLoop1 => by
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hLoop1 (0#64, false, 0#64, vs.red_refs) m
                ⟨by decide, Nat.zero_le _, hrr_len, fun _ hk => absurd hk (Nat.not_lt_zero _),
                  hm⟩)
        (fun _ (bn, any_prio, pass, rr) m1 ⟨hpass_le, hbn_le, hrr1_len, hrr1_mem, hm1⟩ hLoop1 => by
          rw [Blocks.get_here]; dsimp only
          refine wp_join_group (ts := [])
            (fun () m_exit => m_exit = m1)
            (fun _ () m_exit hm_eq => by
              subst m_exit
              rw [Blocks.get_here]
              refine wp_join_group (ts := [])
                (fun () m_ret =>
                  ∃ (ar' : List (BitVec 32)),
                    ar'.length = h.arena_cap.toNat ∧
                    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' ∧
                    ArenaVarsNodup h.arena_len.toNat ar' ∧
                    VivArenaVivPres h.arena_len.toNat vs.arena ar' ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.arena ar' ⋆
                      array (t := i32) h.red_refs rr ⋆ R) m_ret)
                (fun _ () m_ret ⟨ar', har'_len, ha', hnd', hpres', hm_ret⟩ => by
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rw [← collect_arrSet_eq hp h vs ar' rr R] at hm_ret
                      exact hQ bn ar' rr m_ret hbn_le har'_len hrr1_len ha' hnd' hpres'
                        (fun k hk => by rw [hpres'.1]; exact hrr1_mem k hk) hm_ret)
                (fun _ hJret => by
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact ⟨vs.arena, har_len, ha, hnd, viv_arenaVivPres_refl _ _, hm1⟩
                    · ftactic =>
                        let Inv3 : BitVec 64 × List (BitVec 32) → Mem 64 → Prop :=
                          fun (k, ar) m3 =>
                            k.toNat ≤ bn.toNat ∧
                            ar.length = h.arena_cap.toNat ∧
                            ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
                            ArenaVarsNodup h.arena_len.toNat ar ∧
                            VivArenaVivPres h.arena_len.toNat vs.arena ar ∧
                            (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                              array (t := i32) h.red_refs rr ⋆ R) m3
                        refine wp_while_state1 (α := BitVec 64 × List (BitVec 32))
                          (fun st => st.1) (fun (k, _) => bn.toNat - k.toNat) Inv3
                          (fun _ hLoop3 => by
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact hLoop3 (0#64, vs.arena) m1
                                  ⟨Nat.zero_le _, har_len, ha, hnd,
                                    viv_arenaVivPres_refl _ _, hm1⟩)
                          (fun _ (k, ar3) m3
                              ⟨hk_le, har3_len, ha3, hnd3, hpres3, hm3⟩ hLoop3 => by
                            rw [Blocks.get_here]; dsimp only
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hk_lt : k.toNat < bn.toNat := by grind (instances := 0)
                                  have hk_rr : k.toNat < rr.length := by omega
                                  have hcref_mem0 := hrr1_mem k.toNat hk_lt
                                  have hcref_mem : (rr[k.toNat]'hk_rr).toNat ∈
                                      arenaClauseRefs ar3 h.arena_len.toNat := by
                                    rw [hpres3.1]; rw [List.getElem?_eq_getElem hk_rr,
                                      Option.getD_some] at hcref_mem0
                                    exact hcref_mem0
                                  have hwf3 := ha3.refs_wf _ hcref_mem
                                  have hcr_len : (rr[k.toNat]'hk_rr).toNat < ar3.length := by omega
                                  have hcr64 : ((rr[k.toNat]'hk_rr).setWidth 64).toNat =
                                      (rr[k.toNat]'hk_rr).toNat := by grind (instances := 0)
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      rename_i pk hpk _ _
                                      let cref := (rr[k.toNat]'hk_rr).toNat
                                      let hdr := ar3[cref]'hcr_len
                                      let v := hdr ||| 1048576#32
                                      have hbits := collect_pres_from_bit20 hdr
                                      have hhdr_eq : arenaHdr ar3 cref = hdr := by
                                        unfold arenaHdr
                                        rw [List.getElem?_eq_getElem hcr_len, Option.getD_some]
                                      have hu := viv_arena_hdr_update_viv_pres (v := v)
                                        (by omega) ha3 hnd3 hcref_mem hcr_len
                                        (by rw [hhdr_eq]; exact hbits.1)
                                        (by rw [hhdr_eq]; exact hbits.2.1)
                                        (by rw [hhdr_eq]; exact hbits.2.2.1)
                                        (by rw [hhdr_eq]; exact hbits.2.2.2.1)
                                        (by rw [hhdr_eq]; exact hbits.2.2.2.2)
                                      refine hLoop3 (k + 1#64, ar3.set cref v) _
                                        (by grind (instances := 0))
                                        ⟨by grind (instances := 0), by simp [har3_len],
                                          hu.1, hu.2.1, viv_arenaVivPres_trans hpres3 hu.2.2, ?_⟩
                                      dsimp only [v, hdr, cref]
                                      rw [← hpk]
                                      framecalc
                              · ftactic =>
                                  exact ⟨ar3, har3_len, ha3, hnd3, hpres3, hm3⟩)))
            (fun _ hJexit => by
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hpass_lt : pass.toNat < 2 := by grind (instances := 0)
                    have hbn_lt : bn.toNat < h.red_cap.toNat := by grind (instances := 0)
                    refine wp_while_state (ts := [i64, .bool, i64])
                      (fun (bn', any_prio', p, _) => (bn', any_prio', p, ()))
                      (fun (_, _, p, _) => h.arena_len.toNat - p.toNat)
                      Inv2
                      (fun _ hLoop2 => by
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine hLoop2 (bn, any_prio, 0#64, rr) m1 ⟨?_, hbn_le, hrr1_len,
                              hrr1_mem, hm1⟩
                            by_cases h0 : h.arena_len.toNat = 0
                            · exact Or.inl (by simp [h0])
                            · exact Or.inr (Dense.arenaClauseRefs_zero_mem ha
                                (Nat.pos_of_ne_zero h0)))
                      (fun _ (bn2, any_prio2, p, rr2) m2
                          ⟨hp_in, hbn2_le, hrr2_len, hrr2_mem, hm2⟩ hLoop2 => by
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hp_lt : p.toNat < h.arena_len.toNat := by grind (instances := 0)
                              have hp_mem : p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
                                hp_in.resolve_left (by omega)
                              have hwf := ha.refs_wf p.toNat hp_mem
                              have hp_len : p.toNat < vs.arena.length := by omega
                              rw [← collect_arrSet_eq hp h vs vs.arena rr2 R] at hm2
                              have hok2 :
                                  ArenaOk h { vs with arena := vs.arena, red_refs := rr2 }.arena :=
                                ⟨hal, har_len, by omega⟩
                              refine wp_call_of_spec _ _
                                (hNextArr (hp, p.truncate 32, ()) m2 _ X
                                  ⟨h, { vs with arena := vs.arena, red_refs := rr2 }, R,
                                    hok2, hm2, ?_⟩)
                              dsimp only [Arg.val]
                              rw [collect_arrSet_eq hp h vs vs.arena rr2 R] at hm2
                              have hp32 : (p.truncate 32).toNat = p.toNat := by
                                grind (instances := 0)
                              have hnxt_b := Dense.arenaNextOff_bounds (ar := vs.arena)
                                (alen := h.arena_len.toNat) (cref := p.toNat) hwf.1
                              have hnxt_lt32 : arenaNextOff vs.arena h.arena_len.toNat p.toNat <
                                  2 ^ 32 := by omega
                              have hnxt_mem := Dense.arenaClauseRefs_next_mem ha hp_mem
                              let np := (BitVec.ofNat 32
                                (arenaNextOff vs.arena h.arena_len.toNat
                                  (p.truncate 32).toNat)).setWidth 64
                              have hnp_eq : np.toNat =
                                  arenaNextOff vs.arena h.arena_len.toNat p.toNat := by
                                dsimp only [np]; rw [hp32]; grind (instances := 0)
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_join_group (ts := [i64, .bool])
                                    (fun (bn3, any_prio3, ()) m3 =>
                                      ∃ rr3,
                                        bn3.toNat ≤ h.red_cap.toNat ∧
                                        rr3.length = h.red_cap.toNat ∧
                                        (∀ k < bn3.toNat, (rr3[k]?.getD 0#32).toNat ∈
                                          arenaClauseRefs vs.arena h.arena_len.toNat) ∧
                                        (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
                                          array (t := i32) h.red_refs rr3 ⋆ R) m3)
                                    (fun _ (bn3, any_prio3, ()) m3
                                        ⟨rr3, hbn3_le, hrr3_len, hrr3_mem, hm3⟩ => by
                                      rw [Blocks.get_here]; dsimp only
                                      refine hLoop2 (bn3, any_prio3, np, rr3) m3
                                        (by grind (instances := 0))
                                        ⟨by rcases hnxt_mem with hdone | hmore
                                            · exact Or.inl (hnp_eq.trans hdone)
                                            · exact Or.inr (hnp_eq ▸ hmore),
                                          hbn3_le, hrr3_len, hrr3_mem, hm3⟩)
                                    (fun _ hJinner => by
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            refine wp_join_group (ts := [i32])
                                              (fun _ m3 => m3 = m2)
                                              (fun _ (_, ()) m3 hm3 => by
                                                subst m3
                                                rw [Blocks.get_here]; dsimp only
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    refine wp_join_group (ts := [i64, .bool])
                                                      (fun (bn3, any_prio3, ()) m3 =>
                                                        ∃ rr3,
                                                          bn3.toNat ≤ h.red_cap.toNat ∧
                                                          rr3.length = h.red_cap.toNat ∧
                                                          (∀ k < bn3.toNat,
                                                            (rr3[k]?.getD 0#32).toNat ∈
                                                              arenaClauseRefs vs.arena
                                                                h.arena_len.toNat) ∧
                                                          (Eq (h.At hp) ⋆ array (t := i32) h.arena
                                                            vs.arena ⋆ array (t := i32) h.red_refs
                                                            rr3 ⋆ R) m3)
                                                      (fun _ (bn3, any_prio3, ()) m3 hm3 => by
                                                        rw [Blocks.get_here]; dsimp only
                                                        exact hJinner (bn3, any_prio3, ()) m3 hm3)
                                                      (fun _ hJwant => by
                                                        sym =>
                                                          fsteps_nogrp
                                                          · ftactic =>
                                                              rw [← collect_arrSet_eq hp h vs
                                                                vs.arena rr2 R] at hm2
                                                              refine wp_call_of_spec _ _
                                                                (hMatchArr (hp,
                                                                  vs.arena[p.toNat]'hp_len,
                                                                  tier_mode, ()) m2 _ X
                                                                  ⟨h, { vs with
                                                                    arena := vs.arena,
                                                                    red_refs := rr2 }, R, hm2,
                                                                    fun r => ?_⟩)
                                                              dsimp only
                                                              rw [collect_arrSet_eq hp h vs
                                                                vs.arena rr2 R] at hm2
                                                              sym =>
                                                                fsteps_nogrp
                                                                · ftactic =>
                                                                    rename_i pk hpk _ _
                                                                    have hbn2_lt :
                                                                        bn2.toNat <
                                                                          h.red_cap.toNat := by
                                                                      grind (instances := 0)
                                                                    have hbn3_le :
                                                                        (bn2 + 1#64).toNat ≤
                                                                          h.red_cap.toNat := by
                                                                      grind (instances := 0)
                                                                    let rr3 :=
                                                                      rr2.set bn2.toNat
                                                                        (p.truncate 32)
                                                                    have hrr3_len :
                                                                        rr3.length =
                                                                          h.red_cap.toNat := by
                                                                      simp [rr3, hrr2_len]
                                                                    have hrr3_mem :
                                                                        ∀ k < (bn2 + 1#64).toNat,
                                                                          (rr3[k]?.getD 0#32).toNat
                                                                            ∈ arenaClauseRefs
                                                                              vs.arena
                                                                              h.arena_len.toNat :=
                                                                      fun k hk => by
                                                                      by_cases hkb : k = bn2.toNat
                                                                      · subst hkb
                                                                        dsimp only [rr3]
                                                                        rw [List.getElem?_set_self
                                                                          (by omega),
                                                                          Option.getD_some, hp32]
                                                                        exact hp_mem
                                                                      · dsimp only [rr3]
                                                                        rw [List.getElem?_set_ne
                                                                          (Ne.symm hkb)]
                                                                        exact hrr2_mem k (by
                                                                          grind (instances := 0))
                                                                    refine wp_join_group
                                                                      (ts := [.bool])
                                                                      (fun _ m3 =>
                                                                        (Eq (h.At hp) ⋆
                                                                          array (t := i32) h.arena
                                                                            vs.arena ⋆
                                                                          array (t := i32)
                                                                            h.red_refs rr3 ⋆ R) m3)
                                                                      (fun _ (ap3, ()) m3 hm3 => by
                                                                        rw [Blocks.get_here]
                                                                        dsimp only
                                                                        exact hJwant
                                                                          (bn2 + 1#64, ap3, ()) m3
                                                                          ⟨rr3, hbn3_le, hrr3_len,
                                                                            hrr3_mem, hm3⟩)
                                                                      (fun _ _ => by
                                                                        sym =>
                                                                          fsteps_nogrp
                                                                          · ftactic =>
                                                                              dsimp only [rr3]
                                                                              rw [← hpk]
                                                                              framecalc
                                                                          · ftactic =>
                                                                              dsimp only [rr3]
                                                                              rw [← hpk]
                                                                              framecalc)
                                                                · ftactic =>
                                                                    exact ⟨rr2, hbn2_le, hrr2_len,
                                                                      hrr2_mem, hm2⟩
                                                                · ftactic =>
                                                                    exact ⟨rr2, hbn2_le, hrr2_len,
                                                                      hrr2_mem, hm2⟩
                                                          · ftactic =>
                                                              exact ⟨rr2, hbn2_le, hrr2_len,
                                                                hrr2_mem, hm2⟩))
                                              (fun _ _ => by
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic => rfl
                                                  · ftactic => rfl)
                                        · ftactic =>
                                            exact ⟨rr2, hbn2_le, hrr2_len, hrr2_mem, hm2⟩)
                          · ftactic =>
                              exact hLoop1 (bn2, any_prio2, pass + 1#64, rr2) _
                                (by grind (instances := 0))
                                ⟨by grind (instances := 0), hbn2_le, hrr2_len, hrr2_mem, hm2⟩)
                · ftactic => rfl
                · ftactic => rfl))

end LeanQbe.T.Examples.Kissat.Proofs.Vivify