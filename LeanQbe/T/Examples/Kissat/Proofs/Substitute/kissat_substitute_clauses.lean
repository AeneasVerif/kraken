/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Substitute
public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_substitute_clauses
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.RewriteArHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.RewriteArLoops
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas

/-!
# Canonical FrameCalc WP Proof for `kissat_substitute_clauses`
(`Proofs.Substitute.kissat_substitute_clauses`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Substitute
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private theorem ra_wp_call {Γ : Env} {rs ps rets : List Ty} {Q : Post rs} {X : XPost}
    {f : String} {args : Tup (Arg Val) ps} {k : Tup Val rets → Expr Val Cont rs}
    {m : Mem 64} {S : Spec ps rets}
    (hf : Γ.Has f S) (hcall : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f args k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X, hf (vals args) m _ X hcall,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

/-- Framed `substClausesArrs` WP proof for `kissat_substitute_clauses`. -/
public theorem kissat_substitute_clauses_wp_framed (F : SubstExtraFrame)
    (hF : SubstExtraFrameOk F) (Γ : Env)
    (hArenaNext : Γ.Has "kissat_arena_next" (arenaNextSpecWith substClausesArrs F))
    (hAddUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith substClausesArrs F))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinSpecWith substClausesArrs F)) :
    ∀ args m Q X, substClausesSpecWith F args m Q X →
      Func.wp Γ kissat_substitute_clauses_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h0, vs0, R, hb0, hlen0, hinv0, hrepr0, hm0, hQ⟩
  have hmx0 : h0.max_vars.toNat < 2 * dimacsBound := hb0.dense.max_vars_lt
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hb0.dense.cur_vars_le
  have hac0 : h0.arena_cap.toNat < 2 * dimacsBound := hb0.dense.arena_cap_lt
  have hale0 : h0.arena_len.toNat ≤ h0.arena_cap.toNat := hb0.dense.arena_len_le
  unfold dimacsBound at hmx0 hac0
  unfold Func.wp kissat_substitute_clauses_body
  have hm0' : (Eq (h0.At hp) ⋆ ArrSet h0 substClausesArrs vs0 ⋆ F hp h0 ⋆ R) m := by
    unfold SubstMem at hm0; framecalc using hm0
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ true h0 vs0 m (DenseHdrFrame.refl h0) hb0 hlen0 hinv0 rfl rfl rfl
          (fun h => by cases h) hm0
    · ftactic =>
        clear hm0'
        have hnlits : (h0.cur_vars <<< (1 : Nat)).toNat = 2 * h0.cur_vars.toNat :=
          ra_u64_shl1_toNat h0.cur_vars (by omega)
        have hp0_pos : 0 = h0.arena_len.toNat ∨
            0 ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat := by
          by_cases h0z : h0.arena_len.toNat = 0
          · exact Or.inl h0z.symm
          · exact Or.inr (arenaClauseRefs_zero_mem hinv0.core.witness.arena (by omega))
        refine wp_loop_inv (ts := [i64])
          (fun (p, ()) ml => ∃ h_out vs_out,
            RaOuterPure F0 F_cur h0 h_out vs0 vs_out p.toNat ∧
            (SubstMem hp h_out substClausesArrs vs_out ⋆ F hp h_out ⋆ R) ml)
          (fun (p, ()) _ => h0.arena_len.toNat - p.toNat) ?_ ?_
        · intro _ hJ
          sym =>
            fsteps_nogrp
            ftactic =>
              exact ⟨h0, vs0, ⟨DenseHdrFrame.refl h0, hb0, hlen0, hinv0, rfl, rfl, rfl, rfl,
                hp0_pos⟩, hm0⟩
        rintro _ ⟨p, ⟨⟩⟩ ml ⟨h_out, vs_out, ho, hml⟩ hJ
        have hcv_out : h_out.cur_vars = h0.cur_vars := ho.fr.cur_vars
        have hmv_out : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars ho.fr.cfg
        have hac_out : h_out.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap ho.fr.cfg
        have halen_out : h_out.arena_len = h0.arena_len := ho.alen_eq
        have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := ho.len .arena (by decide)
        have hrpl_o : vs_out.repr.length = 2 * h_out.max_vars.toNat := ho.len .repr (by decide)
        have hlml_o : vs_out.lit_mark.length = 2 * h_out.max_vars.toNat :=
          ho.len .lit_mark (by decide)
        have hml_open := ra_open_mem0 hF ho.fr (raHdrEq_refl h_out) hml
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hc_lt : p.toNat < h_out.arena_len.toNat := by assumption
              have hp_ref : p.toNat ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat := by
                rcases ho.p_pos with heq | href
                · omega
                · exact href
              have hwf := ho.inv.core.witness.arena.refs_wf p.toNat hp_ref
              have hale_o := ho.hb.dense.arena_len_le
              have hp_lt_ar : p.toNat < vs_out.arena.length := by rw [harl_o]; omega
              have hp2_toNat : (p + 2#64).toNat = p.toNat + 2 := by
                rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl,
                  Nat.mod_eq_of_lt (by rw [hac_out] at hale_o; omega)]
              have hp2_lt_ar : p.toNat + 2 < vs_out.arena.length := by rw [harl_o]; omega
              have hp_div : (p * 4#64).toNat / 4 = p.toNat :=
                bv64_mul4_div4 p (by rw [hac_out] at hale_o; omega)
              have hp2_div : ((p + 2#64) * 4#64).toNat / 4 = p.toNat + 2 := by
                rw [bv64_mul4_div4 _ (by rw [hp2_toNat, hac_out] at *; omega), hp2_toNat]
              have hp_ar' : (p * 4#64).toNat / 4 < vs_out.arena.length := by
                rw [hp_div]; exact hp_lt_ar
              have hp2_ar' : ((p + 2#64) * 4#64).toNat / 4 < vs_out.arena.length := by
                rw [hp2_div]; exact hp2_lt_ar
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine ra_wp_call hArenaNext ?_
                  dsimp only [vals, Arg.val]
                  refine ⟨h_out, vs_out, R, ho.hb.dense, ho.len, hml, ?_⟩
                  let hdr := vs_out.arena[(p * 4#64).toNat / 4]'hp_ar'
                  let sz := vs_out.arena[((p + 2#64) * 4#64).toNat / 4]'hp2_ar'
                  have hhdr_eq : hdr = arenaHdr vs_out.arena p.toNat := by
                    dsimp only [hdr, arenaHdr]
                    rw [getElem_congr_idx _ _ hp_div, List.getElem?_eq_getElem hp_lt_ar,
                      Option.getD_some]
                  have hsz_eq : sz.toNat = arenaClauseSize vs_out.arena p.toNat := by
                    dsimp only [sz, arenaClauseSize]
                    rw [getElem_congr_idx _ _ hp2_div, List.getElem?_eq_getElem hp2_lt_ar,
                      Option.getD_some]
                  have hp32_toNat : (BitVec.setWidth 32 p).toNat = p.toNat := by
                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by rw [hac_out] at hale_o; omega)]
                  let np_nat := arenaNextOff vs_out.arena h_out.arena_len.toNat p.toNat
                  have hnp_lt32 : np_nat < 2 ^ 32 := by
                    have := hwf.2.2.2.1; rw [hac_out] at hale_o; omega
                  have hnp_bv : (BitVec.setWidth 64
                      (BitVec.ofNat 32 (arenaNextOff vs_out.arena h_out.arena_len.toNat
                        (BitVec.setWidth 32 p).toNat))).toNat = np_nat := by
                    rw [hp32_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt hnp_lt32, Nat.mod_eq_of_lt (by omega)]
                  have hnp_pos : np_nat = h_out.arena_len.toNat ∨
                      np_nat ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat :=
                    arenaClauseRefs_next_or_end ho.inv.core.witness.arena hp_ref
                  have hp_lt_np : p.toNat < np_nat := by omega
                  have hsz3 : 3 ≤ sz.toNat := by rw [hsz_eq]; exact hwf.2.1
                  sym =>
                    fsteps_nogrp
                    · ftactic => rw [hnp_bv, ← halen_out]; omega
                    · ftactic =>
                        exact ⟨h_out, vs_out, ⟨ho.fr, ho.hb, ho.len, ho.inv, ho.fuel_eq,
                          ho.alen_eq, ho.repr_eq, ho.refs_eq, by rw [hnp_bv]; exact hnp_pos⟩, hml⟩
                    · ftactic =>
                        -- Not garb and sz >= 3: Loop 1 (check if any literal changes)
                        have hng_bv : (hdr &&& 0x00080000#32) = 0#32 := by assumption
                        have hng : arenaClauseGarb vs_out.arena p.toNat = false := by
                          unfold arenaClauseGarb; rw [← hhdr_eq, bne_eq_false_iff_eq]; exact hng_bv
                        -- Loop 1 has break: outer join for `(chg, k)`, inner loop for `k`
                        refine wp_join_group (ts := [.bool, i32])
                          (fun (_, _, ()) m1 => m1 = ml)
                          (fun _ ⟨chg, _k1, ⟨⟩⟩ m1 hm1_eq => by
                            subst hm1_eq; rw [Blocks.get_here]; dsimp only
                            cases chg
                            · -- chg = false: skip clause
                              sym =>
                                fsteps_nogrp
                                · ftactic => rw [hnp_bv, ← halen_out]; omega
                                · ftactic =>
                                    exact ⟨h_out, vs_out, ⟨ho.fr, ho.hb, ho.len, ho.inv, ho.fuel_eq,
                                      ho.alen_eq, ho.repr_eq, ho.refs_eq,
                                      by rw [hnp_bv]; exact hnp_pos⟩, hml⟩
                            · -- chg = true: rewrite clause
                              have hp2_get : vs_out.arena[p.toNat + 2]? = some sz := by
                                dsimp only [sz]
                                rw [getElem_congr_idx _ _ hp2_div,
                                  List.getElem?_eq_getElem hp2_lt_ar]
                              refine ⟨fun _ => ra_rewrite_clause hF hAddUnit hAddBin ho hrepr0
                                hp_ref hng hhdr_eq.symm hsz_eq hp2_get hml_open hQ
                                (fun h5 vs5 m5 hd5 hm5 =>
                                  hJ (BitVec.setWidth 64 (BitVec.ofNat 32 (arenaNextOff
                                      vs_out.arena h_out.arena_len.toNat
                                      (BitVec.setWidth 32 p).toNat)), ()) m5
                                    (by dsimp only; rw [hnp_bv, ← halen_out]; omega)
                                    ⟨h5, vs5, ⟨hd5.fr, hd5.hb, hd5.len, hd5.inv, hd5.fuel_eq,
                                      hd5.alen_eq, hd5.repr_eq, hd5.refs_eq.trans ho.refs_eq,
                                      by rw [hnp_bv, hd5.refs_eq, hd5.alen_eq, ← halen_out]
                                         exact hnp_pos⟩, hm5⟩), fun h => by cases h⟩)
                          (fun _ hB1 => ?_)
                        refine wp_loop_inv (ts := [i32])
                          (fun (k, ()) m1 => m1 = ml ∧ k.toNat ≤ sz.toNat)
                          (fun (k, ()) _ => sz.toNat - k.toNat) ?_ ?_
                        · intro _ hL1
                          sym =>
                            fsteps_nogrp
                            ftactic => exact ⟨rfl, Nat.zero_le _⟩
                        rintro _ ⟨k1, ⟨⟩⟩ m1 ⟨rfl, hk1_le⟩ hL1
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hk1_lt : k1.toNat < sz.toNat := by assumption
                              have hp_blk : p.toNat + 3 + sz.toNat ≤ h_out.arena_cap.toNat := by
                                rw [hsz_eq]; omega
                              have hk1_1 : (k1 + 1).toNat = k1.toNat + 1 :=
                                ra_bv32_add1_toNat (by
                                  have := sz.isLt; rw [hac_out] at hp_blk; omega)
                              have hoff3 : (p + 3#64 + BitVec.setWidth 64 k1).toNat =
                                  p.toNat + 3 + k1.toNat :=
                                ra_off3_toNat (by rw [hac_out] at hp_blk; omega)
                              have hoff3_lt : p.toNat + 3 + k1.toNat < vs_out.arena.length := by
                                rw [harl_o]; omega
                              have hoff3_div :
                                  ((p + 3#64 + BitVec.setWidth 64 k1) * 4#64).toNat / 4 =
                                  p.toNat + 3 + k1.toNat := by
                                rw [bv64_mul4_div4 _ (by rw [hoff3, hac_out] at *; omega), hoff3]
                              have hoff3_ar' :
                                  ((p + 3#64 + BitVec.setWidth 64 k1) * 4#64).toNat / 4 <
                                  vs_out.arena.length := by
                                rw [hoff3_div]; exact hoff3_lt
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_join0 (fun m2 => m2 = m1)
                                    (fun _ m2 hm2 => by
                                      subst hm2; rw [Blocks.get_here]
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => rw [hk1_1]; omega
                                        · ftactic => exact ⟨rfl, by rw [hk1_1]; omega⟩)
                                    (fun _ hCont => ?_)
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => rfl
                                    · ftactic => rfl
                                    · ftactic => rfl
                          · ftactic => rfl
          · ftactic =>
              exact hQ true h_out vs_out ml ho.fr ho.hb ho.len ho.inv ho.fuel_eq ho.alen_eq
                ho.refs_eq (fun h => by cases h) hml

/-- Canonical standalone WP soundness theorem for `kissat_substitute_clauses` against
`Spec.Substitute.substClausesSpec`. -/
public theorem kissat_substitute_clauses_wp (Γ : Env)
    (hArenaNext : Γ.Has "kissat_arena_next" (arenaNextSpecWith substClausesArrs substEmpFrame))
    (hAddUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith substClausesArrs substEmpFrame))
    (hAddBin : Γ.Has "kissat_new_binary_clause" (addBinSpecWith substClausesArrs substEmpFrame)) :
    ∀ args m Q X, substClausesSpec args m Q X →
      Func.wp Γ kissat_substitute_clauses_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h0, vs0, R, hb0, hlen0, hinv0, hrepr0, hm0, hQ⟩
  exact kissat_substitute_clauses_wp_framed substEmpFrame substEmpFrame_ok Γ hArenaNext hAddUnit
    hAddBin (hp, ()) m Q X ⟨F0, F_cur, h0, vs0, R, hb0, hlen0, hinv0, hrepr0,
      by unfold substEmpFrame; framecalc using hm0,
      fun ok h' vs' m' hfr hb' hlen' hinv' hfl hal har hfail hm' =>
        hQ ok h' vs' m' hfr hb' hlen' hinv' hfl hal har hfail
          (by unfold substEmpFrame at hm'; framecalc using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
