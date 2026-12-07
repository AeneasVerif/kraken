/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_unit_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_equiv
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.MatchHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateAst
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateTag2Helpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Congruence Gate Re-Evaluation ITE-Gate WP (`EvalGateTag2`)

Proves V2 `ev_tag2_wp` for `evTag2Expr` (optional `!is_simp` literal substitution, ITE gate
simplification, constant/branch/polarity folding via `kissat_congruence_eval_equiv`, ITE-to-XOR
case 7, and 8-case ITE-to-AND2 normalization in `kissat_congruence_eval_gate`).
Zero `FullMem`, zero `Proof.*`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence

/-! ## 1. Case-7 ITE-to-XOR WP (`ev_tag2_case7_wp`) -/

private theorem t2_pack_tl_vals {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i8) h.values vs.values ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.tmp_lits, .values])) vs ⋆ R)) m) :
    EvHeap h hp vs R m := by
  have hsub := ev_overlay_heap (sub := [.tmp_lits, .values]) (by decide) (by decide)
    (rfl : h.CfgEq h) (vs' := vs) (by
      dsimp only [ArrSet.cons, ArrSet.nil, arrAtom]
      rw [Std.ExtHashMap.sep_emp]
      change (Eq (h.At hp) ⋆ (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i8) h.values vs.values) ⋆
        (ArrSet h (congEvalGateArrs.filter (· ∉ [.tmp_lits, .values])) vs ⋆ R)) m
      framecalc using hm)
  have hov : cgOverlay [.tmp_lits, .values] vs vs = vs := by
    apply ArrVals.ext; intro a
    by_cases hmem : a ∈ ([.tmp_lits, .values] : List ArrayFieldTag)
    · exact cgOverlay_mem hmem
    · exact cgOverlay_not_mem hmem
  rwa [hov] at hsub

private theorem ev_tag2_case7_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp g : BitVec 64} {m0 : Mem 64}
    {next_ep arity gtype lhs lc lt le : BitVec 32} {vt ve : BitVec 8}
    {J1179 : Cont [i32, i32, i32, .bool, .bool, .bool, i32, i32, i32]} {J1180 : Cont []}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_n : g.toNat = g_n)
    (hstr0 : congGateStride (scr0[g_n + 1]?.getD 0#32) = 3)
    (h3_tmp : 3 ≤ vsi0.tmp_lits.length)
    (h2_cv : 2 ≤ h0.cur_vars.toNat) (h2_max : 2 ≤ maxA)
    (hlhs_lt : lhs.toNat < 2 * h0.cur_vars.toNat)
    (hlc_lt : lc.toNat < 2 * h0.cur_vars.toNat)
    (hlt_lt : lt.toNat < 2 * h0.cur_vars.toNat)
    (hite : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α → evalLitVal α lhs.toNat =
      if evalLitVal α lc.toNat then evalLitVal α lt.toNat else evalLitVal α le.toNat)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hi0 vs0 vsi0)
    (hm0 : EvHeap hi0 hp vsi0 R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ1179 : ∀ xs mj,
      T2Mid maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 vs0 hp gtype R
        xs mj → J1179 xs mj)
    (hJ1180 : J1180 () m0) :
    wp Γ Q X (evTag2Case7Expr hp g (h0.scratch_buf) (h0.tmp_lits)
      next_ep arity gtype lhs lc lt le vt ve J1179 J1180) m0 := by
  subst hg_n
  have hsc := hok0.1.core.caps.scratch_cap_lt
  have hmx := hok0.1.core.bounds.max_vars_lt
  unfold dimacsBound at hsc hmx
  have hcv_eq : hi0.cur_vars.toNat = h0.cur_vars.toNat := congrArg BitVec.toNat hok0.1.hdr.cur_vars
  have hcv_le : h0.cur_vars.toNat ≤ hi0.max_vars.toNat := hcv_eq ▸ hok0.1.core.bounds.cur_vars_le
  have htmpl0 : vsi0.tmp_lits.length = hi0.max_vars.toNat := hok0.1.arr_lens .tmp_lits (by decide)
  have hscr_len0 : vsi0.scratch_buf.length = hi0.scratch_cap.toNat :=
    hok0.1.arr_lens .scratch_buf (by decide)
  have htk0 : hi0.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hok0.1.hdr.cfg
  have hsc0 : hi0.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hok0.1.hdr.cfg
  change hi0.tmp_lits = h0.tmp_lits at htk0
  change hi0.scratch_buf = h0.scratch_buf at hsc0
  have h0_tmp : 0 < vsi0.tmp_lits.length := by omega
  have h1_tmp : 1 < vsi0.tmp_lits.length := by omega
  unfold evTag2Case7Expr
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hte_xor : lt = le ^^^ 1#32 := hc
        obtain ⟨hbit01, hlhs_xor⟩ := t2_ite_xor_eval lhs lc lt le hte_xor (cnfOfClauses F_cur) hite
        let lhs' := lhs ^^^ ((1#32 ^^^ lc ^^^ lt) &&& 1#32)
        let r0 := lc &&& ~~~1#32
        let r1 := lt &&& ~~~1#32
        have hlhs'_lt : lhs'.toNat < 2 * h0.cur_vars.toNat := ev_xor1_bit01_lt hlhs_lt hbit01
        have hr0_lt : r0.toNat < 2 * h0.cur_vars.toNat := t2_bv32_and_not1_lt hlc_lt
        have hr1_lt : r1.toNat < 2 * h0.cur_vars.toNat := t2_bv32_and_not1_lt hlt_lt
        refine wp_join_group (ts := [i32, i32, .bool, .bool])
          (fun (htag', har', nh', _, ()) mj => ∃ hj vsj,
            EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz
              scr0 scr_in h0 hj vs0 vsj ∧
            (nh' = true →
              EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype htag' har' lhs' vsj.tmp_lits) ∧
            EvHeap hj hp vsj R mj) ?_ ?_
        · rintro _ ⟨htag', har', nh', ch', ⟨⟩⟩ mj ⟨hj, vsj, hokj, hgatej, hmj⟩
          dsimp only [Blocks.get]
          exact hJ1179 (lhs', htag', har', nh', ch', false, _, _, _, ()) mj
            ⟨hj, vsj, hokj, hgatej, fun h => absurd h (by decide), hmj⟩
        · intro J1199 hJ1199
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hr_eq : r0 = r1 := hc
                have hent : (cnfOfClauses F_cur).EntailsClause
                    (cnfClause [(lhs' ^^^ 1#32).toNat]) :=
                  ev_entails_of_eval fun α hα => by
                    have h1 := hlhs_xor α hα
                    change evalLitVal α lhs'.toNat =
                      (evalLitVal α r0.toNat != evalLitVal α r1.toNat) at h1
                    rw [hr_eq] at h1; simp only [bne_self_eq_false] at h1
                    rw [cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg, h1]; rfl
                refine ev_unit_wp Γ hUnit hok0 (ev_bv32_xor1_lt_cv hlhs'_lt) hent hm0 hQ2
                  fun ch' h' vs' m' _ _ hok' hm' => ?_
                sym => fsteps_nogrp; ftactic => exact ⟨h', vs', hok',
                  (fun h => False.elim (Bool.noConfusion h)), hm'⟩
            · ftactic =>
                refine wp_join_group (ts := [i32]) (fun (m0v, ()) mj => m0 = mj ∧
                    (m0v = r0 ∧ r0.toNat < r1.toNat ∨
                     m0v = r1 ∧ r1.toNat ≤ r0.toNat)) ?_ ?_
                · rintro _ ⟨m0v, ⟨⟩⟩ mj ⟨rfl, hm0v⟩
                  have h0_sext : (BitVec.signExtend 64
                      (0#32 : BitVec 32)).toNat < vsi0.tmp_lits.length := by
                    have : (BitVec.signExtend 64 (0#32 : BitVec 32)).toNat = 0 := by decide
                    omega
                  have hm_ts := ev_carve_heap (sub := [.tmp_lits, .scratch_buf])
                    (by decide) (by decide) hm0
                  dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hm_ts
                  rw [Std.ExtHashMap.sep_emp, htk0, hsc0] at hm_ts
                  dsimp only [Blocks.get]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group (ts := [i32]) (fun (m1v, ()) mk =>
                          (m0v = r0 ∧ m1v = r1 ∨ m0v = r1 ∧ m1v = r0) ∧
                          (Eq (hi0.At hp) ⋆
                            array (t := i32) h0.tmp_lits (vsi0.tmp_lits.set 0 m0v) ⋆
                            array (t := i32) h0.scratch_buf vsi0.scratch_buf ⋆
                            (ArrSet hi0 (congEvalGateArrs.filter
                              (· ∉ [.tmp_lits, .scratch_buf])) vsi0 ⋆ R)) mk) ?_ ?_
                      · rintro _ ⟨m1v, ⟨⟩⟩ mk ⟨hpair, hmk⟩
                        have hm0v_lt : m0v.toNat < 2 * h0.cur_vars.toNat := by
                          rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
                        have hm1v_lt : m1v.toNat < 2 * h0.cur_vars.toNat := by
                          rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
                        let tmp' := (vsi0.tmp_lits.set 0 m0v).set 1 m1v
                        have htl' : tmp'.length = hi0.max_vars.toNat := by simp [tmp', htmpl0]
                        have h0_tl : 0 < tmp'.length := by omega
                        have h1_tl : 1 < tmp'.length := by omega
                        have h0_s : tmp'[0]'h0_tl = m0v := by simp [tmp']
                        have h1_s : tmp'[1]'h1_tl = m1v := by simp [tmp']
                        have h0_g : tmp'[0]?.getD 0#32 = m0v := by
                          rw [List.getElem?_eq_getElem h0_tl, Option.getD_some, h0_s]
                        have h1_g : tmp'[1]?.getD 0#32 = m1v := by
                          rw [List.getElem?_eq_getElem h1_tl, Option.getD_some, h1_s]
                        have htmp'_lt : ∀ k < 2,
                            (tmp'[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat := by
                          intro k hk; rcases k with _ | _ | _
                          · rw [h0_g]; exact hm0v_lt
                          · rw [h1_g]; exact hm1v_lt
                          · omega
                        have hev' : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
                            evalLitVal α lhs'.toNat =
                              xorEvalList α ((tmp'.take 2).map BitVec.toNat) := fun α hα => by
                          rw [t2_take_two tmp' h0_tl h1_tl, h0_s, h1_s, List.map_cons,
                            List.map_singleton, xorEvalList_pair, hlhs_xor α hα]
                          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                          · rfl
                          · cases evalLitVal α r0.toNat <;> cases evalLitVal α r1.toNat <;> rfl
                        have hcap5 := t2_gn5_le_cap hstr0 hok0
                        have hg0_lt : g.toNat < vsi0.scratch_buf.length := by omega
                        have hg1_lt : (g + 1#64).toNat < vsi0.scratch_buf.length := by bv_omega
                        have hg2_lt : (g + 2#64).toNat < vsi0.scratch_buf.length := by bv_omega
                        have hg3_lt : (g + 3#64).toNat < vsi0.scratch_buf.length := by bv_omega
                        have hg4_lt : (g + 4#64).toNat < vsi0.scratch_buf.length := by bv_omega
                        have h0_sext' : (BitVec.signExtend 64
                            (0#32 : BitVec 32)).toNat < tmp'.length := by
                          have : (BitVec.signExtend 64 (0#32 : BitVec 32)).toNat = 0 := by decide
                          omega
                        have h1_sext : (BitVec.signExtend 64
                            (1#32 : BitVec 32)).toNat < tmp'.length := by
                          have : (BitVec.signExtend 64 (1#32 : BitVec 32)).toNat = 1 := by decide
                          omega
                        dsimp only [Blocks.get]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i _m4 pk5 _ _ _ _m3 pk4 _ _ _ _m2 pk3 _ _ _ _m1 pk2 _ _ _
                              _m0 pk1 _ _ _ m_new2 pk0 _ _ hm_new2
                            subst pk5 pk4 pk3 pk2 pk1 pk0
                            rw [← htk0, ← hsc0] at hm_new2
                            let mw1 : BitVec 32 := ((1#32 <<< 28#32) ||| 0x08000000#32) ||| 2#32
                            let scr' :=
                              ((((vsi0.scratch_buf.set g.toNat lhs').set (g.toNat + 1) mw1).set
                                (g.toNat + 2) m0v).set (g.toNat + 3) m1v).set
                                (g.toNat + 4) 0xFFFFFFFF#32
                            have hm_pk : EvHeap hi0 hp ((vsi0.set .tmp_lits tmp').set
                                .scratch_buf scr') R m_new2 :=
                              t2_pack_tmp_scr (tmp' := tmp') (scr' := scr') (by
                                simp only [tmp', scr', mw1,
                                  show ((1#32 <<< 28#32) ||| 0x08000000#32) ||| 2#32 =
                                    (1 <<< 28 ||| 0x08000000 ||| 2 : BitVec 32) from by decide]
                                  at hm_new2 h0_s h1_s ⊢
                                rw [h0_s, h1_s] at hm_new2
                                framecalc using hm_new2)
                            have hok_t := evCoreOk_tmp hok0 htl'
                            have hxor_m : XorListGateDef (cnfOfClauses F_cur) lhs'.toNat
                                [m0v.toNat, m1v.toNat] := fun α hα => by
                              have h := hev' α hα
                              rwa [t2_take_two tmp' h0_tl h1_tl, h0_s, h1_s, List.map_cons,
                                List.map_singleton] at h
                            have hgat' : CongGateAt maxA F_cur hi0.cur_vars.toNat scr'
                                g_len g.toNat :=
                              t2_congGateAt_bin (by rw [hscr_len0]; exact hcap5.2) hcap5.1
                                (by omega) (hcv_eq.symm ▸ h2_cv) h2_max (hcv_eq ▸ hlhs'_lt)
                                (hcv_eq ▸ hm0v_lt) (hcv_eq ▸ hm1v_lt) (Or.inr (by decide))
                                (by decide) (by decide) (Or.inr ⟨by decide, hxor_m⟩)
                            have hok' := t2_evCoreOk_rewrite_5 hstr0 hok_t hcap5.2 (by decide)
                              (by decide) hgat'
                            have htmp_fin : ((vsi0.set .tmp_lits tmp').set
                                .scratch_buf scr').tmp_lits = tmp' :=
                              ArrVals.get_set_ne (a := .scratch_buf) (b := .tmp_lits)
                                (vsi0.set .tmp_lits tmp') (by decide) scr'
                            have h2_bv : (2 : BitVec 32).toNat = 2 := by decide
                            exact ⟨hi0, (vsi0.set .tmp_lits tmp').set .scratch_buf scr',
                              hok', fun _ => by
                                rw [htmp_fin]
                                exact ⟨hlhs'_lt, by omega, by omega, by decide, htmp'_lt,
                                  Or.inr (Or.inr rfl), fun h => absurd h (by decide),
                                  fun _ => ⟨by decide, hev'⟩,
                                  fun h => absurd h (by decide), Or.inr (Or.inl rfl)⟩,
                              hm_pk⟩
                      · intro J1307 hJ1307
                        rename_i m_new _ _ _ hm_new
                        have h429 : (~~~1#32 : BitVec 32).toNat = 4294967294 := by decide
                        have hr0_and : r0.toNat = lc.toNat &&& 4294967294 := by
                          dsimp only [r0]; rw [BitVec.toNat_and, h429]
                        have hr1_and : r1.toNat = lt.toNat &&& 4294967294 := by
                          dsimp only [r1]; rw [BitVec.toNat_and, h429]
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hult : r0.toNat < r1.toNat := by
                                rw [hr0_and, hr1_and]; exact hc
                              refine ⟨Or.inl ⟨(hm0v.resolve_right
                                fun h => Nat.not_lt_of_le h.2 hult).1, rfl⟩, ?_⟩
                              framecalc using hm_new
                          · ftactic =>
                              have hge : r1.toNat ≤ r0.toNat := by
                                rw [hr0_and, hr1_and]; exact hc
                              refine ⟨Or.inr ⟨(hm0v.resolve_left
                                fun h => Nat.not_le_of_lt h.2 hge).1, rfl⟩, ?_⟩
                              framecalc using hm_new
                · intro J1204 hJ1204
                  have h429 : (~~~1#32 : BitVec 32).toNat = 4294967294 := by decide
                  have hr0_and : r0.toNat = lc.toNat &&& 4294967294 := by
                    dsimp only [r0]; rw [BitVec.toNat_and, h429]
                  have hr1_and : r1.toNat = lt.toNat &&& 4294967294 := by
                    dsimp only [r1]; rw [BitVec.toNat_and, h429]
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact ⟨rfl, Or.inl ⟨rfl, by rw [hr0_and, hr1_and]; exact hc⟩⟩
                    · ftactic => exact ⟨rfl, Or.inr ⟨rfl, by rw [hr0_and, hr1_and]; exact hc⟩⟩

/-! ## 2. Eight-Case ITE-to-AND2 Cascade WP (`ev_tag2_8cases_wp`) -/

private def evTag2CasesExpr {V : Ty → Type} {L : List Ty → Type}
    (h g ctrl_off ld1 ld3 : V i64) (next_ep p233_0 p116_0 ld8 lc lt le : V i32)
    (ld764 ld767 : V i8) (J1179 : L [i32, i32, i32, .bool, .bool, .bool, i32, i32, i32]) :
    Expr V L [i64] :=
  .group (sig := [[i32, .bool, i32, i32]]) (fun (_J1280, ()) =>
    .cons (fun (p0, (p1, (p2, (p3, ())))) =>
  evTag2And2NormExpr h g ctrl_off ld1 ld3 next_ep p233_0 p116_0 lc lt le p0 p2 p3 p1 J1179 )
    .nil) fun (J1280, ()) =>
  evSgn0 .sgt ld764 fun v1284 => .jnz (.var v1284) (
  evL2 (.xor i32) (.var ld8) (.imm 1) fun v1285 =>
  evL2 (.xor i32) (.var lc) (.imm 1) fun v1286 =>
  evL2 (.xor i32) (.var le) (.imm 1) fun v1287 =>
  .jump J1280 (.var v1285, (.imm true, (.var v1286, (.var v1287, ())))) ) (
  .group (sig := [[i32, .bool, i32, i32]]) (fun (_J1285, ()) =>
    .cons (fun (p0, (p1, (p2, (p3, ())))) =>
  .jump J1280 (.var p0, (.var p1, (.var p2, (.var p3, ())))) ) .nil) fun (J1285, ()) =>
  evSgn0 .slt ld764 fun v1289 => .jnz (.var v1289) (
  evL2 (.xor i32) (.var lc) (.imm 1) fun v1290 =>
  .jump J1285 (.var ld8, (.imm true, (.var v1290, (.var le, ())))) ) (
  .group (sig := [[i32, .bool, i32, i32]]) (fun (_J1290, ()) =>
    .cons (fun (p0, (p1, (p2, (p3, ())))) =>
  .jump J1285 (.var p0, (.var p1, (.var p2, (.var p3, ())))) ) .nil) fun (J1290, ()) =>
  evSgn0 .sgt ld767 fun v1294 => .jnz (.var v1294) (
  evL2 (.xor i32) (.var ld8) (.imm 1) fun v1295 =>
  evL2 (.xor i32) (.var lt) (.imm 1) fun v1296 =>
  .jump J1290 (.var v1295, (.imm true, (.var lc, (.var v1296, ())))) ) (
  .group (sig := [[i32, .bool, i32, i32]]) (fun (_J1295, ()) =>
    .cons (fun (p0, (p1, (p2, (p3, ())))) =>
  .jump J1290 (.var p0, (.var p1, (.var p2, (.var p3, ())))) ) .nil) fun (J1295, ()) =>
  evSgn0 .slt ld767 fun v1299 => .jnz (.var v1299) (
  .jump J1295 (.var ld8, (.imm true, (.var lc, (.var lt, ())))) ) (
  .group (sig := [[i32, .bool, i32, i32]]) (fun (_J1300, ()) =>
    .cons (fun (p0, (p1, (p2, (p3, ())))) =>
  .jump J1295 (.var p0, (.var p1, (.var p2, (.var p3, ())))) ) .nil) fun (J1300, ()) =>
  evCmp32 .eq (.var lc) (.var lt) fun v1301 => .jnz (.var v1301) (
  evL2 (.xor i32) (.var ld8) (.imm 1) fun v1302 =>
  evL2 (.xor i32) (.var lc) (.imm 1) fun v1303 =>
  evL2 (.xor i32) (.var le) (.imm 1) fun v1304 =>
  .jump J1300 (.var v1302, (.imm true, (.var v1303, (.var v1304, ())))) ) (
  .group (sig := [[i32, .bool, i32, i32]]) (fun (_J1302, ()) =>
    .cons (fun (p0, (p1, (p2, (p3, ())))) =>
  .jump J1300 (.var p0, (.var p1, (.var p2, (.var p3, ())))) ) .nil) fun (J1302, ()) =>
  evL2 (.xor i32) (.var lt) (.imm 1) fun v1303 =>
  evCmp32 .eq (.var lc) (.var v1303) fun v1304 => .jnz (.var v1304) (
  evL2 (.xor i32) (.var lc) (.imm 1) fun v1305 =>
  .jump J1302 (.var ld8, (.imm true, (.var v1305, (.var le, ())))) ) (
  .group (sig := [[i32, .bool, i32, i32]]) (fun (_J1305, ()) =>
    .cons (fun (p0, (p1, (p2, (p3, ())))) =>
  .jump J1302 (.var p0, (.var p1, (.var p2, (.var p3, ())))) ) .nil) fun (J1305, ()) =>
  evL2 (.xor i32) (.var le) (.imm 1) fun v1306 =>
  evCmp32 .eq (.var lc) (.var v1306) fun v1307 => .jnz (.var v1307) (
  evL2 (.xor i32) (.var ld8) (.imm 1) fun v1308 =>
  evL2 (.xor i32) (.var lt) (.imm 1) fun v1309 =>
  .jump J1305 (.var v1308, (.imm true, (.var lc, (.var v1309, ())))) ) (
  .group (sig := [[.bool, i32, i32]]) (fun (_J1308, ()) => .cons (fun (p0, (p1, (p2, ()))) =>
  .jump J1305 (.var ld8, (.var p0, (.var p1, (.var p2, ())))) ) .nil) fun (J1308, ()) =>
  evCmp32 .eq (.var lc) (.var le) fun v1309 => .jnz (.var v1309) (
  .jump J1308 (.imm true, (.var lc, (.var lt, ()))) ) (
  .jump J1308 (.imm false, (.imm 0, (.imm 0, ()))) ) ) ) ) ) ) ) )

private theorem ev_tag2_8cases_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp g ctrl64 : BitVec 64} {m0 : Mem 64}
    {next_ep arity gtype lhs lc lt le mword : BitVec 32} {vt ve : BitVec 8}
    {J1179 : Cont [i32, i32, i32, .bool, .bool, .bool, i32, i32, i32]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_n : g.toNat = g_n) (hctrl : ctrl64.toNat = ctrl_off)
    (hmw : vsi0.scratch_buf[g_n + 1]? = some mword)
    (htag2 : (mword >>> 28).toNat = 2) (hmw_ar3 : congGateArity mword = 3)
    (hmw_str3 : congGateStride mword = 3)
    (hstr0 : congGateStride (scr0[g_n + 1]?.getD 0#32) = 3)
    (hgtype : gtype = 2#32) (har3 : arity = 3#32)
    (har_cv : arity.toNat ≤ h0.cur_vars.toNat) (har_max : arity.toNat ≤ maxA)
    (hlhs_lt : lhs.toNat < 2 * h0.cur_vars.toNat)
    (hlc_lt : lc.toNat < 2 * h0.cur_vars.toNat)
    (hlt_lt : lt.toNat < 2 * h0.cur_vars.toNat)
    (hle_lt : le.toNat < 2 * h0.cur_vars.toNat)
    (hvt : vt = vsi0.values[lt.toNat]?.getD 0#8)
    (hve : ve = vsi0.values[le.toNat]?.getD 0#8)
    (hite : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α → evalLitVal α lhs.toNat =
      if evalLitVal α lc.toNat then evalLitVal α lt.toNat else evalLitVal α le.toNat)
    (hdom_all : ∀ l < 2 * h0.cur_vars.toNat, vsi0.values[l]?.getD 0#8 = 0#8 ∨
      vsi0.values[l]?.getD 0#8 = 1#8 ∨ vsi0.values[l]?.getD 0#8 = 0xFF#8)
    (hev1_all : ∀ l < 2 * h0.cur_vars.toNat, vsi0.values[l]?.getD 0#8 = 1#8 →
      ∀ α, (cnfOfClauses F_cur).Sat α → evalLitVal α l = true)
    (hevff_all : ∀ l < 2 * h0.cur_vars.toNat, vsi0.values[l]?.getD 0#8 = 0xFF#8 →
      ∀ α, (cnfOfClauses F_cur).Sat α → evalLitVal α l = false)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hi0 vs0 vsi0)
    (hm0 : EvHeap hi0 hp vsi0 R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ1179 : ∀ xs mj,
      T2Mid maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 vs0 hp gtype R
        xs mj → J1179 xs mj) :
    wp Γ Q X (evTag2CasesExpr hp g ctrl64 h0.scratch_buf h0.tmp_lits
      next_ep arity gtype lhs lc lt le vt ve J1179) m0 := by
  subst hvt hve hg_n hctrl
  have h8 := t2_ite_8cases_ok hdom_all hev1_all hevff_all hlt_lt hle_lt hite
  unfold evTag2CasesExpr
  refine wp_join_group (ts := [i32, .bool, i32, i32])
    (T2And2P h0.cur_vars.toNat F_cur lhs m0) ?_ ?_
  · rintro _ ⟨lhs', is_and2, a0, a1, ⟨⟩⟩ m82 ⟨rfl, hlhs_f, hand2⟩
    dsimp only [Blocks.get]
    exact ev_tag2_and2_norm_wp Γ hUnit hEquiv rfl rfl hmw htag2 hmw_ar3 hmw_str3 hstr0 hgtype
      har3 har_cv har_max hlhs_lt hlc_lt hlt_lt hle_lt hite hlhs_f hand2 hok0 hm0 hQ2 hJ1179
  · intro J1280 hJ1280
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact ⟨rfl, fun h => False.elim (Bool.noConfusion h),
            fun _ => ⟨ev_bv32_xor1_lt_cv hlhs_lt, ev_bv32_xor1_lt_cv hlc_lt,
              ev_bv32_xor1_lt_cv hle_lt, h8.1 hc⟩⟩
      · ftactic =>
          refine wp_join_group (ts := [i32, .bool, i32, i32])
            (T2And2P h0.cur_vars.toNat F_cur lhs m0) ?_ ?_
          · rintro _ ⟨p1, p2, p3, p4, ⟨⟩⟩ m' h
            dsimp only [Blocks.get]; exact hJ1280 (p1, p2, p3, p4, ()) m' h
          · intro J1285 hJ1285
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact ⟨rfl, fun h => False.elim (Bool.noConfusion h),
                    fun _ => ⟨hlhs_lt, ev_bv32_xor1_lt_cv hlc_lt, hle_lt, h8.2.1 hc⟩⟩
              · ftactic =>
                  refine wp_join_group (ts := [i32, .bool, i32, i32])
                    (T2And2P h0.cur_vars.toNat F_cur lhs m0) ?_ ?_
                  · rintro _ ⟨p1, p2, p3, p4, ⟨⟩⟩ m' h
                    dsimp only [Blocks.get]; exact hJ1285 (p1, p2, p3, p4, ()) m' h
                  · intro J1290 hJ1290
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact ⟨rfl, fun h => False.elim (Bool.noConfusion h),
                            fun _ => ⟨ev_bv32_xor1_lt_cv hlhs_lt, hlc_lt,
                              ev_bv32_xor1_lt_cv hlt_lt, h8.2.2.1 hc⟩⟩
                      · ftactic =>
                          refine wp_join_group (ts := [i32, .bool, i32, i32])
                            (T2And2P h0.cur_vars.toNat F_cur lhs m0) ?_ ?_
                          · rintro _ ⟨p1, p2, p3, p4, ⟨⟩⟩ m' h
                            dsimp only [Blocks.get]; exact hJ1290 (p1, p2, p3, p4, ()) m' h
                          · intro J1295 hJ1295
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact ⟨rfl, fun h => False.elim (Bool.noConfusion h),
                                    fun _ => ⟨hlhs_lt, hlc_lt, hlt_lt, h8.2.2.2.1 hc⟩⟩
                              · ftactic =>
                                  refine wp_join_group (ts := [i32, .bool, i32, i32])
                                    (T2And2P h0.cur_vars.toNat F_cur lhs m0) ?_ ?_
                                  · rintro _ ⟨p1, p2, p3, p4, ⟨⟩⟩ m' h
                                    dsimp only [Blocks.get]; exact hJ1295 (p1, p2, p3, p4, ()) m' h
                                  · intro J1300 hJ1300
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          exact ⟨rfl, fun h => False.elim (Bool.noConfusion h),
                                            fun _ => ⟨ev_bv32_xor1_lt_cv hlhs_lt,
                                              ev_bv32_xor1_lt_cv hlc_lt,
                                              ev_bv32_xor1_lt_cv hle_lt, h8.2.2.2.2.1 hc⟩⟩
                                      · ftactic =>
                                          refine wp_join_group (ts := [i32, .bool, i32, i32])
                                            (T2And2P h0.cur_vars.toNat F_cur lhs m0) ?_ ?_
                                          · rintro _ ⟨p1, p2, p3, p4, ⟨⟩⟩ m' h
                                            dsimp only [Blocks.get]
                                            exact hJ1300 (p1, p2, p3, p4, ()) m' h
                                          · intro J1302 hJ1302
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  exact ⟨rfl,
                                                    fun h => False.elim (Bool.noConfusion h),
                                                    fun _ => ⟨hlhs_lt, ev_bv32_xor1_lt_cv hlc_lt,
                                                      hle_lt, h8.2.2.2.2.2.1 hc⟩⟩
                                              · ftactic =>
                                                  refine wp_join_group
                                                    (ts := [i32, .bool, i32, i32])
                                                    (T2And2P h0.cur_vars.toNat F_cur lhs m0) ?_ ?_
                                                  · rintro _ ⟨p1, p2, p3, p4, ⟨⟩⟩ m' h
                                                    dsimp only [Blocks.get]
                                                    exact hJ1302 (p1, p2, p3, p4, ()) m' h
                                                  · intro J1305 hJ1305
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          exact ⟨rfl,
                                                            fun h =>
                                                              False.elim (Bool.noConfusion h),
                                                            fun _ => ⟨ev_bv32_xor1_lt_cv hlhs_lt,
                                                              hlc_lt, ev_bv32_xor1_lt_cv hlt_lt,
                                                              h8.2.2.2.2.2.2.1 hc⟩⟩
                                                      · ftactic =>
                                                          refine wp_join_group
                                                            (ts := [.bool, i32, i32])
                                                            (fun x m' => T2And2P h0.cur_vars.toNat
                                                              F_cur lhs m0
                                                              (lhs, x.1, x.2.1, x.2.2.1, ()) m')
                                                            ?_ ?_
                                                          · rintro _ ⟨p1, p2, p3, ⟨⟩⟩ m' h
                                                            dsimp only [Blocks.get]
                                                            exact hJ1305 (lhs, p1, p2, p3, ()) m' h
                                                          · intro J1308 hJ1308
                                                            sym =>
                                                              fsteps_nogrp
                                                              · ftactic =>
                                                                  exact ⟨rfl,
                                                                    fun h => False.elim
                                                                      (Bool.noConfusion h),
                                                                    fun _ => ⟨hlhs_lt, hlc_lt,
                                                                      hlt_lt,
                                                                      h8.2.2.2.2.2.2.2 hc⟩⟩
                                                              · ftactic =>
                                                                  exact ⟨rfl, fun _ => rfl,
                                                                    fun h => False.elim
                                                                      (Bool.noConfusion h)⟩

/-! ## 3. Main V2 ITE-Gate WP Theorem (`ev_tag2_body_wp`, `ev_tag2_wp`) -/

private theorem ev_tag2_body_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp g ctrl64 : BitVec 64} {m0 : Mem 64}
    {next_ep arity gtype lhs lc lt le mword : BitVec 32}
    {J644 : Cont [i32, i32, i32, .bool, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_n : g.toNat = g_n) (hctrl : ctrl64.toNat = ctrl_off)
    (hgtype : gtype = 2#32) (har3 : arity = 3#32)
    (hmw : vsi0.scratch_buf[g_n + 1]? = some mword)
    (htag2 : (mword >>> 28).toNat = 2) (hmw_ar3 : congGateArity mword = 3)
    (hmw_str3 : congGateStride mword = 3)
    (hstr0 : congGateStride (scr0[g_n + 1]?.getD 0#32) = 3)
    (har_cv : arity.toNat ≤ h0.cur_vars.toNat) (har_max : arity.toNat ≤ maxA)
    (hlhs_lt : lhs.toNat < 2 * h0.cur_vars.toNat)
    (hlc_lt : lc.toNat < 2 * h0.cur_vars.toNat)
    (hlt_lt : lt.toNat < 2 * h0.cur_vars.toNat)
    (hle_lt : le.toNat < 2 * h0.cur_vars.toNat)
    (hite : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α → evalLitVal α lhs.toNat =
      if evalLitVal α lc.toNat then evalLitVal α lt.toNat else evalLitVal α le.toNat)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hi0 vs0 vsi0)
    (hm0 : EvHeap hi0 hp vsi0 R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ644 : ∀ xs mj,
      T2Out maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 vs0 hp gtype R
        xs mj → J644 xs mj) :
    wp Γ Q X (
      evLd8 (h0.values) lc fun ld761 =>
      evLd8 (h0.values) lt fun ld764 =>
      evLd8 (h0.values) le fun ld767 =>
      .group (sig := [[i32, i32, i32, .bool, .bool, .bool, i32, i32, i32]]) (fun (_J768, ()) =>
        .cons (fun (q0, (q1, (q2, (q3, (q4, (q5, (_q6, (_q7, (_q8, ()))))))))) =>
      .jump J644 (.var q0, (.var q1, (.var q2, (.var q3, (.var q4, (.var q5, ())))))) ) .nil)
        fun (J768, ()) =>
      evSgn0 .ne ld761 fun v772 => .jnz (.var v772) (
      .group (sig := [[i32]]) (fun (_J773, ()) => .cons (fun (p773, ()) =>
      evEquivExpr hp ctrl64 lhs p773 next_ep (.imm false) fun p875 =>
      .jump J768 (.var lhs, (.var gtype, (.var arity, (.imm false, (.var p875,
        (.imm false, (.var lc, (.var lt, (.var le, ()))))))))) ) .nil) fun (J773, ()) =>
      evSgn0 .sgt ld761 fun v777 =>
      .jnz (.var v777) (.jump J773 (.var lt, ())) (.jump J773 (.var le, ())) ) (
      .group (sig := [[i32, i32, i32, .bool, .bool, .bool, i32, i32, i32]]) (fun (_J773, ()) =>
        .cons (fun (r0, (r1, (r2, (r3, (r4, (r5, (r6, (r7, (r8, ()))))))))) =>
      .jump J768 (.var r0, (.var r1, (.var r2, (.var r3, (.var r4, (.var r5,
        (.var r6, (.var r7, (.var r8, ()))))))))) ) .nil) fun (J773, ()) =>
      evCmp32 .eq (.var lt) (.var le) fun v774 => .jnz (.var v774) (
      evEquivExpr hp ctrl64 lhs lt next_ep (.imm false) fun p777 =>
      .jump J773 (.var lhs, (.var gtype, (.var arity, (.imm false, (.var p777,
        (.imm false, (.var lc, (.var lt, (.var le, ()))))))))) ) (
      .group (sig := [[i32, i32, i32, .bool, .bool, .bool, i32, i32, i32]]) (fun (_J775, ()) =>
        .cons (fun (s0, (s1, (s2, (s3, (s4, (s5, (s6, (s7, (s8, ()))))))))) =>
      .jump J773 (.var s0, (.var s1, (.var s2, (.var s3, (.var s4, (.var s5,
        (.var s6, (.var s7, (.var s8, ()))))))))) ) .nil) fun (J775, ()) =>
      .group (sig := [[]]) (fun (_J776, ()) => .cons (fun () =>
      .group (sig := [[i32, i32, i32, .bool, .bool, .bool, i32, i32, i32]]) (fun (_J876, ()) =>
        .cons (fun (t0, (t1, (t2, (t3, (t4, (t5, (t6, (t7, (t8, ()))))))))) =>
      .jump J775 (.var t0, (.var t1, (.var t2, (.var t3, (.var t4, (.var t5,
        (.var t6, (.var t7, (.var t8, ()))))))))) ) .nil) fun (J876, ()) =>
      .group (sig := [[]]) (fun (_J877, ()) => .cons (fun () =>
      .group (sig := [[i32, i32, i32, .bool, .bool, .bool, i32, i32, i32]]) (fun (_J977, ()) =>
        .cons (fun (u0, (u1, (u2, (u3, (u4, (u5, (u6, (u7, (u8, ()))))))))) =>
      .jump J876 (.var u0, (.var u1, (.var u2, (.var u3, (.var u4, (.var u5,
        (.var u6, (.var u7, (.var u8, ()))))))))) ) .nil) fun (J977, ()) =>
      .group (sig := [[]]) (fun (_J978, ()) => .cons (fun () =>
      .group (sig := [[i32, i32, i32, .bool, .bool, .bool, i32, i32, i32]]) (fun (_J1078, ()) =>
        .cons (fun (w0, (w1, (w2, (w3, (w4, (w5, (w6, (w7, (w8, ()))))))))) =>
      .jump J977 (.var w0, (.var w1, (.var w2, (.var w3, (.var w4, (.var w5,
        (.var w6, (.var w7, (.var w8, ()))))))))) ) .nil) fun (J1078, ()) =>
      .group (sig := [[]]) (fun (_J1079, ()) => .cons (fun () =>
      .group (sig := [[i32, i32, i32, .bool, .bool, .bool, i32, i32, i32]]) (fun (_J1179, ()) =>
        .cons (fun (x0, (x1, (x2, (x3, (x4, (x5, (x6, (x7, (x8, ()))))))))) =>
      .jump J1078 (.var x0, (.var x1, (.var x2, (.var x3, (.var x4, (.var x5,
        (.var x6, (.var x7, (.var x8, ()))))))))) ) .nil) fun (J1179, ()) =>
      .group (sig := [[]]) (fun (_J1180, ()) => .cons (fun () =>
      evTag2CasesExpr hp g ctrl64 h0.scratch_buf h0.tmp_lits next_ep arity gtype lhs lc lt le
        ld764 ld767 J1179 ) .nil) fun (J1180, ()) =>
      evTag2Case7Expr hp g h0.scratch_buf h0.tmp_lits next_ep arity gtype lhs lc lt le
        ld764 ld767 J1179 J1180 ) .nil) fun (J1079, ()) =>
      evSgn0 .slt ld764 fun v1083 => .jnz (.var v1083) (
      evSgn0 .slt ld767 fun v1087 => .jnz (.var v1087) (
      evL2 (.xor i32) (.var lhs) (.imm 1) fun v1088 =>
      evUnitExpr hp v1088 next_ep (.imm false) fun p1091 =>
      .jump J1078 (.var lhs, (.var gtype, (.var arity, (.imm false, (.var p1091,
        (.imm false, (.var lc, (.var lt, (.var le, ()))))))))) ) (.jump J1079 ()) )
        (.jump J1079 ()) ) .nil) fun (J978, ()) =>
      evSgn0 .sgt ld764 fun v982 => .jnz (.var v982) (
      evSgn0 .sgt ld767 fun v986 => .jnz (.var v986) (
      evUnitExpr hp lhs next_ep (.imm false) fun p989 =>
      .jump J977 (.var lhs, (.var gtype, (.var arity, (.imm false, (.var p989,
        (.imm false, (.var lc, (.var lt, (.var le, ()))))))))) ) (.jump J978 ()) )
        (.jump J978 ()) ) .nil) fun (J877, ()) =>
      evSgn0 .slt ld764 fun v881 => .jnz (.var v881) (
      evSgn0 .sgt ld767 fun v885 => .jnz (.var v885) (
      evL2 (.xor i32) (.var lc) (.imm 1) fun v886 =>
      evEquivExpr hp ctrl64 lhs v886 next_ep (.imm false) fun p889 =>
      .jump J876 (.var lhs, (.var gtype, (.var arity, (.imm false, (.var p889,
        (.imm false, (.var lc, (.var lt, (.var le, ()))))))))) ) (.jump J877 ()) )
        (.jump J877 ()) ) .nil) fun (J776, ()) =>
      evSgn0 .sgt ld764 fun v780 => .jnz (.var v780) (
      evSgn0 .slt ld767 fun v784 => .jnz (.var v784) (
      evEquivExpr hp ctrl64 lhs lc next_ep (.imm false) fun p787 =>
      .jump J775 (.var lhs, (.var gtype, (.var arity, (.imm false, (.var p787,
        (.imm false, (.var lc, (.var lt, (.var le, ()))))))))) ) (.jump J776 ()) )
        (.jump J776 ()) ) ) ) m0 := by
  subst hg_n hctrl
  have hmx := hok0.1.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hcv_eq : hi0.cur_vars.toNat = h0.cur_vars.toNat := congrArg BitVec.toNat hok0.1.hdr.cur_vars
  have hcv_le : h0.cur_vars.toNat ≤ hi0.max_vars.toNat := hcv_eq ▸ hok0.1.core.bounds.cur_vars_le
  have htmpl0 : vsi0.tmp_lits.length = hi0.max_vars.toNat := hok0.1.arr_lens .tmp_lits (by decide)
  have hvlen0 : vsi0.values.length = 2 * hi0.max_vars.toNat := hok0.1.arr_lens .values (by decide)
  have htk0 : hi0.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hok0.1.hdr.cfg
  have hvl0 : hi0.values = h0.values := congrArg FullHdrCfg.values hok0.1.hdr.cfg
  change hi0.tmp_lits = h0.tmp_lits at htk0
  change hi0.values = h0.values at hvl0
  have har_n : arity.toNat = 3 := by rw [har3]; decide
  have h3_tmp : 3 ≤ vsi0.tmp_lits.length := by omega
  let P_mid := T2Mid maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off ht_sz scr0 scr_in
    h0 vs0 hp gtype R
  have hvs0 := cg_congValsSound_of_core hok0.1.core.witness hok0.1.core.cur_level_zero
  have hdom_all : ∀ l < 2 * h0.cur_vars.toNat, vsi0.values[l]?.getD 0#8 = 0#8 ∨
      vsi0.values[l]?.getD 0#8 = 1#8 ∨ vsi0.values[l]?.getD 0#8 = 0xFF#8 :=
    fun l hl => hvs0.domain l (hcv_eq.symm ▸ hl)
  have hev1_all : ∀ l < 2 * h0.cur_vars.toNat, vsi0.values[l]?.getD 0#8 = 1#8 →
      ∀ α, (cnfOfClauses F_cur).Sat α → evalLitVal α l = true := fun l hl hv _ hα =>
    cg_entails_eval_true (hvs0.true_sound l (hcv_eq.symm ▸ hl) hv) hα
  have hevff_all : ∀ l < 2 * h0.cur_vars.toNat,
      vsi0.values[l]?.getD 0#8 = 0xFF#8 →
      ∀ α, (cnfOfClauses F_cur).Sat α → evalLitVal α l = false := fun l hl hv _ hα =>
    cg_entails_neg_eval_false (hvs0.false_sound l (hcv_eq.symm ▸ hl) hv) hα
  have hlc_v : lc.toNat < vsi0.values.length := by omega
  have hlt_v : lt.toNat < vsi0.values.length := by omega
  have hle_v : le.toNat < vsi0.values.length := by omega
  have hlc_z : (BitVec.setWidth 64 lc).toNat < vsi0.values.length := by bv_omega
  have hlt_z : (BitVec.setWidth 64 lt).toNat < vsi0.values.length := by bv_omega
  have hle_z : (BitVec.setWidth 64 le).toNat < vsi0.values.length := by bv_omega
  have hm_tv := ev_carve_heap (sub := [.tmp_lits, .values]) (by decide) (by decide) hm0
  dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hm_tv
  rw [Std.ExtHashMap.sep_emp, htk0, hvl0] at hm_tv
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [← htk0, ← hvl0] at hm_tv
      have hm_p : EvHeap hi0 hp vsi0 R m0 := t2_pack_tl_vals (m := m0) (by framecalc using hm_tv)
      clear hm_tv
      refine wp_join_group P_mid ?_ ?_
      · rintro _ ⟨lhs', htag', har', nh', ch', irw, _, _, _, ⟨⟩⟩ mj h
        exact hJ644 (lhs', htag', har', nh', ch', irw, ()) mj h
      · intro J768 hJ768
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hvc_ne0 : vsi0.values[lc.toNat]?.getD 0#8 ≠ 0#8 := by
                have hdom := hdom_all lc.toNat hlc_lt
                rw [List.getElem?_eq_getElem hlc_v, Option.getD_some] at hdom ⊢
                exact t2_ne0_of_sext hdom (by simpa using hc)
              refine wp_join_group (ts := [i32])
                (fun (br, ()) mbr => mbr = m0 ∧ br.toNat < 2 * h0.cur_vars.toNat ∧
                  LitEquiv (cnfOfClauses F_cur) lhs.toNat br.toNat) ?_ ?_
              · rintro _ ⟨br, ⟨⟩⟩ mbr ⟨rfl, hbr_lt, heqv⟩
                rw [Blocks.get_here]
                refine ev_equiv_wp Γ hEquiv rfl hok0 hlhs_lt hbr_lt heqv hm_p hQ2
                  fun ch' h' vs' m' _ _ hok' hm' => ?_
                sym => fsteps_nogrp; ftactic => exact ⟨h', vs', hok',
                  (fun h => False.elim (Bool.noConfusion h)),
                  (fun h => False.elim (Bool.noConfusion h)), hm'⟩
              · intro J773 hJ773
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hc1_g : vsi0.values[lc.toNat]?.getD 0#8 = 1#8 := by
                        have hdom := hdom_all lc.toNat hlc_lt
                        rw [List.getElem?_eq_getElem hlc_v, Option.getD_some] at hdom ⊢
                        exact t2_eq1_of_sgt0 hdom (by simpa using hc)
                      have hc1 := hev1_all lc.toNat hlc_lt hc1_g
                      exact ⟨rfl, hlt_lt, ev_litEquiv_of_eval fun α hα => by
                        rw [hite α hα, hc1 α hα]; rfl⟩
                  · ftactic =>
                      have hnsgt : ¬ (0#32 : BitVec 32).slt
                          ((vsi0.values[lc.toNat]?.getD 0#8).signExtend 32) = true := by
                        intro h; rw [List.getElem?_eq_getElem hlc_v, Option.getD_some] at h
                        have hc' : (0#32 : BitVec 32).slt
                            ((vsi0.values[lc.toNat]'hlc_v).signExtend 32) = false := by
                          simpa using hc
                        rw [h] at hc'; cases hc'
                      have hcff := hevff_all lc.toNat hlc_lt
                        (t2_ne0_not_sgt0_eqff (hdom_all lc.toNat hlc_lt) hvc_ne0 hnsgt)
                      exact ⟨rfl, hle_lt, ev_litEquiv_of_eval fun α hα => by
                        rw [hite α hα, hcff α hα]; rfl⟩
          · ftactic =>
              refine wp_join_group P_mid ?_ ?_
              · rintro _ ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, ⟨⟩⟩ mj h
                exact hJ768 (p0, p1, p2, p3, p4, p5, p6, p7, p8, ()) mj h
              · intro J773 hJ773
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have heq_te : lt = le := hc
                      have heqv : LitEquiv (cnfOfClauses F_cur) lhs.toNat lt.toNat :=
                        ev_litEquiv_of_eval fun α hα => by
                          rw [hite α hα, heq_te]; cases evalLitVal α lc.toNat <;> rfl
                      refine ev_equiv_wp Γ hEquiv rfl hok0 hlhs_lt hlt_lt heqv hm_p hQ2
                        fun ch' h' vs' m' _ _ hok' hm' => ?_
                      sym => fsteps_nogrp; ftactic => exact ⟨h', vs', hok',
                        (fun h => False.elim (Bool.noConfusion h)),
                        (fun h => False.elim (Bool.noConfusion h)), hm'⟩
                  · ftactic =>
                      refine wp_join_group P_mid ?_ ?_
                      · rintro _ ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, ⟨⟩⟩ mj h
                        exact hJ773 (p0, p1, p2, p3, p4, p5, p6, p7, p8, ()) mj h
                      · intro J775 hJ775
                        refine wp_join_group (ts := []) (fun () m73 => m0 = m73) ?_ ?_
                        · rintro _ ⟨⟩ m73 rfl
                          dsimp only [Blocks.get]
                          refine wp_join_group P_mid ?_ ?_
                          · rintro _ ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, ⟨⟩⟩ mj h
                            exact hJ775 (p0, p1, p2, p3, p4, p5, p6, p7, p8, ()) mj h
                          · intro J876 hJ876
                            refine wp_join_group (ts := []) (fun () m75 => m0 = m75) ?_ ?_
                            · rintro _ ⟨⟩ m75 rfl
                              dsimp only [Blocks.get]
                              refine wp_join_group P_mid ?_ ?_
                              · rintro _ ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, ⟨⟩⟩ mj h
                                exact hJ876 (p0, p1, p2, p3, p4, p5, p6, p7, p8, ()) mj h
                              · intro J977 hJ977
                                refine wp_join_group (ts := []) (fun () m77 => m0 = m77) ?_ ?_
                                · rintro _ ⟨⟩ m77 rfl
                                  dsimp only [Blocks.get]
                                  refine wp_join_group P_mid ?_ ?_
                                  · rintro _ ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, ⟨⟩⟩ mj h
                                    exact hJ977 (p0, p1, p2, p3, p4, p5, p6, p7, p8, ()) mj h
                                  · intro J1078 hJ1078
                                    refine wp_join_group (ts := []) (fun () m79 => m0 = m79) ?_ ?_
                                    · rintro _ ⟨⟩ m79 rfl
                                      dsimp only [Blocks.get]
                                      refine wp_join_group P_mid ?_ ?_
                                      · rintro _ ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, ⟨⟩⟩ mj h
                                        exact hJ1078 (p0, p1, p2, p3, p4, p5, p6, p7, p8, ()) mj h
                                      · intro J1179 hJ1179
                                        refine wp_join_group (ts := [])
                                          (fun () m81 => m0 = m81) ?_ ?_
                                        · rintro _ ⟨⟩ m81 rfl
                                          dsimp only [Blocks.get]
                                          exact ev_tag2_8cases_wp Γ hUnit hEquiv rfl rfl hmw htag2
                                            hmw_ar3 hmw_str3 hstr0 hgtype har3 har_cv har_max
                                            hlhs_lt hlc_lt hlt_lt hle_lt
                                            (by
                                              rw [List.getElem?_eq_getElem hlt_v, Option.getD_some])
                                            (by
                                              rw [List.getElem?_eq_getElem hle_v, Option.getD_some])
                                            hite hdom_all hev1_all hevff_all hok0 hm_p hQ2 hJ1179
                                        · intro J1180 hJ1180
                                          exact ev_tag2_case7_wp Γ hUnit rfl hstr0 h3_tmp (by omega)
                                            (by omega) hlhs_lt hlc_lt hlt_lt hite hok0 hm_p hQ2
                                            hJ1179 (hJ1180 () m0 rfl)
                                    · intro J1079 hJ1079
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have htf : vsi0.values[lt.toNat]?.getD 0#8 = 0xFF#8 :=
                                              by
                                                rw [List.getElem?_eq_getElem hlt_v,
                                                  Option.getD_some]
                                                exact t2_eqff_of_slt0 (by
                                                  simpa [List.getElem?_eq_getElem hlt_v]
                                                    using hdom_all lt.toNat hlt_lt)
                                                  (by assumption)
                                            have hef : vsi0.values[le.toNat]?.getD 0#8 = 0xFF#8 :=
                                              by
                                                rw [List.getElem?_eq_getElem hle_v,
                                                  Option.getD_some]
                                                exact t2_eqff_of_slt0 (by
                                                  simpa [List.getElem?_eq_getElem hle_v]
                                                    using hdom_all le.toNat hle_lt)
                                                  (by simpa using hc)
                                            have hent : (cnfOfClauses F_cur).EntailsClause
                                                (cnfClause [(lhs ^^^ 1#32).toNat]) :=
                                              ev_entails_of_eval fun α hα => by
                                                rw [cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg,
                                                  hite α hα, hevff_all lt.toNat hlt_lt htf α hα,
                                                  hevff_all le.toNat hle_lt hef α hα]
                                                cases evalLitVal α lc.toNat <;> rfl
                                            refine ev_unit_wp Γ hUnit hok0
                                              (ev_bv32_xor1_lt_cv hlhs_lt) hent hm_p hQ2
                                              fun ch' h' vs' m' _ _ hok' hm' => ?_
                                            sym => fsteps_nogrp; ftactic => exact ⟨h', vs', hok',
                                              (fun h => False.elim (Bool.noConfusion h)),
                                              (fun h => False.elim (Bool.noConfusion h)), hm'⟩
                                        · ftactic => exact rfl
                                        · ftactic => exact rfl
                                · intro J978 hJ978
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have ht1_g : vsi0.values[lt.toNat]?.getD 0#8 = 1#8 := by
                                          rw [List.getElem?_eq_getElem hlt_v, Option.getD_some]
                                          exact t2_eq1_of_sgt0 (by
                                            simpa [List.getElem?_eq_getElem hlt_v]
                                              using hdom_all lt.toNat hlt_lt)
                                            (by assumption)
                                        have he1_g : vsi0.values[le.toNat]?.getD 0#8 = 1#8 := by
                                          rw [List.getElem?_eq_getElem hle_v, Option.getD_some]
                                          exact t2_eq1_of_sgt0 (by
                                            simpa [List.getElem?_eq_getElem hle_v]
                                              using hdom_all le.toNat hle_lt)
                                            (by simpa using hc)
                                        have hent : (cnfOfClauses F_cur).EntailsClause
                                            (cnfClause [lhs.toNat]) :=
                                          ev_entails_of_eval fun α hα => by
                                            rw [hite α hα, hev1_all lt.toNat hlt_lt ht1_g α hα,
                                              hev1_all le.toNat hle_lt he1_g α hα]
                                            cases evalLitVal α lc.toNat <;> rfl
                                        refine ev_unit_wp Γ hUnit hok0 hlhs_lt hent hm_p hQ2
                                          fun ch' h' vs' m' _ _ hok' hm' => ?_
                                        sym => fsteps_nogrp; ftactic => exact ⟨h', vs', hok',
                                          (fun h => False.elim (Bool.noConfusion h)),
                                          (fun h => False.elim (Bool.noConfusion h)), hm'⟩
                                    · ftactic => exact rfl
                                    · ftactic => exact rfl
                            · intro J877 hJ877
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have htf : vsi0.values[lt.toNat]?.getD 0#8 = 0xFF#8 := by
                                      rw [List.getElem?_eq_getElem hlt_v, Option.getD_some]
                                      exact t2_eqff_of_slt0 (by
                                        simpa [List.getElem?_eq_getElem hlt_v]
                                          using hdom_all lt.toNat hlt_lt)
                                        (by assumption)
                                    have he1_g : vsi0.values[le.toNat]?.getD 0#8 = 1#8 := by
                                      rw [List.getElem?_eq_getElem hle_v, Option.getD_some]
                                      exact t2_eq1_of_sgt0 (by
                                        simpa [List.getElem?_eq_getElem hle_v]
                                          using hdom_all le.toNat hle_lt)
                                        (by simpa using hc)
                                    have heqv : LitEquiv (cnfOfClauses F_cur)
                                        lhs.toNat (lc ^^^ 1#32).toNat :=
                                      ev_litEquiv_of_eval fun α hα => by
                                        rw [hite α hα, hevff_all lt.toNat hlt_lt htf α hα,
                                          hev1_all le.toNat hle_lt he1_g α hα,
                                          cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg]
                                        cases evalLitVal α lc.toNat <;> rfl
                                    refine ev_equiv_wp Γ hEquiv rfl hok0 hlhs_lt
                                      (ev_bv32_xor1_lt_cv hlc_lt) heqv hm_p hQ2
                                      fun ch' h' vs' m' _ _ hok' hm' => ?_
                                    sym => fsteps_nogrp; ftactic => exact ⟨h', vs', hok',
                                      (fun h => False.elim (Bool.noConfusion h)),
                                      (fun h => False.elim (Bool.noConfusion h)), hm'⟩
                                · ftactic => exact rfl
                                · ftactic => exact rfl
                        · intro J776 hJ776
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have ht1_g : vsi0.values[lt.toNat]?.getD 0#8 = 1#8 := by
                                  rw [List.getElem?_eq_getElem hlt_v, Option.getD_some]
                                  exact t2_eq1_of_sgt0 (by
                                    simpa [List.getElem?_eq_getElem hlt_v]
                                      using hdom_all lt.toNat hlt_lt)
                                    (by assumption)
                                have hef : vsi0.values[le.toNat]?.getD 0#8 = 0xFF#8 := by
                                  rw [List.getElem?_eq_getElem hle_v, Option.getD_some]
                                  exact t2_eqff_of_slt0 (by
                                    simpa [List.getElem?_eq_getElem hle_v]
                                      using hdom_all le.toNat hle_lt)
                                    (by simpa using hc)
                                have heqv : LitEquiv (cnfOfClauses F_cur) lhs.toNat lc.toNat :=
                                  ev_litEquiv_of_eval fun α hα => by
                                    rw [hite α hα, hev1_all lt.toNat hlt_lt ht1_g α hα,
                                      hevff_all le.toNat hle_lt hef α hα]
                                    cases evalLitVal α lc.toNat <;> rfl
                                refine ev_equiv_wp Γ hEquiv rfl hok0 hlhs_lt hlc_lt heqv hm_p hQ2
                                  fun ch' h' vs' m' _ _ hok' hm' => ?_
                                sym => fsteps_nogrp; ftactic => exact ⟨h', vs', hok',
                                  (fun h => False.elim (Bool.noConfusion h)),
                                  (fun h => False.elim (Bool.noConfusion h)), hm'⟩
                            · ftactic => exact rfl
                            · ftactic => exact rfl

public theorem ev_tag2_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp g ctrl64 : BitVec 64} {m0 : Mem 64}
    {next_ep arity gtype lhs mword mode dst_lit : BitVec 32} {is_simp : Bool}
    {J543 : Cont [i32, i32, i32, .bool, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_n : g.toNat = g_n) (hctrl : ctrl64.toNat = ctrl_off)
    (hmw : gtype = 2#32 → vsi0.scratch_buf[g_n + 1]? = some mword)
    (htag2 : gtype = 2#32 → (mword >>> 28).toNat = 2)
    (hmw_ar3 : gtype = 2#32 → congGateArity mword = 3)
    (hmw_str3 : gtype = 2#32 → congGateStride mword = 3)
    (hstr0 : gtype = 2#32 → congGateStride (scr0[g_n + 1]?.getD 0#32) = 3)
    (har_cv : arity.toNat ≤ h0.cur_vars.toNat) (har_max : arity.toNat ≤ maxA)
    (hlhs_lt : lhs.toNat < 2 * h0.cur_vars.toNat)
    (hite0 : gtype = 2#32 → arity = 3#32 →
      IteGateDef (cnfOfClauses F_cur) lhs.toNat
        (scr0[g_n + 2]?.getD 0#32).toNat (scr0[g_n + 3]?.getD 0#32).toNat
        (scr0[g_n + 4]?.getD 0#32).toNat)
    (hmode_eqv : is_simp = false → dst_lit.toNat < 2 * h0.cur_vars.toNat ∧
      LitEquiv (cnfOfClauses F_cur) mode.toNat dst_lit.toNat)
    (htmp_i : ∀ k < arity.toNat, (vsi0.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      LitEquiv (cnfOfClauses F_cur) (scr0[g_n + 2 + k]?.getD 0#32).toNat
        (vsi0.tmp_lits[k]?.getD 0#32).toNat)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hi0 vs0 vsi0)
    (hm0 : EvHeap hi0 hp vsi0 R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ543 : ∀ lhs' htag' har' nh' ch' irw h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 h' vs0 vs' →
      (nh' = true →
        EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype htag' har' lhs' vs'.tmp_lits) →
      (irw = true → nh' = true ∧ htag' = 0#32 ∧ har' = 2#32) →
      EvHeap h' hp vs' R m' → J543 (lhs', htag', har', nh', ch', irw, ()) m') :
    wp Γ Q X (evTag2Expr hp g ctrl64 (h0.scratch_buf) (h0.tmp_lits) (h0.values)
      next_ep arity gtype lhs mode dst_lit is_simp J543) m0 := by
  subst hg_n hctrl
  have hmx := hok0.1.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hcv_eq : hi0.cur_vars.toNat = h0.cur_vars.toNat := congrArg BitVec.toNat hok0.1.hdr.cur_vars
  have hcv_le : h0.cur_vars.toNat ≤ hi0.max_vars.toNat := hcv_eq ▸ hok0.1.core.bounds.cur_vars_le
  have htmpl0 : vsi0.tmp_lits.length = hi0.max_vars.toNat := hok0.1.arr_lens .tmp_lits (by decide)
  have htk0 : hi0.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hok0.1.hdr.cfg
  change hi0.tmp_lits = h0.tmp_lits at htk0
  let P_out := T2Out maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off ht_sz scr0 scr_in
    h0 vs0 hp gtype R
  unfold evTag2Expr
  refine wp_join_group P_out ?_ ?_
  · rintro _ ⟨lhs', htag', har', nh', ch', irw, ⟨⟩⟩ mj ⟨h', vs', hok', hhash', hirw', hm'⟩
    dsimp only [Blocks.get]
    exact hJ543 lhs' htag' har' nh' ch' irw h' vs' mj hok' hhash' hirw' hm'
  · intro J644 hJ644
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hgtype : gtype = 2#32 := by assumption
          have har3 : arity = 3#32 := hc
          have har_n : arity.toNat = 3 := by rw [har3]; decide
          have h3_tmp : 3 ≤ vsi0.tmp_lits.length := by omega
          have h0_tmp : 0 < vsi0.tmp_lits.length := by omega
          have h1_tmp : 1 < vsi0.tmp_lits.length := by omega
          have h2_tmp : 2 < vsi0.tmp_lits.length := by omega
          let lc0 := vsi0.tmp_lits[0]'h0_tmp
          let lt0 := vsi0.tmp_lits[1]'h1_tmp
          let le0 := vsi0.tmp_lits[2]'h2_tmp
          have hlc0_lt : lc0.toNat < 2 * h0.cur_vars.toNat := by
            simpa [lc0, List.getElem?_eq_getElem h0_tmp] using (htmp_i 0 (by omega)).1
          have hlt0_lt : lt0.toNat < 2 * h0.cur_vars.toNat := by
            simpa [lt0, List.getElem?_eq_getElem h1_tmp] using (htmp_i 1 (by omega)).1
          have hle0_lt : le0.toNat < 2 * h0.cur_vars.toNat := by
            simpa [le0, List.getElem?_eq_getElem h2_tmp] using (htmp_i 2 (by omega)).1
          have hite_raw : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
              evalLitVal α lhs.toNat =
                if evalLitVal α lc0.toNat then evalLitVal α lt0.toNat
                else evalLitVal α le0.toNat := by
            intro α hα
            have h0' := iteGateDef_eval hα (hite0 hgtype har3)
            have hc_e := litEquiv_eval hα (by simpa using (htmp_i 0 (by omega)).2)
            have ht_e := litEquiv_eval hα (by simpa using (htmp_i 1 (by omega)).2)
            have he_e := litEquiv_eval hα (by simpa using (htmp_i 2 (by omega)).2)
            rw [List.getElem?_eq_getElem h0_tmp, Option.getD_some] at hc_e
            rw [List.getElem?_eq_getElem h1_tmp, Option.getD_some] at ht_e
            rw [List.getElem?_eq_getElem h2_tmp, Option.getD_some] at he_e
            rw [h0', hc_e, ht_e, he_e]
          have h0_sext : (BitVec.signExtend 64 (0 : BitVec 32)).toNat <
              vsi0.tmp_lits.length := by
            have : (BitVec.signExtend 64 (0 : BitVec 32)).toNat = 0 := by decide
            omega
          have h1_sext : (BitVec.signExtend 64 (1 : BitVec 32)).toNat <
              vsi0.tmp_lits.length := by
            have : (BitVec.signExtend 64 (1 : BitVec 32)).toNat = 1 := by decide
            omega
          have h2_sext : (BitVec.signExtend 64 (2 : BitVec 32)).toNat <
              vsi0.tmp_lits.length := by
            have : (BitVec.signExtend 64 (2 : BitVec 32)).toNat = 2 := by decide
            omega
          have hm_tl := ev_carve_single_heap (a := .tmp_lits) (by decide) hm0
          change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits vsi0.tmp_lits ⋆
            (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi0 ⋆ R)) m0 at hm_tl
          rw [htk0] at hm_tl
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [← htk0] at hm_tl
              have hm_p0 := ev_pack_single_heap (a := .tmp_lits) (by decide)
                (by simpa only [arrAtom] using hm_tl)
              clear hm_tl
              refine wp_join_group (ts := [i32, i32, i32])
                (fun (lc, lt, le, ()) m659 => m0 = m659 ∧
                  lc.toNat < 2 * h0.cur_vars.toNat ∧ lt.toNat < 2 * h0.cur_vars.toNat ∧
                  le.toNat < 2 * h0.cur_vars.toNat ∧
                  LitEquiv (cnfOfClauses F_cur) lc0.toNat lc.toNat ∧
                  LitEquiv (cnfOfClauses F_cur) lt0.toNat lt.toNat ∧
                  LitEquiv (cnfOfClauses F_cur) le0.toNat le.toNat) ?_ ?_
              · rintro _ ⟨lc, lt, le, ⟨⟩⟩ m659 ⟨rfl, hlc_lt, hlt_lt, hle_lt, hc_eq, ht_eq, he_eq⟩
                rw [Blocks.get_here]
                have hite : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
                    evalLitVal α lhs.toNat =
                      if evalLitVal α lc.toNat then evalLitVal α lt.toNat
                      else evalLitVal α le.toNat := fun α hα => by
                  rw [hite_raw α hα, litEquiv_eval hα hc_eq, litEquiv_eval hα ht_eq,
                    litEquiv_eval hα he_eq]
                exact ev_tag2_body_wp Γ hUnit hEquiv rfl rfl hgtype har3 (hmw hgtype)
                  (htag2 hgtype) (hmw_ar3 hgtype) (hmw_str3 hgtype) (hstr0 hgtype) har_cv har_max
                  hlhs_lt hlc_lt hlt_lt hle_lt hite hok0 hm_p0 hQ2 hJ644
              · intro J659 hJ659
                have hrefl : ∀ x : BitVec 32, LitEquiv (cnfOfClauses F_cur) x.toNat x.toNat :=
                  fun _ => ev_litEquiv_of_eval fun _ _ => rfl
                cases is_simp
                · sym =>
                    fsteps_nogrp
                    ftactic =>
                      have hsub_ok : ∀ x : BitVec 32, x.toNat < 2 * h0.cur_vars.toNat →
                          let y := if x = mode then dst_lit
                            else if x = mode ^^^ 1#32 then dst_lit ^^^ 1#32 else x
                          y.toNat < 2 * h0.cur_vars.toNat ∧
                            LitEquiv (cnfOfClauses F_cur) x.toNat y.toNat := by
                        intro x hx; dsimp only
                        by_cases h1 : x = mode
                        · rw [ite_eq_left h1]; exact ⟨(hmode_eqv rfl).1, h1 ▸ (hmode_eqv rfl).2⟩
                        · rw [ite_eq_right h1]
                          by_cases h2 : x = mode ^^^ 1#32
                          · rw [ite_eq_left h2]
                            exact ⟨ev_bv32_xor1_lt_cv (hmode_eqv rfl).1,
                              h2 ▸ ev_litEquiv_xor1 (hmode_eqv rfl).2⟩
                          · rw [ite_eq_right h2]; exact ⟨hx, hrefl x⟩
                      refine wp_join_group (ts := [i32])
                        (fun (lc, ()) m1 => m0 = m1 ∧ lc.toNat < 2 * h0.cur_vars.toNat ∧
                          LitEquiv (cnfOfClauses F_cur) lc0.toNat lc.toNat)
                        (fun _ ⟨lc, _⟩ m1 ⟨rfl, hlc_lt, hc_eq⟩ => by
                          dsimp only [Blocks.get]
                          refine wp_join_group (ts := [i32])
                            (fun (lt, ()) m2 => m0 = m2 ∧ lt.toNat < 2 * h0.cur_vars.toNat ∧
                              LitEquiv (cnfOfClauses F_cur) lt0.toNat lt.toNat)
                            (fun _ ⟨lt, _⟩ m2 ⟨rfl, hlt_lt, ht_eq⟩ => by
                              dsimp only [Blocks.get]
                              refine wp_join_group (ts := [i32])
                                (fun (le, ()) m3 => m0 = m3 ∧ le.toNat < 2 * h0.cur_vars.toNat ∧
                                  LitEquiv (cnfOfClauses F_cur) le0.toNat le.toNat)
                                (fun _ ⟨le, _⟩ m3 ⟨rfl, hle_lt, he_eq⟩ => by
                                  dsimp only [Blocks.get]
                                  exact hJ659 (lc, lt, le, ()) m0
                                    ⟨rfl, hlc_lt, hlt_lt, hle_lt, hc_eq, ht_eq, he_eq⟩)
                                (fun J860 hJ860 => ev_subst_else_if_wp Γ (hJ860 _ m0
                                  ⟨rfl, (hsub_ok le0 hle0_lt).1, (hsub_ok le0 hle0_lt).2⟩)))
                            (fun J760 hJ760 => ev_subst_else_if_wp Γ (hJ760 _ m0
                              ⟨rfl, (hsub_ok lt0 hlt0_lt).1, (hsub_ok lt0 hlt0_lt).2⟩)))
                        (fun J660 hJ660 => ev_subst_else_if_wp Γ (hJ660 _ m0
                          ⟨rfl, (hsub_ok lc0 hlc0_lt).1, (hsub_ok lc0 hlc0_lt).2⟩))
                · sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ⟨rfl, hlc0_lt, hlt0_lt, hle0_lt, hrefl lc0, hrefl lt0, hrefl le0⟩
      · ftactic => exact ⟨hi0, vsi0, hok0, fun h => False.elim (Bool.noConfusion h),
          fun h => False.elim (Bool.noConfusion h), hm0⟩
      · ftactic => exact ⟨hi0, vsi0, hok0, fun h => False.elim (Bool.noConfusion h),
          fun h => False.elim (Bool.noConfusion h), hm0⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
