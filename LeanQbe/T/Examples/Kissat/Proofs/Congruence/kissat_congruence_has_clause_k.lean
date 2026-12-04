/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_has_clause_k
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.XorHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.HckHelpers
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness of `kissat_congruence_has_clause_k`
(`Proofs.Congruence.kissat_congruence_has_clause_k`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

private theorem hck_cas_mem_of_unass
    {tmp : List (BitVec 32)} {k s3 s4 sg0 si1 si2 sh3 se4 : BitVec 32}
    (hk3 : 3 ≤ k.toNat) (htmp : k.toNat ≤ tmp.length)
    (hsg0 : sg0 = (hckCas9 (tmp[0]'(by omega)) (tmp[1]'(by omega))
      (tmp[2]'(by omega)) s3 s4).1)
    (hsi1 : si1 = (hckCas9 (tmp[0]'(by omega)) (tmp[1]'(by omega))
      (tmp[2]'(by omega)) s3 s4).2.1)
    (hsi2 : si2 = (hckCas9 (tmp[0]'(by omega)) (tmp[1]'(by omega))
      (tmp[2]'(by omega)) s3 s4).2.2.1)
    (hsh3 : sh3 = (hckCas9 (tmp[0]'(by omega)) (tmp[1]'(by omega))
      (tmp[2]'(by omega)) s3 s4).2.2.2.1)
    (hse4 : se4 = (hckCas9 (tmp[0]'(by omega)) (tmp[1]'(by omega))
      (tmp[2]'(by omega)) s3 s4).2.2.2.2)
    (htmp_mem : ∀ j < k.toNat, (tmp[j]?.getD 0#32).toNat ∈ hckUnass tmp k.toNat)
    (hs3 : s3 = 0xFFFFFFFF#32 ∨ s3.toNat ∈ hckUnass tmp k.toNat)
    (hs4 : s4 = 0xFFFFFFFF#32 ∨ s4.toNat ∈ hckUnass tmp k.toNat) :
    ∀ z, (z = sg0 ∨ z = si1 ∨ z = si2 ∨ z = sh3 ∨ z = se4) →
      z = 0xFFFFFFFF#32 ∨ z.toNat ∈ hckUnass tmp k.toNat := by
  intro z hz
  have hcas := hck_cas9_mem (tmp[0]'(by omega)) (tmp[1]'(by omega)) (tmp[2]'(by omega)) s3 s4
  rw [hsg0, hsi1, hsi2, hsh3, hse4] at hz
  rcases hcas.1 z |>.mp hz with rfl | rfl | rfl | rfl | rfl
  · right; have h := htmp_mem 0 (by omega)
    rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at h
  · right; have h := htmp_mem 1 (by omega)
    rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at h
  · right; have h := htmp_mem 2 (by omega)
    rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at h
  · exact hs3
  · exact hs4

private theorem hckMem_to_wsMem {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {lm : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : HckMem hp h vs lm R m) :
    HckWsMem h vs lm (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R) m :=
  sep_cast hm (by dsimp only [HckMem, HckWsMem]; ac_rfl)

private theorem hckMem_to_htMem {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : HckMem hp h vs vs.lit_mark R m) :
    HckHtMem h vs (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i8) h.lit_mark vs.lit_mark ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ R) m :=
  sep_cast hm (by dsimp only [HckMem, HckHtMem]; ac_rfl)

private theorem hck_cas_step {Γ : Env} {Q : Tup Val [.bool] → Mem 64 → Prop} {X : XPost}
    {sw : Arg Val i32} {x y : BitVec 32} {mj : Mem 64}
    {K : Val i32 × Val i32 × Val i32 × PUnit → Expr Val Cont [.bool]}
    (hk : ∀ x' y' sw', x' = (hckCas2 x y).1 → y' = (hckCas2 x y).2 →
      wp Γ Q X (K (x', y', sw', ())) mj) :
    wp Γ Q X
      (.group (sig := [[i32, i32, i32]]) (fun _ => .cons K .nil) fun Js =>
        .let_ { sig := [i32, i32], code := OpCode.cmp .ugt i32 .bool (by decide),
                 args := (.var x, .var y, ()) } fun p =>
          .jnz (.var p.fst) (.jump Js.fst (.var y, .var x, .var x, ()))
            (.jump Js.fst (.var x, .var y, sw, ()))) mj := by
  refine wp_join_group (ts := [i32, i32, i32])
    (fun (x', y', _sw', ()) mp => mp = mj ∧ x' = (hckCas2 x y).1 ∧ y' = (hckCas2 x y).2)
    (by rintro _ ⟨x', y', sw', ⟨⟩⟩ mp ⟨rfl, hx, hy⟩; rw [Blocks.get_here]; exact hk x' y' sw' hx hy)
    (fun Jc hJc => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hlt : y < x := BitVec.lt_def.mpr ‹_›
            exact ⟨rfl, by simp [hckCas2, hlt], by simp [hckCas2, hlt]⟩
        · ftactic =>
            have hnlt : ¬ y < x := fun h => absurd (BitVec.lt_def.mp h) ‹_›
            exact ⟨rfl, by simp [hckCas2, hnlt], by simp [hckCas2, hnlt]⟩)

public theorem kissat_congruence_has_clause_k_wp (Γ : Env) :
    ∀ a m Q X, congHasClauseKSpec a m Q X →
      Func.wp Γ kissat_congruence_has_clause_k_body a m Q X := by
  rintro ⟨hp, k, ht_off, ht_sz, ⟨⟩⟩ m0 Q X
    ⟨F0, F_cur, h, vs, R, hwb, hcb, hlen, har, hnd, hwt, hvdom, hvf, hext, hmk,
      hl0, hk3, hk5, hkcv, hht, htmp_lt, _htmp_inj, hm0, hQ⟩
  have hmx := hwb.max_vars_lt; have hwc := hwb.wcap_lt; have hsc := hcb.scratch_cap_lt
  unfold dimacsBound at hmx hwc hsc
  have hcv_le := hwb.cur_vars_le
  have htmpl := hlen .tmp_lits (by decide)
  have hlml := hlen .lit_mark (by decide)
  have hwvl := hlen .watch_vec (by decide)
  have hscrl := hlen .scratch_buf (by decide)
  change vs.tmp_lits.length = h.max_vars.toNat at htmpl
  change vs.lit_mark.length = 2 * h.max_vars.toNat at hlml
  change vs.watch_vec.length = 4 * h.max_vars.toNat at hwvl
  change vs.scratch_buf.length = h.scratch_cap.toNat at hscrl
  have htmp_mem : ∀ j < k.toNat,
      (vs.tmp_lits[j]?.getD 0#32).toNat ∈ hckUnass vs.tmp_lits k.toNat := fun j hj => by
    unfold hckUnass; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  have hm0_hck : HckMem hp h vs vs.lit_mark R m0 := hckMem_of_arrSet hm0
  clear hm0
  have hl0_lt : (vs.tmp_lits[0]'(by omega)).toNat < 2 * h.cur_vars.toNat := by
    have h1 := htmp_lt 0 (by omega)
    rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
  dsimp only [Func.wp, kissat_congruence_has_clause_k_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_loop_inv (ts := [i32, i32, i32])
          (fun (_max_i, _max_d, i, ()) mi => i.toNat ≤ k.toNat ∧ ∃ lm' : List (BitVec 8),
            lm'.length = 2 * h.max_vars.toNat ∧
            (∀ q, (∀ j < i.toNat, q ≠ (vs.tmp_lits[j]?.getD 0#32).toNat) →
              lm'[q]? = vs.lit_mark[q]?) ∧
            HckMem hp h vs lm' R mi)
          (fun (_, _, i, ()) _ => k.toNat - i.toNat)
          (fun _ hLp => by
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact ⟨Nat.zero_le _, vs.lit_mark, hlml, fun _ _ => rfl, hm0_hck⟩)
          ?_
        rintro Jl ⟨max_i, max_d, i, ⟨⟩⟩ mi ⟨hi_le, lm', hlml', hagree, hmi⟩ hLp
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hi_lt : i.toNat < k.toNat := ‹_›
              have hi_tmp : i.toNat < vs.tmp_lits.length := by omega
              let li := vs.tmp_lits[i.toNat]'hi_tmp
              have hli_eq : li = vs.tmp_lits[i.toNat]?.getD 0#32 := by
                dsimp only [li]; rw [List.getElem?_eq_getElem hi_tmp, Option.getD_some]
              have hli_lt : li.toNat < 2 * h.cur_vars.toNat := by
                rw [hli_eq]; exact htmp_lt i.toNat hi_lt
              have hli_lm : li.toNat < lm'.length := by omega
              have hwvec_li : 2 * li.toNat + 1 < vs.watch_vec.length := by omega
              have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
              have hagree'' := hck_lm_mark_agree_step
                (val := BitVec.setWidth 8 (i + 1)) hagree hli_eq
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_join_group (ts := [i32, i32])
                      (fun _ m1' => HckMem hp h vs
                        (lm'.set li.toNat (BitVec.setWidth 8 (i + 1))) R m1') ?_ ?_
                    · rintro _ ⟨mi', md', ⟨⟩⟩ m1' hm1'
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        · ftactic => rw [hi1]; omega
                        · ftactic =>
                            exact ⟨by bv_omega, lm'.set li.toNat (BitVec.setWidth 8 (i + 1)),
                              by simp [hlml'], by rw [hi1]; exact hagree'', hm1'⟩
                    · intro Js hJs
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            rename_i pk hpk _ hm
                            rw [hpk] at hm
                            simpa only [HckMem, li, sep_assoc,
                              show (1#32 : BitVec 32) = 1 from rfl] using hm
                        · ftactic =>
                            rename_i pk hpk _ hm
                            rw [hpk] at hm
                            simpa only [HckMem, li, sep_assoc,
                              show (1#32 : BitVec 32) = 1 from rfl] using hm
          · ftactic =>
              have hi_eq : i.toNat = k.toNat := by omega
              have hagree_unass : ∀ q, q ∉ hckUnass vs.tmp_lits k.toNat →
                  lm'[q]? = vs.lit_mark[q]? := fun q hq => by
                refine hagree q fun j hj => ?_
                intro hqj; apply hq; rw [hqj]; exact htmp_mem j (by omega)
              refine wp_loop_inv (ts := [i32, .bool])
                (fun (ii, res, ()) m1 => m1 = mi ∧ ii.toNat ≤ k.toNat ∧
                  (res = true → (cnfOfClauses F_cur).EntailsClause
                    (cnfClause (hckUnass vs.tmp_lits k.toNat))))
                (fun (ii, _, ()) _ => k.toNat - ii.toNat)
                (fun _ hL1 => by
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact ⟨rfl, Nat.zero_le _, fun hf => by cases hf⟩)
                ?_
              rintro J1 ⟨ii, res, ⟨⟩⟩ m1 ⟨hm1, hii_le, hres⟩ ih1
              subst m1; rw [Blocks.get_here]
              refine wp_join_group (ts := [])
                (fun () m2 => m2 = mi ∧
                  (res = true → (cnfOfClauses F_cur).EntailsClause
                    (cnfClause (hckUnass vs.tmp_lits k.toNat)))) ?_ ?_
              · rintro _ ⟨⟩ m2 ⟨hm2, hres2⟩
                subst m2; rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_loop_inv (ts := [i32])
                        (fun (j, ()) mj => j.toNat ≤ k.toNat ∧ ∃ lmc : List (BitVec 8),
                          lmc.length = 2 * h.max_vars.toNat ∧
                          (∀ q, (∀ r, j.toNat ≤ r → r < k.toNat →
                            q ≠ (vs.tmp_lits[r]?.getD 0#32).toNat) →
                            lmc[q]? = vs.lit_mark[q]?) ∧
                          HckMem hp h vs lmc R mj)
                        (fun (j, ()) _ => k.toNat - j.toNat)
                        (fun _ hLc => by
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact ⟨Nat.zero_le _, lm', hlml',
                                  fun q hq => hagree_unass q fun hm => by
                                    unfold hckUnass at hm
                                    obtain ⟨r, hr, hqr⟩ := List.mem_map.mp hm
                                    rw [List.mem_range] at hr
                                    exact hq r (Nat.zero_le _) hr hqr.symm,
                                  hmi⟩)
                        ?_
                      rintro Jc ⟨j, ⟨⟩⟩ mj ⟨hj_le, lmc, hlmcl, hagr_j, hmj⟩ hLc
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hj_lt : j.toNat < k.toNat := ‹_›
                            have hj_tmp : j.toNat < vs.tmp_lits.length := by omega
                            let lj := vs.tmp_lits[j.toNat]'hj_tmp
                            have hlj_eq : lj = vs.tmp_lits[j.toNat]?.getD 0#32 := by
                              dsimp only [lj]
                              rw [List.getElem?_eq_getElem hj_tmp, Option.getD_some]
                            have hlj_lt : lj.toNat < 2 * h.cur_vars.toNat := by
                              rw [hlj_eq]; exact htmp_lt j.toNat hj_lt
                            have hlj_lm : lj.toNat < lmc.length := by omega
                            have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                            have hagr' := hck_lm_clear_agree_step hlmcl hlml hmk
                              hagr_j hlj_eq (by omega)
                            sym =>
                              fsteps_nogrp
                              · ftactic => rw [hj1]; omega
                              · ftactic =>
                                  exact ⟨by bv_omega, lmc.set lj.toNat 0#8, by simp [hlmcl],
                                    by rw [hj1]; exact hagr', by
                                      rename_i pkc hpkc _ hmclr
                                      rw [hpkc] at hmclr
                                      simpa only [HckMem, lj, sep_assoc] using hmclr⟩
                        · ftactic =>
                            have hj_eq : j.toNat = k.toNat := by omega
                            have hmj' : HckMem hp h vs vs.lit_mark R mj := by
                              have hlm_eq : lmc = vs.lit_mark := by
                                apply List.ext_getElem (by omega); intro q hq1 hq2
                                rw [← Option.some_inj, ← List.getElem?_eq_getElem hq1,
                                  ← List.getElem?_eq_getElem hq2]
                                exact hagr_j q fun r hr1 hr2 => by omega
                              rwa [hlm_eq] at hmj
                            exact hQ true vs.lit_mark mj hlml hmk
                              (fun _ => hres2 ‹_›) (hckMem_to_arrSet hmj')
                        · ftactic =>
                            have hj_eq : j.toNat = k.toNat := by omega
                            have hmj' : HckMem hp h vs vs.lit_mark R mj := by
                              have hlm_eq : lmc = vs.lit_mark := by
                                apply List.ext_getElem (by omega); intro q hq1 hq2
                                rw [← Option.some_inj, ← List.getElem?_eq_getElem hq1,
                                  ← List.getElem?_eq_getElem hq2]
                                exact hagr_j q fun r hr1 hr2 => by omega
                              rwa [hlm_eq] at hmj
                            exact hQ false vs.lit_mark mj hlml hmk
                              (fun hf => by cases hf) (hckMem_to_arrSet hmj')
                        · ftactic =>
                            have hj_eq : j.toNat = k.toNat := by omega
                            have hmj' : HckMem hp h vs vs.lit_mark R mj := by
                              have hlm_eq : lmc = vs.lit_mark := by
                                apply List.ext_getElem (by omega); intro q hq1 hq2
                                rw [← Option.some_inj, ← List.getElem?_eq_getElem hq1,
                                  ← List.getElem?_eq_getElem hq2]
                                exact hagr_j q fun r hr1 hr2 => by omega
                              rwa [hlm_eq] at hmj
                            have hht64 : 64 ≤ ht_sz.toNat := by bv_omega
                            obtain ⟨hht_bd, hpow, he, hht_refs⟩ := hht hht64
                            refine wp_join_group (ts := [i32])
                              (fun (s3_0, ()) m3 => m3 = mj ∧
                                (s3_0 = 0xFFFFFFFF#32 ∨
                                  s3_0.toNat ∈ hckUnass vs.tmp_lits k.toNat) ∧
                                (k.toNat = 3 → s3_0 = 0xFFFFFFFF#32)) ?_ ?_
                            · rintro _ ⟨s3_0, ⟨⟩⟩ m3 ⟨hm3, hs3_mem, _⟩
                              subst m3; rw [Blocks.get_here]
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    refine wp_join_group (ts := [i32])
                                      (fun (s4_0, ()) m4 => m4 = mj ∧
                                        (s4_0 = 0xFFFFFFFF#32 ∨
                                          s4_0.toNat ∈ hckUnass vs.tmp_lits k.toNat) ∧
                                        (k.toNat ≤ 4 → s4_0 = 0xFFFFFFFF#32)) ?_ ?_
                                    · rintro _ ⟨s4_0, ⟨⟩⟩ m4 ⟨hm4, hs4_mem, _⟩
                                      subst m4; rw [Blocks.get_here]
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            dsimp only
                                            refine hck_cas_step fun a0 a1 _ ha0 ha1 => ?_
                                            refine hck_cas_step fun b3 b4 _ hb3 hb4 => ?_
                                            refine hck_cas_step fun c2 c4 _ hc2 hc4 => ?_
                                            refine hck_cas_step fun d2 d3 _ hd2 hd3 => ?_
                                            refine hck_cas_step fun e1 e4 _ he1 he4 => ?_
                                            refine hck_cas_step fun f0 f3 _ hf0 hf3 => ?_
                                            refine hck_cas_step fun g0 g2 _ hg0 hg2 => ?_
                                            refine hck_cas_step fun h1 h3 _ hh1 hh3 => ?_
                                            refine hck_cas_step fun i1 i2 _ hi1 hi2 => ?_
                                            subst ha0 ha1 hb3 hb4 hc2 hc4 hd2 hd3
                                              he1 he4 hf0 hf3 hg0 hg2 hh1 hh3 hi1 hi2
                                            dsimp only
                                            have hs_mem := hck_cas_mem_of_unass hk3
                                              (by omega) rfl rfl rfl rfl rfl
                                              htmp_mem hs3_mem hs4_mem
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  refine wp_join_group (ts := [i64])
                                                    (fun (_hv1, ()) m10 => m10 = mj) ?_ ?_
                                                  · rintro _ ⟨_hv1, ⟨⟩⟩ m10 hm10
                                                    subst m10; rw [Blocks.get_here]
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          refine wp_join_group (ts := [i64])
                                                            (fun (hv2, ()) m11 => m11 = mj) ?_ ?_
                                                          · rintro _ ⟨hv2, ⟨⟩⟩ m11 hm11
                                                            subst m11; rw [Blocks.get_here]
                                                            sym =>
                                                              fsteps_nogrp
                                                              · ftactic =>
                                                                  have ⟨p_ht, _, hp_ht⟩ := hpow
                                                                  have hht_mask :
                                                                      (ht_sz - 1#64).toNat =
                                                                        2 ^ p_ht - 1 := by
                                                                    rw [BitVec.toNat_sub_of_le
                                                                      (BitVec.le_def.mpr (by
                                                                        rw [hp_ht]
                                                                        exact
                                                                          Nat.two_pow_pos p_ht))]
                                                                    change ht_sz.toNat - 1 = _
                                                                    omega
                                                                  have hslot0_lt :
                                                                      ((hv2 ^^^ (hv2 >>> 16#64)) &&&
                                                                        (ht_sz - 1#64)).toNat <
                                                                        ht_sz.toNat := by
                                                                    rw [BitVec.toNat_and, hht_mask]
                                                                    rw [
                                                                      Nat.and_two_pow_sub_one_eq_mod
                                                                      ]
                                                                    rw [hp_ht]
                                                                    exact Nat.mod_lt _
                                                                      (Nat.two_pow_pos p_ht)
                                                                  have hht_mj :=
                                                                    hckMem_to_htMem hmj'
                                                                  exact hck_ht_probe_loop_wp
                                                                    (Γ := Γ) (Q := Q) (X := X)
                                                                    hwb hcb hlen har hvdom hvf
                                                                    hk3 hk5 (by omega) hht_bd
                                                                    hpow he hht_refs hs_mem
                                                                    hslot0_lt hht_mj
                                                                    fun res' hres_t =>
                                                                      hQ res' vs.lit_mark mj
                                                                        hlml hmk hres_t
                                                                        (hckMem_to_arrSet hmj')
                                                          · intro J5 hJ5
                                                            sym =>
                                                              fsteps_nogrp
                                                              · ftactic => rfl
                                                              · ftactic => rfl
                                                  · intro J4 hJ4
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic => rfl
                                                      · ftactic => rfl
                                    · intro J4 hJ4
                                      c0_hsteps_nogrp
                                      · have h5 : 5 ≤ k.toNat := by bv_omega
                                        have h4m := htmp_mem 4 (by omega)
                                        rw [List.getElem?_eq_getElem (by omega),
                                          Option.getD_some] at h4m
                                        clear hm0_hck hmi hmj
                                        have h4lt : 4 < vs.tmp_lits.length := by omega
                                        dsimp only
                                        rw [show h.tmp_lits + BitVec.ofNat 64 4 * 4 =
                                          h.tmp_lits + BitVec.ofNat 64 (4 * 4) from rfl]
                                        sym =>
                                          fsteps
                                          ftactic => exact ⟨rfl, Or.inr h4m, fun h => by omega⟩
                                      · exact hJ4 (0xFFFFFFFF#32, ()) mj
                                          ⟨rfl, Or.inl rfl, fun _ => rfl⟩
                            · intro J3 hJ3
                              c0_hsteps_nogrp
                              · have h4 : 4 ≤ k.toNat := by bv_omega
                                have h3m := htmp_mem 3 (by omega)
                                rw [List.getElem?_eq_getElem (by omega),
                                  Option.getD_some] at h3m
                                clear hm0_hck hmi hmj
                                have h3lt : 3 < vs.tmp_lits.length := by omega
                                dsimp only
                                dsimp only [HckMem] at hmj'
                                rw [show h.tmp_lits + BitVec.ofNat 64 3 * 4 =
                                  h.tmp_lits + BitVec.ofNat 64 (4 * 3) from rfl]
                                sym =>
                                  fsteps
                                  ftactic => exact ⟨rfl, Or.inr h3m, fun h => by omega⟩
                              · exact hJ3 (0xFFFFFFFF#32, ()) mj ⟨rfl, Or.inl rfl, fun _ => rfl⟩
              · intro J2 hJ2
                c0_hsteps_nogrp
                · exact hJ2 () mi ⟨rfl, hres⟩
                · have hii_lt : ii.toNat < k.toNat := ‹_›
                  have hii1 : (ii + 1).toNat = ii.toNat + 1 := by bv_omega
                  clear hc
                  refine wp_join_group (ts := [.bool])
                    (fun (res', ()) mn => mn = mi ∧
                      (res' = true → (cnfOfClauses F_cur).EntailsClause
                        (cnfClause (hckUnass vs.tmp_lits k.toNat)))) ?_ ?_
                  · rintro _ ⟨res', ⟨⟩⟩ mn ⟨hm_eq, hres'⟩
                    rw [hm_eq, Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      · ftactic => rw [hii1]; omega
                      · ftactic => exact ⟨rfl, by bv_omega, hres'⟩
                  · intro J3 hJ3
                    c0_hsplit
                    · clear hc
                      have hws_mi := hckMem_to_wsMem hmi
                      have hnlits : (h.cur_vars <<< (1 : BitVec 64)).toNat =
                          2 * h.cur_vars.toNat := by
                        change (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat
                        rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
                      dsimp only
                      have hcall := hck_watch_scan_wp (Γ := Γ) (Q := Q) (X := X) (J3 := J3)
                        hwb hlen hwt hvdom hvf hnlits hii_lt hkcv hlml' htmp_lt htmp_mem
                        hagree_unass hmk hres hws_mi fun res' m' hm' => hJ3 (res', ()) m' hm'
                      dsimp only [hck_watchScanExpr, hckL1, hckL2, hckCmp32, hckCmp64,
                        hckLd32Idx, hckLd32, hckLd32Off, hckLdWvec, hckLd8, hckSgn0,
                        hckLmNe0] at hcall
                      exact hcall
                    · dsimp only; exact hJ3 (res, ()) mi ⟨rfl, hres⟩
                · exact hJ2 () mi ⟨rfl, hres⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
