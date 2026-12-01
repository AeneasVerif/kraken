/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_forward_connect_subsumer`
(`Proofs.Forward.kissat_forward_connect_subsumer`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Src.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private theorem connectSubsumer_hdr_garb_false {x : BitVec 32}
    (h : (x &&& (524288#32 ||| 4194304#32)) = 0#32) : (x &&& 0x00080000#32) = 0#32 := by
  have hsub : ((524288#32 ||| 4194304#32) &&& 0x00080000#32) = 0x00080000#32 := by decide
  calc (x &&& 0x00080000#32)
      = (x &&& ((524288#32 ||| 4194304#32) &&& 0x00080000#32)) := by rw [hsub]
    _ = ((x &&& (524288#32 ||| 4194304#32)) &&& 0x00080000#32) := by rw [BitVec.and_assoc]
    _ = 0#32 := by rw [h]; decide

private theorem connectSubsumer_sz_mask {sz : BitVec 32} (hlt : sz.toNat < 2 ^ 31) :
    ((sz &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 ∧
    (sz &&& 0x7FFFFFFF#32) = sz := by
  have h1 : (sz &&& 0x7FFFFFFF#32) = sz := fwd_bv32_mask_7fffffff_eq hlt
  refine ⟨?_, h1⟩
  rw [BitVec.and_assoc, show (0x7FFFFFFF#32 &&& 0x80000000#32) = 0#32 by decide]
  simp

private theorem connectSubsumer_ok_update {h : FullHdr}
    {fl ar wvec wstk wsort wvec' wstk' wsort' : List (BitVec 32)}
    {oom' wlen' wusable' : BitVec 64}
    (hok : ConnectSubsumerOk h fl ar wvec wstk wsort)
    (hwl' : wlen'.toNat ≤ h.wcap.toNat)
    (hwv' : wvec'.length = 4 * h.max_vars.toNat)
    (hws' : wstk'.length = h.wcap.toNat)
    (hso' : wsort'.length = 2 * h.max_vars.toNat) :
    ConnectSubsumerOk (((h.set_oom oom').set_wlen wlen').set_wusable wusable')
      fl ar wvec' wstk' wsort' :=
  ⟨hok.max_vars_lt, hok.arena_cap_lt, hok.wcap_lt, hok.cur_vars_le, hok.arena_len_le,
   hwl', hok.fl_len, hok.ar_len, hwv', hws', hso', hok.dense_nz⟩

private theorem connectSubsumer_sep_push {P0 P1 P2 P3 P4 P5 P6 P7 : Mem 64 → Prop}
    {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7) m ↔
    (P0 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ (P1 ⋆ P2 ⋆ P7)) m := by
  have heq : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7) =
      (P0 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ (P1 ⋆ P2 ⋆ P7)) := by ac_rfl
  rw [heq]

private theorem connectSubsumer_sep_count {P0 P1 P2 P3 P4 P5 P6 P7 : Mem 64 → Prop}
    {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7) m ↔
    (P0 ⋆ P3 ⋆ P4 ⋆ P6 ⋆ (P1 ⋆ P2 ⋆ P5 ⋆ P7)) m := by
  have heq : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7) =
      (P0 ⋆ P3 ⋆ P4 ⋆ P6 ⋆ (P1 ⋆ P2 ⋆ P5 ⋆ P7)) := by ac_rfl
  rw [heq]

/-- Framed FrameCalc WP soundness proof for `kissat_forward_connect_subsumer`. -/
public theorem kissat_forward_connect_subsumer_wp_framed (Γ : Env)
    (F : FwdExtraFrame) (hF : FwdFrameOk F)
    (hCount : Γ.Has "kissat_count_occurrences" (countOccurrencesSpecWith F))
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith F)) :
    ∀ a m Q X, forwardConnectSubsumerSpecWith F a m Q X →
      Func.wp Γ kissat_forward_connect_subsumer_body a m Q X := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X
    ⟨h, F_cur, fl, ar, wvec, wstk, wsort, R, hok, ha, hw, href, hm, hQ⟩
  have hmx : h.max_vars.toNat < 2 * dimacsBound := hok.max_vars_lt
  have hac : h.arena_cap.toNat < 2 * dimacsBound := hok.arena_cap_lt
  have hwc : h.wcap.toNat < 2 * dimacsBound := hok.wcap_lt
  unfold dimacsBound at hmx hac hwc
  have hcv : h.cur_vars.toNat ≤ h.max_vars.toNat := hok.cur_vars_le
  have hal : h.arena_len.toNat ≤ h.arena_cap.toNat := hok.arena_len_le
  have hwl : h.wlen.toNat ≤ h.wcap.toNat := hok.wlen_le
  have hfl_len : fl.length = h.max_vars.toNat := hok.fl_len
  have har_len : ar.length = h.arena_cap.toNat := hok.ar_len
  have hwv_len : wvec.length = 4 * h.max_vars.toNat := hok.wvec_len
  have hws_len : wstk.length = h.wcap.toNat := hok.wstk_len
  have hso_len : wsort.length = 2 * h.max_vars.toNat := hok.wsort_len
  have hwf := ha.refs_wf cref.toNat href
  have hcr_lt : cref.toNat < ar.length := by omega
  have hcr2_lt : cref.toNat + 2 < ar.length := by omega
  have hcr_zext : (BitVec.setWidth 64 cref).toNat = cref.toNat := Dense.bv32_setWidth64_toNat cref
  have hcr2_n : (BitVec.setWidth 64 cref + 2#64).toNat = cref.toNat + 2 := by
    rw [BitVec.toNat_add, hcr_zext]; simp; omega
  have hhdr_eq : ar[cref.toNat] = arenaHdr ar cref.toNat := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hcr_lt, Option.getD_some]
  have hsz_eq : (ar[cref.toNat + 2]).toNat = arenaClauseSize ar cref.toNat := by
    unfold arenaClauseSize; rw [List.getElem?_eq_getElem hcr2_lt, Option.getD_some]
  have hret_same : ∀ (m' : Mem 64),
      (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
        array (t := i32) h.wsort wsort ⋆ F hp h ⋆ R) m' →
      Q () m' := by
    intro m' hm'
    have hself : (((h.set_oom h.oom).set_wlen h.wlen).set_wusable h.wusable) = h := by
      cases h; rfl
    have hq := hQ h.oom h.wlen h.wusable wvec wstk wsort m'
    rw [hself] at hq
    exact hq hok hw hm'
  unfold Func.wp kissat_forward_connect_subsumer_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hret_same m hm
    · ftactic =>
        rename_i hmask_z
        have hsz_n : (ar[cref.toNat + 2]).toNat ≥ 3 := by omega
        have hgarb_f : arenaClauseGarb ar cref.toNat = false := by
          unfold arenaClauseGarb
          have h0 : (ar[cref.toNat] &&& 0x00080000#32) = 0#32 :=
            connectSubsumer_hdr_garb_false (by simpa using hmask_z)
          rw [← hhdr_eq, h0]; decide
        have hlive := ha.lits_lt cref.toNat href hgarb_f
        let BrkSt := BitVec 32 × BitVec 32 × Bool × BitVec 32
        let LpSt := BitVec 32 × BitVec 32 × BitVec 32
        let BrkPost : BrkSt → Mem 64 → Prop := fun (bl, _bd, _asub, _iv) m1 =>
          m1 = m ∧ (bl ≠ 0xFFFFFFFF#32 → bl.toNat < 2 * h.cur_vars.toNat)
        let LpInv : LpSt → Mem 64 → Prop := fun (bl, _bd, iv) m1 =>
          m1 = m ∧ iv.toNat ≤ (ar[cref.toNat + 2]).toNat ∧
          (bl ≠ 0xFFFFFFFF#32 → bl.toNat < 2 * h.cur_vars.toNat)
        refine wp_while_break_state (β := BrkSt) (α := LpSt)
          (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2, ())) BrkPost
          (fun s => (s.1, s.2.1, s.2.2, ()))
          (fun s => (ar[cref.toNat + 2]).toNat - s.2.2.toNat) LpInv ?_ ?_ ?_
        · rintro _ ⟨bl, bd, asub, iv⟩ m1 ⟨hm1, hbl_lt⟩
          subst m1
          rw [Blocks.get_here]; dsimp only
          refine wp_join0 (fun m' => Q () m') ?_ ?_
          · intro _ m' hq'; rw [Blocks.get_here]; exact hq'
          · intro J hJ
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hbl_ne : bl ≠ 0xFFFFFFFF#32 := by
                    intro heq; simp [heq] at *
                  have hbl_nat : bl.toNat < 2 * h.cur_vars.toNat := hbl_lt hbl_ne
                  have hsz_lt31 : (ar[cref.toNat + 2]).toNat < 2 ^ 31 := by omega
                  have hcr_lt31 : cref.toNat < 2 ^ 31 := by omega
                  have ⟨hnb, hsz_m⟩ := connectSubsumer_sz_mask hsz_lt31
                  have hfl_ok : FlushLargeOk h wvec wstk wsort :=
                    ⟨hok.max_vars_lt, hok.wcap_lt, hcv, hwl, hwv_len, hws_len, hso_len⟩
                  refine wp_join0 (fun m' => Q () m') ?_ ?_
                  · intro _ m' hq'; rw [Blocks.get_here]; exact hJ m' hq'
                  · intro J2 hJ2
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_call_of_spec _ _ (hPush _ m _ X ?_)
                        dsimp only [pushWatchSpecWith, vals, Arg.val]
                        refine ⟨h, wvec, wstk, wsort,
                          array (t := i32) h.flags fl ⋆ array (t := i32) h.arena ar ⋆ R,
                          hfl_ok, hw.layout,
                          fun h1 => by simp at h1,
                          fun _ => ⟨by simpa [hsz_m] using fwd_bv32_ne_sent_of_lt hsz_lt31,
                            fwd_bv32_ne_sent_of_lt hcr_lt31⟩,
                          connectSubsumer_sep_push.mp hm,
                          fun ok wlen' wusable' wvec' wstk' wsort' m' hpost hm' => ?_⟩
                        obtain ⟨hwl', hwv', hws', hso', hlay', hoth, htrue, hfalse⟩ := hpost
                        have hw' : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat
                            wlen'.toNat ar wvec' wstk' :=
                          denseWatchesInv_of_push_occ hw hlay' hoth
                            (fun hok_t => by
                              obtain ⟨hl, _, hsz', hcpy, hw0, hw1⟩ := htrue hok_t
                              exact ⟨hl, hsz', hcpy, hw0, hw1 (by decide)⟩)
                            hfalse (by simpa using hnb)
                            (by simpa [hsz_m] using hsz_n) hcr_lt31 href
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hhdr_eq' : (((h.set_oom h.oom).set_wlen wlen').set_wusable
                                  wusable') = ((h.set_wlen wlen').set_wusable wusable') := by
                                cases h; rfl
                              refine hQ h.oom wlen' wusable' wvec' wstk' wsort' m'
                                (connectSubsumer_ok_update hok hwl' hwv' hws' hso') hw' ?_
                              rw [hhdr_eq']; exact connectSubsumer_sep_push.mpr hm'
                          · ftactic =>
                              rename_i _ mFin hmFin
                              have hhdr_eq' : (((h.set_oom 1#64).set_wlen wlen').set_wusable
                                  wusable') =
                                  (((h.set_wlen wlen').set_wusable wusable').set_oom 1#64) := by
                                cases h; rfl
                              have hFeq : F hp ((h.set_wlen wlen').set_wusable wusable') =
                                  F hp (((h.set_oom 1#64).set_wlen wlen').set_wusable
                                    wusable') :=
                                hF hp _ _ (by
                                  rw [hhdr_eq']
                                  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
                              refine hQ 1#64 wlen' wusable' wvec' wstk' wsort' mFin
                                (connectSubsumer_ok_update hok hwl' hwv' hws' hso') hw' ?_
                              rw [← hFeq, hhdr_eq']
                              exact connectSubsumer_sep_push.mpr
                                (by simpa only [sep_assoc] using hmFin)
              · ftactic => exact hret_same m hm
              · ftactic => exact hret_same m hm
              · ftactic => exact hret_same m hm
        · rintro _ _ ⟨bl, bd, iv⟩ m1 hB hL ⟨hm1, hiv_le, hbl_lt⟩
          subst m1
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i hilt
                have hiv_lt : iv.toNat < (ar[cref.toNat + 2]).toNat := by omega
                have hli_idx : cref.toNat + 3 + iv.toNat < ar.length := by omega
                have hli_comm : cref.toNat + 3 + iv.toNat = cref.toNat + iv.toNat + 3 := by omega
                have hli_idx' : cref.toNat + iv.toNat + 3 < ar.length := by omega
                have hl_eq : ar[cref.toNat + iv.toNat + 3] = ar[cref.toNat + 3 + iv.toNat] := by
                  congr 1; omega
                have hidx3 : (BitVec.setWidth 64 cref + 3#64 + BitVec.setWidth 64 iv).toNat =
                    cref.toNat + 3 + iv.toNat := by
                  rw [BitVec.toNat_add, BitVec.toNat_add, hcr_zext, Dense.bv32_setWidth64_toNat]
                  simp; omega
                have hl_mem : (ar[cref.toNat + 3 + iv.toNat]).toNat ∈
                    arenaClauseLits ar cref.toNat := by
                  have hget : (arenaClauseLits ar cref.toNat)[iv.toNat]? =
                      some (ar[cref.toNat + 3 + iv.toNat]).toNat := by
                    unfold arenaClauseLits
                    rw [List.getElem?_map, List.getElem?_take_of_lt (by omega),
                      List.getElem?_drop, List.getElem?_eq_getElem hli_idx, Option.map_some]
                  exact List.mem_of_getElem? hget
                have hl_lt : (ar[cref.toNat + 3 + iv.toNat]).toNat < 2 * h.cur_vars.toNat :=
                  hlive _ hl_mem
                have hv_lt : (ar[cref.toNat + 3 + iv.toNat] >>> 1#32).toNat < fl.length := by
                  simp only [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
                  have : (1#32 : BitVec 32).toNat = 1 := rfl
                  rw [this]; omega
                have hiv1_n : (iv + 1).toNat = iv.toNat + 1 := by
                  rw [BitVec.toNat_add]; simp; omega
                let JSt := BitVec 32 × BitVec 32 × Bool
                let JInv : JSt → Mem 64 → Prop := fun (bl', _bd', _asub') m2 =>
                  m2 = m ∧ (bl' ≠ 0xFFFFFFFF#32 → bl'.toNat < 2 * h.cur_vars.toNat)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_state (α := JSt) (fun s => (s.1, s.2.1, s.2.2, ())) JInv ?_ ?_
                    · rintro _ ⟨bl', bd', asub'⟩ m2 ⟨hm2, hbl'_lt⟩
                      subst m2
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact hL (bl', bd', iv + 1) m
                            (by dsimp only; rw [hiv1_n]; omega)
                            ⟨rfl, by rw [hiv1_n]; omega, hbl'_lt⟩
                    · intro J hJ
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact hB (bl, bd, false, iv) m ⟨rfl, hbl_lt⟩
                        · ftactic =>
                            have hocc : OccCountOk wvec wstk ar[cref.toNat + iv.toNat + 3] := by
                              rw [hl_eq]
                              have hbd := hw.layout.bounds
                                (ar[cref.toNat + 3 + iv.toNat]).toNat hl_lt
                              exact ⟨by omega, by omega, by omega, by omega⟩
                            refine wp_call_of_spec _ _ (hCount _ m _ X ?_)
                            dsimp only [countOccurrencesSpecWith, vals, Arg.val]
                            refine ⟨h, wvec, wstk,
                              array (t := i32) h.flags fl ⋆ array (t := i32) h.arena ar ⋆
                                array (t := i32) h.wsort wsort ⋆ R,
                              hocc, connectSubsumer_sep_count.mp hm, fun r => ?_⟩
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_join_state (α := BitVec 32 × BitVec 32)
                                  (fun s => (s.1, s.2, ()))
                                  (fun s m3 => JInv (s.1, s.2, true) m3) ?_ ?_
                                · rintro _ ⟨bl2, bd2⟩ m3 hinv3
                                  rw [Blocks.get_here]; dsimp only
                                  rw [wp_jump]; exact hJ (bl2, bd2, true) m3 hinv3
                                · intro _ hJ2
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact hJ2 (ar[cref.toNat + iv.toNat + 3],
                                          BitVec.setWidth 32 r) m
                                          ⟨rfl, fun _ => by rw [hl_eq]; exact hl_lt⟩
                                    · ftactic =>
                                        exact hJ2 (ar[cref.toNat + iv.toNat + 3],
                                          BitVec.setWidth 32 r) m
                                          ⟨rfl, fun _ => by rw [hl_eq]; exact hl_lt⟩
                                    · ftactic => exact hJ2 (bl, bd) m ⟨rfl, hbl_lt⟩
                        · ftactic => exact hJ (bl, bd, true) m ⟨rfl, hbl_lt⟩
            · ftactic => exact hB (bl, bd, true, iv) m ⟨rfl, hbl_lt⟩
        · intro _ _ _ hL
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hL (0xFFFFFFFF#32, 0xFFFFFFFF#32, 0#32) m
                ⟨rfl, by simp, fun hne => absurd rfl hne⟩

/-- Canonical FrameCalc WP soundness proof for `kissat_forward_connect_subsumer`. -/
public theorem kissat_forward_connect_subsumer_wp (Γ : Env)
    (hCount : Γ.Has "kissat_count_occurrences" countOccurrencesSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec) :
    ∀ a m Q X, forwardConnectSubsumerSpec a m Q X →
      Func.wp Γ kissat_forward_connect_subsumer_body a m Q X := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X
    ⟨h, F_cur, fl, ar, wvec, wstk, wsort, R, hok, ha, hw, href, hm, hQ⟩
  exact kissat_forward_connect_subsumer_wp_framed Γ fwdEmpFrame fwdEmpFrame_ok
    (countOccurrencesSpecWith_emp_of_spec hCount) hPush (hp, cref, ()) m Q X
    ⟨h, F_cur, fl, ar, wvec, wstk, wsort, R, hok, ha, hw, href,
      by simpa only [fwdEmpFrame, sep_emp] using hm,
      fun oom' wl' wu' wvec' wstk' wsort' m' hok' hw' hm' =>
        hQ oom' wl' wu' wvec' wstk' wsort' m' hok' hw'
          (by simpa only [fwdEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Forward
