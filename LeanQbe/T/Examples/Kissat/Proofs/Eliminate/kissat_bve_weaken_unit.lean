/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kissat_bve_weaken_unit`
(`Proofs.Eliminate.kissat_bve_weaken_unit`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward

private theorem wunit_arrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h bveWeakenUnitArrs vs =
      (array (t := i32) h.flags vs.flags ⋆
       array (t := i32) h.watch_vec vs.watch_vec ⋆
       array (t := i32) h.arena vs.arena ⋆
       array (t := i32) h.watch_stk vs.watch_stk ⋆
       array (t := i32) h.extend_stk vs.extend_stk ⋆
       array (t := i32) h.scratch_buf vs.scratch_buf) := by
  simp only [bveWeakenUnitArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

private theorem wunit_sep_delBin {P0 P1 P2 P3 P4 P5 P6 P7 P8 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8) m ↔
    (P0 ⋆ P1 ⋆ P2 ⋆ P4 ⋆ P7 ⋆ (P3 ⋆ P5 ⋆ P6 ⋆ P8)) m := by
  have heq : (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P7 ⋆ P8) =
      (P0 ⋆ P1 ⋆ P2 ⋆ P4 ⋆ P7 ⋆ (P3 ⋆ P5 ⋆ P6 ⋆ P8)) := by ac_rfl
  rw [heq]

private theorem wunit_arrLens_delBin {h : FullHdr} {vs : ArrVals}
    {wu' nb' : BitVec 64} {fl' wvec' wstk' : List (BitVec 32)}
    (hl : ArrLensOk h bveWeakenUnitArrs vs)
    (hfl : fl'.length = h.max_vars.toNat) (hwv : wvec'.length = 4 * h.max_vars.toNat)
    (hws : wstk'.length = h.wcap.toNat) :
    ArrLensOk ((h.set_wusable wu').set_num_binary nb') bveWeakenUnitArrs
      { vs with flags := fl', watch_vec := wvec', watch_stk := wstk' } := by
  intro a ha
  have h0 := hl a ha
  cases a <;> simp only [ArrVals.get, expectedArrLen] at h0 ⊢ <;>
    first | exact h0 | exact hfl | exact hwv | exact hws

private theorem wunit_arrLens_garb {h : FullHdr} {vs : ArrVals} {ag' : BitVec 64}
    {ar' : List (BitVec 32)} (hl : ArrLensOk h bveWeakenUnitArrs vs)
    (har : ar'.length = vs.arena.length) :
    ArrLensOk (h.set_arena_garbage ag') bveWeakenUnitArrs { vs with arena := ar' } := by
  intro a ha
  have h0 := hl a ha
  cases a <;> simp only [ArrVals.get, expectedArrLen] at h0 ⊢ <;>
    first | exact h0 | exact har.trans h0

private theorem wunit_arrLens_ext {h : FullHdr} {vs : ArrVals} {el' : BitVec 64}
    {ext' : List (BitVec 32)} (hl : ArrLensOk h bveWeakenUnitArrs vs)
    (hext : ext'.length = vs.extend_stk.length) :
    ArrLensOk (h.set_extend_len el') bveWeakenUnitArrs { vs with extend_stk := ext' } := by
  intro a ha
  have h0 := hl a ha
  cases a <;> simp only [ArrVals.get, expectedArrLen] at h0 ⊢ <;>
    first | exact h0 | exact hext.trans h0

private theorem wunit_frame_delBin {h0 hL : FullHdr} {wu' nb' : BitVec 64}
    (hfr : BveWeakenFrame h0 hL) :
    BveWeakenFrame h0 ((hL.set_wusable wu').set_num_binary nb') :=
  hfr.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hfr.extend_len_le⟩

private theorem wunit_frame_garb {h0 hL : FullHdr} {ag' : BitVec 64}
    (hfr : BveWeakenFrame h0 hL) :
    BveWeakenFrame h0 (hL.set_arena_garbage ag') :=
  hfr.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hfr.extend_len_le⟩

private theorem wunit_frame_ext {h0 hL : FullHdr} {el' : BitVec 64}
    (hfr : BveWeakenFrame h0 hL) (hel : el'.toNat ≤ hL.extend_cap.toNat) :
    BveWeakenFrame h0 (hL.set_extend_len el') :=
  hfr.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hel⟩

private theorem wunit_unpack_mem {h0 hL : FullHdr} {vsL : ArrVals}
    {hp : BitVec 64} {F : ElimExtraFrame} {R : Mem 64 → Prop} {mL : Mem 64}
    (hcfg : h0.CfgEq hL)
    (hm : (Eq (hL.At hp) ⋆ ArrSet hL bveWeakenUnitArrs vsL ⋆ F hp hL ⋆ R) mL) :
    (Eq (hL.At hp) ⋆ array (t := i32) h0.flags vsL.flags ⋆
      array (t := i32) h0.watch_vec vsL.watch_vec ⋆ array (t := i32) h0.arena vsL.arena ⋆
      array (t := i32) h0.watch_stk vsL.watch_stk ⋆ array (t := i32) h0.extend_stk vsL.extend_stk ⋆
      array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ F hp hL ⋆ R) mL := by
  rw [wunit_arrSet_eq hL vsL] at hm
  have hp1 : hL.flags = h0.flags := congrArg FullHdrCfg.flags hcfg
  have hp2 : hL.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hcfg
  have hp3 : hL.arena = h0.arena := congrArg FullHdrCfg.arena hcfg
  have hp4 : hL.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hcfg
  have hp5 : hL.extend_stk = h0.extend_stk := congrArg FullHdrCfg.extend_stk hcfg
  have hp6 : hL.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hcfg
  rw [← hp1, ← hp2, ← hp3, ← hp4, ← hp5, ← hp6]
  simpa only [sep_assoc] using hm

private theorem wunit_pack_mem {h0 hL : FullHdr} {vsL : ArrVals}
    {hp : BitVec 64} {F : ElimExtraFrame} {R : Mem 64 → Prop} {mL : Mem 64}
    (hcfg : h0.CfgEq hL)
    (hm : (Eq (hL.At hp) ⋆ array (t := i32) h0.flags vsL.flags ⋆
      array (t := i32) h0.watch_vec vsL.watch_vec ⋆ array (t := i32) h0.arena vsL.arena ⋆
      array (t := i32) h0.watch_stk vsL.watch_stk ⋆ array (t := i32) h0.extend_stk vsL.extend_stk ⋆
      array (t := i32) h0.scratch_buf vsL.scratch_buf ⋆ F hp hL ⋆ R) mL) :
    (Eq (hL.At hp) ⋆ ArrSet hL bveWeakenUnitArrs vsL ⋆ F hp hL ⋆ R) mL := by
  rw [wunit_arrSet_eq hL vsL]
  have hp1 : hL.flags = h0.flags := congrArg FullHdrCfg.flags hcfg
  have hp2 : hL.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hcfg
  have hp3 : hL.arena = h0.arena := congrArg FullHdrCfg.arena hcfg
  have hp4 : hL.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hcfg
  have hp5 : hL.extend_stk = h0.extend_stk := congrArg FullHdrCfg.extend_stk hcfg
  have hp6 : hL.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hcfg
  rw [hp1, hp2, hp3, hp4, hp5, hp6]
  simpa only [sep_assoc] using hm

/-- Framed FrameCalc WP soundness proof for `kissat_bve_weaken_unit`. -/
public theorem kissat_bve_weaken_unit_wp_framed (Γ : Env)
    (F : ElimExtraFrame) (hF : ElimFrameOk F)
    (hDb : Γ.Has "kissat_delete_binary" (deleteBinarySpecWith F)) :
    ∀ a m Q X, bveWeakenUnitSpecWith F a m Q X →
      Func.wp Γ kissat_bve_weaken_unit_body a m Q X := by
  rintro ⟨hp, blk_lit, off, cnt, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vs, R, hb, hlens, ha, hsrch, hnd, hw, hblk, hcap_bd, hit, hm, hQ⟩
  have hmx : h.max_vars.toNat < 2 * dimacsBound := hb.max_vars_lt
  have hac : h.arena_cap.toNat < 2 * dimacsBound := hb.arena_cap_lt
  have hwc : h.wcap.toNat < 2 * dimacsBound := hb.wcap_lt
  have hsc : h.scratch_cap.toNat < dimacsBound := hb.scratch_cap_lt
  have hec : h.extend_cap.toNat < dimacsBound := hb.extend_cap_lt
  unfold dimacsBound at hmx hac hwc hsc hec
  have hcv : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.cur_vars_le
  have hal : h.arena_len.toNat ≤ h.arena_cap.toNat := hb.arena_len_le
  have hwl : h.wlen.toNat ≤ h.wcap.toNat := hb.wlen_le
  have hel : h.extend_len.toNat ≤ h.extend_cap.toNat := hb.extend_len_le
  have hm0 := wunit_unpack_mem rfl hm
  clear hm
  unfold Func.wp kissat_bve_weaken_unit_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ true h vs m (BveWeakenFrame.refl hel) hlens rfl ha hsrch hnd hw rfl
          (wunit_pack_mem rfl hm0)
    · ftactic =>
        exact hQ false h vs m (BveWeakenFrame.refl hel) hlens rfl ha hsrch hnd hw rfl
          (wunit_pack_mem rfl hm0)
    · ftactic =>
        have hel_lt : h.extend_len.toNat < h.extend_cap.toNat := by omega
        let LpSt := BitVec 32 × FullHdr × ArrVals
        let LpInv : LpSt → Mem 64 → Prop := fun (i, hL, vsL) mL =>
          i.toNat ≤ cnt.toNat ∧
          BveWeakenFrame h hL ∧ hL.extend_len = h.extend_len ∧
          ArrLensOk hL bveWeakenUnitArrs vsL ∧
          vsL.scratch_buf = vs.scratch_buf ∧
          ArenaClausesInv F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena ∧
          Spec.Arena.arenaLargeSrchOk (arenaClauseRefs vsL.arena hL.arena_len.toNat) vsL.arena ∧
          ArenaVarsNodup hL.arena_len.toNat vsL.arena ∧
          ModeWatchesInv F_cur hL.cur_vars.toNat hL.arena_len.toNat hL.wlen.toNat hL.dense_mode
            vsL.arena vsL.watch_vec vsL.watch_stk ∧
          arenaClauseRefs vsL.arena hL.arena_len.toNat =
            arenaClauseRefs vs.arena h.arena_len.toNat ∧
          (Eq (hL.At hp) ⋆ array (t := i32) h.flags vsL.flags ⋆
            array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.arena vsL.arena ⋆
            array (t := i32) h.watch_stk vsL.watch_stk ⋆
            array (t := i32) h.extend_stk vsL.extend_stk ⋆
            array (t := i32) h.scratch_buf vsL.scratch_buf ⋆ F hp hL ⋆ R) mL
        refine wp_while_state1 (t := i32) (α := LpSt) (fun s => s.1)
          (fun s => cnt.toNat - s.1.toNat) LpInv ?_ ?_
        · intro _ hL
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hL (0#32, h, vs) m
                ⟨by simp, BveWeakenFrame.refl hel, rfl, hlens, rfl, ha, hsrch, hnd, hw, rfl, hm0⟩
        · rintro _ ⟨i, hL, vsL⟩ mL
            ⟨hi_le, hfrL, helL, hlensL, hscrL, haL, hsrchL, hndL, hwL, hrefsL, hmL⟩ hLoop
          rw [Blocks.get_here]; dsimp only
          have hmvL : hL.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfrL.cfg
          have hacL : hL.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hfrL.cfg
          have hwcL : hL.wcap = h.wcap := congrArg FullHdrCfg.wcap hfrL.cfg
          have hscL : hL.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hfrL.cfg
          have hecL : hL.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfrL.cfg
          have hcvL : hL.cur_vars = h.cur_vars := hfrL.cur_vars
          have halL : hL.arena_len = h.arena_len := hfrL.arena_len
          have hwlL : hL.wlen = h.wlen := hfrL.wlen
          have hfl_lenL : vsL.flags.length = h.max_vars.toNat := by
            have h0 := hlensL .flags (by decide)
            dsimp only [ArrVals.get, expectedArrLen] at h0; rw [hmvL] at h0; exact h0
          have hwv_lenL : vsL.watch_vec.length = 4 * h.max_vars.toNat := by
            have h0 := hlensL .watch_vec (by decide)
            dsimp only [ArrVals.get, expectedArrLen] at h0; rw [hmvL] at h0; exact h0
          have har_lenL : vsL.arena.length = h.arena_cap.toNat := by
            have h0 := hlensL .arena (by decide)
            dsimp only [ArrVals.get, expectedArrLen] at h0; rw [hacL] at h0; exact h0
          have hws_lenL : vsL.watch_stk.length = h.wcap.toNat := by
            have h0 := hlensL .watch_stk (by decide)
            dsimp only [ArrVals.get, expectedArrLen] at h0; rw [hwcL] at h0; exact h0
          have hext_lenL : vsL.extend_stk.length = h.extend_cap.toNat := by
            have h0 := hlensL .extend_stk (by decide)
            dsimp only [ArrVals.get, expectedArrLen] at h0; rw [hecL] at h0; exact h0
          have hscr_lenL : vsL.scratch_buf.length = h.scratch_cap.toNat := by
            have h0 := hlensL .scratch_buf (by decide)
            dsimp only [ArrVals.get, expectedArrLen] at h0; rw [hscL] at h0; exact h0
          have halL_n : hL.arena_len.toNat = h.arena_len.toNat := congrArg BitVec.toNat halL
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hi_lt : i.toNat < cnt.toNat := by assumption
                have hoffi_n : (off + i).toNat = off.toNat + i.toNat := by
                  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                have hoffi_lt : (off + i).toNat < vsL.scratch_buf.length := by omega
                have hi1_n : (i + 1#32).toNat = i.toNat + 1 := by
                  rw [BitVec.toNat_add]; simp; omega
                have hw_eq : vs.scratch_buf[off.toNat + i.toNat]?.getD 0#32 =
                    vsL.scratch_buf[(off + i).toNat] := by
                  rw [← hscrL, ← hoffi_n, List.getElem?_eq_getElem hoffi_lt, Option.getD_some]
                have hitem := hit i.toNat hi_lt
                rw [hw_eq] at hitem
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    let JInv : (FullHdr × ArrVals) → Mem 64 → Prop := fun (hJ, vsJ) mJ =>
                      BveWeakenFrame h hJ ∧ hJ.extend_len = h.extend_len ∧
                      ArrLensOk hJ bveWeakenUnitArrs vsJ ∧
                      vsJ.scratch_buf = vs.scratch_buf ∧
                      ArenaClausesInv F_cur hJ.cur_vars.toNat hJ.arena_len.toNat vsJ.arena ∧
                      Spec.Arena.arenaLargeSrchOk
                        (arenaClauseRefs vsJ.arena hJ.arena_len.toNat) vsJ.arena ∧
                      ArenaVarsNodup hJ.arena_len.toNat vsJ.arena ∧
                      ModeWatchesInv F_cur hJ.cur_vars.toNat hJ.arena_len.toNat hJ.wlen.toNat
                        hJ.dense_mode vsJ.arena vsJ.watch_vec vsJ.watch_stk ∧
                      arenaClauseRefs vsJ.arena hJ.arena_len.toNat =
                        arenaClauseRefs vs.arena h.arena_len.toNat ∧
                      (Eq (hJ.At hp) ⋆ array (t := i32) h.flags vsJ.flags ⋆
                        array (t := i32) h.watch_vec vsJ.watch_vec ⋆
                        array (t := i32) h.arena vsJ.arena ⋆
                        array (t := i32) h.watch_stk vsJ.watch_stk ⋆
                        array (t := i32) h.extend_stk vsJ.extend_stk ⋆
                        array (t := i32) h.scratch_buf vsJ.scratch_buf ⋆ F hp hJ ⋆ R) mJ
                    refine wp_join_state0 (α := FullHdr × ArrVals) JInv ?_ ?_
                    · rintro _ ⟨hJ, vsJ⟩ mJ
                        ⟨hfrJ, helJ, hlJ, hscJ, haJ, hsrchJ, hndJ, hwJ, hrefsJ, hmJ⟩
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact hLoop (i + 1#32, hJ, vsJ) mJ (by dsimp only; rw [hi1_n]; omega)
                            ⟨by rw [hi1_n]; omega, hfrJ, helJ, hlJ, hscJ, haJ, hsrchJ, hndJ, hwJ,
                             hrefsJ, hmJ⟩
                    · intro _ hJ
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hbin : (vsL.scratch_buf[(off + i).toNat] &&& 0x80000000#32) ≠
                                0#32 := by
                              intro heq
                              exact (by assumption : ¬(vsL.scratch_buf[off.toNat + i.toNat] &&&
                                2147483648) = 0) (by simpa [hoffi_n] using heq)
                            unfold BveWeakItemOk at hitem
                            rw [ite_eq_left hbin] at hitem
                            have hptrs : hL.flags = h.flags ∧ hL.watch_vec = h.watch_vec ∧
                                hL.watch_stk = h.watch_stk :=
                              ⟨congrArg FullHdrCfg.flags hfrL.cfg,
                               congrArg FullHdrCfg.watch_vec hfrL.cfg,
                               congrArg FullHdrCfg.watch_stk hfrL.cfg⟩
                            refine wp_call_of_spec _ _ (hDb _ mL _ X ?_)
                            dsimp only [deleteBinarySpecWith, vals, Arg.val]
                            refine ⟨hL, vsL.flags, vsL.watch_vec, vsL.watch_stk,
                              array (t := i32) h.arena vsL.arena ⋆
                                array (t := i32) h.extend_stk vsL.extend_stk ⋆
                                array (t := i32) h.scratch_buf vsL.scratch_buf ⋆ R,
                              by rw [hmvL]; exact hb.max_vars_lt,
                              by rw [hwcL]; exact hb.wcap_lt,
                              by rw [hcvL, hmvL]; exact hcv,
                              by rw [hwlL, hwcL]; exact hwl,
                              by rw [hmvL]; exact hfl_lenL,
                              by rw [hmvL]; exact hwv_lenL,
                              by rw [hwcL]; exact hws_lenL,
                              modeWatchesInv_layout hwL,
                              by rw [hmvL]; omega,
                              by rw [hmvL]
                                 simpa [hoffi_n] using Nat.lt_of_lt_of_le hitem (by omega),
                              by rw [hptrs.1, hptrs.2.1, hptrs.2.2]; exact wunit_sep_delBin.mp hmL,
                              fun wu' nb' fl' wvec' wstk' m' hfl' hwv' hws' _ hmw_pres hm' => ?_⟩
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                let h1 := (hL.set_wusable wu').set_num_binary nb'
                                let vs1 := { vsL with
                                  flags := fl', watch_vec := wvec', watch_stk := wstk' }
                                refine hJ (h1, vs1) m'
                                  ⟨wunit_frame_delBin hfrL, helL,
                                   wunit_arrLens_delBin hlensL hfl' hwv' hws', hscrL,
                                   haL, hsrchL, hndL,
                                   hmw_pres F_cur hL.arena_len.toNat vsL.arena hwL,
                                   hrefsL, ?_⟩
                                rw [hptrs.1, hptrs.2.1, hptrs.2.2] at hm'
                                exact wunit_sep_delBin.mpr hm'
                        · ftactic =>
                            have hnb : (vsL.scratch_buf[(off + i).toNat] &&& 0x80000000#32) =
                                0#32 := by
                              simpa [hoffi_n] using (by assumption :
                                (vsL.scratch_buf[off.toNat + i.toNat] &&& 2147483648) = 0)
                            unfold BveWeakItemOk at hitem
                            rw [ite_eq_right (fun hne => hne hnb)] at hitem
                            have hrefL : vsL.scratch_buf[(off + i).toNat].toNat ∈
                                arenaClauseRefs vsL.arena hL.arena_len.toNat := by
                              rw [hrefsL]; exact hitem
                            have hwf := haL.refs_wf _ hrefL
                            have hw_ar : vsL.scratch_buf[(off + i).toNat].toNat <
                                vsL.arena.length := by omega
                            have hw2_ar : vsL.scratch_buf[(off + i).toNat].toNat + 2 <
                                vsL.arena.length := by omega
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rename_i ar1 har1 _ _ m1 hm1
                                let cr := vsL.scratch_buf[(off + i).toNat].toNat
                                have har1_eq : ar1 =
                                    vsL.arena.set cr (arenaHdr vsL.arena cr ||| 0x00080000#32) := by
                                  simp only [cr, hoffi_n]
                                  rw [har1]; unfold arenaHdr
                                  rw [List.getElem?_eq_getElem (by simpa [hoffi_n] using hw_ar),
                                    Option.getD_some]
                                have hmg := arenaClausesInv_markGarb (by omega) haL hrefL
                                have hrefs1 : arenaClauseRefs ar1 hL.arena_len.toNat =
                                    arenaClauseRefs vs.arena h.arena_len.toNat := by
                                  rw [har1_eq, hmg.1, hrefsL]
                                have ha1 : ArenaClausesInv F_cur hL.cur_vars.toNat
                                    hL.arena_len.toNat ar1 := har1_eq ▸ hmg.2.1
                                have hnd1 : ArenaVarsNodup hL.arena_len.toNat ar1 :=
                                  har1_eq ▸ hmg.2.2.1 hndL
                                have hw1 : ModeWatchesInv F_cur hL.cur_vars.toNat
                                    hL.arena_len.toNat hL.wlen.toNat hL.dense_mode
                                    ar1 vsL.watch_vec vsL.watch_stk :=
                                  modeWatchesInv_with_refs hwL
                                    (fun r hr => by rw [har1_eq, hmg.1]; exact hr)
                                let ag' := hL.arena_garbage + 3#64 +
                                  BitVec.setWidth 64 (ar1[cr + 2]'(by
                                    rw [har1_eq, List.length_set]; exact hw2_ar))
                                let h1 := hL.set_arena_garbage ag'
                                let vs1 := { vsL with arena := ar1 }
                                have hFeq : F hp hL = F hp h1 := hF hp hL h1 rfl
                                have hsrch1 : Spec.Arena.arenaLargeSrchOk
                                    (arenaClauseRefs ar1 h1.arena_len.toNat) ar1 :=
                                  har1_eq ▸ arenaLargeSrchOk_markGarb (by omega) haL hrefL hsrchL
                                refine hJ (h1, vs1) m1
                                  ⟨wunit_frame_garb hfrL, helL,
                                   wunit_arrLens_garb hlensL (by rw [har1_eq, List.length_set]),
                                   hscrL, ha1, hsrch1, hnd1, hw1, hrefs1, ?_⟩
                                rw [← hFeq]
                                simp only [vs1, h1, ag', cr, hoffi_n, sep_assoc] at hm1 ⊢
                                exact hm1
            · ftactic =>
                have hel_ltL : hL.extend_len.toNat < vsL.extend_stk.length := by
                  rw [helL]; omega
                have hptrs_ext : hL.extend_stk = h.extend_stk :=
                  congrArg FullHdrCfg.extend_stk hfrL.cfg
                have hmL' : (Eq (hL.At hp) ⋆ array (t := i32) h.flags vsL.flags ⋆
                    array (t := i32) h.watch_vec vsL.watch_vec ⋆
                    array (t := i32) h.arena vsL.arena ⋆
                    array (t := i32) h.watch_stk vsL.watch_stk ⋆
                    array (t := i32) hL.extend_stk vsL.extend_stk ⋆
                    array (t := i32) h.scratch_buf vsL.scratch_buf ⋆ F hp hL ⋆ R) mL := by
                  rw [hptrs_ext]; exact hmL
                clear hmL
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i ext1 hext1 _ _ m1 hm1
                    have hel1_n : (hL.extend_len + 1#64).toNat = hL.extend_len.toNat + 1 := by
                      rw [BitVec.toNat_add]; simp; omega
                    let hFin := hL.set_extend_len (hL.extend_len + 1#64)
                    let vsFin := { vsL with extend_stk := ext1 }
                    have hFeq : F hp hL = F hp hFin := hF hp hL hFin rfl
                    refine hQ true hFin vsFin m1
                      (wunit_frame_ext hfrL (by rw [hel1_n, hecL, helL]; omega))
                      (wunit_arrLens_ext hlensL (by rw [hext1, List.length_set]))
                      hscrL haL hsrchL hndL hwL hrefsL ?_
                    refine wunit_pack_mem (h0 := h) (hL := hFin) (vsL := vsFin) hfrL.cfg ?_
                    rw [← hFeq]
                    rw [hptrs_ext] at hm1
                    simpa only [vsFin, hFin, sep_assoc] using hm1

/-- Canonical FrameCalc WP soundness proof for `kissat_bve_weaken_unit`. -/
public theorem kissat_bve_weaken_unit_wp (Γ : Env)
    (hDb : Γ.Has "kissat_delete_binary" deleteBinarySpec) :
    ∀ a m Q X, bveWeakenUnitSpec a m Q X →
      Func.wp Γ kissat_bve_weaken_unit_body a m Q X := by
  rintro ⟨hp, blk_lit, off, cnt, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vs, R, hb, hlens, ha, hsrch, hnd, hw, hblk, hcap_bd, hit, hm, hQ⟩
  exact kissat_bve_weaken_unit_wp_framed Γ elimEmpFrame elimEmpFrame_ok hDb
    (hp, blk_lit, off, cnt, ()) m Q X
    ⟨h, F_cur, vs, R, hb, hlens, ha, hsrch, hnd, hw, hblk, hcap_bd, hit,
      by simpa only [elimEmpFrame, sep_emp] using hm,
      fun ok h' vs' m' hfr hl' hsc ha' hsrch' hnd' hw' hrefs hm' =>
        hQ ok h' vs' m' hfr hl' hsc ha' hsrch' hnd' hw' hrefs
          (by simpa only [elimEmpFrame, sep_emp] using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
