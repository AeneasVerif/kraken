/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Sweep.Spec
public import LeanQbe.T.Examples.Kissat.Src.Sweep
import LeanQbe.T.Examples.Kissat.Proof.Kitten.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Sweep.WpCone1
import LeanQbe.T.Examples.Kissat.Proof.Sweep.WpConeBin
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics1
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.ProofKit

/-!
# Step 13 `kissat_sweep_add_cone` WP Proof (`Kissat.Proof.Sweep.WpCone`)

Proves `kissat_sweep_add_cone_wp` (`1/20` of `Src.Sweep.fns`) matching `Spec.fullM6SweepConeSpec`,
composing `step13_cone_bin_watch_body_wp` (`WpConeBin`) and `step13_cone_occ_watch_body_wp`
(`WpCone1`) inside the merged watch/polarity loops.
Zero legacy imports; zero `@[expose]` on theorems, lemmas, or sections.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Sweep

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T LeanQbe.T.C0HeadStep LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Kitten

open scoped FullArenaTactics FullK6DynMem M6SweepTactics

private theorem cone_getElem_congr {α : Type} {xs : List α} {i j : Nat}
    (h : i = j) (hi : i < xs.length) (hj : j < xs.length) : xs[i]'hi = xs[j]'hj := by
  subst h; rfl

private theorem s13_cone_call_k6_init {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hInit : Γ.Has "kitten_init" Kitten.Spec.step13K6InitSpec)
    {c : FullCfg} {L : K6Layout} {s : FullState} {mv : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [] → Expr Val Cont rs}
    (hcap : k6MinScr ≤ c.scratch_cap) (hLscr : L.scrLen = c.scratch_cap)
    (hLmv : L.maxV = k6MaxV c.scratch_cap) (hmv_le : mv.toNat ≤ k6MaxV c.scratch_cap)
    (hlen : s.LengthsOk c)
    (hclean : K6HwmClean L (s.scratch.glue_used[33]?.getD 0#32)
      (k6StateOfScratch L s.scratch.scratch_buf))
    (hm : (FullMem c s ⋆ R) m)
    (hk : ∀ (scr0 gu0 : List (BitVec 32)) (m0 : Mem 64),
      ({ s with scratch := { s.scratch with scratch_buf := scr0, glue_used := gu0 } } :
        FullState).LengthsOk c →
      (∀ i < 64, i ≠ 33 → gu0[i]? = s.scratch.glue_used[i]?) →
      K6HwmClean L (gu0[33]?.getD 0#32) (k6StateOfScratch L scr0) →
      (∀ P, K6Inv L P (k6StateOfScratch L scr0)) → K6TrailSynced (k6StateOfScratch L scr0) →
      (k6StateOfScratch L scr0).nv = mv → (k6StateOfScratch L scr0).nc = 0#32 →
      (k6StateOfScratch L scr0).lvl = 0#32 → (k6StateOfScratch L scr0).trl_end = 0#32 →
      (k6StateOfScratch L scr0).nassump = 0#32 →
      (FullMem c { s with scratch := { s.scratch with scratch_buf := scr0, glue_used := gu0 } } ⋆
        R) m0 →
      wp Γ Q X (k ()) m0) :
    wp Γ Q X (.call (as := [i64, i32]) (bs := []) "kitten_init"
      (Arg.var c.hdr, Arg.var mv, ()) k) m := by
  m6_call hInit
  refine ⟨c, s, R, rfl, hlen, hm, fun h => by dsimp only [Arg.val_var] at h; omega,
    fun _ _ => ⟨L, hLscr, hLmv, hclean, ?_⟩⟩
  intro scr0 gu0 m0
  dsimp only
  intro hlen0 _ hgu0 _ _ hcl0 hinv0 hsy0 hnv0 hnc0 hlvl0 _ htr0 _ _ hna0 _ _ _ hm0
  exact hk scr0 gu0 m0 hlen0 hgu0 hcl0 hinv0 hsy0 hnv0 hnc0 hlvl0 htr0 hna0 hm0

private theorem step13_cone_seed_init_ok {c : FullCfg} {F_cur : List (List Nat)}
    {L : K6Layout} {s : FullState} {mv root_v : BitVec 32} {scr0 gu0 : List (BitVec 32)}
    (hlen : s.LengthsOk c) (hLscr : L.scrLen = c.scratch_cap)
    (hmv_pos : 1 ≤ mv.toNat) (hmv_le : mv.toNat ≤ L.maxV) (hroot : root_v.toNat < s.core.cur_vars)
    (htmk : ∀ i < s.core.cur_vars, s.scratch.tarjan_mark[i]?.getD 0#32 = 0#32)
    (hlen0 : ({ s with scratch :=
      { s.scratch with scratch_buf := scr0, glue_used := gu0 } } : FullState).LengthsOk c)
    (hgu0 : ∀ i < 64, i ≠ 33 → gu0[i]? = s.scratch.glue_used[i]?)
    (hcl0 : K6HwmClean L (gu0[33]?.getD 0#32) (k6StateOfScratch L scr0))
    (hinv0 : ∀ P, K6Inv L P (k6StateOfScratch L scr0))
    (hsy0 : K6TrailSynced (k6StateOfScratch L scr0))
    (hnv0 : (k6StateOfScratch L scr0).nv = mv) (hnc0 : (k6StateOfScratch L scr0).nc = 0#32)
    (hlvl0 : (k6StateOfScratch L scr0).lvl = 0#32)
    (htr0 : (k6StateOfScratch L scr0).trl_end = 0#32)
    (hna0 : (k6StateOfScratch L scr0).nassump = 0#32) :
    let seed : BitVec 32 := (root_v ^^^ 2654435769#32) ||| 1#32
    let scr1 := scr0.set (L.k6Base + 25) seed
    let s1 : FullState :=
      { s with scratch := { s.scratch with
        work_stk1 := s.scratch.work_stk1.set 0 root_v,
        tarjan_mark := s.scratch.tarjan_mark.set root_v.toNat 1#32,
        scratch_buf := scr1, glue_used := gu0 } }
    s1.LengthsOk c ∧ AgreesExcept step13ConeMask s s1 ∧ S13GuOk L s 1 s1 ∧
      FidConeInv F_cur L mv s1 1 0 := by
  intro seed scr1 s1
  have hscr0 : scr0.length = c.scratch_cap := hlen0.scratch_ok.scratch_buf_len
  have hscr1_len : scr1.length = L.scrLen := by
    dsimp only [scr1]; rw [List.length_set, hscr0, hLscr]
  have hscr1_cap : scr1.length = c.scratch_cap := hscr1_len.trans hLscr
  obtain ⟨hnv25, hnc25, hlvl25, htr25, hna25, hsy25, hinv25, hcl25⟩ :=
    s13_k6StateOfScratch_set25 L scr0 seed (hscr0.trans hLscr.symm)
  have hlen0_25 :
      ({ s with scratch := { s.scratch with scratch_buf := scr1, glue_used := gu0 } } :
        FullState).LengthsOk c :=
    ⟨hlen0.core_ok, { hlen0.scratch_ok with scratch_buf_len := hscr1_cap }⟩
  exact step13_cone_init_ok (F_cur := F_cur) hlen hLscr hmv_pos hmv_le hroot htmk
    hscr1_len hlen0_25 hgu0 (hcl25 _ hcl0) (fun P => hinv25 P (hinv0 P))
    (hsy25 hsy0) (hnv25.trans hnv0) (hnc25.trans hnc0) (hlvl25.trans hlvl0)
    (htr25.trans htr0) (hna25.trans hna0)

private theorem step13_cone_wvec_bounds {c : FullCfg} {F_cur : List (List Nat)}
    {L : K6Layout} {mv : BitVec 32} {s st_p : FullState} {cv qi_l pol : BitVec 32}
    {nv_p nc_p : Nat}
    (hlen : s.LengthsOk c) (hb_p : Step13ConeBase F_cur L mv c s cv qi_l nv_p nc_p st_p)
    (hqi : qi_l.toNat < nv_p) (hpol : pol.toNat < 2) :
    let lit := (cv <<< (1 : Nat)) ||| pol
    (lit.toNat < 2 * s.core.cur_vars) ∧
      (BitVec.setWidth 64 lit <<< 1).toNat < st_p.core.wvec.length ∧
      (BitVec.setWidth 64 lit <<< 1 + 1#64).toNat < st_p.core.wvec.length := by
  intro lit
  have hcv_s : cv.toNat < s.core.cur_vars := by
    have h1 := hb_p.hcone.fwd qi_l.toNat hqi
    have h2 := congrArg FullCoreState.cur_vars (s13ConeMask_core_eq hb_p.hag)
    rw [hb_p.hwk, h2] at h1; exact h1.1
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hcv_le := hlen.core_ok.cur_vars_le
  have hcv_lt31 : cv.toNat < 2 ^ 31 := by omega
  have hlit_eq : lit.toNat = 2 * cv.toNat + pol.toNat :=
    m6_bv32_shl1_or_pol cv pol hcv_lt31 hpol
  have hlit_lt : lit.toNat < 2 * s.core.cur_vars := by omega
  have hwvec_len := hb_p.hlen.core_ok.wvec_len
  refine ⟨hlit_lt, ?_, ?_⟩
  · rw [hwvec_len, m6_bv64_shl1]; omega
  · rw [hwvec_len, m6_bv64_shl1_add1]; omega

private theorem step13_cone_setup_facts {c : FullCfg} {L : K6Layout}
    (hLmv : L.maxV = k6MaxV c.scratch_cap) :
    let mv : BitVec 32 := (BitVec.ofNat 64 (k6MaxV c.scratch_cap)).setWidth 32
    mv = L.mv32 ∧ mv.toNat = L.maxV ∧ (mv * 3#32).toNat = L.maxOrig ∧
      c.pScratchBuf + BitVec.setWidth 64 ((1280 : BitVec 32) + (mv <<< (1 : Nat))) * 4 =
        L.kPtr c.pScratchBuf := by
  intro mv
  have hmL := L.hmaxV
  have hmv_eq : mv = L.mv32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [mv, K6PtrTactics.k6_mv32_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hLmv]
  have hmv_nat : mv.toNat = L.maxV := by rw [hmv_eq, K6PtrTactics.k6_mv32_toNat]
  have hmo_nat : (mv * 3#32).toNat = L.maxOrig := by unfold K6Layout.maxOrig; bv_omega
  exact ⟨hmv_eq, hmv_nat, hmo_nat, m6_k6Ptr_eq hLmv (by omega)⟩

private theorem step13_cone_cv_lt_tm {c : FullCfg} {F_cur : List (List Nat)} {L : K6Layout}
    {mv : BitVec 32} {st_l : FullState} {qi_l : BitVec 32} {nv_l nc_l : Nat}
    (hlen_l : st_l.LengthsOk c) (hcone_l : FidConeInv F_cur L mv st_l nv_l nc_l)
    (hqi_nv : qi_l.toNat < nv_l)
    (hqi_ws : (BitVec.setWidth 64 qi_l).toNat < st_l.scratch.work_stk1.length) :
    (BitVec.setWidth 64
      (st_l.scratch.work_stk1[(BitVec.setWidth 64 qi_l).toNat]'hqi_ws)).toNat <
      st_l.scratch.tarjan_mark.length := by
  have hbd : qi_l.toNat < st_l.scratch.work_stk1.length := bv_c0_zext32_64 qi_l ▸ hqi_ws
  have hwk_cv : (st_l.scratch.work_stk1[qi_l.toNat]?.getD 0#32).toNat =
      (st_l.scratch.work_stk1[(BitVec.setWidth 64 qi_l).toNat]'hqi_ws).toNat := by
    rw [List.getElem?_eq_getElem hbd, Option.getD_some]
    exact congrArg BitVec.toNat (cone_getElem_congr (bv_c0_zext32_64 qi_l).symm hbd hqi_ws)
  have hfwd := (hcone_l.fwd qi_l.toNat hqi_nv).1
  rw [bv_c0_zext32_64, hlen_l.scratch_ok.tarjan_mark_len]
  have := hlen_l.core_ok.cur_vars_le; omega

private theorem step13_cone_cur_var_facts {c : FullCfg} {F_cur : List (List Nat)} {L : K6Layout}
    {mv : BitVec 32} {s st_l : FullState} {qi_l : BitVec 32} {nv_l nc_l : Nat}
    (hlen_l : st_l.LengthsOk c) (hag_l : AgreesExcept step13ConeMask s st_l)
    (hgu_l : S13GuOk L s nv_l st_l) (hcone_l : FidConeInv F_cur L mv st_l nv_l nc_l)
    (hqi_nv : qi_l.toNat < nv_l)
    (hqi_ws : (BitVec.setWidth 64 qi_l).toNat < st_l.scratch.work_stk1.length)
    (hcv_tm : (BitVec.setWidth 64
      (st_l.scratch.work_stk1[(BitVec.setWidth 64 qi_l).toNat]'hqi_ws)).toNat <
      st_l.scratch.tarjan_mark.length) :
    let cv := st_l.scratch.work_stk1[(BitVec.setWidth 64 qi_l).toNat]'hqi_ws
    (st_l.scratch.tarjan_mark[(BitVec.setWidth 64 cv).toNat]'hcv_tm =
      st_l.scratch.tarjan_mark[cv.toNat]?.getD 0#32) ∧
      (qi_l + 1#32).toNat = qi_l.toNat + 1 ∧
      Step13ConeBase F_cur L mv c s cv qi_l nv_l nc_l st_l := by
  intro cv
  have hwk_cv : (st_l.scratch.work_stk1[qi_l.toNat]?.getD 0#32).toNat = cv.toNat := by
    have hbd : qi_l.toNat < st_l.scratch.work_stk1.length := bv_c0_zext32_64 qi_l ▸ hqi_ws
    rw [List.getElem?_eq_getElem hbd, Option.getD_some]
    exact congrArg BitVec.toNat (cone_getElem_congr (bv_c0_zext32_64 qi_l).symm hbd hqi_ws)
  have hfwd_l := hcone_l.fwd qi_l.toNat hqi_nv
  rw [hwk_cv] at hfwd_l
  have hcur_eq : st_l.scratch.tarjan_mark[(BitVec.setWidth 64 cv).toNat]'hcv_tm =
      st_l.scratch.tarjan_mark[cv.toNat]?.getD 0#32 := by
    have hbd : cv.toNat < st_l.scratch.tarjan_mark.length := bv_c0_zext32_64 cv ▸ hcv_tm
    rw [List.getElem?_eq_getElem hbd, Option.getD_some]
    exact cone_getElem_congr (bv_c0_zext32_64 cv) hcv_tm hbd
  have hqi1 : (qi_l + 1#32).toNat = qi_l.toNat + 1 := m6_bv32_add1 (by
    have hmx := c.hmaxv; unfold dimacsBound at hmx
    have := hcone_l.nv_le_cv; have := hlen_l.core_ok.cur_vars_le; omega)
  exact ⟨hcur_eq, hqi1, ⟨hlen_l, hag_l, hgu_l, hcone_l, hfwd_l.2, hwk_cv⟩⟩

private theorem step13_cone_watch_slice_facts {s st_p : FullState} {cv pol : BitVec 32}
    (hshl_cv : cv <<< 1#32 = cv <<< (1 : Nat))
    (h2l_bd : (BitVec.setWidth 64 ((cv <<< (1 : Nat)) ||| pol) <<< 1).toNat <
      st_p.core.wvec.length)
    (h2l1_bd : (BitVec.setWidth 64 ((cv <<< (1 : Nat)) ||| pol) <<< 1 + 1#64).toNat <
      st_p.core.wvec.length)
    (hwo : (BitVec.setWidth 64 (st_p.core.wvec[(BitVec.setWidth 64
      ((cv <<< (1 : Nat)) ||| pol) <<< 1).toNat]'h2l_bd)).toNat =
      fullWatchOffCore s.core ((cv <<< (1 : Nat)) ||| pol).toNat)
    (hend_eq : (BitVec.setWidth 64 (st_p.core.wvec[(BitVec.setWidth 64
      ((cv <<< (1 : Nat)) ||| pol) <<< 1).toNat]'h2l_bd) +
      BitVec.setWidth 64 (st_p.core.wvec[(BitVec.setWidth 64
        ((cv <<< (1 : Nat)) ||| pol) <<< 1 + 1#64).toNat]'h2l1_bd)).toNat =
      fullWatchOffCore s.core ((cv <<< (1 : Nat)) ||| pol).toNat +
        fullWatchSizeCore s.core ((cv <<< (1 : Nat)) ||| pol).toNat)
    (hwo_le : (BitVec.setWidth 64 (st_p.core.wvec[(BitVec.setWidth 64
      ((cv <<< (1 : Nat)) ||| pol) <<< 1).toNat]'h2l_bd)).toNat ≤
      (BitVec.setWidth 64 (st_p.core.wvec[(BitVec.setWidth 64
        ((cv <<< (1 : Nat)) ||| pol) <<< 1).toNat]'h2l_bd) +
      BitVec.setWidth 64 (st_p.core.wvec[(BitVec.setWidth 64
        ((cv <<< (1 : Nat)) ||| pol) <<< 1 + 1#64).toNat]'h2l1_bd)).toNat)
    (hend_ws : (BitVec.setWidth 64 (st_p.core.wvec[(BitVec.setWidth 64
      ((cv <<< (1 : Nat)) ||| pol) <<< 1).toNat]'h2l_bd) +
      BitVec.setWidth 64 (st_p.core.wvec[(BitVec.setWidth 64
        ((cv <<< (1 : Nat)) ||| pol) <<< 1 + 1#64).toNat]'h2l1_bd)).toNat ≤
      s.core.wstk.length) :
    let wOff := BitVec.setWidth 64 (st_p.core.wvec[(BitVec.setWidth 64
      ((cv <<< 1#32) ||| pol) <<< 1).toNat]'(by simp only [hshl_cv]; exact h2l_bd))
    let wSz := BitVec.setWidth 64 (st_p.core.wvec[(BitVec.setWidth 64
      ((cv <<< 1#32) ||| pol) <<< 1 + 1#64).toNat]'(by simp only [hshl_cv]; exact h2l1_bd))
    let pWEnd := wOff + wSz
    wOff.toNat = fullWatchOffCore s.core ((cv <<< (1 : Nat)) ||| pol).toNat ∧
      pWEnd.toNat = fullWatchOffCore s.core ((cv <<< (1 : Nat)) ||| pol).toNat +
        fullWatchSizeCore s.core ((cv <<< (1 : Nat)) ||| pol).toNat ∧
      wOff.toNat ≤ pWEnd.toNat ∧ pWEnd.toNat ≤ s.core.wstk.length := by
  intro wOff wSz pWEnd
  have hwOff_def : wOff = BitVec.setWidth 64 (st_p.core.wvec[(BitVec.setWidth 64
      ((cv <<< (1 : Nat)) ||| pol) <<< 1).toNat]'h2l_bd) :=
    congrArg (BitVec.setWidth 64) (cone_getElem_congr (by simp only [hshl_cv]) _ h2l_bd)
  have hwSz_def : wSz = BitVec.setWidth 64 (st_p.core.wvec[(BitVec.setWidth 64
      ((cv <<< (1 : Nat)) ||| pol) <<< 1 + 1#64).toNat]'h2l1_bd) :=
    congrArg (BitVec.setWidth 64) (cone_getElem_congr (by simp only [hshl_cv]) _ h2l1_bd)
  rw [show pWEnd = wOff + wSz from rfl, hwOff_def, hwSz_def]
  exact ⟨hwo, hend_eq, hwo_le, hend_ws⟩

private theorem step13_cone_w0_facts {c : FullCfg} {F_cur : List (List Nat)} {L : K6Layout}
    {mv : BitVec 32} {s st_p st_w : FullState} {cv qi_l cur_tmk : BitVec 32}
    {nv_p nc_p nv_w nc_w : Nat} {pw pWEnd : BitVec 64}
    (hlen : s.LengthsOk c) (hb_p : Step13ConeBase F_cur L mv c s cv qi_l nv_p nc_p st_p)
    (hb_w : Step13ConeBase F_cur L mv c s cv qi_l nv_w nc_w st_w)
    (hcur_p : cur_tmk - 1#32 = st_p.scratch.tarjan_mark[cv.toNat]?.getD 0#32 - 1#32)
    (hwstk_eq : st_w.core.wstk = s.core.wstk) (hp_lt : pw.toNat < pWEnd.toNat)
    (hwEnd_ws : pWEnd.toNat ≤ s.core.wstk.length) :
    ∃ hp_wstk : pw.toNat < st_w.core.wstk.length,
      (pw + 1#64).toNat = pw.toNat + 1 ∧ (pw + 1#64 + 1#64).toNat = pw.toNat + 2 ∧
      s.core.wstk[pw.toNat]? = some (st_w.core.wstk[pw.toNat]'hp_wstk) ∧
      cur_tmk - 1#32 = st_w.scratch.tarjan_mark[cv.toNat]?.getD 0#32 - 1#32 := by
  have hwcap := c.hwcap; unfold dimacsBound at hwcap
  have hp_len := hlen.core_ok.wstk_len_arr
  have hp_wstk : pw.toNat < st_w.core.wstk.length := fid_cone_hp_wstk hwstk_eq hp_lt hwEnd_ws
  have hp1_nat : (pw + 1#64).toNat = pw.toNat + 1 :=
    fid_cone_wstk_p_toNat_eq pw (by have := hlen.core_ok.wlen_le; omega)
  have hp2_nat : (pw + 1#64 + 1#64).toNat = pw.toNat + 2 := by
    have := fid_cone_wstk_p_toNat_eq (pw + 1#64) (by omega); omega
  have hw0_s : s.core.wstk[pw.toNat]? = some (st_w.core.wstk[pw.toNat]'hp_wstk) := by
    have hbd : pw.toNat < s.core.wstk.length := hwstk_eq ▸ hp_wstk
    rw [List.getElem?_eq_getElem hbd]
    congr 1
    exact Option.some.inj (by
      rw [← List.getElem?_eq_getElem hbd, ← List.getElem?_eq_getElem hp_wstk, hwstk_eq])
  refine ⟨hp_wstk, hp1_nat, hp2_nat, hw0_s, ?_⟩
  rw [hcur_p, hb_p.htmk, hb_w.htmk]

private theorem step13_cone_hp_lt {xs : List (BitVec 32)} {cv cv0 pol : BitVec 32}
    {pw : BitVec 64} (hcv : cv = cv0)
    (h1 : (BitVec.setWidth 64 ((cv <<< 1#32) ||| pol) <<< 1).toNat < xs.length)
    (h2 : (BitVec.setWidth 64 ((cv <<< 1#32) ||| pol) <<< 1 + 1#64).toNat < xs.length)
    {hb1 : (cv0 <<< (1 : Nat) ||| pol).toNat * 2 ^ (1 : Nat) % 2 ^ 64 < xs.length}
    {hb2 : ((cv0 <<< (1 : Nat) ||| pol).toNat * 2 ^ (1 : Nat) + 1) % 2 ^ 64 < xs.length}
    (hc : pw.toNat <
      ((xs[(cv0 <<< (1 : Nat) ||| pol).toNat * 2 ^ (1 : Nat) % 2 ^ 64]'hb1).toNat +
       (xs[((cv0 <<< (1 : Nat) ||| pol).toNat * 2 ^ (1 : Nat) + 1) % 2 ^ 64]'hb2).toNat) %
        2 ^ 64) :
    pw.toNat < (BitVec.setWidth 64
      (xs[(BitVec.setWidth 64 ((cv <<< 1#32) ||| pol) <<< 1).toNat]'h1) +
      BitVec.setWidth 64
        (xs[(BitVec.setWidth 64 ((cv <<< 1#32) ||| pol) <<< 1 + 1#64).toNat]'h2)).toNat := by
  have hshl : cv <<< 1#32 = cv0 <<< (1 : Nat) := by
    rw [hcv]; exact BitVec.eq_of_toNat_eq (by simp)
  have hi1 : (BitVec.setWidth 64 ((cv <<< 1#32) ||| pol) <<< 1).toNat =
      (cv0 <<< (1 : Nat) ||| pol).toNat * 2 ^ (1 : Nat) % 2 ^ 64 := by
    rw [hshl, BitVec.toNat_shiftLeft, bv_c0_zext32_64, Nat.shiftLeft_eq]
  have hi2 : (BitVec.setWidth 64 ((cv <<< 1#32) ||| pol) <<< 1 + 1#64).toNat =
      ((cv0 <<< (1 : Nat) ||| pol).toNat * 2 ^ (1 : Nat) + 1) % 2 ^ 64 := by
    rw [hshl, BitVec.toNat_add, BitVec.toNat_shiftLeft, bv_c0_zext32_64, Nat.shiftLeft_eq,
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_add_mod]
  have g1 : (xs[(BitVec.setWidth 64 ((cv <<< 1#32) ||| pol) <<< 1).toNat]'h1).toNat =
      (xs[(cv0 <<< (1 : Nat) ||| pol).toNat * 2 ^ (1 : Nat) % 2 ^ 64]'hb1).toNat :=
    congrArg BitVec.toNat (cone_getElem_congr hi1 h1 hb1)
  have g2 : (xs[(BitVec.setWidth 64 ((cv <<< 1#32) ||| pol) <<< 1 + 1#64).toNat]'h2).toNat =
      (xs[((cv0 <<< (1 : Nat) ||| pol).toNat * 2 ^ (1 : Nat) + 1) % 2 ^ 64]'hb2).toNat :=
    congrArg BitVec.toNat (cone_getElem_congr hi2 h2 hb2)
  rw [BitVec.toNat_add, bv_c0_zext32_64, bv_c0_zext32_64, g1, g2]; exact hc

private theorem step13_cone_mc_clamp_le {cap LmaxO : Nat} {comp : BitVec 32}
    (hmo : ((BitVec.ofNat 64 (k6MaxV cap)).setWidth 32 * 3#32).toNat = LmaxO)
    (h : ¬ ((BitVec.ofNat 64 (k6MaxV cap)).setWidth 32).toNat * (3 : BitVec 32).toNat % 2 ^ 32 <
      (1024 : BitVec 32).toNat * 2 ^ (comp.toNat % 32) % 2 ^ 32) :
    ((1024 : BitVec 32) <<< (comp.toNat % 32)).toNat ≤ LmaxO := by
  have h1 : ¬ (((BitVec.ofNat 64 (k6MaxV cap)).setWidth 32) * 3#32).toNat <
      ((1024 : BitVec 32) <<< (comp.toNat % 32)).toNat := by
    simpa only [BitVec.toNat_mul, show (3#32 : BitVec 32).toNat = 3 from rfl,
      show (3 : BitVec 32).toNat = 3 from rfl, BitVec.toNat_shiftLeft,
      show (1024 : BitVec 32).toNat = 1024 from rfl, Nat.shiftLeft_eq] using h
  have := Nat.le_of_not_lt h1; omega

private theorem step13_cone_mv_clamp_le {cap : Nat} {comp : BitVec 32}
    (h : ¬ k6MaxV cap % 2 ^ 64 % 2 ^ 32 <
      (256 : BitVec 32).toNat * 2 ^ (comp.toNat % 32) % 2 ^ 32) :
    ((256 : BitVec 32) <<< (comp.toNat % 32)).toNat ≤
      ((BitVec.ofNat 64 (k6MaxV cap)).setWidth 32).toNat := by
  have h1 : ¬ ((BitVec.ofNat 64 (k6MaxV cap)).setWidth 32).toNat <
      ((256 : BitVec 32) <<< (comp.toNat % 32)).toNat := by
    simpa only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq] using h
  exact Nat.le_of_not_lt h1

private theorem step13_cone_comp_le {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    (h : ¬ (5 : BitVec 32).toNat < (s.scratch.glue_used[(28 : Nat) % 2 ^ 64]'(by
      rw [hlen.scratch_ok.glue_used_len]; decide)).toNat) :
    (s.scratch.glue_used[(BitVec.ofNat 64 28).toNat]'(by
      rw [hlen.scratch_ok.glue_used_len]; decide)).toNat ≤ 5 := by
  have hle := Nat.le_of_not_lt h
  simpa only [show (5 : BitVec 32).toNat = 5 from rfl,
    show (BitVec.ofNat 64 28).toNat = 28 from rfl, show (28 : Nat) % 2 ^ 64 = 28 from rfl] using hle

private theorem step13_cone_mv_clamp_ge {comp : BitVec 32} (hc : comp.toNat ≤ 5) :
    256 ≤ ((256 : BitVec 32) <<< (comp.toNat % 32)).toNat := by
  rw [BitVec.toNat_shiftLeft, show (256 : BitVec 32).toNat = 256 from rfl,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : comp.toNat < 32)]
  have h1 : 1 ≤ 2 ^ comp.toNat := Nat.one_le_pow _ _ (by decide)
  have h2 : 2 ^ comp.toNat ≤ 32 := Nat.pow_le_pow_right (by decide) hc
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem step13_cone_exit_amem {c : FullCfg} {F_cur : List (List Nat)} {L : K6Layout}
    {mv nv : BitVec 32} {nc : Nat} {st_e : FullState} {R : Mem 64 → Prop} {m_ex : Mem 64}
    (hcone_e : FidConeInv F_cur L mv st_e nv.toNat nc) (hm_e : (FullMem c st_e ⋆ R) m_ex) :
    let ks_e := k6StateOfScratch L st_e.scratch.scratch_buf
    let E : K6Sub := ⟨L, ks_e.max_v.toNat, hcone_e.k6_inv.heff⟩
    ks_e.trl_end.toNat ≤ nv.toNat ∧ 1 ≤ nv.toNat ∧ nv.toNat ≤ E.effV ∧
      ks_e.max_v = E.mv32 ∧
      (K6MemA E (L.kPtr c.pScratchBuf) ks_e ⋆ (FullK6Frame c L st_e ⋆ R)) m_ex := by
  intro ks_e E
  have hsub_eq : k6SubOf L ks_e.max_v.toNat = E := k6SubOf_eq E
  have hsub_slab : k6SubOfSlab L (st_e.scratch.scratch_buf.drop L.k6Base) = E := by
    unfold k6SubOfSlab; exact hsub_eq
  have hnv_eff : nv.toNat ≤ E.effV := by
    have h1 := k6Inv_nv_le_max_v hcone_e.k6_inv
    rw [hcone_e.k6_nv] at h1
    exact Nat.le_trans hcone_e.nv_le_mvC h1
  refine ⟨m6_trl_end_le_of_bdd hcone_e.k6_inv hcone_e.k6_trl_bdd, hcone_e.nv_ge1, hnv_eff,
    (hsub_eq ▸ hcone_e.k6_inv.clauses).max_v_eq, ?_⟩
  rw [fullMem_eq_k6Frame hcone_e.scr_len, hsub_slab] at hm_e
  exact k6Mem_to_amem (hsub_eq ▸ hcone_e.k6_inv.shapes) (sep_ac hm_e)

public section

theorem kissat_sweep_add_cone_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" Kitten.Spec.m6MaxVSpec)
    (hInit : Γ.Has "kitten_init" Kitten.Spec.step13K6InitSpec)
    (hAddCl : Γ.Has "kitten_add_clause" Kitten.Spec.step13K6AddClauseHwSpec) :
    ∀ args m Q X, Spec.fullM6SweepConeSpec args m Q X →
      Func.wp Γ Src.Sweep.kissat_sweep_add_cone_body args m Q X := by
  rintro ⟨h, root_v, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s, R, rfl, hdense, hcap, hroot, htmk, ⟨L, hLscr, hLmv, hclean0⟩, hm, hQ⟩
  have hlen := hdense.1; have hw := hdense.2.1; have hnd := hdense.2.2.2.1
  have hcl0 := hdense.2.2.2.2.2.1; have hdm := hdense.2.2.2.2.2.2
  have hcv_le := hlen.core_ok.cur_vars_le
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hdwatches : DenseWatchesInv F_cur s.core := by
    have hmw := hw.watches; unfold ModeWatchesInv at hmw; rwa [ite_eq_right hdm] at hmw
  have hmL := L.hmaxV
  have hscr64 : c.scratch_cap < 2 ^ 64 := Nat.lt_trans c.hscr (by unfold dimacsBound; decide)
  let mv : BitVec 32 := (BitVec.ofNat 64 (k6MaxV c.scratch_cap)).setWidth 32
  obtain ⟨hmv_eq, hmv_nat, hmo_nat, hkptr_c0⟩ := step13_cone_setup_facts (c := c) hLmv
  unfold Func.wp Src.Sweep.kissat_sweep_add_cone_body
  c0_hsteps_nogrp
  refine m6_call_max_v hMaxV hscr64 ?_
  c0_hsplit
  · exfalso; have h0 := congrArg BitVec.toNat (‹mv = 0#32›); rw [hmv_nat] at h0; simp at h0; omega
  · have hgu28_lt : (BitVec.signExtend 64 (28 : BitVec 32)).toNat < s.scratch.glue_used.length :=
      by rw [hlen.scratch_ok.glue_used_len]; decide
    c0_hsteps_nogrp
    refine wp_join_group (ts := [i32]) (fun (comp, ()) m1 => comp.toNat ≤ 5 ∧ m1 = m) ?_ ?_
    · rintro _ ⟨comp, ⟨⟩⟩ m1 ⟨hcomp_le, hm1⟩; subst m1
      c0_hsteps_nogrp
      refine wp_join_group (ts := [i32]) (fun (dlim, ()) m2 => dlim.toNat ≤ 3 ∧ m2 = m) ?_ ?_
      · rintro _ ⟨dlim, ⟨⟩⟩ m2 ⟨hdlim_le, hm2⟩; subst m2
        c0_hsteps_nogrp
        refine wp_join_group (ts := [i32])
          (fun (mv_c, ()) m3 => 256 ≤ mv_c.toNat ∧ mv_c.toNat ≤ mv.toNat ∧ m3 = m) ?_ ?_
        · rintro _ ⟨mv_c, ⟨⟩⟩ m3 ⟨hmvc_ge, hmvc_le, hm3⟩; subst m3
          c0_hsteps_nogrp
          refine wp_join_group (ts := [i32])
            (fun (mc_c, ()) m4 => mc_c.toNat ≤ L.maxOrig ∧ m4 = m) ?_ ?_
          · rintro _ ⟨mc_c, ⟨⟩⟩ m4 ⟨hmcc_le, hm4⟩; subst m4
            c0_hsteps_nogrp
            refine s13_cone_call_k6_init hInit hcap hLscr hLmv
              (by rw [← hLmv, ← hmv_nat]; exact hmvc_le) hlen hclean0 hm ?_
            intro scr0 gu0 m0 hlen0 hgu0 hcl0_k hinv0 hsy0 hnv0 hnc0 hlvl0 htr0 hna0 hm0
            obtain ⟨hlen1, hag1, hgu1, hcone1⟩ := step13_cone_seed_init_ok hlen hLscr
              (Nat.le_trans (by decide : 1 ≤ 256) hmvc_ge)
              (by rw [← hmv_nat]; exact hmvc_le) hroot htmk hlen0 hgu0 hcl0_k hinv0
              hsy0 hnv0 hnc0 hlvl0 htr0 hna0
            let s0 : FullState :=
              { s with scratch := { s.scratch with scratch_buf := scr0, glue_used := gu0 } }
            have hscr0_cap :
                ({ s with scratch := { s.scratch with scratch_buf := scr0, glue_used := gu0 } } :
                  FullState).scratch.scratch_buf.length = c.scratch_cap :=
              hlen0.scratch_ok.scratch_buf_len
            have h0_wk0 : (BitVec.signExtend 64 (0 : BitVec 32)).toNat <
                s0.scratch.work_stk1.length := by
              rw [hlen0.scratch_ok.work_stk1_len,
                show (BitVec.signExtend 64 (0 : BitVec 32)).toNat = 0 from rfl]; omega
            have hrt_tm0 : (BitVec.setWidth 64 root_v).toNat <
                s0.scratch.tarjan_mark.length := by
              rw [hlen0.scratch_ok.tarjan_mark_len, bv_c0_zext32_64]; omega
            c0_hsteps_nogrp; rw [hkptr_c0]; c0_hsteps_nogrp
            -- Outer BFS depth loop (`Jd`)
            refine wp_loop_inv (ts := [i32, i32, i32, i32, .bool])
              (fun (nv, nc, qi, depth, _lim, ()) mo =>
                qi.toNat ≤ nv.toNat ∧ depth.toNat ≤ dlim.toNat ∧ ∃ st : FullState,
                  st.LengthsOk c ∧ AgreesExcept step13ConeMask s st ∧
                  S13GuOk L s nv.toNat st ∧ FidConeInv F_cur L mv_c st nv.toNat nc.toNat ∧
                  (FullMem c st ⋆ R) mo)
              (fun (_, _, _, depth, _, ()) _ => dlim.toNat - depth.toNat) ?_ ?_
            · intro _ hJd
              c0_hsteps!
              refine hJd (1#32, 0#32, 0#32, 0#32, false, ()) _
                ⟨Nat.zero_le _, Nat.zero_le _, _, hlen1, hag1, hgu1, hcone1, ?_⟩
              simpa only [s0, show (BitVec.signExtend 64 (0 : BitVec 32)).toNat = 0 from rfl,
                bv_c0_zext32_64] using ‹_›
            · rintro _ ⟨nv, nc, qi, depth, lim, ⟨⟩⟩ mo
                ⟨hqi_le, hdep_le, st, hlen_st, hag_st, hgu_st, hcone_st, hmo⟩ hJd
              refine wp_join_group (ts := [])
                (fun () m_ex => ∃ st_e : FullState,
                  st_e.LengthsOk c ∧ AgreesExcept step13ConeMask s st_e ∧
                  S13GuOk L s nv.toNat st_e ∧ FidConeInv F_cur L mv_c st_e nv.toNat nc.toNat ∧
                  (FullMem c st_e ⋆ R) m_ex) ?_ ?_
              · rintro _ ⟨⟩ m_ex ⟨st_e, hlen_e, hag_e, hgu_e, hcone_e, hm_e⟩
                let ks_e := k6StateOfScratch L st_e.scratch.scratch_buf
                let E : K6Sub := ⟨L, ks_e.max_v.toNat, hcone_e.k6_inv.heff⟩
                obtain ⟨hte_le, hnv_ge1, hnv_leEff, hkmv_eq, hm_ka⟩ :=
                  step13_cone_exit_amem hcone_e hm_e
                have hqnext_c0 := K6PtrTactics.k6_ptr_qnext E (L.kPtr c.pScratchBuf)
                open scoped K6MemATactics K6PtrTactics in c0_hsteps_nogrp
                refine wp_join_group (ts := [i32])
                  (fun (un_v, ()) mu => un_v = nv - ks_e.trl_end ∧
                    (K6MemA E (L.kPtr c.pScratchBuf) (ks_e.putHdr .nv nv) ⋆
                      (FullK6Frame c L st_e ⋆ R)) mu) ?_ ?_
                · rintro _ ⟨un_v, ⟨⟩⟩ mu ⟨hun_eq, hmu⟩
                  subst hun_eq
                  have hnv_sub_bv : (nv - (1 : BitVec 32)).toNat = nv.toNat - 1 := by bv_omega
                  have hnv_subMax : (nv - (1 : BitVec 32)).toNat < K6MemATactics.szV E := by
                    dsimp only [K6MemATactics.szV, E, ks_e]; rw [hnv_sub_bv]
                    dsimp only [E] at hnv_leEff; omega
                  open scoped K6MemATactics K6PtrTactics in c0_hsteps_nogrp
                  refine wp_join_group (ts := [])
                    (fun () mf =>
                      (K6MemA E (L.kPtr c.pScratchBuf)
                        ((((((ks_e.putHdr .nv nv).putHdr .unass (nv - ks_e.trl_end)).putHdr
                          .qlast (nv - 1#32)).putHdr .qsearch (nv - 1#32)).putHdr .qstamp
                            nv).putArr .qnext (nv.toNat - 1) 4294967295#32) ⋆
                        (FullK6Frame c L st_e ⋆ R)) mf) ?_ ?_
                  · rintro _ ⟨⟩ mf hmf
                    c0_hsteps!
                    exact step13_cone_exit_post hdense hcap hLscr hLmv hlen_e hag_e hgu_e
                      hcone_e hmf hQ
                  · intro _ hJnv
                    open scoped K6MemATactics K6PtrTactics in c0_hsplit
                    · open scoped K6MemATactics K6PtrTactics in c0_hsteps_nogrp
                      rw [show ((ks_e.putHdr .nv nv).putHdr .unass (nv - ks_e.trl_end)).max_v =
                        E.mv32 from hkmv_eq, hqnext_c0]
                      open scoped K6MemATactics K6PtrTactics in c0_hsteps!
                      rw [hnv_sub_bv, show (1 : BitVec 32) = 1#32 from rfl,
                        show (4294967295 : BitVec 32) = 4294967295#32 from rfl] at ‹_›
                      exact hJnv () _ ‹_›
                    · exfalso; have : nv = 0#32 := by bv_omega
                      have h0 := congrArg BitVec.toNat this; simp at h0; omega
                · intro _ hJter; c0_hsplit
                  · c0_hsteps!; exact hJter (nv - ks_e.trl_end, ()) _ ⟨rfl, ‹_›⟩
                  · exfalso; exact (‹¬ ks_e.trl_end.toNat ≤ nv.toNat›) hte_le
              · intro _ hJex; c0_hsplit
                · have hqi_lt : qi.toNat < nv.toNat := ‹_›
                  c0_hsplit
                  · have hdep_lt : depth.toNat < dlim.toNat := ‹_›; c0_hsplit
                    · c0_hsteps!; exact hJex () mo ⟨st, hlen_st, hag_st, hgu_st, hcone_st, hmo⟩
                    · c0_hsplit
                      · have hdep1 : (depth + 1#32).toNat = depth.toNat + 1 :=
                          m6_bv32_add1 (by omega)
                        obtain ⟨layer_end, hle_def⟩ : ∃ le : BitVec 32, le = nv := ⟨_, rfl⟩
                        c0_hsteps_nogrp
                        -- Layer BFS loop (`Jll`)
                        refine wp_loop_inv (ts := [i32, i32, i32, .bool])
                          (fun (nv_l, nc_l, qi_l, _lim_l, ()) ml =>
                            qi_l.toNat ≤ layer_end.toNat ∧ layer_end.toNat ≤ nv_l.toNat ∧
                            ∃ st_l : FullState,
                              st_l.LengthsOk c ∧ AgreesExcept step13ConeMask s st_l ∧
                              S13GuOk L s nv_l.toNat st_l ∧
                              FidConeInv F_cur L mv_c st_l nv_l.toNat nc_l.toNat ∧
                              (FullMem c st_l ⋆ R) ml)
                          (fun (_, _, qi_l, _, ()) _ => layer_end.toNat - qi_l.toNat) ?_ ?_
                        · intro _ hJll
                          c0_hsteps!
                          exact hJll (nv, nc, qi, lim, ()) mo
                            ⟨hle_def ▸ hqi_le, hle_def ▸ le_refl _, st, hlen_st, hag_st, hgu_st,
                              hcone_st, hmo⟩
                        · rintro Jll ⟨nv_l, nc_l, qi_l, lim_l, ⟨⟩⟩ ml
                            ⟨hqi_l_le, hle_nv_l, st_l, hlen_l, hag_l, hgu_l, hcone_l, hml⟩ hJll
                          c0_hsplit
                          · have hqi_l_lt : qi_l.toNat < layer_end.toNat := hle_def ▸ ‹_›
                            c0_hsplit
                            · c0_hsteps!
                              exact hJd (nv_l, nc_l, qi_l, depth + 1#32, lim_l, ()) ml
                                (by dsimp only; omega)
                                ⟨Nat.le_trans hqi_l_le hle_nv_l, by rw [hdep1]; omega, st_l,
                                  hlen_l, hag_l, hgu_l, hcone_l, hml⟩
                            · c0_hsplit
                              · have hqi_nv : qi_l.toNat < nv_l.toNat :=
                                  Nat.lt_of_lt_of_le hqi_l_lt hle_nv_l
                                have hqi_ws : (BitVec.setWidth 64 qi_l).toNat <
                                    st_l.scratch.work_stk1.length := by
                                  rw [bv_c0_zext32_64, hlen_l.scratch_ok.work_stk1_len]
                                  have := hcone_l.nv_le_cv
                                  have := hlen_l.core_ok.cur_vars_le; omega
                                let cv : BitVec 32 :=
                                  st_l.scratch.work_stk1[(BitVec.setWidth 64 qi_l).toNat]'hqi_ws
                                have hcv_tm := step13_cone_cv_lt_tm hlen_l hcone_l hqi_nv hqi_ws
                                let cur_tmk : BitVec 32 :=
                                  st_l.scratch.tarjan_mark[(BitVec.setWidth 64 cv).toNat]'hcv_tm
                                obtain ⟨hcur_eq, hqi1, hb_l⟩ := step13_cone_cur_var_facts
                                  hlen_l hag_l hgu_l hcone_l hqi_nv hqi_ws hcv_tm
                                c0_hsteps_nogrp
                                dsimp only [Prod.fst, Prod.snd]
                                refine wp_loop_inv (ts := [i32, i32, .bool, i32])
                                  (fun (nv_p, nc_p, _lim_p, pol, ()) mp =>
                                    pol.toNat ≤ 2 ∧ layer_end.toNat ≤ nv_p.toNat ∧
                                    ∃ st_p : FullState,
                                      Step13ConeBase F_cur L mv_c c s cv qi_l nv_p.toNat
                                        nc_p.toNat st_p ∧ (FullMem c st_p ⋆ R) mp)
                                  (fun (_, _, _, pol, ()) _ => 2 - pol.toNat) ?_ ?_
                                · intro _ hJpol; c0_hsteps!
                                  exact hJpol (nv_l, nc_l, lim_l, 0#32, ()) ml
                                    ⟨Nat.zero_le _, hle_nv_l, st_l, hb_l, hml⟩
                                · rintro _ ⟨nv_p, nc_p, lim_p, pol, ⟨⟩⟩ mp
                                    ⟨hpol_le, hnv_mono, st_p, hb_p, hmp⟩ hJpol
                                  have hdone_pol : ∀ (nvE ncE : BitVec 32) (limE : Bool)
                                      (stE : FullState) (mE : Mem 64),
                                      layer_end.toNat ≤ nvE.toNat →
                                      Step13ConeBase F_cur L mv_c c s cv qi_l nvE.toNat
                                        ncE.toNat stE →
                                      (FullMem c stE ⋆ R) mE →
                                      wp Γ Q X (Expr.jump Jll (Arg.var nvE, Arg.var ncE,
                                        Arg.var (qi_l + 1#32), Arg.var limE, ())) mE := by
                                    intro nvE ncE limE stE mE hleE hbE hmE
                                    c0_hsteps!
                                    exact hJll (nvE, ncE, qi_l + 1#32, limE, ()) mE
                                      (by dsimp only; omega)
                                      ⟨by rw [hqi1]; omega, hleE, stE, hbE.hlen, hbE.hag,
                                        hbE.hgu, hbE.hcone, hmE⟩
                                  c0_hsplit
                                  · have hpol_lt : pol.toNat < 2 := ‹_›
                                    have hpol_01 : pol = 0#32 ∨ pol = 1#32 := by
                                      by_cases h0 : pol = 0#32
                                      · exact Or.inl h0
                                      · exact Or.inr (by bv_omega)
                                    c0_hsplit
                                    · c0_hsteps!; exact hdone_pol nv_p nc_p lim_p st_p mp hnv_mono
                                        hb_p hmp
                                    · c0_hsplit
                                      · obtain ⟨hlit_lt, h2l_bd, h2l1_bd⟩ := step13_cone_wvec_bounds
                                          hlen hb_p (by omega) hpol_lt
                                        let lit := (cv <<< (1 : Nat)) ||| pol
                                        have hlit_def : lit = (cv <<< (1 : Nat)) ||| pol := rfl
                                        obtain ⟨hwo, _, hend_eq, hwo_le, _, hend_ws, _, _⟩ :=
                                          step13_cone_wvec_facts hlen hb_p.hlen hb_p.hag hdwatches
                                            hlit_lt
                                        have hpol1 : (pol + 1#32).toNat = pol.toNat + 1 :=
                                          m6_bv32_add1 (by omega)
                                        have hcur_p : cur_tmk - 1#32 =
                                            st_p.scratch.tarjan_mark[cv.toNat]?.getD 0#32 -
                                              1#32 := by
                                          rw [show cur_tmk =
                                              st_l.scratch.tarjan_mark[cv.toNat]?.getD 0#32 from
                                            hcur_eq, hb_l.htmk, hb_p.htmk]
                                        have hshl_cv : cv <<< 1#32 = cv <<< (1 : Nat) :=
                                          BitVec.eq_of_toNat_eq (by simp)
                                        c0_hsteps_nogrp
                                        refine wp_join_group (ts := [i32, i32, .bool, i64])
                                          (fun (nvE, ncE, _limE, _, ()) mE =>
                                            layer_end.toNat ≤ nvE.toNat ∧ ∃ stE : FullState,
                                              Step13ConeBase F_cur L mv_c c s cv qi_l nvE.toNat
                                                ncE.toNat stE ∧ (FullMem c stE ⋆ R) mE)
                                          (fun _ (nvE, ncE, limE, _, ()) mE ⟨hnvE, stE, hbE, hmE⟩ =>
                                            by c0_hsteps!
                                               exact hJpol (nvE, ncE, limE, pol + 1#32, ()) mE
                                                 (by dsimp only; omega) ⟨by omega, hnvE, stE, hbE,
                                                   hmE⟩)
                                          (fun Jwe hJwe => by
                                            let wOff := BitVec.setWidth 64
                                              (st_p.core.wvec[(BitVec.setWidth 64
                                                ((cv <<< 1#32) ||| pol) <<< 1).toNat]'(by
                                                simpa only [lit, hshl_cv] using h2l_bd))
                                            let wSz := BitVec.setWidth 64
                                              (st_p.core.wvec[(BitVec.setWidth 64
                                                ((cv <<< 1#32) ||| pol) <<< 1 + 1#64).toNat]'(by
                                                simpa only [lit, hshl_cv] using h2l1_bd))
                                            let pWEnd := wOff + wSz
                                            obtain ⟨hwOff_eq, hwEnd_eq, hwOff_le, hwEnd_ws⟩ :=
                                              step13_cone_watch_slice_facts hshl_cv h2l_bd h2l1_bd
                                                hwo hend_eq hwo_le hend_ws
                                            refine wp_loop_inv (ts := [i32, i32, .bool, i64])
                                              (fun (nv_w, nc_w, _lim_w, pw, ()) mw =>
                                                pw.toNat ≤ pWEnd.toNat ∧
                                                layer_end.toNat ≤ nv_w.toNat ∧
                                                DenseWatchSliceOk F_cur s.core lit.toNat pw.toNat
                                                  (pWEnd.toNat - pw.toNat) ∧
                                                ∃ st_w : FullState,
                                                  Step13ConeBase F_cur L mv_c c s cv qi_l nv_w.toNat
                                                    nc_w.toNat st_w ∧ (FullMem c st_w ⋆ R) mw)
                                              (fun (_, _, _, pw, ()) _ => pWEnd.toNat - pw.toNat)
                                              ?_ ?_
                                            · intro _ hJw; c0_hsteps!
                                              refine hJw (nv_p, nc_p, lim_p, wOff, ()) mp
                                                ⟨hwOff_le, hnv_mono, ?_, st_p, hb_p, hmp⟩
                                              rw [hwOff_eq, hwEnd_eq, Nat.add_sub_cancel_left]
                                              exact hdwatches.slices lit.toNat hlit_lt
                                            · rintro Jw ⟨nv_w, nc_w, lim_w, pw, ⟨⟩⟩ mw
                                                ⟨hp_le, hnv_w, hslice, st_w, hb_w, hmw⟩ hJw
                                              have hwstk_eq : st_w.core.wstk = s.core.wstk := by
                                                simpa using congrArg FullCoreState.wstk
                                                  (s13ConeMask_core_eq hb_w.hag)
                                              c0_hsplit
                                              · have hp_lt : pw.toNat < pWEnd.toNat :=
                                                  step13_cone_hp_lt (cone_getElem_congr
                                                    (bv_c0_zext32_64 qi_l) hqi_ws _) _ _ ‹_›
                                                c0_hsplit
                                                · c0_hsteps!; exact hJwe (nv_w, nc_w, lim_w, pw, ())
                                                    mw ⟨hnv_w, st_w, hb_w, hmw⟩
                                                · have hlim_f : lim_w = false := by
                                                    cases lim_w <;> simp at ‹_› ⊢
                                                  c0_hsplit
                                                  · have hnc_lt : nc_w.toNat < L.maxOrig := by
                                                      have hlt : nc_w.toNat < mc_c.toNat := ‹_›
                                                      omega
                                                    obtain ⟨hp_wstk, hp1_nat, hp2_nat, hw0_s,
                                                        hcur_w⟩ :=
                                                      step13_cone_w0_facts hlen hb_p hb_w hcur_p
                                                        hwstk_eq hp_lt hwEnd_ws
                                                    let w0 := st_w.core.wstk[pw.toNat]'hp_wstk
                                                    c0_hsteps_nogrp
                                                    refine wp_join_group
                                                      (ts := [i32, i32, .bool, i64])
                                                      (fun (nvJ, ncJ, _limJ, pJ, ()) mJ =>
                                                        pJ.toNat ≤ pWEnd.toNat ∧
                                                        pw.toNat < pJ.toNat ∧
                                                        layer_end.toNat ≤ nvJ.toNat ∧
                                                        DenseWatchSliceOk F_cur s.core lit.toNat
                                                          pJ.toNat (pWEnd.toNat - pJ.toNat) ∧
                                                        ∃ stJ : FullState,
                                                          Step13ConeBase F_cur L mv_c c s cv qi_l
                                                            nvJ.toNat ncJ.toNat stJ ∧
                                                          (FullMem c stJ ⋆ R) mJ)
                                                      (fun _ (nvJ, ncJ, limJ, pJ, ()) mJ
                                                          ⟨hpJ_le, hpJ_gt, hnvJ, hsliceJ, stJ, hbJ,
                                                            hmJ⟩ => by
                                                        c0_hsteps!
                                                        exact hJw (nvJ, ncJ, limJ, pJ, ()) mJ
                                                          (by dsimp only; omega)
                                                          ⟨hpJ_le, hnvJ, hsliceJ, stJ, hbJ, hmJ⟩)
                                                      (fun Jif hJif => by
                                                        c0_hsplit
                                                        · have hbin : w0 &&& 2147483648#32 ≠ 0#32 :=
                                                            ‹_›
                                                          refine step13_cone_bin_watch_body_wp
                                                            (pH := c.hdr) (pVals := c.pVals)
                                                            (pFl := c.pFlags) (pTmp := c.pTmp)
                                                            (pTmk := c.pTarjanMark)
                                                            (pWs := c.pWorkStk1) (mvC := mv_c)
                                                            (pK := L.kPtr c.pScratchBuf)
                                                            (w0 := w0) (p_w := pw)
                                                            (p1 := pw + 1#64) (pWEnd := pWEnd)
                                                            (aPol := Arg.var pol)
                                                            (aLit :=
                                                              Arg.var ((cv <<< 1#32) ||| pol))
                                                            (aCv := Arg.var cv)
                                                            (aCurTmk := Arg.var (cur_tmk - 1#32))
                                                            (aLimV := Arg.var mv_c)
                                                            (aLayerStart := Arg.var qi)
                                                            (k_cont := fun nv' nc' lim' =>
                                                              Expr.jump Jw (Arg.var nv',
                                                                Arg.var nc', Arg.var lim',
                                                                Arg.var (pw + 1#64), ()))
                                                            (k_add2 := fun nv' nc' lim' =>
                                                              Expr.jump Jif (Arg.var nv',
                                                                Arg.var nc', Arg.var lim',
                                                                Arg.var (pw + 1#64), ()))
                                                            (k_brk := fun nv' nc' =>
                                                              Expr.jump Jwe (Arg.var nv',
                                                                Arg.var nc', Arg.imm true,
                                                                Arg.var (pw + 1#64), ()))
                                                            hAddCl hLscr hLmv rfl rfl rfl rfl rfl
                                                            rfl rfl rfl (by rw [hshl_cv]; rfl) rfl
                                                            rfl (le_refl _) hlim_f rfl hp_lt hp1_nat
                                                            hwEnd_ws hlen hw hcl0 hslice hw0_s hbin
                                                            hlit_def hpol_01 hnc_lt hqi_l_lt hnv_w
                                                            hcur_w hb_w hmw
                                                            (fun {st1 nv1 nc1 lim1 m1} hnv1 _ _
                                                              hs1 _ hb1 hm1 => by
                                                              c0_hsteps!; exact hJw (nv1, nc1, lim1,
                                                                pw + 1#64, ()) m1
                                                                (by dsimp only; omega)
                                                                ⟨by omega, hnv1,
                                                                  by rw [hp1_nat]; exact hs1, st1,
                                                                  hb1, hm1⟩)
                                                            (fun {st1 nv1 nc1 lim1 m1} hnv1 _ _
                                                              hs1 _ hb1 hm1 => by
                                                              c0_hsteps!; exact hJif (nv1, nc1,
                                                                lim1, pw + 1#64, ()) m1 ⟨by omega,
                                                                  by omega, hnv1,
                                                                  by rw [hp1_nat]; exact hs1, st1,
                                                                  hb1, hm1⟩) ?_
                                                          c0_hsteps!; exact hJwe (nv_w, nc_w, true,
                                                            pw + 1#64, ()) mw
                                                            ⟨hnv_w, st_w, hb_w, hmw⟩
                                                        · have hocc : (s.core.wstk[pw.toNat]?.getD
                                                              0#32 &&& 0x80000000#32) = 0#32 := by
                                                            rw [hw0_s, Option.getD_some]; exact ‹_›
                                                          refine step13_cone_occ_watch_body_wp
                                                            (pH := c.hdr) (pAr := c.pArena)
                                                            (pWstk := c.pWstk) (pVals := c.pVals)
                                                            (pFl := c.pFlags) (pTmp := c.pTmp)
                                                            (pTmk := c.pTarjanMark) (mvC := mv_c)
                                                            (pWs := c.pWorkStk1) (pWEnd := pWEnd)
                                                            (pK := L.kPtr c.pScratchBuf)
                                                            (lit := lit) (pw := pw)
                                                            (p1 := pw + 1#64) (aPol := Arg.var pol)
                                                            (aCv := Arg.var cv)
                                                            (aCurTmk := Arg.var cur_tmk)
                                                            (aLimV := Arg.var mv_c)
                                                            (k_cont := fun nv' nc' lim' p2 =>
                                                              Expr.jump Jw (Arg.var nv',
                                                                Arg.var nc', Arg.var lim',
                                                                Arg.var p2, ()))
                                                            (k_add := fun nv' nc' lim' p2 =>
                                                              Expr.jump Jif (Arg.var nv',
                                                                Arg.var nc', Arg.var lim',
                                                                Arg.var p2, ()))
                                                            (k_brk := fun nv' nc' lim' p1 =>
                                                              Expr.jump Jwe (Arg.var nv',
                                                                Arg.var nc', Arg.var lim',
                                                                Arg.var p1, ()))
                                                            hAddCl hLscr hLmv rfl rfl rfl rfl rfl
                                                            rfl rfl rfl rfl rfl rfl rfl (le_refl _)
                                                            hlim_f rfl hp_lt hp1_nat hwEnd_ws hlen
                                                            hw hcl0 hnd hslice hocc hnc_lt
                                                            hqi_l_lt hnv_w hb_w hmw
                                                            (fun nv' nc' lim' st' m' hnv' hs2 _
                                                              hb' hm' => by
                                                              c0_hsteps!; exact hJw (nv', nc', lim',
                                                                pw + 1#64 + 1#64, ()) m'
                                                                (by dsimp only; omega) ⟨by omega,
                                                                  hnv', by rw [hp2_nat]; exact hs2,
                                                                  st', hb', hm'⟩)
                                                            (fun nv' nc' lim' st' m' hnv' hs2 _
                                                              hb' hm' => by
                                                              c0_hsteps!; exact hJif (nv', nc',
                                                                lim', pw + 1#64 + 1#64, ()) m'
                                                                ⟨by omega, by omega, hnv',
                                                                  by rw [hp2_nat]; exact hs2, st',
                                                                  hb', hm'⟩) ?_
                                                          c0_hsteps!
                                                          exact hJwe (nv_w, nc_w, lim_w, pw + 1#64,
                                                            ()) mw ⟨hnv_w, st_w, hb_w, hmw⟩)
                                                  · c0_hsteps!; exact hJwe (nv_w, nc_w, lim_w, pw,
                                                      ()) mw ⟨hnv_w, st_w, hb_w, hmw⟩
                                              · c0_hsteps!; exact hJwe (nv_w, nc_w, lim_w, pw, ())
                                                  mw ⟨hnv_w, st_w, hb_w, hmw⟩)
                                      · c0_hsteps!
                                        exact hdone_pol nv_p nc_p lim_p st_p mp hnv_mono hb_p hmp
                                  · c0_hsteps!
                                    exact hdone_pol nv_p nc_p lim_p st_p mp hnv_mono hb_p hmp
                              · c0_hsteps!; exact hJd (nv_l, nc_l, qi_l, depth + 1#32, lim_l, ())
                                  ml (by dsimp only; rw [hdep1]; omega)
                                  ⟨Nat.le_trans hqi_l_le hle_nv_l, by rw [hdep1]; omega, st_l,
                                    hlen_l, hag_l, hgu_l, hcone_l, hml⟩
                          · c0_hsteps!; exact hJd (nv_l, nc_l, qi_l, depth + 1#32, lim_l, ())
                              ml (by dsimp only; rw [hdep1]; omega)
                              ⟨Nat.le_trans hqi_l_le hle_nv_l, by rw [hdep1]; omega, st_l,
                                hlen_l, hag_l, hgu_l, hcone_l, hml⟩
                      · c0_hsteps!; exact hJex () mo ⟨st, hlen_st, hag_st, hgu_st, hcone_st, hmo⟩
                  · c0_hsteps!; exact hJex () mo ⟨st, hlen_st, hag_st, hgu_st, hcone_st, hmo⟩
                · c0_hsteps!; exact hJex () mo ⟨st, hlen_st, hag_st, hgu_st, hcone_st, hmo⟩
          · intro _ hJ4; c0_hsplit
            · c0_hsteps!; exact hJ4 (mv * 3#32, ()) m ⟨by rw [hmo_nat]; exact le_refl _, rfl⟩
            · c0_hsteps!; exact hJ4 (_, ()) m ⟨step13_cone_mc_clamp_le hmo_nat ‹_›, rfl⟩
        · intro _ hJ3; c0_hsplit
          · c0_hsteps!; exact hJ3 (mv, ()) m ⟨by rw [hmv_nat]; omega, le_refl _, rfl⟩
          · c0_hsteps!; exact hJ3 (_, ()) m
              ⟨step13_cone_mv_clamp_ge hcomp_le, step13_cone_mv_clamp_le ‹_›, rfl⟩
      · intro _ hJ2; c0_hsplit
        · c0_hsteps!; exact hJ2 (3#32, ()) m ⟨by decide, rfl⟩
        · c0_hsteps!; exact hJ2 (2#32, ()) m ⟨by decide, rfl⟩
    · intro _ hJ1; c0_hsplit
      · c0_hsteps!; exact hJ1 (5#32, ()) m ⟨by decide, rfl⟩
      · c0_hsteps!; exact hJ1 (_, ()) m ⟨step13_cone_comp_le hlen ‹_›, rfl⟩

end

end LeanQbe.T.Examples.Kissat.Proof.Sweep
