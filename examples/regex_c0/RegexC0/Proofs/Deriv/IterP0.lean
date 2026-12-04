module

public import RegexC0.Specs
import RegexC0.Lemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import RegexC0.Proofs.Deriv.Frag
import RegexC0.Proofs.Deriv.StepsP0

/-!
# `RegexC0.Proofs.Deriv.IterP0`: phase-0 iterations (`iter_done`, `iter_leaf`, `iter_expand*`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace RegexC0

open Std LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 RegexSpec
open scoped LeanQbe.T.FC

namespace Deriv

section Iter
public section
set_option linter.unusedVariables false

theorem iter_done {Γ : Env}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    (hinv : Inv cx ws hts) (htbl : tbs.length = tcapOf cx)
        (hdcl : dcs.length = 3 * (cmaskOf cx + 1))
    (hfsl : fss.length = 2 * kcapOf cx) (hvsl : vss.length = kcapOf cx) (hsn : s.toNat < nOf cx)
    (hoom : ∀ (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)) (m' : Mem 64),
      Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' →
      (Eq ((withOom cx').At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
            (array64 cx.vs vss' ⋆ R))))))) m' →
      Q (0#64, ()) m')
    (hoom2 : ∀ (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)) (v : BitVec 64)
      (m' : Mem 64), Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' →
      (Eq ((withOom (withFuel cx' v)).At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
            (array64 cx.vs vss' ⋆ R))))))) m' →
      Q (0#64, ()) m')
    (hQ : ∀ (k : BitVec 64) (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64))
      (m' : Mem 64), Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' → k.toNat < nOf cx' →
      (oomOf cx' = 0 → (den ws' k.toNat).Equiv ((den ws s.toNat).deriv p.toNat)) →
      ctxMem c cx' ws' hts' (array64 cx'.tb tbs' ⋆ array64 cx'.dc dcs' ⋆ array64 cx'.fs fss' ⋆
        array64 cx'.vs vss' ⋆ R) m' → Q (k, ()) m')
    {J : Cont [i64, i64]} {n : Nat} {fsp vsp : BitVec 64} {ml : Mem 64}
    (ih : ∀ (n' : Nat) (ys : Tup Val [i64, i64]) (m' : Mem 64), n' < n →
      LoopP c cx p.toNat s.toNat ws tbs dcs fss vss R n' ys m' → J ys m')
    {cx' : RxCtx} {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)} {v : Nat}
    (hLS : LoopSt cx ws tbs dcs fss vss p.toNat s.toNat cx' ws' hts' tbs' dcs' fss'
        vss' (DCf.done v)
      fsp.toNat vsp.toNat) (hw : (DCf.done v).w = n)
    (hml : (Eq (cx'.At c) ⋆ array64 cx.ar ws' ⋆ array64 cx.ht hts' ⋆
      (array64 cx.tb tbs' ⋆ array64 cx.dc dcs' ⋆ array64 cx.fs fss' ⋆ array64 cx.vs vss' ⋆ R)) ml) :
    wp Γ Q X (Blocks.get (derivLoopBlocks (c, s, p, ()) cx.ar cx.dc cx.fs cx.vs cx.h.cmask cx.h.kcap
      (J, ())) .here (fsp, vsp, ())) ml := by
  obtain ⟨hinv', hg, htl', hdl', hfl', hvl', hco', hok, hfrl, hvll, hfk, hvk, hfm, hvm⟩ := hLS
  have hwl' := hinv'.arena.len
  have hcap' := hinv'.arena.cap_lt
  have hncap' := hinv'.arena.le_cap
  have hkc' := hg.kcapOf
  have hcc' := hg.cmaskOf
  have hkl := hinv.kcap_lt
  have hcl := hinv.cmask_lt
  have hfsl' : fss'.length = 2 * cx.h.kcap.toNat := hfl'.trans hfsl
  have hvsl' : vss'.length = cx.h.kcap.toNat := hvl'.trans hvsl
  have hdcl' : dcs'.length = 3 * (cx.h.cmask.toNat + 1) := hdl'.trans hdcl
  have hwl'' : ws'.length = 4 * cx'.h.cap.toNat := hwl'
  have hkk : cx'.h.kcap = cx.h.kcap := hg.kcap
  unfold derivLoopBlocks
  have hf0 : fsp = 0#64 := by
    apply BitVec.eq_of_toNat_eq; simp [DCf.fr] at hfrl; simp; omega
  subst hf0
  have hv1 : vsp.toNat = 1 := by simp [DCf.vl] at hvll; omega
  have hv0 : wd vss' 0 = v := by
    have := hvm 0 (by simp [DCf.vl]); simpa [DCf.vl] using this
  have hcor : Cor cx' ws' p.toNat s.toNat v := hok
  sym =>
    fsteps
    tactic =>
      have e : vss'[0 / 8]'(by simp; omega) = vss'.getD 0 0#64 := by
        exact getElem_getD0 _ _ _
      refine hQ _ cx' ws' hts' tbs' dcs' fss' vss' ml hinv' hg htl' hdl' hfl' hvl' hco' ?_ ?_ ?_
      · rw [e]; change wd vss' 0 < nOf cx'; rw [hv0]; exact hcor.2.1
      · intro ho; rw [e]; change (den ws' (wd vss' 0)).Equiv _; rw [hv0, ← hg.den hsn]
        exact hcor.2.2 ho
      · show (Eq (cx'.At c) ⋆ array64 cx'.ar ws' ⋆ array64 cx'.ht hts' ⋆ (array64 cx'.tb tbs' ⋆
          array64 cx'.dc dcs' ⋆ array64 cx'.fs fss' ⋆ array64 cx'.vs vss' ⋆ R)) ml
        rw [hg.ar, hg.ht, hg.tb, hg.dc, hg.fs, hg.vs]; exact hml


theorem iter_leaf {Γ : Env}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    (hinv : Inv cx ws hts) (htbl : tbs.length = tcapOf cx)
        (hdcl : dcs.length = 3 * (cmaskOf cx + 1))
    (hfsl : fss.length = 2 * kcapOf cx) (hvsl : vss.length = kcapOf cx) (hsn : s.toNat < nOf cx)
    (hoom : ∀ (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)) (m' : Mem 64),
      Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' →
      (Eq ((withOom cx').At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
            (array64 cx.vs vss' ⋆ R))))))) m' →
      Q (0#64, ()) m')
    (hoom2 : ∀ (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)) (v : BitVec 64)
      (m' : Mem 64), Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' →
      (Eq ((withOom (withFuel cx' v)).At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
            (array64 cx.vs vss' ⋆ R))))))) m' →
      Q (0#64, ()) m')
    (hQ : ∀ (k : BitVec 64) (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64))
      (m' : Mem 64), Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' → k.toNat < nOf cx' →
      (oomOf cx' = 0 → (den ws' k.toNat).Equiv ((den ws s.toNat).deriv p.toNat)) →
      ctxMem c cx' ws' hts' (array64 cx'.tb tbs' ⋆ array64 cx'.dc dcs' ⋆ array64 cx'.fs fss' ⋆
        array64 cx'.vs vss' ⋆ R) m' → Q (k, ()) m')
    {J : Cont [i64, i64]} {n : Nat} {fsp vsp : BitVec 64} {ml : Mem 64}
    (ih : ∀ (n' : Nat) (ys : Tup Val [i64, i64]) (m' : Mem 64), n' < n →
      LoopP c cx p.toNat s.toNat ws tbs dcs fss vss R n' ys m' → J ys m')
    {cx' : RxCtx} {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)} {Ks : List DCtx} {y : Nat}
    (hLS : LoopSt cx ws tbs dcs fss vss p.toNat s.toNat cx' ws' hts' tbs' dcs' fss' vss'
        (DCf.run Ks (.pend y))
      fsp.toNat vsp.toNat) (hw : (DCf.run Ks (.pend y)).w = n)
    (hml : (Eq (cx'.At c) ⋆ array64 cx.ar ws' ⋆ array64 cx.ht hts' ⋆
      (array64 cx.tb tbs' ⋆ array64 cx.dc dcs' ⋆ array64 cx.fs fss' ⋆ array64 cx.vs vss' ⋆ R)) ml)
    (htK : wd ws' (4 * y) ≤ 2) :
    wp Γ Q X (Blocks.get (derivLoopBlocks (c, s, p, ()) cx.ar cx.dc cx.fs cx.vs cx.h.cmask cx.h.kcap
      (J, ())) .here (fsp, vsp, ())) ml := by
  obtain ⟨hinv', hg, htl', hdl', hfl', hvl', hco', hok, hfrl, hvll, hfk, hvk, hfm, hvm⟩ := hLS
  have hwl' := hinv'.arena.len
  have hcap' := hinv'.arena.cap_lt
  have hncap' := hinv'.arena.le_cap
  have hkc' := hg.kcapOf
  have hcc' := hg.cmaskOf
  have hkl := hinv.kcap_lt
  have hcl := hinv.cmask_lt
  have hfsl' : fss'.length = 2 * cx.h.kcap.toNat := hfl'.trans hfsl
  have hvsl' : vss'.length = cx.h.kcap.toNat := hvl'.trans hvsl
  have hdcl' : dcs'.length = 3 * (cx.h.cmask.toNat + 1) := hdl'.trans hdcl
  have hwl'' : ws'.length = 4 * cx'.h.cap.toNat := hwl'
  have hkk : cx'.h.kcap = cx.h.kcap := hg.kcap
  unfold derivLoopBlocks
  have hfr : (DCf.run Ks (.pend y)).fr = ctxsFr Ks ++ [(y, 0)] := rfl
  rw [hfr] at hfrl hfm
  simp only [List.length_append, List.length_cons, List.length_nil] at hfrl
  have htop := hfm.top
  have hy : y < nOf cx' := hok.2.2
  have hvl0 : (ctxsVl Ks).length = vsp.toNat := by simpa [DCf.vl, DFoc.vl] using hvll
  have hi0 := idx_top fsp (by omega) (by omega)
  have hi1 := idx_top1 fsp (by omega) (by omega)
  have hX : (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat = y := by
    rw [toNat_getElem, hi0, show 2 * (fsp.toNat - 1) = 2 * (ctxsFr Ks).length
        by omega]; exact htop.1
  have hP : (fss'[((2#64 * (fsp - 1#64) + 1#64) * 8#64).toNat /
      8]'(by rw [hi1]; omega)) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_getElem, hi1, show 2 * (fsp.toNat - 1) + 1 = 2 * (ctxsFr Ks).length + 1 by omega,
      htop.2]; rfl
  sym =>
    fsteps_nogrp
    · tactic =>
        subst_vars
        first
          | exact hoom _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
          | exact hoom2 _ _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
    · tactic =>
        subst_vars
        first
          | exact hoom _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
          | exact hoom2 _ _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
    · tactic =>
        subst_vars
        first
          | exact hoom _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
          | exact hoom2 _ _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
    · ftactic =>
        rename_i hfsp0 hfuel m1 hm0 hkc1 hvc1
        obtain ⟨hi1', hg1', hn1, ho1⟩ := set_fuel hinv' (cx'.h.fuel - 1#64)
        have hm1 : (Eq ((withFuel cx' (cx'.h.fuel - 1#64)).At c) ⋆ (array64 cx.ar ws' ⋆
          (array64 cx.ht hts' ⋆ (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
          (array64 cx.vs vss' ⋆ R))))))) m1 := hm0
        clear hm0
        generalize withFuel cx' (cx'.h.fuel - 1#64) = hs1 at hm1 hi1' hg1' hn1 ho1
        have hgA1 := hg.trans hg1'
        have har1 : hs1.ar = cx.ar := hgA1.ar
        have hht1 : hs1.ht = cx.ht := hgA1.ht
        have htb1 : hs1.tb = cx.tb := hgA1.tb
        have hkc2 : fsp.toNat + 2 ≤ kcapOf cx := by
          have := hkc1; simp at this; unfold kcapOf; omega
        have hvc2 : vsp.toNat + 1 ≤ kcapOf cx := by
          have := hvc1; simp at this; unfold kcapOf; omega
        have hok1 := DCf.Ok.grow hg1' hinv'.arena hok
        have hnode := hinv'.arena.nodes y hy
        have hret : ∀ (V : BitVec 64) (hs2 : RxCtx) (ws2 hts2 tbs2 dcs2 vs2 : List (BitVec 64))
            (m2 : Mem 64),
            Inv hs2 ws2 hts2 → Grows hs1 ws' hs2 ws2 → tbs2.length = tbs.length →
            dcs2.length = dcs.length → CacheOk ws2 (nOf hs2) dcs2 →
            Cor hs2 ws2 p.toNat y V.toNat → vs2 = vss'.set vsp.toNat V →
            (Eq (hs2.At c) ⋆ (array64 cx.ar ws2 ⋆ (array64 cx.ht hts2 ⋆ (array64 cx.tb tbs2 ⋆
              (array64 cx.dc dcs2 ⋆ (array64 cx.fs fss' ⋆ (array64 cx.vs vs2 ⋆ R))))))) m2 →
            J (fsp - 1#64, vsp + 1#64, ()) m2 := by
          intro V hs2 ws2 hts2 tbs2 dcs2 vs2 m2 hi2 hg2 ht2 hd2 hc2 hcor hvs hm2
          have hgA := hg1'.trans hg2
          obtain ⟨hch2, hK2, -⟩ := DCf.Ok.grow hgA hinv'.arena hok
          obtain ⟨c', hLS, hlt⟩ := ret_inv (F := (fsp - 1#64).toNat)
            (V1 := (vsp + 1#64).toNat) (W := 4 ^ y) V vs2 hi2 (hg.trans hgA) ht2 hd2
            hfl' hvl' hc2 hch2 hK2 hcor (by omega) (by omega) hvsl
            hfm.left (by simpa [DCf.vl, DFoc.vl] using hvm) (Nat.pow_pos (by decide))
            (by bv_omega) (by bv_omega) (by rw [hvs, hvl0])
          exact ih c'.w (fsp - 1#64, vsp + 1#64, ()) m2
            (by rw [← hw]; simpa [DCf.w, DFoc.w] using hlt)
            ⟨_, _, _, _, _, _, _, c', hLS, rfl, by framecalc⟩
        have hexp : ∀ (c0 : Nat) (rest : List Nat) (fssN : List (BitVec 64)) (F : BitVec 64)
            (m2 : Mem 64), kids ws' y = c0 :: rest →
            FsMem fssN (ctxsFr Ks ++ (y, 1) :: rest.reverse.map (fun r => (r, 0)) ++ [(c0, 0)]) →
            fssN.length = fss.length → F.toNat = (ctxsFr Ks).length + 2 + rest.length →
            (Eq (hs1.At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆ (array64 cx.tb tbs' ⋆
              (array64 cx.dc dcs' ⋆ (array64 cx.fs fssN ⋆ (array64 cx.vs vss' ⋆ R))))))) m2 →
            J (F, vsp, ()) m2 := by
          intro c0 rest fssN F m2 hk hfN hlN hF hm2
          obtain ⟨hok2, hfr2, hvl2, hw2⟩ := expand_step hi1'.arena hok1 hk
          have hrl : rest.length ≤ 1 := by
            have := kids_length_le ws' y; rw [hk] at this; simp at this; omega
          exact ih _ (F, vsp, ()) m2 (by rw [← hw]; exact hw2)
            ⟨hs1, ws', hts', tbs', dcs', fssN, vss', _, ⟨hi1', hg.trans hg1', htl', hdl', hlN, hvl',
              CacheOk.grow hg1' hco', hok2, by rw [hfr2]; simp; omega,
              by rw [hvl2]; exact hvl0, by omega, hvk, by rw [hfr2]; exact hfN,
              by rw [hvl2]; simpa [DCf.vl, DFoc.vl] using hvm⟩, rfl, by framecalc⟩
        have hxn : (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat
            < 2 ^ 40 := by
          rw [hX]; omega
        have hyc : y < capOf cx' := by omega
        have hxl : 4 * (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat + 3
            < ws'.length := by rw [hX, hwl']; omega
        have ht0 : (ws'[(4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) *
            8#64).toNat / 8]'(by rw [idx4_0 _ hxn]; omega)).toNat
            = wd ws' (4 * y) := by rw [toNat_getElem, idx4_0 _ hxn, hX]
        have ha0 : (ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            1#64) * 8#64).toNat / 8]'(by rw [idx4_1 _ hxn]; omega)).toNat
            = wd ws' (4 * y + 1) := by rw [toNat_getElem, idx4_1 _ hxn, hX]
        have hb0 : (ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            2#64) * 8#64).toNat / 8]'(by rw [idx4_2 _ hxn]; omega)).toNat
            = wd ws' (4 * y + 2) := by rw [toNat_getElem, idx4_2 _ hxn, hX]
        generalize ws'[(4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) *
            8#64).toNat / 8]'(by rw [idx4_0 _ hxn]; omega) = tw at ht0 ⊢
        generalize ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            1#64) * 8#64).toNat / 8]'(by rw [idx4_1 _ hxn]; omega) = aw at ha0 ⊢
        generalize ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            2#64) * 8#64).toNat / 8]'(by rw [idx4_2 _ hxn]; omega) = bw at hb0 ⊢
        generalize fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) = xw
            at hX hxn hxl ⊢
        generalize hsl : (xw * 11400714819323198485 ^^^ p * 14029467366897019727) &&&
            cx.h.cmask = sl
        have hslot : sl.toNat ≤ cmaskOf cx := by
          rw [← hsl, BitVec.toNat_and]; exact Nat.and_le_right
        obtain ⟨hg0, hg1, hg2⟩ := slot_guards (L := dcs'.length) sl hslot hcl (by rw [hdl', hdcl])
        refine wp_join_group (ts := [i64, i64]) (fun (f, v, ()) ml => ml = m1 ∧ f = fsp ∧ v = vsp)
          (fun J' (f, v, ()) ml hP => ?_) (fun J' hJ => ?_)
        · obtain ⟨rfl, rfl, rfl⟩ := hP
          exact p0_leaf (hinv := hinv) (htbl := htbl) (hdcl := hdcl) (hfsl := hfsl) (hvsl := hvsl)
              (hsn := hsn) (hinv' := hinv') (hg := hg) (htl' := htl') (hdl' := hdl') (hfl' := hfl')
              (hvl' := hvl') (hco' := hco') (hwl' := hwl') (hcap' := hcap') (hncap' := hncap')
              (hkc' := hkc') (hcc' := hcc') (hkl := hkl) (hcl := hcl) (hfsl' := hfsl')
              (hvsl' := hvsl') (hdcl' := hdcl') (hwl'' := hwl'') (hkk := hkk) (hfrl := hfrl)
              (hfk := hfk) (hvk := hvk) (hfm := hfm) (htop := htop) (hm1 := hm1) (hi1' := hi1')
              (hg1' := hg1') (hn1 := hn1) (ho1 := ho1) (hgA1 := hgA1) (har1 := har1) (hht1 := hht1)
              (htb1 := htb1) (hkc2 := hkc2) (hvc2 := hvc2) (hX := hX) (hxn := hxn) (hxl := hxl)
              (ht0 := ht0) (ha0 := ha0) (hb0 := hb0) (hslot := hslot) (hg0 := hg0) (hg1 := hg1)
              (hg2 := hg2) (hnode := hnode) (hy := hy) (hvl0 := hvl0) (hvm := hvm) (hok1 := hok1)
              (hret := hret) (hexp := hexp) (htK := htK) (J' := J')
        · exact p0_entry (hinv := hinv) (htbl := htbl) (hdcl := hdcl) (hfsl := hfsl) (hvsl := hvsl)
              (hsn := hsn) (hinv' := hinv') (hg := hg) (htl' := htl') (hdl' := hdl') (hfl' := hfl')
              (hvl' := hvl') (hco' := hco') (hwl' := hwl') (hcap' := hcap') (hncap' := hncap')
              (hkc' := hkc') (hcc' := hcc') (hkl := hkl) (hcl := hcl) (hfsl' := hfsl')
              (hvsl' := hvsl') (hdcl' := hdcl') (hwl'' := hwl'') (hkk := hkk) (hfrl := hfrl)
              (hfk := hfk) (hvk := hvk) (hfm := hfm) (htop := htop) (hm1 := hm1) (hi1' := hi1')
              (hg1' := hg1') (hn1 := hn1) (ho1 := ho1) (hgA1 := hgA1) (har1 := har1) (hht1 := hht1)
              (htb1 := htb1) (hkc2 := hkc2) (hvc2 := hvc2) (hX := hX) (hxn := hxn) (hxl := hxl)
              (ht0 := ht0) (ha0 := ha0) (hb0 := hb0) (hslot := hslot) (hg0 := hg0) (hg1 := hg1)
              (hg2 := hg2) (hnode := hnode) (hy := hy) (hvl0 := hvl0) (hvm := hvm) (hok1 := hok1)
              (hret := hret) (hexp := hexp) (hJ := hJ)
    · tactic =>
        rename_i hc
        exfalso; apply hc; apply BitVec.eq_of_toNat_eq; rw [toNat_getElem]
        rw [show (2 % 2 ^ 64 * ((2 ^ 64 - 1 % 2 ^ 64 + fsp.toNat) % 2 ^ 64) + 1) % 2 ^ 64 *
            (8 % 2 ^ 64) % 2 ^ 64 / 8 = 2 * (ctxsFr Ks).length + 1 by omega]
        exact htop.2


theorem iter_expand3 {Γ : Env}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    (hinv : Inv cx ws hts) (htbl : tbs.length = tcapOf cx)
        (hdcl : dcs.length = 3 * (cmaskOf cx + 1))
    (hfsl : fss.length = 2 * kcapOf cx) (hvsl : vss.length = kcapOf cx) (hsn : s.toNat < nOf cx)
    (hoom : ∀ (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)) (m' : Mem 64),
      Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' →
      (Eq ((withOom cx').At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
            (array64 cx.vs vss' ⋆ R))))))) m' →
      Q (0#64, ()) m')
    (hoom2 : ∀ (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)) (v : BitVec 64)
      (m' : Mem 64), Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' →
      (Eq ((withOom (withFuel cx' v)).At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
            (array64 cx.vs vss' ⋆ R))))))) m' →
      Q (0#64, ()) m')
    (hQ : ∀ (k : BitVec 64) (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64))
      (m' : Mem 64), Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' → k.toNat < nOf cx' →
      (oomOf cx' = 0 → (den ws' k.toNat).Equiv ((den ws s.toNat).deriv p.toNat)) →
      ctxMem c cx' ws' hts' (array64 cx'.tb tbs' ⋆ array64 cx'.dc dcs' ⋆ array64 cx'.fs fss' ⋆
        array64 cx'.vs vss' ⋆ R) m' → Q (k, ()) m')
    {J : Cont [i64, i64]} {n : Nat} {fsp vsp : BitVec 64} {ml : Mem 64}
    (ih : ∀ (n' : Nat) (ys : Tup Val [i64, i64]) (m' : Mem 64), n' < n →
      LoopP c cx p.toNat s.toNat ws tbs dcs fss vss R n' ys m' → J ys m')
    {cx' : RxCtx} {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)} {Ks : List DCtx} {y : Nat}
    (hLS : LoopSt cx ws tbs dcs fss vss p.toNat s.toNat cx' ws' hts' tbs' dcs' fss' vss'
        (DCf.run Ks (.pend y))
      fsp.toNat vsp.toNat) (hw : (DCf.run Ks (.pend y)).w = n)
    (hml : (Eq (cx'.At c) ⋆ array64 cx.ar ws' ⋆ array64 cx.ht hts' ⋆
      (array64 cx.tb tbs' ⋆ array64 cx.dc dcs' ⋆ array64 cx.fs fss' ⋆ array64 cx.vs vss' ⋆ R)) ml)
    (htK : wd ws' (4 * y) = 3) :
    wp Γ Q X (Blocks.get (derivLoopBlocks (c, s, p, ()) cx.ar cx.dc cx.fs cx.vs cx.h.cmask cx.h.kcap
      (J, ())) .here (fsp, vsp, ())) ml := by
  obtain ⟨hinv', hg, htl', hdl', hfl', hvl', hco', hok, hfrl, hvll, hfk, hvk, hfm, hvm⟩ := hLS
  have hwl' := hinv'.arena.len
  have hcap' := hinv'.arena.cap_lt
  have hncap' := hinv'.arena.le_cap
  have hkc' := hg.kcapOf
  have hcc' := hg.cmaskOf
  have hkl := hinv.kcap_lt
  have hcl := hinv.cmask_lt
  have hfsl' : fss'.length = 2 * cx.h.kcap.toNat := hfl'.trans hfsl
  have hvsl' : vss'.length = cx.h.kcap.toNat := hvl'.trans hvsl
  have hdcl' : dcs'.length = 3 * (cx.h.cmask.toNat + 1) := hdl'.trans hdcl
  have hwl'' : ws'.length = 4 * cx'.h.cap.toNat := hwl'
  have hkk : cx'.h.kcap = cx.h.kcap := hg.kcap
  unfold derivLoopBlocks
  have hfr : (DCf.run Ks (.pend y)).fr = ctxsFr Ks ++ [(y, 0)] := rfl
  rw [hfr] at hfrl hfm
  simp only [List.length_append, List.length_cons, List.length_nil] at hfrl
  have htop := hfm.top
  have hy : y < nOf cx' := hok.2.2
  have hvl0 : (ctxsVl Ks).length = vsp.toNat := by simpa [DCf.vl, DFoc.vl] using hvll
  have hi0 := idx_top fsp (by omega) (by omega)
  have hi1 := idx_top1 fsp (by omega) (by omega)
  have hX : (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat = y := by
    rw [toNat_getElem, hi0, show 2 * (fsp.toNat - 1) = 2 * (ctxsFr Ks).length
        by omega]; exact htop.1
  have hP : (fss'[((2#64 * (fsp - 1#64) + 1#64) * 8#64).toNat /
      8]'(by rw [hi1]; omega)) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_getElem, hi1, show 2 * (fsp.toNat - 1) + 1 = 2 * (ctxsFr Ks).length + 1 by omega,
      htop.2]; rfl
  sym =>
    fsteps_nogrp
    · tactic =>
        subst_vars
        first
          | exact hoom _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
          | exact hoom2 _ _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
    · tactic =>
        subst_vars
        first
          | exact hoom _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
          | exact hoom2 _ _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
    · tactic =>
        subst_vars
        first
          | exact hoom _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
          | exact hoom2 _ _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
    · ftactic =>
        rename_i hfsp0 hfuel m1 hm0 hkc1 hvc1
        obtain ⟨hi1', hg1', hn1, ho1⟩ := set_fuel hinv' (cx'.h.fuel - 1#64)
        have hm1 : (Eq ((withFuel cx' (cx'.h.fuel - 1#64)).At c) ⋆ (array64 cx.ar ws' ⋆
          (array64 cx.ht hts' ⋆ (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
          (array64 cx.vs vss' ⋆ R))))))) m1 := hm0
        clear hm0
        generalize withFuel cx' (cx'.h.fuel - 1#64) = hs1 at hm1 hi1' hg1' hn1 ho1
        have hgA1 := hg.trans hg1'
        have har1 : hs1.ar = cx.ar := hgA1.ar
        have hht1 : hs1.ht = cx.ht := hgA1.ht
        have htb1 : hs1.tb = cx.tb := hgA1.tb
        have hkc2 : fsp.toNat + 2 ≤ kcapOf cx := by
          have := hkc1; simp at this; unfold kcapOf; omega
        have hvc2 : vsp.toNat + 1 ≤ kcapOf cx := by
          have := hvc1; simp at this; unfold kcapOf; omega
        have hok1 := DCf.Ok.grow hg1' hinv'.arena hok
        have hnode := hinv'.arena.nodes y hy
        have hret : ∀ (V : BitVec 64) (hs2 : RxCtx) (ws2 hts2 tbs2 dcs2 vs2 : List (BitVec 64))
            (m2 : Mem 64),
            Inv hs2 ws2 hts2 → Grows hs1 ws' hs2 ws2 → tbs2.length = tbs.length →
            dcs2.length = dcs.length → CacheOk ws2 (nOf hs2) dcs2 →
            Cor hs2 ws2 p.toNat y V.toNat → vs2 = vss'.set vsp.toNat V →
            (Eq (hs2.At c) ⋆ (array64 cx.ar ws2 ⋆ (array64 cx.ht hts2 ⋆ (array64 cx.tb tbs2 ⋆
              (array64 cx.dc dcs2 ⋆ (array64 cx.fs fss' ⋆ (array64 cx.vs vs2 ⋆ R))))))) m2 →
            J (fsp - 1#64, vsp + 1#64, ()) m2 := by
          intro V hs2 ws2 hts2 tbs2 dcs2 vs2 m2 hi2 hg2 ht2 hd2 hc2 hcor hvs hm2
          have hgA := hg1'.trans hg2
          obtain ⟨hch2, hK2, -⟩ := DCf.Ok.grow hgA hinv'.arena hok
          obtain ⟨c', hLS, hlt⟩ := ret_inv (F := (fsp - 1#64).toNat)
            (V1 := (vsp + 1#64).toNat) (W := 4 ^ y) V vs2 hi2 (hg.trans hgA) ht2 hd2
            hfl' hvl' hc2 hch2 hK2 hcor (by omega) (by omega) hvsl
            hfm.left (by simpa [DCf.vl, DFoc.vl] using hvm) (Nat.pow_pos (by decide))
            (by bv_omega) (by bv_omega) (by rw [hvs, hvl0])
          exact ih c'.w (fsp - 1#64, vsp + 1#64, ()) m2
            (by rw [← hw]; simpa [DCf.w, DFoc.w] using hlt)
            ⟨_, _, _, _, _, _, _, c', hLS, rfl, by framecalc⟩
        have hexp : ∀ (c0 : Nat) (rest : List Nat) (fssN : List (BitVec 64)) (F : BitVec 64)
            (m2 : Mem 64), kids ws' y = c0 :: rest →
            FsMem fssN (ctxsFr Ks ++ (y, 1) :: rest.reverse.map (fun r => (r, 0)) ++ [(c0, 0)]) →
            fssN.length = fss.length → F.toNat = (ctxsFr Ks).length + 2 + rest.length →
            (Eq (hs1.At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆ (array64 cx.tb tbs' ⋆
              (array64 cx.dc dcs' ⋆ (array64 cx.fs fssN ⋆ (array64 cx.vs vss' ⋆ R))))))) m2 →
            J (F, vsp, ()) m2 := by
          intro c0 rest fssN F m2 hk hfN hlN hF hm2
          obtain ⟨hok2, hfr2, hvl2, hw2⟩ := expand_step hi1'.arena hok1 hk
          have hrl : rest.length ≤ 1 := by
            have := kids_length_le ws' y; rw [hk] at this; simp at this; omega
          exact ih _ (F, vsp, ()) m2 (by rw [← hw]; exact hw2)
            ⟨hs1, ws', hts', tbs', dcs', fssN, vss', _, ⟨hi1', hg.trans hg1', htl', hdl', hlN, hvl',
              CacheOk.grow hg1' hco', hok2, by rw [hfr2]; simp; omega,
              by rw [hvl2]; exact hvl0, by omega, hvk, by rw [hfr2]; exact hfN,
              by rw [hvl2]; simpa [DCf.vl, DFoc.vl] using hvm⟩, rfl, by framecalc⟩
        have hxn : (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat
            < 2 ^ 40 := by
          rw [hX]; omega
        have hyc : y < capOf cx' := by omega
        have hxl : 4 * (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat + 3
            < ws'.length := by rw [hX, hwl']; omega
        have ht0 : (ws'[(4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) *
            8#64).toNat / 8]'(by rw [idx4_0 _ hxn]; omega)).toNat
            = wd ws' (4 * y) := by rw [toNat_getElem, idx4_0 _ hxn, hX]
        have ha0 : (ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            1#64) * 8#64).toNat / 8]'(by rw [idx4_1 _ hxn]; omega)).toNat
            = wd ws' (4 * y + 1) := by rw [toNat_getElem, idx4_1 _ hxn, hX]
        have hb0 : (ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            2#64) * 8#64).toNat / 8]'(by rw [idx4_2 _ hxn]; omega)).toNat
            = wd ws' (4 * y + 2) := by rw [toNat_getElem, idx4_2 _ hxn, hX]
        generalize ws'[(4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) *
            8#64).toNat / 8]'(by rw [idx4_0 _ hxn]; omega) = tw at ht0 ⊢
        generalize ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            1#64) * 8#64).toNat / 8]'(by rw [idx4_1 _ hxn]; omega) = aw at ha0 ⊢
        generalize ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            2#64) * 8#64).toNat / 8]'(by rw [idx4_2 _ hxn]; omega) = bw at hb0 ⊢
        generalize fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) = xw
            at hX hxn hxl ⊢
        generalize hsl : (xw * 11400714819323198485 ^^^ p * 14029467366897019727) &&&
            cx.h.cmask = sl
        have hslot : sl.toNat ≤ cmaskOf cx := by
          rw [← hsl, BitVec.toNat_and]; exact Nat.and_le_right
        obtain ⟨hg0, hg1, hg2⟩ := slot_guards (L := dcs'.length) sl hslot hcl (by rw [hdl', hdcl])
        refine wp_join_group (ts := [i64, i64]) (fun (f, v, ()) ml => ml = m1 ∧ f = fsp ∧ v = vsp)
          (fun J' (f, v, ()) ml hP => ?_) (fun J' hJ => ?_)
        · obtain ⟨rfl, rfl, rfl⟩ := hP
          exact p0_expand3 (hinv := hinv) (htbl := htbl) (hdcl := hdcl) (hfsl := hfsl)
              (hvsl := hvsl) (hsn := hsn) (hinv' := hinv') (hg := hg) (htl' := htl') (hdl' := hdl')
              (hfl' := hfl') (hvl' := hvl') (hco' := hco') (hwl' := hwl') (hcap' := hcap')
              (hncap' := hncap') (hkc' := hkc') (hcc' := hcc') (hkl := hkl) (hcl := hcl)
              (hfsl' := hfsl') (hvsl' := hvsl') (hdcl' := hdcl') (hwl'' := hwl'') (hkk := hkk)
              (hfrl := hfrl) (hfk := hfk) (hvk := hvk) (hfm := hfm) (htop := htop) (hm1 := hm1)
              (hi1' := hi1') (hg1' := hg1') (hn1 := hn1) (ho1 := ho1) (hgA1 := hgA1) (har1 := har1)
              (hht1 := hht1) (htb1 := htb1) (hkc2 := hkc2) (hvc2 := hvc2) (hX := hX) (hxn := hxn)
              (hxl := hxl) (ht0 := ht0) (ha0 := ha0) (hb0 := hb0) (hslot := hslot) (hg0 := hg0)
              (hg1 := hg1) (hg2 := hg2) (hnode := hnode) (hy := hy) (hvl0 := hvl0) (hvm := hvm)
              (hok1 := hok1) (hret := hret) (hexp := hexp) (htK := htK) (J' := J')
        · exact p0_entry (hinv := hinv) (htbl := htbl) (hdcl := hdcl) (hfsl := hfsl) (hvsl := hvsl)
              (hsn := hsn) (hinv' := hinv') (hg := hg) (htl' := htl') (hdl' := hdl') (hfl' := hfl')
              (hvl' := hvl') (hco' := hco') (hwl' := hwl') (hcap' := hcap') (hncap' := hncap')
              (hkc' := hkc') (hcc' := hcc') (hkl := hkl) (hcl := hcl) (hfsl' := hfsl')
              (hvsl' := hvsl') (hdcl' := hdcl') (hwl'' := hwl'') (hkk := hkk) (hfrl := hfrl)
              (hfk := hfk) (hvk := hvk) (hfm := hfm) (htop := htop) (hm1 := hm1) (hi1' := hi1')
              (hg1' := hg1') (hn1 := hn1) (ho1 := ho1) (hgA1 := hgA1) (har1 := har1) (hht1 := hht1)
              (htb1 := htb1) (hkc2 := hkc2) (hvc2 := hvc2) (hX := hX) (hxn := hxn) (hxl := hxl)
              (ht0 := ht0) (ha0 := ha0) (hb0 := hb0) (hslot := hslot) (hg0 := hg0) (hg1 := hg1)
              (hg2 := hg2) (hnode := hnode) (hy := hy) (hvl0 := hvl0) (hvm := hvm) (hok1 := hok1)
              (hret := hret) (hexp := hexp) (hJ := hJ)
    · tactic =>
        rename_i hc
        exfalso; apply hc; apply BitVec.eq_of_toNat_eq; rw [toNat_getElem]
        rw [show (2 % 2 ^ 64 * ((2 ^ 64 - 1 % 2 ^ 64 + fsp.toNat) % 2 ^ 64) + 1) % 2 ^ 64 *
            (8 % 2 ^ 64) % 2 ^ 64 / 8 = 2 * (ctxsFr Ks).length + 1 by omega]
        exact htop.2


theorem iter_expand4 {Γ : Env}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    (hinv : Inv cx ws hts) (htbl : tbs.length = tcapOf cx)
        (hdcl : dcs.length = 3 * (cmaskOf cx + 1))
    (hfsl : fss.length = 2 * kcapOf cx) (hvsl : vss.length = kcapOf cx) (hsn : s.toNat < nOf cx)
    (hoom : ∀ (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)) (m' : Mem 64),
      Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' →
      (Eq ((withOom cx').At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
            (array64 cx.vs vss' ⋆ R))))))) m' →
      Q (0#64, ()) m')
    (hoom2 : ∀ (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)) (v : BitVec 64)
      (m' : Mem 64), Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' →
      (Eq ((withOom (withFuel cx' v)).At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
            (array64 cx.vs vss' ⋆ R))))))) m' →
      Q (0#64, ()) m')
    (hQ : ∀ (k : BitVec 64) (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64))
      (m' : Mem 64), Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' → k.toNat < nOf cx' →
      (oomOf cx' = 0 → (den ws' k.toNat).Equiv ((den ws s.toNat).deriv p.toNat)) →
      ctxMem c cx' ws' hts' (array64 cx'.tb tbs' ⋆ array64 cx'.dc dcs' ⋆ array64 cx'.fs fss' ⋆
        array64 cx'.vs vss' ⋆ R) m' → Q (k, ()) m')
    {J : Cont [i64, i64]} {n : Nat} {fsp vsp : BitVec 64} {ml : Mem 64}
    (ih : ∀ (n' : Nat) (ys : Tup Val [i64, i64]) (m' : Mem 64), n' < n →
      LoopP c cx p.toNat s.toNat ws tbs dcs fss vss R n' ys m' → J ys m')
    {cx' : RxCtx} {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)} {Ks : List DCtx} {y : Nat}
    (hLS : LoopSt cx ws tbs dcs fss vss p.toNat s.toNat cx' ws' hts' tbs' dcs' fss' vss'
        (DCf.run Ks (.pend y))
      fsp.toNat vsp.toNat) (hw : (DCf.run Ks (.pend y)).w = n)
    (hml : (Eq (cx'.At c) ⋆ array64 cx.ar ws' ⋆ array64 cx.ht hts' ⋆
      (array64 cx.tb tbs' ⋆ array64 cx.dc dcs' ⋆ array64 cx.fs fss' ⋆ array64 cx.vs vss' ⋆ R)) ml)
    (htK : wd ws' (4 * y) = 4) :
    wp Γ Q X (Blocks.get (derivLoopBlocks (c, s, p, ()) cx.ar cx.dc cx.fs cx.vs cx.h.cmask cx.h.kcap
      (J, ())) .here (fsp, vsp, ())) ml := by
  obtain ⟨hinv', hg, htl', hdl', hfl', hvl', hco', hok, hfrl, hvll, hfk, hvk, hfm, hvm⟩ := hLS
  have hwl' := hinv'.arena.len
  have hcap' := hinv'.arena.cap_lt
  have hncap' := hinv'.arena.le_cap
  have hkc' := hg.kcapOf
  have hcc' := hg.cmaskOf
  have hkl := hinv.kcap_lt
  have hcl := hinv.cmask_lt
  have hfsl' : fss'.length = 2 * cx.h.kcap.toNat := hfl'.trans hfsl
  have hvsl' : vss'.length = cx.h.kcap.toNat := hvl'.trans hvsl
  have hdcl' : dcs'.length = 3 * (cx.h.cmask.toNat + 1) := hdl'.trans hdcl
  have hwl'' : ws'.length = 4 * cx'.h.cap.toNat := hwl'
  have hkk : cx'.h.kcap = cx.h.kcap := hg.kcap
  unfold derivLoopBlocks
  have hfr : (DCf.run Ks (.pend y)).fr = ctxsFr Ks ++ [(y, 0)] := rfl
  rw [hfr] at hfrl hfm
  simp only [List.length_append, List.length_cons, List.length_nil] at hfrl
  have htop := hfm.top
  have hy : y < nOf cx' := hok.2.2
  have hvl0 : (ctxsVl Ks).length = vsp.toNat := by simpa [DCf.vl, DFoc.vl] using hvll
  have hi0 := idx_top fsp (by omega) (by omega)
  have hi1 := idx_top1 fsp (by omega) (by omega)
  have hX : (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat = y := by
    rw [toNat_getElem, hi0, show 2 * (fsp.toNat - 1) = 2 * (ctxsFr Ks).length
        by omega]; exact htop.1
  have hP : (fss'[((2#64 * (fsp - 1#64) + 1#64) * 8#64).toNat /
      8]'(by rw [hi1]; omega)) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_getElem, hi1, show 2 * (fsp.toNat - 1) + 1 = 2 * (ctxsFr Ks).length + 1 by omega,
      htop.2]; rfl
  sym =>
    fsteps_nogrp
    · tactic =>
        subst_vars
        first
          | exact hoom _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
          | exact hoom2 _ _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
    · tactic =>
        subst_vars
        first
          | exact hoom _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
          | exact hoom2 _ _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
    · tactic =>
        subst_vars
        first
          | exact hoom _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
          | exact hoom2 _ _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
    · ftactic =>
        rename_i hfsp0 hfuel m1 hm0 hkc1 hvc1
        obtain ⟨hi1', hg1', hn1, ho1⟩ := set_fuel hinv' (cx'.h.fuel - 1#64)
        have hm1 : (Eq ((withFuel cx' (cx'.h.fuel - 1#64)).At c) ⋆ (array64 cx.ar ws' ⋆
          (array64 cx.ht hts' ⋆ (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
          (array64 cx.vs vss' ⋆ R))))))) m1 := hm0
        clear hm0
        generalize withFuel cx' (cx'.h.fuel - 1#64) = hs1 at hm1 hi1' hg1' hn1 ho1
        have hgA1 := hg.trans hg1'
        have har1 : hs1.ar = cx.ar := hgA1.ar
        have hht1 : hs1.ht = cx.ht := hgA1.ht
        have htb1 : hs1.tb = cx.tb := hgA1.tb
        have hkc2 : fsp.toNat + 2 ≤ kcapOf cx := by
          have := hkc1; simp at this; unfold kcapOf; omega
        have hvc2 : vsp.toNat + 1 ≤ kcapOf cx := by
          have := hvc1; simp at this; unfold kcapOf; omega
        have hok1 := DCf.Ok.grow hg1' hinv'.arena hok
        have hnode := hinv'.arena.nodes y hy
        have hret : ∀ (V : BitVec 64) (hs2 : RxCtx) (ws2 hts2 tbs2 dcs2 vs2 : List (BitVec 64))
            (m2 : Mem 64),
            Inv hs2 ws2 hts2 → Grows hs1 ws' hs2 ws2 → tbs2.length = tbs.length →
            dcs2.length = dcs.length → CacheOk ws2 (nOf hs2) dcs2 →
            Cor hs2 ws2 p.toNat y V.toNat → vs2 = vss'.set vsp.toNat V →
            (Eq (hs2.At c) ⋆ (array64 cx.ar ws2 ⋆ (array64 cx.ht hts2 ⋆ (array64 cx.tb tbs2 ⋆
              (array64 cx.dc dcs2 ⋆ (array64 cx.fs fss' ⋆ (array64 cx.vs vs2 ⋆ R))))))) m2 →
            J (fsp - 1#64, vsp + 1#64, ()) m2 := by
          intro V hs2 ws2 hts2 tbs2 dcs2 vs2 m2 hi2 hg2 ht2 hd2 hc2 hcor hvs hm2
          have hgA := hg1'.trans hg2
          obtain ⟨hch2, hK2, -⟩ := DCf.Ok.grow hgA hinv'.arena hok
          obtain ⟨c', hLS, hlt⟩ := ret_inv (F := (fsp - 1#64).toNat)
            (V1 := (vsp + 1#64).toNat) (W := 4 ^ y) V vs2 hi2 (hg.trans hgA) ht2 hd2
            hfl' hvl' hc2 hch2 hK2 hcor (by omega) (by omega) hvsl
            hfm.left (by simpa [DCf.vl, DFoc.vl] using hvm) (Nat.pow_pos (by decide))
            (by bv_omega) (by bv_omega) (by rw [hvs, hvl0])
          exact ih c'.w (fsp - 1#64, vsp + 1#64, ()) m2
            (by rw [← hw]; simpa [DCf.w, DFoc.w] using hlt)
            ⟨_, _, _, _, _, _, _, c', hLS, rfl, by framecalc⟩
        have hexp : ∀ (c0 : Nat) (rest : List Nat) (fssN : List (BitVec 64)) (F : BitVec 64)
            (m2 : Mem 64), kids ws' y = c0 :: rest →
            FsMem fssN (ctxsFr Ks ++ (y, 1) :: rest.reverse.map (fun r => (r, 0)) ++ [(c0, 0)]) →
            fssN.length = fss.length → F.toNat = (ctxsFr Ks).length + 2 + rest.length →
            (Eq (hs1.At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆ (array64 cx.tb tbs' ⋆
              (array64 cx.dc dcs' ⋆ (array64 cx.fs fssN ⋆ (array64 cx.vs vss' ⋆ R))))))) m2 →
            J (F, vsp, ()) m2 := by
          intro c0 rest fssN F m2 hk hfN hlN hF hm2
          obtain ⟨hok2, hfr2, hvl2, hw2⟩ := expand_step hi1'.arena hok1 hk
          have hrl : rest.length ≤ 1 := by
            have := kids_length_le ws' y; rw [hk] at this; simp at this; omega
          exact ih _ (F, vsp, ()) m2 (by rw [← hw]; exact hw2)
            ⟨hs1, ws', hts', tbs', dcs', fssN, vss', _, ⟨hi1', hg.trans hg1', htl', hdl', hlN, hvl',
              CacheOk.grow hg1' hco', hok2, by rw [hfr2]; simp; omega,
              by rw [hvl2]; exact hvl0, by omega, hvk, by rw [hfr2]; exact hfN,
              by rw [hvl2]; simpa [DCf.vl, DFoc.vl] using hvm⟩, rfl, by framecalc⟩
        have hxn : (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat
            < 2 ^ 40 := by
          rw [hX]; omega
        have hyc : y < capOf cx' := by omega
        have hxl : 4 * (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat + 3
            < ws'.length := by rw [hX, hwl']; omega
        have ht0 : (ws'[(4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) *
            8#64).toNat / 8]'(by rw [idx4_0 _ hxn]; omega)).toNat
            = wd ws' (4 * y) := by rw [toNat_getElem, idx4_0 _ hxn, hX]
        have ha0 : (ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            1#64) * 8#64).toNat / 8]'(by rw [idx4_1 _ hxn]; omega)).toNat
            = wd ws' (4 * y + 1) := by rw [toNat_getElem, idx4_1 _ hxn, hX]
        have hb0 : (ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            2#64) * 8#64).toNat / 8]'(by rw [idx4_2 _ hxn]; omega)).toNat
            = wd ws' (4 * y + 2) := by rw [toNat_getElem, idx4_2 _ hxn, hX]
        generalize ws'[(4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) *
            8#64).toNat / 8]'(by rw [idx4_0 _ hxn]; omega) = tw at ht0 ⊢
        generalize ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            1#64) * 8#64).toNat / 8]'(by rw [idx4_1 _ hxn]; omega) = aw at ha0 ⊢
        generalize ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            2#64) * 8#64).toNat / 8]'(by rw [idx4_2 _ hxn]; omega) = bw at hb0 ⊢
        generalize fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) = xw
            at hX hxn hxl ⊢
        generalize hsl : (xw * 11400714819323198485 ^^^ p * 14029467366897019727) &&&
            cx.h.cmask = sl
        have hslot : sl.toNat ≤ cmaskOf cx := by
          rw [← hsl, BitVec.toNat_and]; exact Nat.and_le_right
        obtain ⟨hg0, hg1, hg2⟩ := slot_guards (L := dcs'.length) sl hslot hcl (by rw [hdl', hdcl])
        refine wp_join_group (ts := [i64, i64]) (fun (f, v, ()) ml => ml = m1 ∧ f = fsp ∧ v = vsp)
          (fun J' (f, v, ()) ml hP => ?_) (fun J' hJ => ?_)
        · obtain ⟨rfl, rfl, rfl⟩ := hP
          exact p0_expand4 (hinv := hinv) (htbl := htbl) (hdcl := hdcl) (hfsl := hfsl)
              (hvsl := hvsl) (hsn := hsn) (hinv' := hinv') (hg := hg) (htl' := htl') (hdl' := hdl')
              (hfl' := hfl') (hvl' := hvl') (hco' := hco') (hwl' := hwl') (hcap' := hcap')
              (hncap' := hncap') (hkc' := hkc') (hcc' := hcc') (hkl := hkl) (hcl := hcl)
              (hfsl' := hfsl') (hvsl' := hvsl') (hdcl' := hdcl') (hwl'' := hwl'') (hkk := hkk)
              (hfrl := hfrl) (hfk := hfk) (hvk := hvk) (hfm := hfm) (htop := htop) (hm1 := hm1)
              (hi1' := hi1') (hg1' := hg1') (hn1 := hn1) (ho1 := ho1) (hgA1 := hgA1) (har1 := har1)
              (hht1 := hht1) (htb1 := htb1) (hkc2 := hkc2) (hvc2 := hvc2) (hX := hX) (hxn := hxn)
              (hxl := hxl) (ht0 := ht0) (ha0 := ha0) (hb0 := hb0) (hslot := hslot) (hg0 := hg0)
              (hg1 := hg1) (hg2 := hg2) (hnode := hnode) (hy := hy) (hvl0 := hvl0) (hvm := hvm)
              (hok1 := hok1) (hret := hret) (hexp := hexp) (htK := htK) (J' := J')
        · exact p0_entry (hinv := hinv) (htbl := htbl) (hdcl := hdcl) (hfsl := hfsl) (hvsl := hvsl)
              (hsn := hsn) (hinv' := hinv') (hg := hg) (htl' := htl') (hdl' := hdl') (hfl' := hfl')
              (hvl' := hvl') (hco' := hco') (hwl' := hwl') (hcap' := hcap') (hncap' := hncap')
              (hkc' := hkc') (hcc' := hcc') (hkl := hkl) (hcl := hcl) (hfsl' := hfsl')
              (hvsl' := hvsl') (hdcl' := hdcl') (hwl'' := hwl'') (hkk := hkk) (hfrl := hfrl)
              (hfk := hfk) (hvk := hvk) (hfm := hfm) (htop := htop) (hm1 := hm1) (hi1' := hi1')
              (hg1' := hg1') (hn1 := hn1) (ho1 := ho1) (hgA1 := hgA1) (har1 := har1) (hht1 := hht1)
              (htb1 := htb1) (hkc2 := hkc2) (hvc2 := hvc2) (hX := hX) (hxn := hxn) (hxl := hxl)
              (ht0 := ht0) (ha0 := ha0) (hb0 := hb0) (hslot := hslot) (hg0 := hg0) (hg1 := hg1)
              (hg2 := hg2) (hnode := hnode) (hy := hy) (hvl0 := hvl0) (hvm := hvm) (hok1 := hok1)
              (hret := hret) (hexp := hexp) (hJ := hJ)
    · tactic =>
        rename_i hc
        exfalso; apply hc; apply BitVec.eq_of_toNat_eq; rw [toNat_getElem]
        rw [show (2 % 2 ^ 64 * ((2 ^ 64 - 1 % 2 ^ 64 + fsp.toNat) % 2 ^ 64) + 1) % 2 ^ 64 *
            (8 % 2 ^ 64) % 2 ^ 64 / 8 = 2 * (ctxsFr Ks).length + 1 by omega]
        exact htop.2


theorem iter_expand5 {Γ : Env}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    (hinv : Inv cx ws hts) (htbl : tbs.length = tcapOf cx)
        (hdcl : dcs.length = 3 * (cmaskOf cx + 1))
    (hfsl : fss.length = 2 * kcapOf cx) (hvsl : vss.length = kcapOf cx) (hsn : s.toNat < nOf cx)
    (hoom : ∀ (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)) (m' : Mem 64),
      Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' →
      (Eq ((withOom cx').At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
            (array64 cx.vs vss' ⋆ R))))))) m' →
      Q (0#64, ()) m')
    (hoom2 : ∀ (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)) (v : BitVec 64)
      (m' : Mem 64), Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' →
      (Eq ((withOom (withFuel cx' v)).At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
            (array64 cx.vs vss' ⋆ R))))))) m' →
      Q (0#64, ()) m')
    (hQ : ∀ (k : BitVec 64) (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64))
      (m' : Mem 64), Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' → k.toNat < nOf cx' →
      (oomOf cx' = 0 → (den ws' k.toNat).Equiv ((den ws s.toNat).deriv p.toNat)) →
      ctxMem c cx' ws' hts' (array64 cx'.tb tbs' ⋆ array64 cx'.dc dcs' ⋆ array64 cx'.fs fss' ⋆
        array64 cx'.vs vss' ⋆ R) m' → Q (k, ()) m')
    {J : Cont [i64, i64]} {n : Nat} {fsp vsp : BitVec 64} {ml : Mem 64}
    (ih : ∀ (n' : Nat) (ys : Tup Val [i64, i64]) (m' : Mem 64), n' < n →
      LoopP c cx p.toNat s.toNat ws tbs dcs fss vss R n' ys m' → J ys m')
    {cx' : RxCtx} {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)} {Ks : List DCtx} {y : Nat}
    (hLS : LoopSt cx ws tbs dcs fss vss p.toNat s.toNat cx' ws' hts' tbs' dcs' fss' vss'
        (DCf.run Ks (.pend y))
      fsp.toNat vsp.toNat) (hw : (DCf.run Ks (.pend y)).w = n)
    (hml : (Eq (cx'.At c) ⋆ array64 cx.ar ws' ⋆ array64 cx.ht hts' ⋆
      (array64 cx.tb tbs' ⋆ array64 cx.dc dcs' ⋆ array64 cx.fs fss' ⋆ array64 cx.vs vss' ⋆ R)) ml)
    (htK : wd ws' (4 * y) = 5) :
    wp Γ Q X (Blocks.get (derivLoopBlocks (c, s, p, ()) cx.ar cx.dc cx.fs cx.vs cx.h.cmask cx.h.kcap
      (J, ())) .here (fsp, vsp, ())) ml := by
  obtain ⟨hinv', hg, htl', hdl', hfl', hvl', hco', hok, hfrl, hvll, hfk, hvk, hfm, hvm⟩ := hLS
  have hwl' := hinv'.arena.len
  have hcap' := hinv'.arena.cap_lt
  have hncap' := hinv'.arena.le_cap
  have hkc' := hg.kcapOf
  have hcc' := hg.cmaskOf
  have hkl := hinv.kcap_lt
  have hcl := hinv.cmask_lt
  have hfsl' : fss'.length = 2 * cx.h.kcap.toNat := hfl'.trans hfsl
  have hvsl' : vss'.length = cx.h.kcap.toNat := hvl'.trans hvsl
  have hdcl' : dcs'.length = 3 * (cx.h.cmask.toNat + 1) := hdl'.trans hdcl
  have hwl'' : ws'.length = 4 * cx'.h.cap.toNat := hwl'
  have hkk : cx'.h.kcap = cx.h.kcap := hg.kcap
  unfold derivLoopBlocks
  have hfr : (DCf.run Ks (.pend y)).fr = ctxsFr Ks ++ [(y, 0)] := rfl
  rw [hfr] at hfrl hfm
  simp only [List.length_append, List.length_cons, List.length_nil] at hfrl
  have htop := hfm.top
  have hy : y < nOf cx' := hok.2.2
  have hvl0 : (ctxsVl Ks).length = vsp.toNat := by simpa [DCf.vl, DFoc.vl] using hvll
  have hi0 := idx_top fsp (by omega) (by omega)
  have hi1 := idx_top1 fsp (by omega) (by omega)
  have hX : (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat = y := by
    rw [toNat_getElem, hi0, show 2 * (fsp.toNat - 1) = 2 * (ctxsFr Ks).length
        by omega]; exact htop.1
  have hP : (fss'[((2#64 * (fsp - 1#64) + 1#64) * 8#64).toNat /
      8]'(by rw [hi1]; omega)) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_getElem, hi1, show 2 * (fsp.toNat - 1) + 1 = 2 * (ctxsFr Ks).length + 1 by omega,
      htop.2]; rfl
  sym =>
    fsteps_nogrp
    · tactic =>
        subst_vars
        first
          | exact hoom _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
          | exact hoom2 _ _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
    · tactic =>
        subst_vars
        first
          | exact hoom _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
          | exact hoom2 _ _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
    · tactic =>
        subst_vars
        first
          | exact hoom _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
          | exact hoom2 _ _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
    · ftactic =>
        rename_i hfsp0 hfuel m1 hm0 hkc1 hvc1
        obtain ⟨hi1', hg1', hn1, ho1⟩ := set_fuel hinv' (cx'.h.fuel - 1#64)
        have hm1 : (Eq ((withFuel cx' (cx'.h.fuel - 1#64)).At c) ⋆ (array64 cx.ar ws' ⋆
          (array64 cx.ht hts' ⋆ (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
          (array64 cx.vs vss' ⋆ R))))))) m1 := hm0
        clear hm0
        generalize withFuel cx' (cx'.h.fuel - 1#64) = hs1 at hm1 hi1' hg1' hn1 ho1
        have hgA1 := hg.trans hg1'
        have har1 : hs1.ar = cx.ar := hgA1.ar
        have hht1 : hs1.ht = cx.ht := hgA1.ht
        have htb1 : hs1.tb = cx.tb := hgA1.tb
        have hkc2 : fsp.toNat + 2 ≤ kcapOf cx := by
          have := hkc1; simp at this; unfold kcapOf; omega
        have hvc2 : vsp.toNat + 1 ≤ kcapOf cx := by
          have := hvc1; simp at this; unfold kcapOf; omega
        have hok1 := DCf.Ok.grow hg1' hinv'.arena hok
        have hnode := hinv'.arena.nodes y hy
        have hret : ∀ (V : BitVec 64) (hs2 : RxCtx) (ws2 hts2 tbs2 dcs2 vs2 : List (BitVec 64))
            (m2 : Mem 64),
            Inv hs2 ws2 hts2 → Grows hs1 ws' hs2 ws2 → tbs2.length = tbs.length →
            dcs2.length = dcs.length → CacheOk ws2 (nOf hs2) dcs2 →
            Cor hs2 ws2 p.toNat y V.toNat → vs2 = vss'.set vsp.toNat V →
            (Eq (hs2.At c) ⋆ (array64 cx.ar ws2 ⋆ (array64 cx.ht hts2 ⋆ (array64 cx.tb tbs2 ⋆
              (array64 cx.dc dcs2 ⋆ (array64 cx.fs fss' ⋆ (array64 cx.vs vs2 ⋆ R))))))) m2 →
            J (fsp - 1#64, vsp + 1#64, ()) m2 := by
          intro V hs2 ws2 hts2 tbs2 dcs2 vs2 m2 hi2 hg2 ht2 hd2 hc2 hcor hvs hm2
          have hgA := hg1'.trans hg2
          obtain ⟨hch2, hK2, -⟩ := DCf.Ok.grow hgA hinv'.arena hok
          obtain ⟨c', hLS, hlt⟩ := ret_inv (F := (fsp - 1#64).toNat)
            (V1 := (vsp + 1#64).toNat) (W := 4 ^ y) V vs2 hi2 (hg.trans hgA) ht2 hd2
            hfl' hvl' hc2 hch2 hK2 hcor (by omega) (by omega) hvsl
            hfm.left (by simpa [DCf.vl, DFoc.vl] using hvm) (Nat.pow_pos (by decide))
            (by bv_omega) (by bv_omega) (by rw [hvs, hvl0])
          exact ih c'.w (fsp - 1#64, vsp + 1#64, ()) m2
            (by rw [← hw]; simpa [DCf.w, DFoc.w] using hlt)
            ⟨_, _, _, _, _, _, _, c', hLS, rfl, by framecalc⟩
        have hexp : ∀ (c0 : Nat) (rest : List Nat) (fssN : List (BitVec 64)) (F : BitVec 64)
            (m2 : Mem 64), kids ws' y = c0 :: rest →
            FsMem fssN (ctxsFr Ks ++ (y, 1) :: rest.reverse.map (fun r => (r, 0)) ++ [(c0, 0)]) →
            fssN.length = fss.length → F.toNat = (ctxsFr Ks).length + 2 + rest.length →
            (Eq (hs1.At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆ (array64 cx.tb tbs' ⋆
              (array64 cx.dc dcs' ⋆ (array64 cx.fs fssN ⋆ (array64 cx.vs vss' ⋆ R))))))) m2 →
            J (F, vsp, ()) m2 := by
          intro c0 rest fssN F m2 hk hfN hlN hF hm2
          obtain ⟨hok2, hfr2, hvl2, hw2⟩ := expand_step hi1'.arena hok1 hk
          have hrl : rest.length ≤ 1 := by
            have := kids_length_le ws' y; rw [hk] at this; simp at this; omega
          exact ih _ (F, vsp, ()) m2 (by rw [← hw]; exact hw2)
            ⟨hs1, ws', hts', tbs', dcs', fssN, vss', _, ⟨hi1', hg.trans hg1', htl', hdl', hlN, hvl',
              CacheOk.grow hg1' hco', hok2, by rw [hfr2]; simp; omega,
              by rw [hvl2]; exact hvl0, by omega, hvk, by rw [hfr2]; exact hfN,
              by rw [hvl2]; simpa [DCf.vl, DFoc.vl] using hvm⟩, rfl, by framecalc⟩
        have hxn : (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat
            < 2 ^ 40 := by
          rw [hX]; omega
        have hyc : y < capOf cx' := by omega
        have hxl : 4 * (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat + 3
            < ws'.length := by rw [hX, hwl']; omega
        have ht0 : (ws'[(4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) *
            8#64).toNat / 8]'(by rw [idx4_0 _ hxn]; omega)).toNat
            = wd ws' (4 * y) := by rw [toNat_getElem, idx4_0 _ hxn, hX]
        have ha0 : (ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            1#64) * 8#64).toNat / 8]'(by rw [idx4_1 _ hxn]; omega)).toNat
            = wd ws' (4 * y + 1) := by rw [toNat_getElem, idx4_1 _ hxn, hX]
        have hb0 : (ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            2#64) * 8#64).toNat / 8]'(by rw [idx4_2 _ hxn]; omega)).toNat
            = wd ws' (4 * y + 2) := by rw [toNat_getElem, idx4_2 _ hxn, hX]
        generalize ws'[(4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) *
            8#64).toNat / 8]'(by rw [idx4_0 _ hxn]; omega) = tw at ht0 ⊢
        generalize ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            1#64) * 8#64).toNat / 8]'(by rw [idx4_1 _ hxn]; omega) = aw at ha0 ⊢
        generalize ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            2#64) * 8#64).toNat / 8]'(by rw [idx4_2 _ hxn]; omega) = bw at hb0 ⊢
        generalize fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) = xw
            at hX hxn hxl ⊢
        generalize hsl : (xw * 11400714819323198485 ^^^ p * 14029467366897019727) &&&
            cx.h.cmask = sl
        have hslot : sl.toNat ≤ cmaskOf cx := by
          rw [← hsl, BitVec.toNat_and]; exact Nat.and_le_right
        obtain ⟨hg0, hg1, hg2⟩ := slot_guards (L := dcs'.length) sl hslot hcl (by rw [hdl', hdcl])
        refine wp_join_group (ts := [i64, i64]) (fun (f, v, ()) ml => ml = m1 ∧ f = fsp ∧ v = vsp)
          (fun J' (f, v, ()) ml hP => ?_) (fun J' hJ => ?_)
        · obtain ⟨rfl, rfl, rfl⟩ := hP
          exact p0_expand5 (hinv := hinv) (htbl := htbl) (hdcl := hdcl) (hfsl := hfsl)
              (hvsl := hvsl) (hsn := hsn) (hinv' := hinv') (hg := hg) (htl' := htl') (hdl' := hdl')
              (hfl' := hfl') (hvl' := hvl') (hco' := hco') (hwl' := hwl') (hcap' := hcap')
              (hncap' := hncap') (hkc' := hkc') (hcc' := hcc') (hkl := hkl) (hcl := hcl)
              (hfsl' := hfsl') (hvsl' := hvsl') (hdcl' := hdcl') (hwl'' := hwl'') (hkk := hkk)
              (hfrl := hfrl) (hfk := hfk) (hvk := hvk) (hfm := hfm) (htop := htop) (hm1 := hm1)
              (hi1' := hi1') (hg1' := hg1') (hn1 := hn1) (ho1 := ho1) (hgA1 := hgA1) (har1 := har1)
              (hht1 := hht1) (htb1 := htb1) (hkc2 := hkc2) (hvc2 := hvc2) (hX := hX) (hxn := hxn)
              (hxl := hxl) (ht0 := ht0) (ha0 := ha0) (hb0 := hb0) (hslot := hslot) (hg0 := hg0)
              (hg1 := hg1) (hg2 := hg2) (hnode := hnode) (hy := hy) (hvl0 := hvl0) (hvm := hvm)
              (hok1 := hok1) (hret := hret) (hexp := hexp) (htK := htK) (J' := J')
        · exact p0_entry (hinv := hinv) (htbl := htbl) (hdcl := hdcl) (hfsl := hfsl) (hvsl := hvsl)
              (hsn := hsn) (hinv' := hinv') (hg := hg) (htl' := htl') (hdl' := hdl') (hfl' := hfl')
              (hvl' := hvl') (hco' := hco') (hwl' := hwl') (hcap' := hcap') (hncap' := hncap')
              (hkc' := hkc') (hcc' := hcc') (hkl := hkl) (hcl := hcl) (hfsl' := hfsl')
              (hvsl' := hvsl') (hdcl' := hdcl') (hwl'' := hwl'') (hkk := hkk) (hfrl := hfrl)
              (hfk := hfk) (hvk := hvk) (hfm := hfm) (htop := htop) (hm1 := hm1) (hi1' := hi1')
              (hg1' := hg1') (hn1 := hn1) (ho1 := ho1) (hgA1 := hgA1) (har1 := har1) (hht1 := hht1)
              (htb1 := htb1) (hkc2 := hkc2) (hvc2 := hvc2) (hX := hX) (hxn := hxn) (hxl := hxl)
              (ht0 := ht0) (ha0 := ha0) (hb0 := hb0) (hslot := hslot) (hg0 := hg0) (hg1 := hg1)
              (hg2 := hg2) (hnode := hnode) (hy := hy) (hvl0 := hvl0) (hvm := hvm) (hok1 := hok1)
              (hret := hret) (hexp := hexp) (hJ := hJ)
    · tactic =>
        rename_i hc
        exfalso; apply hc; apply BitVec.eq_of_toNat_eq; rw [toNat_getElem]
        rw [show (2 % 2 ^ 64 * ((2 ^ 64 - 1 % 2 ^ 64 + fsp.toNat) % 2 ^ 64) + 1) % 2 ^ 64 *
            (8 % 2 ^ 64) % 2 ^ 64 / 8 = 2 * (ctxsFr Ks).length + 1 by omega]
        exact htop.2


theorem iter_expand6 {Γ : Env}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    (hinv : Inv cx ws hts) (htbl : tbs.length = tcapOf cx)
        (hdcl : dcs.length = 3 * (cmaskOf cx + 1))
    (hfsl : fss.length = 2 * kcapOf cx) (hvsl : vss.length = kcapOf cx) (hsn : s.toNat < nOf cx)
    (hoom : ∀ (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)) (m' : Mem 64),
      Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' →
      (Eq ((withOom cx').At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
            (array64 cx.vs vss' ⋆ R))))))) m' →
      Q (0#64, ()) m')
    (hoom2 : ∀ (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)) (v : BitVec 64)
      (m' : Mem 64), Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' →
      (Eq ((withOom (withFuel cx' v)).At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
            (array64 cx.vs vss' ⋆ R))))))) m' →
      Q (0#64, ()) m')
    (hQ : ∀ (k : BitVec 64) (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64))
      (m' : Mem 64), Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' → k.toNat < nOf cx' →
      (oomOf cx' = 0 → (den ws' k.toNat).Equiv ((den ws s.toNat).deriv p.toNat)) →
      ctxMem c cx' ws' hts' (array64 cx'.tb tbs' ⋆ array64 cx'.dc dcs' ⋆ array64 cx'.fs fss' ⋆
        array64 cx'.vs vss' ⋆ R) m' → Q (k, ()) m')
    {J : Cont [i64, i64]} {n : Nat} {fsp vsp : BitVec 64} {ml : Mem 64}
    (ih : ∀ (n' : Nat) (ys : Tup Val [i64, i64]) (m' : Mem 64), n' < n →
      LoopP c cx p.toNat s.toNat ws tbs dcs fss vss R n' ys m' → J ys m')
    {cx' : RxCtx} {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)} {Ks : List DCtx} {y : Nat}
    (hLS : LoopSt cx ws tbs dcs fss vss p.toNat s.toNat cx' ws' hts' tbs' dcs' fss' vss'
        (DCf.run Ks (.pend y))
      fsp.toNat vsp.toNat) (hw : (DCf.run Ks (.pend y)).w = n)
    (hml : (Eq (cx'.At c) ⋆ array64 cx.ar ws' ⋆ array64 cx.ht hts' ⋆
      (array64 cx.tb tbs' ⋆ array64 cx.dc dcs' ⋆ array64 cx.fs fss' ⋆ array64 cx.vs vss' ⋆ R)) ml)
    (htK : wd ws' (4 * y) = 6) :
    wp Γ Q X (Blocks.get (derivLoopBlocks (c, s, p, ()) cx.ar cx.dc cx.fs cx.vs cx.h.cmask cx.h.kcap
      (J, ())) .here (fsp, vsp, ())) ml := by
  obtain ⟨hinv', hg, htl', hdl', hfl', hvl', hco', hok, hfrl, hvll, hfk, hvk, hfm, hvm⟩ := hLS
  have hwl' := hinv'.arena.len
  have hcap' := hinv'.arena.cap_lt
  have hncap' := hinv'.arena.le_cap
  have hkc' := hg.kcapOf
  have hcc' := hg.cmaskOf
  have hkl := hinv.kcap_lt
  have hcl := hinv.cmask_lt
  have hfsl' : fss'.length = 2 * cx.h.kcap.toNat := hfl'.trans hfsl
  have hvsl' : vss'.length = cx.h.kcap.toNat := hvl'.trans hvsl
  have hdcl' : dcs'.length = 3 * (cx.h.cmask.toNat + 1) := hdl'.trans hdcl
  have hwl'' : ws'.length = 4 * cx'.h.cap.toNat := hwl'
  have hkk : cx'.h.kcap = cx.h.kcap := hg.kcap
  unfold derivLoopBlocks
  have hfr : (DCf.run Ks (.pend y)).fr = ctxsFr Ks ++ [(y, 0)] := rfl
  rw [hfr] at hfrl hfm
  simp only [List.length_append, List.length_cons, List.length_nil] at hfrl
  have htop := hfm.top
  have hy : y < nOf cx' := hok.2.2
  have hvl0 : (ctxsVl Ks).length = vsp.toNat := by simpa [DCf.vl, DFoc.vl] using hvll
  have hi0 := idx_top fsp (by omega) (by omega)
  have hi1 := idx_top1 fsp (by omega) (by omega)
  have hX : (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat = y := by
    rw [toNat_getElem, hi0, show 2 * (fsp.toNat - 1) = 2 * (ctxsFr Ks).length
        by omega]; exact htop.1
  have hP : (fss'[((2#64 * (fsp - 1#64) + 1#64) * 8#64).toNat /
      8]'(by rw [hi1]; omega)) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_getElem, hi1, show 2 * (fsp.toNat - 1) + 1 = 2 * (ctxsFr Ks).length + 1 by omega,
      htop.2]; rfl
  sym =>
    fsteps_nogrp
    · tactic =>
        subst_vars
        first
          | exact hoom _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
          | exact hoom2 _ _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
    · tactic =>
        subst_vars
        first
          | exact hoom _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
          | exact hoom2 _ _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
    · tactic =>
        subst_vars
        first
          | exact hoom _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
          | exact hoom2 _ _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
    · ftactic =>
        rename_i hfsp0 hfuel m1 hm0 hkc1 hvc1
        obtain ⟨hi1', hg1', hn1, ho1⟩ := set_fuel hinv' (cx'.h.fuel - 1#64)
        have hm1 : (Eq ((withFuel cx' (cx'.h.fuel - 1#64)).At c) ⋆ (array64 cx.ar ws' ⋆
          (array64 cx.ht hts' ⋆ (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
          (array64 cx.vs vss' ⋆ R))))))) m1 := hm0
        clear hm0
        generalize withFuel cx' (cx'.h.fuel - 1#64) = hs1 at hm1 hi1' hg1' hn1 ho1
        have hgA1 := hg.trans hg1'
        have har1 : hs1.ar = cx.ar := hgA1.ar
        have hht1 : hs1.ht = cx.ht := hgA1.ht
        have htb1 : hs1.tb = cx.tb := hgA1.tb
        have hkc2 : fsp.toNat + 2 ≤ kcapOf cx := by
          have := hkc1; simp at this; unfold kcapOf; omega
        have hvc2 : vsp.toNat + 1 ≤ kcapOf cx := by
          have := hvc1; simp at this; unfold kcapOf; omega
        have hok1 := DCf.Ok.grow hg1' hinv'.arena hok
        have hnode := hinv'.arena.nodes y hy
        have hret : ∀ (V : BitVec 64) (hs2 : RxCtx) (ws2 hts2 tbs2 dcs2 vs2 : List (BitVec 64))
            (m2 : Mem 64),
            Inv hs2 ws2 hts2 → Grows hs1 ws' hs2 ws2 → tbs2.length = tbs.length →
            dcs2.length = dcs.length → CacheOk ws2 (nOf hs2) dcs2 →
            Cor hs2 ws2 p.toNat y V.toNat → vs2 = vss'.set vsp.toNat V →
            (Eq (hs2.At c) ⋆ (array64 cx.ar ws2 ⋆ (array64 cx.ht hts2 ⋆ (array64 cx.tb tbs2 ⋆
              (array64 cx.dc dcs2 ⋆ (array64 cx.fs fss' ⋆ (array64 cx.vs vs2 ⋆ R))))))) m2 →
            J (fsp - 1#64, vsp + 1#64, ()) m2 := by
          intro V hs2 ws2 hts2 tbs2 dcs2 vs2 m2 hi2 hg2 ht2 hd2 hc2 hcor hvs hm2
          have hgA := hg1'.trans hg2
          obtain ⟨hch2, hK2, -⟩ := DCf.Ok.grow hgA hinv'.arena hok
          obtain ⟨c', hLS, hlt⟩ := ret_inv (F := (fsp - 1#64).toNat)
            (V1 := (vsp + 1#64).toNat) (W := 4 ^ y) V vs2 hi2 (hg.trans hgA) ht2 hd2
            hfl' hvl' hc2 hch2 hK2 hcor (by omega) (by omega) hvsl
            hfm.left (by simpa [DCf.vl, DFoc.vl] using hvm) (Nat.pow_pos (by decide))
            (by bv_omega) (by bv_omega) (by rw [hvs, hvl0])
          exact ih c'.w (fsp - 1#64, vsp + 1#64, ()) m2
            (by rw [← hw]; simpa [DCf.w, DFoc.w] using hlt)
            ⟨_, _, _, _, _, _, _, c', hLS, rfl, by framecalc⟩
        have hexp : ∀ (c0 : Nat) (rest : List Nat) (fssN : List (BitVec 64)) (F : BitVec 64)
            (m2 : Mem 64), kids ws' y = c0 :: rest →
            FsMem fssN (ctxsFr Ks ++ (y, 1) :: rest.reverse.map (fun r => (r, 0)) ++ [(c0, 0)]) →
            fssN.length = fss.length → F.toNat = (ctxsFr Ks).length + 2 + rest.length →
            (Eq (hs1.At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆ (array64 cx.tb tbs' ⋆
              (array64 cx.dc dcs' ⋆ (array64 cx.fs fssN ⋆ (array64 cx.vs vss' ⋆ R))))))) m2 →
            J (F, vsp, ()) m2 := by
          intro c0 rest fssN F m2 hk hfN hlN hF hm2
          obtain ⟨hok2, hfr2, hvl2, hw2⟩ := expand_step hi1'.arena hok1 hk
          have hrl : rest.length ≤ 1 := by
            have := kids_length_le ws' y; rw [hk] at this; simp at this; omega
          exact ih _ (F, vsp, ()) m2 (by rw [← hw]; exact hw2)
            ⟨hs1, ws', hts', tbs', dcs', fssN, vss', _, ⟨hi1', hg.trans hg1', htl', hdl', hlN, hvl',
              CacheOk.grow hg1' hco', hok2, by rw [hfr2]; simp; omega,
              by rw [hvl2]; exact hvl0, by omega, hvk, by rw [hfr2]; exact hfN,
              by rw [hvl2]; simpa [DCf.vl, DFoc.vl] using hvm⟩, rfl, by framecalc⟩
        have hxn : (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat
            < 2 ^ 40 := by
          rw [hX]; omega
        have hyc : y < capOf cx' := by omega
        have hxl : 4 * (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat + 3
            < ws'.length := by rw [hX, hwl']; omega
        have ht0 : (ws'[(4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) *
            8#64).toNat / 8]'(by rw [idx4_0 _ hxn]; omega)).toNat
            = wd ws' (4 * y) := by rw [toNat_getElem, idx4_0 _ hxn, hX]
        have ha0 : (ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            1#64) * 8#64).toNat / 8]'(by rw [idx4_1 _ hxn]; omega)).toNat
            = wd ws' (4 * y + 1) := by rw [toNat_getElem, idx4_1 _ hxn, hX]
        have hb0 : (ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            2#64) * 8#64).toNat / 8]'(by rw [idx4_2 _ hxn]; omega)).toNat
            = wd ws' (4 * y + 2) := by rw [toNat_getElem, idx4_2 _ hxn, hX]
        generalize ws'[(4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) *
            8#64).toNat / 8]'(by rw [idx4_0 _ hxn]; omega) = tw at ht0 ⊢
        generalize ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            1#64) * 8#64).toNat / 8]'(by rw [idx4_1 _ hxn]; omega) = aw at ha0 ⊢
        generalize ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            2#64) * 8#64).toNat / 8]'(by rw [idx4_2 _ hxn]; omega) = bw at hb0 ⊢
        generalize fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) = xw
            at hX hxn hxl ⊢
        generalize hsl : (xw * 11400714819323198485 ^^^ p * 14029467366897019727) &&&
            cx.h.cmask = sl
        have hslot : sl.toNat ≤ cmaskOf cx := by
          rw [← hsl, BitVec.toNat_and]; exact Nat.and_le_right
        obtain ⟨hg0, hg1, hg2⟩ := slot_guards (L := dcs'.length) sl hslot hcl (by rw [hdl', hdcl])
        refine wp_join_group (ts := [i64, i64]) (fun (f, v, ()) ml => ml = m1 ∧ f = fsp ∧ v = vsp)
          (fun J' (f, v, ()) ml hP => ?_) (fun J' hJ => ?_)
        · obtain ⟨rfl, rfl, rfl⟩ := hP
          exact p0_expand6 (hinv := hinv) (htbl := htbl) (hdcl := hdcl) (hfsl := hfsl)
              (hvsl := hvsl) (hsn := hsn) (hinv' := hinv') (hg := hg) (htl' := htl') (hdl' := hdl')
              (hfl' := hfl') (hvl' := hvl') (hco' := hco') (hwl' := hwl') (hcap' := hcap')
              (hncap' := hncap') (hkc' := hkc') (hcc' := hcc') (hkl := hkl) (hcl := hcl)
              (hfsl' := hfsl') (hvsl' := hvsl') (hdcl' := hdcl') (hwl'' := hwl'') (hkk := hkk)
              (hfrl := hfrl) (hfk := hfk) (hvk := hvk) (hfm := hfm) (htop := htop) (hm1 := hm1)
              (hi1' := hi1') (hg1' := hg1') (hn1 := hn1) (ho1 := ho1) (hgA1 := hgA1) (har1 := har1)
              (hht1 := hht1) (htb1 := htb1) (hkc2 := hkc2) (hvc2 := hvc2) (hX := hX) (hxn := hxn)
              (hxl := hxl) (ht0 := ht0) (ha0 := ha0) (hb0 := hb0) (hslot := hslot) (hg0 := hg0)
              (hg1 := hg1) (hg2 := hg2) (hnode := hnode) (hy := hy) (hvl0 := hvl0) (hvm := hvm)
              (hok1 := hok1) (hret := hret) (hexp := hexp) (htK := htK) (J' := J')
        · exact p0_entry (hinv := hinv) (htbl := htbl) (hdcl := hdcl) (hfsl := hfsl) (hvsl := hvsl)
              (hsn := hsn) (hinv' := hinv') (hg := hg) (htl' := htl') (hdl' := hdl') (hfl' := hfl')
              (hvl' := hvl') (hco' := hco') (hwl' := hwl') (hcap' := hcap') (hncap' := hncap')
              (hkc' := hkc') (hcc' := hcc') (hkl := hkl) (hcl := hcl) (hfsl' := hfsl')
              (hvsl' := hvsl') (hdcl' := hdcl') (hwl'' := hwl'') (hkk := hkk) (hfrl := hfrl)
              (hfk := hfk) (hvk := hvk) (hfm := hfm) (htop := htop) (hm1 := hm1) (hi1' := hi1')
              (hg1' := hg1') (hn1 := hn1) (ho1 := ho1) (hgA1 := hgA1) (har1 := har1) (hht1 := hht1)
              (htb1 := htb1) (hkc2 := hkc2) (hvc2 := hvc2) (hX := hX) (hxn := hxn) (hxl := hxl)
              (ht0 := ht0) (ha0 := ha0) (hb0 := hb0) (hslot := hslot) (hg0 := hg0) (hg1 := hg1)
              (hg2 := hg2) (hnode := hnode) (hy := hy) (hvl0 := hvl0) (hvm := hvm) (hok1 := hok1)
              (hret := hret) (hexp := hexp) (hJ := hJ)
    · tactic =>
        rename_i hc
        exfalso; apply hc; apply BitVec.eq_of_toNat_eq; rw [toNat_getElem]
        rw [show (2 % 2 ^ 64 * ((2 ^ 64 - 1 % 2 ^ 64 + fsp.toNat) % 2 ^ 64) + 1) % 2 ^ 64 *
            (8 % 2 ^ 64) % 2 ^ 64 / 8 = 2 * (ctxsFr Ks).length + 1 by omega]
        exact htop.2


theorem iter_expand7 {Γ : Env}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    (hinv : Inv cx ws hts) (htbl : tbs.length = tcapOf cx)
        (hdcl : dcs.length = 3 * (cmaskOf cx + 1))
    (hfsl : fss.length = 2 * kcapOf cx) (hvsl : vss.length = kcapOf cx) (hsn : s.toNat < nOf cx)
    (hoom : ∀ (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)) (m' : Mem 64),
      Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' →
      (Eq ((withOom cx').At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
            (array64 cx.vs vss' ⋆ R))))))) m' →
      Q (0#64, ()) m')
    (hoom2 : ∀ (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)) (v : BitVec 64)
      (m' : Mem 64), Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' →
      (Eq ((withOom (withFuel cx' v)).At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
            (array64 cx.vs vss' ⋆ R))))))) m' →
      Q (0#64, ()) m')
    (hQ : ∀ (k : BitVec 64) (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64))
      (m' : Mem 64), Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
      dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
      CacheOk ws' (nOf cx') dcs' → k.toNat < nOf cx' →
      (oomOf cx' = 0 → (den ws' k.toNat).Equiv ((den ws s.toNat).deriv p.toNat)) →
      ctxMem c cx' ws' hts' (array64 cx'.tb tbs' ⋆ array64 cx'.dc dcs' ⋆ array64 cx'.fs fss' ⋆
        array64 cx'.vs vss' ⋆ R) m' → Q (k, ()) m')
    {J : Cont [i64, i64]} {n : Nat} {fsp vsp : BitVec 64} {ml : Mem 64}
    (ih : ∀ (n' : Nat) (ys : Tup Val [i64, i64]) (m' : Mem 64), n' < n →
      LoopP c cx p.toNat s.toNat ws tbs dcs fss vss R n' ys m' → J ys m')
    {cx' : RxCtx} {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)} {Ks : List DCtx} {y : Nat}
    (hLS : LoopSt cx ws tbs dcs fss vss p.toNat s.toNat cx' ws' hts' tbs' dcs' fss' vss'
        (DCf.run Ks (.pend y))
      fsp.toNat vsp.toNat) (hw : (DCf.run Ks (.pend y)).w = n)
    (hml : (Eq (cx'.At c) ⋆ array64 cx.ar ws' ⋆ array64 cx.ht hts' ⋆
      (array64 cx.tb tbs' ⋆ array64 cx.dc dcs' ⋆ array64 cx.fs fss' ⋆ array64 cx.vs vss' ⋆ R)) ml)
    (htK : wd ws' (4 * y) = 7) :
    wp Γ Q X (Blocks.get (derivLoopBlocks (c, s, p, ()) cx.ar cx.dc cx.fs cx.vs cx.h.cmask cx.h.kcap
      (J, ())) .here (fsp, vsp, ())) ml := by
  obtain ⟨hinv', hg, htl', hdl', hfl', hvl', hco', hok, hfrl, hvll, hfk, hvk, hfm, hvm⟩ := hLS
  have hwl' := hinv'.arena.len
  have hcap' := hinv'.arena.cap_lt
  have hncap' := hinv'.arena.le_cap
  have hkc' := hg.kcapOf
  have hcc' := hg.cmaskOf
  have hkl := hinv.kcap_lt
  have hcl := hinv.cmask_lt
  have hfsl' : fss'.length = 2 * cx.h.kcap.toNat := hfl'.trans hfsl
  have hvsl' : vss'.length = cx.h.kcap.toNat := hvl'.trans hvsl
  have hdcl' : dcs'.length = 3 * (cx.h.cmask.toNat + 1) := hdl'.trans hdcl
  have hwl'' : ws'.length = 4 * cx'.h.cap.toNat := hwl'
  have hkk : cx'.h.kcap = cx.h.kcap := hg.kcap
  unfold derivLoopBlocks
  have hfr : (DCf.run Ks (.pend y)).fr = ctxsFr Ks ++ [(y, 0)] := rfl
  rw [hfr] at hfrl hfm
  simp only [List.length_append, List.length_cons, List.length_nil] at hfrl
  have htop := hfm.top
  have hy : y < nOf cx' := hok.2.2
  have hvl0 : (ctxsVl Ks).length = vsp.toNat := by simpa [DCf.vl, DFoc.vl] using hvll
  have hi0 := idx_top fsp (by omega) (by omega)
  have hi1 := idx_top1 fsp (by omega) (by omega)
  have hX : (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat = y := by
    rw [toNat_getElem, hi0, show 2 * (fsp.toNat - 1) = 2 * (ctxsFr Ks).length
        by omega]; exact htop.1
  have hP : (fss'[((2#64 * (fsp - 1#64) + 1#64) * 8#64).toNat /
      8]'(by rw [hi1]; omega)) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_getElem, hi1, show 2 * (fsp.toNat - 1) + 1 = 2 * (ctxsFr Ks).length + 1 by omega,
      htop.2]; rfl
  sym =>
    fsteps_nogrp
    · tactic =>
        subst_vars
        first
          | exact hoom _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
          | exact hoom2 _ _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
    · tactic =>
        subst_vars
        first
          | exact hoom _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
          | exact hoom2 _ _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
    · tactic =>
        subst_vars
        first
          | exact hoom _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
          | exact hoom2 _ _ _ _ _ _ _ _ _ hinv' hg htl' hdl' hfl' hvl' hco' ‹_›
    · ftactic =>
        rename_i hfsp0 hfuel m1 hm0 hkc1 hvc1
        obtain ⟨hi1', hg1', hn1, ho1⟩ := set_fuel hinv' (cx'.h.fuel - 1#64)
        have hm1 : (Eq ((withFuel cx' (cx'.h.fuel - 1#64)).At c) ⋆ (array64 cx.ar ws' ⋆
          (array64 cx.ht hts' ⋆ (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
          (array64 cx.vs vss' ⋆ R))))))) m1 := hm0
        clear hm0
        generalize withFuel cx' (cx'.h.fuel - 1#64) = hs1 at hm1 hi1' hg1' hn1 ho1
        have hgA1 := hg.trans hg1'
        have har1 : hs1.ar = cx.ar := hgA1.ar
        have hht1 : hs1.ht = cx.ht := hgA1.ht
        have htb1 : hs1.tb = cx.tb := hgA1.tb
        have hkc2 : fsp.toNat + 2 ≤ kcapOf cx := by
          have := hkc1; simp at this; unfold kcapOf; omega
        have hvc2 : vsp.toNat + 1 ≤ kcapOf cx := by
          have := hvc1; simp at this; unfold kcapOf; omega
        have hok1 := DCf.Ok.grow hg1' hinv'.arena hok
        have hnode := hinv'.arena.nodes y hy
        have hret : ∀ (V : BitVec 64) (hs2 : RxCtx) (ws2 hts2 tbs2 dcs2 vs2 : List (BitVec 64))
            (m2 : Mem 64),
            Inv hs2 ws2 hts2 → Grows hs1 ws' hs2 ws2 → tbs2.length = tbs.length →
            dcs2.length = dcs.length → CacheOk ws2 (nOf hs2) dcs2 →
            Cor hs2 ws2 p.toNat y V.toNat → vs2 = vss'.set vsp.toNat V →
            (Eq (hs2.At c) ⋆ (array64 cx.ar ws2 ⋆ (array64 cx.ht hts2 ⋆ (array64 cx.tb tbs2 ⋆
              (array64 cx.dc dcs2 ⋆ (array64 cx.fs fss' ⋆ (array64 cx.vs vs2 ⋆ R))))))) m2 →
            J (fsp - 1#64, vsp + 1#64, ()) m2 := by
          intro V hs2 ws2 hts2 tbs2 dcs2 vs2 m2 hi2 hg2 ht2 hd2 hc2 hcor hvs hm2
          have hgA := hg1'.trans hg2
          obtain ⟨hch2, hK2, -⟩ := DCf.Ok.grow hgA hinv'.arena hok
          obtain ⟨c', hLS, hlt⟩ := ret_inv (F := (fsp - 1#64).toNat)
            (V1 := (vsp + 1#64).toNat) (W := 4 ^ y) V vs2 hi2 (hg.trans hgA) ht2 hd2
            hfl' hvl' hc2 hch2 hK2 hcor (by omega) (by omega) hvsl
            hfm.left (by simpa [DCf.vl, DFoc.vl] using hvm) (Nat.pow_pos (by decide))
            (by bv_omega) (by bv_omega) (by rw [hvs, hvl0])
          exact ih c'.w (fsp - 1#64, vsp + 1#64, ()) m2
            (by rw [← hw]; simpa [DCf.w, DFoc.w] using hlt)
            ⟨_, _, _, _, _, _, _, c', hLS, rfl, by framecalc⟩
        have hexp : ∀ (c0 : Nat) (rest : List Nat) (fssN : List (BitVec 64)) (F : BitVec 64)
            (m2 : Mem 64), kids ws' y = c0 :: rest →
            FsMem fssN (ctxsFr Ks ++ (y, 1) :: rest.reverse.map (fun r => (r, 0)) ++ [(c0, 0)]) →
            fssN.length = fss.length → F.toNat = (ctxsFr Ks).length + 2 + rest.length →
            (Eq (hs1.At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆ (array64 cx.tb tbs' ⋆
              (array64 cx.dc dcs' ⋆ (array64 cx.fs fssN ⋆ (array64 cx.vs vss' ⋆ R))))))) m2 →
            J (F, vsp, ()) m2 := by
          intro c0 rest fssN F m2 hk hfN hlN hF hm2
          obtain ⟨hok2, hfr2, hvl2, hw2⟩ := expand_step hi1'.arena hok1 hk
          have hrl : rest.length ≤ 1 := by
            have := kids_length_le ws' y; rw [hk] at this; simp at this; omega
          exact ih _ (F, vsp, ()) m2 (by rw [← hw]; exact hw2)
            ⟨hs1, ws', hts', tbs', dcs', fssN, vss', _, ⟨hi1', hg.trans hg1', htl', hdl', hlN, hvl',
              CacheOk.grow hg1' hco', hok2, by rw [hfr2]; simp; omega,
              by rw [hvl2]; exact hvl0, by omega, hvk, by rw [hfr2]; exact hfN,
              by rw [hvl2]; simpa [DCf.vl, DFoc.vl] using hvm⟩, rfl, by framecalc⟩
        have hxn : (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat
            < 2 ^ 40 := by
          rw [hX]; omega
        have hyc : y < capOf cx' := by omega
        have hxl : 4 * (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat + 3
            < ws'.length := by rw [hX, hwl']; omega
        have ht0 : (ws'[(4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) *
            8#64).toNat / 8]'(by rw [idx4_0 _ hxn]; omega)).toNat
            = wd ws' (4 * y) := by rw [toNat_getElem, idx4_0 _ hxn, hX]
        have ha0 : (ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            1#64) * 8#64).toNat / 8]'(by rw [idx4_1 _ hxn]; omega)).toNat
            = wd ws' (4 * y + 1) := by rw [toNat_getElem, idx4_1 _ hxn, hX]
        have hb0 : (ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            2#64) * 8#64).toNat / 8]'(by rw [idx4_2 _ hxn]; omega)).toNat
            = wd ws' (4 * y + 2) := by rw [toNat_getElem, idx4_2 _ hxn, hX]
        generalize ws'[(4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) *
            8#64).toNat / 8]'(by rw [idx4_0 _ hxn]; omega) = tw at ht0 ⊢
        generalize ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            1#64) * 8#64).toNat / 8]'(by rw [idx4_1 _ hxn]; omega) = aw at ha0 ⊢
        generalize ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            2#64) * 8#64).toNat / 8]'(by rw [idx4_2 _ hxn]; omega) = bw at hb0 ⊢
        generalize fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) = xw
            at hX hxn hxl ⊢
        generalize hsl : (xw * 11400714819323198485 ^^^ p * 14029467366897019727) &&&
            cx.h.cmask = sl
        have hslot : sl.toNat ≤ cmaskOf cx := by
          rw [← hsl, BitVec.toNat_and]; exact Nat.and_le_right
        obtain ⟨hg0, hg1, hg2⟩ := slot_guards (L := dcs'.length) sl hslot hcl (by rw [hdl', hdcl])
        refine wp_join_group (ts := [i64, i64]) (fun (f, v, ()) ml => ml = m1 ∧ f = fsp ∧ v = vsp)
          (fun J' (f, v, ()) ml hP => ?_) (fun J' hJ => ?_)
        · obtain ⟨rfl, rfl, rfl⟩ := hP
          exact p0_expand7 (hinv := hinv) (htbl := htbl) (hdcl := hdcl) (hfsl := hfsl)
              (hvsl := hvsl) (hsn := hsn) (hinv' := hinv') (hg := hg) (htl' := htl') (hdl' := hdl')
              (hfl' := hfl') (hvl' := hvl') (hco' := hco') (hwl' := hwl') (hcap' := hcap')
              (hncap' := hncap') (hkc' := hkc') (hcc' := hcc') (hkl := hkl) (hcl := hcl)
              (hfsl' := hfsl') (hvsl' := hvsl') (hdcl' := hdcl') (hwl'' := hwl'') (hkk := hkk)
              (hfrl := hfrl) (hfk := hfk) (hvk := hvk) (hfm := hfm) (htop := htop) (hm1 := hm1)
              (hi1' := hi1') (hg1' := hg1') (hn1 := hn1) (ho1 := ho1) (hgA1 := hgA1) (har1 := har1)
              (hht1 := hht1) (htb1 := htb1) (hkc2 := hkc2) (hvc2 := hvc2) (hX := hX) (hxn := hxn)
              (hxl := hxl) (ht0 := ht0) (ha0 := ha0) (hb0 := hb0) (hslot := hslot) (hg0 := hg0)
              (hg1 := hg1) (hg2 := hg2) (hnode := hnode) (hy := hy) (hvl0 := hvl0) (hvm := hvm)
              (hok1 := hok1) (hret := hret) (hexp := hexp) (htK := htK) (J' := J')
        · exact p0_entry (hinv := hinv) (htbl := htbl) (hdcl := hdcl) (hfsl := hfsl) (hvsl := hvsl)
              (hsn := hsn) (hinv' := hinv') (hg := hg) (htl' := htl') (hdl' := hdl') (hfl' := hfl')
              (hvl' := hvl') (hco' := hco') (hwl' := hwl') (hcap' := hcap') (hncap' := hncap')
              (hkc' := hkc') (hcc' := hcc') (hkl := hkl) (hcl := hcl) (hfsl' := hfsl')
              (hvsl' := hvsl') (hdcl' := hdcl') (hwl'' := hwl'') (hkk := hkk) (hfrl := hfrl)
              (hfk := hfk) (hvk := hvk) (hfm := hfm) (htop := htop) (hm1 := hm1) (hi1' := hi1')
              (hg1' := hg1') (hn1 := hn1) (ho1 := ho1) (hgA1 := hgA1) (har1 := har1) (hht1 := hht1)
              (htb1 := htb1) (hkc2 := hkc2) (hvc2 := hvc2) (hX := hX) (hxn := hxn) (hxl := hxl)
              (ht0 := ht0) (ha0 := ha0) (hb0 := hb0) (hslot := hslot) (hg0 := hg0) (hg1 := hg1)
              (hg2 := hg2) (hnode := hnode) (hy := hy) (hvl0 := hvl0) (hvm := hvm) (hok1 := hok1)
              (hret := hret) (hexp := hexp) (hJ := hJ)
    · tactic =>
        rename_i hc
        exfalso; apply hc; apply BitVec.eq_of_toNat_eq; rw [toNat_getElem]
        rw [show (2 % 2 ^ 64 * ((2 ^ 64 - 1 % 2 ^ 64 + fsp.toNat) % 2 ^ 64) + 1) % 2 ^ 64 *
            (8 % 2 ^ 64) % 2 ^ 64 / 8 = 2 * (ctxsFr Ks).length + 1 by omega]
        exact htop.2

end
end Iter

end Deriv

end RegexC0
