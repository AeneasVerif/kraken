module

public import RegexC0.Specs
import RegexC0.Lemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import RegexC0.Proofs.Deriv.Frag
import RegexC0.Proofs.Deriv.StepsP1

/-!
# `RegexC0.Proofs.Deriv.IterP1`: iterations on a phase-1 frame (`iter_ready*`)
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

theorem iter_ready3 {Γ : Env} (hAc : Γ.Has "rx_ac" acSpec) (hCatd : Γ.Has "rx_catd" catdSpec)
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
    {cx' : RxCtx} {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)} {Ks : List DCtx} {x : Nat}
        {vals : List Nat}
    (hLS : LoopSt cx ws tbs dcs fss vss p.toNat s.toNat cx' ws' hts' tbs' dcs' fss' vss'
        (DCf.run Ks (.ready x vals))
      fsp.toNat vsp.toNat) (hw : (DCf.run Ks (.ready x vals)).w = n)
    (hml : (Eq (cx'.At c) ⋆ array64 cx.ar ws' ⋆ array64 cx.ht hts' ⋆
      (array64 cx.tb tbs' ⋆ array64 cx.dc dcs' ⋆ array64 cx.fs fss' ⋆ array64 cx.vs vss' ⋆ R)) ml)
    (htK : wd ws' (4 * x) = 3) :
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
  have hfr : (DCf.run Ks (.ready x vals)).fr = ctxsFr Ks ++ [(x, 1)] := rfl
  rw [hfr] at hfrl hfm
  simp only [List.length_append, List.length_cons, List.length_nil] at hfrl
  have hvr : (DCf.run Ks (.ready x vals)).vl = ctxsVl Ks ++ vals := rfl
  rw [hvr] at hvll hvm
  simp only [List.length_append] at hvll
  have htop := hfm.top
  obtain ⟨hch, hK, hx, hkne, hall⟩ := hok
  have hi0 := idx_top fsp (by omega) (by omega)
  have hi1 := idx_top1 fsp (by omega) (by omega)
  have hX : (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat = x := by
    rw [toNat_getElem, hi0, show 2 * (fsp.toNat - 1) = 2 * (ctxsFr Ks).length
        by omega]; exact htop.1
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
    · tactic =>
        rename_i hc
        exfalso
        have := congrArg BitVec.toNat hc
        rw [toNat_getElem, show (2 % 2 ^ 64 * ((2 ^ 64 - 1 % 2 ^ 64 + fsp.toNat) % 2 ^ 64) + 1) % 2
            ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = 2 * (ctxsFr Ks).length + 1 by omega, htop.2] at this
        simp at this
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
        have hK1 : ∀ K ∈ Ks, CtxOk hs1 ws' p.toNat K :=
          ((DCf.Ok.grow (c := .run Ks (.pend x)) hg1' hinv'.arena ⟨hch, hK, hx⟩).2.1)
        have hall1 := AllCor.grow hg1' hall
        have hx1 : x < nOf hs1 := by rw [hn1]; exact hx
        have hnode := hinv'.arena.nodes x hx
        have htg := kids_ne_tag hkne
        have hret : ∀ (V F' VS : BitVec 64) (hs2 : RxCtx)
            (ws2 hts2 tbs2 dcs2 vs2 : List (BitVec 64))
            (m2 : Mem 64), Inv hs2 ws2 hts2 → Grows hs1 ws' hs2 ws2 → tbs2.length = tbs.length →
            dcs2.length = dcs.length → CacheOk ws2 (nOf hs2) dcs2 →
            Cor hs2 ws2 p.toNat x V.toNat → vs2 = vss'.set (ctxsVl Ks).length V →
            F'.toNat = (ctxsFr Ks).length → VS.toNat = (ctxsVl Ks).length + 1 →
            (Eq (hs2.At c) ⋆ (array64 cx.ar ws2 ⋆ (array64 cx.ht hts2 ⋆ (array64 cx.tb tbs2 ⋆
              (array64 cx.dc dcs2 ⋆ (array64 cx.fs fss' ⋆ (array64 cx.vs vs2 ⋆ R))))))) m2 →
            J (F', VS, ()) m2 := by
          intro V F' VS hs2 ws2 hts2 tbs2 dcs2 vs2 m2 hi2 hg2 ht2 hd2 hc2 hcor hvs hF hVS hm2
          have hK2 : ∀ K ∈ Ks, CtxOk hs2 ws2 p.toNat K :=
            ((DCf.Ok.grow (c := .run Ks (.pend x)) hg2 hi1'.arena ⟨hch, hK1, hx1⟩).2.1)
          obtain ⟨c', hLS, hlt⟩ := ret_inv (F := F'.toNat) (V1 := VS.toNat) (W := 1) V vs2 hi2
            ((hg.trans hg1').trans hg2) ht2 hd2 hfl' hvl' hc2 hch hK2 hcor (by omega)
            (by omega) hvsl (hfm.left) (hvm.left) (by omega) hF.symm hVS.symm hvs
          exact ih c'.w (F', VS, ()) m2 (by rw [← hw]; simpa [DCf.w, DFoc.w] using hlt)
            ⟨_, _, _, _, _, _, _, c', hLS, rfl, by framecalc⟩
        have hxn : (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat < 2
            ^ 40 := by rw [hX]; omega
        have hxl : 4 * (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat + 3
            < ws'.length := by rw [hX, hwl']; omega
        have ht0 : (ws'[(4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) *
            8#64).toNat / 8]'(by rw [idx4_0 _ hxn]; omega)).toNat
            = wd ws' (4 * x) := by rw [toNat_getElem, idx4_0 _ hxn, hX]
        have ha0 : (ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            1#64) * 8#64).toNat / 8]'(by rw [idx4_1 _ hxn]; omega)).toNat
            = wd ws' (4 * x + 1) := by rw [toNat_getElem, idx4_1 _ hxn, hX]
        have hb0 : (ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            2#64) * 8#64).toNat / 8]'(by rw [idx4_2 _ hxn]; omega)).toNat
            = wd ws' (4 * x + 2) := by rw [toNat_getElem, idx4_2 _ hxn, hX]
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
        clear hsl
        by_cases hnw : wd ws' (4 * aw.toNat + 3) = 1
        · exact p1_3n hAc hCatd (hinv := hinv) (htbl := htbl) (hdcl := hdcl) (hfsl := hfsl)
              (hvsl := hvsl) (hsn := hsn) (hinv' := hinv') (hg := hg) (htl' := htl') (hdl' := hdl')
              (hfl' := hfl') (hvl' := hvl') (hco' := hco') (hwl' := hwl') (hcap' := hcap')
              (hncap' := hncap') (hkc' := hkc') (hcc' := hcc') (hkl := hkl) (hcl := hcl)
              (hfsl' := hfsl') (hvsl' := hvsl') (hdcl' := hdcl') (hwl'' := hwl'') (hkk := hkk)
              (hfrl := hfrl) (hfk := hfk) (hvk := hvk) (hfm := hfm) (htop := htop) (hm1 := hm1)
              (hi1' := hi1') (hg1' := hg1') (hn1 := hn1) (ho1 := ho1) (hgA1 := hgA1) (har1 := har1)
              (hht1 := hht1) (htb1 := htb1) (hkc2 := hkc2) (hvc2 := hvc2) (hX := hX) (hxn := hxn)
              (hxl := hxl) (ht0 := ht0) (ha0 := ha0) (hb0 := hb0) (hslot := hslot) (hg0 := hg0)
              (hg1 := hg1) (hg2 := hg2) (hnode := hnode) (hx := hx) (hkne := hkne) (hvll := hvll)
              (hvm := hvm) (hx1 := hx1) (hall1 := hall1) (htg := htg) (hret := hret) (htK := htK)
              (hnw := hnw) (hq1 := rfl)
        · exact p1_3c hCatd (hinv := hinv) (htbl := htbl) (hdcl := hdcl) (hfsl := hfsl)
              (hvsl := hvsl) (hsn := hsn) (hinv' := hinv') (hg := hg) (htl' := htl') (hdl' := hdl')
              (hfl' := hfl') (hvl' := hvl') (hco' := hco') (hwl' := hwl') (hcap' := hcap')
              (hncap' := hncap') (hkc' := hkc') (hcc' := hcc') (hkl := hkl) (hcl := hcl)
              (hfsl' := hfsl') (hvsl' := hvsl') (hdcl' := hdcl') (hwl'' := hwl'') (hkk := hkk)
              (hfrl := hfrl) (hfk := hfk) (hvk := hvk) (hfm := hfm) (htop := htop) (hm1 := hm1)
              (hi1' := hi1') (hg1' := hg1') (hn1 := hn1) (ho1 := ho1) (hgA1 := hgA1) (har1 := har1)
              (hht1 := hht1) (htb1 := htb1) (hkc2 := hkc2) (hvc2 := hvc2) (hX := hX) (hxn := hxn)
              (hxl := hxl) (ht0 := ht0) (ha0 := ha0) (hb0 := hb0) (hslot := hslot) (hg0 := hg0)
              (hg1 := hg1) (hg2 := hg2) (hnode := hnode) (hx := hx) (hkne := hkne) (hvll := hvll)
              (hvm := hvm) (hx1 := hx1) (hall1 := hall1) (htg := htg) (hret := hret) (htK := htK)
              (hnw := hnw) (hq1 := rfl)


theorem iter_ready4 {Γ : Env} (hAc : Γ.Has "rx_ac" acSpec)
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
    {cx' : RxCtx} {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)} {Ks : List DCtx} {x : Nat}
        {vals : List Nat}
    (hLS : LoopSt cx ws tbs dcs fss vss p.toNat s.toNat cx' ws' hts' tbs' dcs' fss' vss'
        (DCf.run Ks (.ready x vals))
      fsp.toNat vsp.toNat) (hw : (DCf.run Ks (.ready x vals)).w = n)
    (hml : (Eq (cx'.At c) ⋆ array64 cx.ar ws' ⋆ array64 cx.ht hts' ⋆
      (array64 cx.tb tbs' ⋆ array64 cx.dc dcs' ⋆ array64 cx.fs fss' ⋆ array64 cx.vs vss' ⋆ R)) ml)
    (htK : wd ws' (4 * x) = 4) :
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
  have hfr : (DCf.run Ks (.ready x vals)).fr = ctxsFr Ks ++ [(x, 1)] := rfl
  rw [hfr] at hfrl hfm
  simp only [List.length_append, List.length_cons, List.length_nil] at hfrl
  have hvr : (DCf.run Ks (.ready x vals)).vl = ctxsVl Ks ++ vals := rfl
  rw [hvr] at hvll hvm
  simp only [List.length_append] at hvll
  have htop := hfm.top
  obtain ⟨hch, hK, hx, hkne, hall⟩ := hok
  have hi0 := idx_top fsp (by omega) (by omega)
  have hi1 := idx_top1 fsp (by omega) (by omega)
  have hX : (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat = x := by
    rw [toNat_getElem, hi0, show 2 * (fsp.toNat - 1) = 2 * (ctxsFr Ks).length
        by omega]; exact htop.1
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
    · tactic =>
        rename_i hc
        exfalso
        have := congrArg BitVec.toNat hc
        rw [toNat_getElem, show (2 % 2 ^ 64 * ((2 ^ 64 - 1 % 2 ^ 64 + fsp.toNat) % 2 ^ 64) + 1) % 2
            ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = 2 * (ctxsFr Ks).length + 1 by omega, htop.2] at this
        simp at this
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
        have hK1 : ∀ K ∈ Ks, CtxOk hs1 ws' p.toNat K :=
          ((DCf.Ok.grow (c := .run Ks (.pend x)) hg1' hinv'.arena ⟨hch, hK, hx⟩).2.1)
        have hall1 := AllCor.grow hg1' hall
        have hx1 : x < nOf hs1 := by rw [hn1]; exact hx
        have hnode := hinv'.arena.nodes x hx
        have htg := kids_ne_tag hkne
        have hret : ∀ (V F' VS : BitVec 64) (hs2 : RxCtx)
            (ws2 hts2 tbs2 dcs2 vs2 : List (BitVec 64))
            (m2 : Mem 64), Inv hs2 ws2 hts2 → Grows hs1 ws' hs2 ws2 → tbs2.length = tbs.length →
            dcs2.length = dcs.length → CacheOk ws2 (nOf hs2) dcs2 →
            Cor hs2 ws2 p.toNat x V.toNat → vs2 = vss'.set (ctxsVl Ks).length V →
            F'.toNat = (ctxsFr Ks).length → VS.toNat = (ctxsVl Ks).length + 1 →
            (Eq (hs2.At c) ⋆ (array64 cx.ar ws2 ⋆ (array64 cx.ht hts2 ⋆ (array64 cx.tb tbs2 ⋆
              (array64 cx.dc dcs2 ⋆ (array64 cx.fs fss' ⋆ (array64 cx.vs vs2 ⋆ R))))))) m2 →
            J (F', VS, ()) m2 := by
          intro V F' VS hs2 ws2 hts2 tbs2 dcs2 vs2 m2 hi2 hg2 ht2 hd2 hc2 hcor hvs hF hVS hm2
          have hK2 : ∀ K ∈ Ks, CtxOk hs2 ws2 p.toNat K :=
            ((DCf.Ok.grow (c := .run Ks (.pend x)) hg2 hi1'.arena ⟨hch, hK1, hx1⟩).2.1)
          obtain ⟨c', hLS, hlt⟩ := ret_inv (F := F'.toNat) (V1 := VS.toNat) (W := 1) V vs2 hi2
            ((hg.trans hg1').trans hg2) ht2 hd2 hfl' hvl' hc2 hch hK2 hcor (by omega)
            (by omega) hvsl (hfm.left) (hvm.left) (by omega) hF.symm hVS.symm hvs
          exact ih c'.w (F', VS, ()) m2 (by rw [← hw]; simpa [DCf.w, DFoc.w] using hlt)
            ⟨_, _, _, _, _, _, _, c', hLS, rfl, by framecalc⟩
        have hxn : (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat < 2
            ^ 40 := by rw [hX]; omega
        have hxl : 4 * (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat + 3
            < ws'.length := by rw [hX, hwl']; omega
        have ht0 : (ws'[(4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) *
            8#64).toNat / 8]'(by rw [idx4_0 _ hxn]; omega)).toNat
            = wd ws' (4 * x) := by rw [toNat_getElem, idx4_0 _ hxn, hX]
        have ha0 : (ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            1#64) * 8#64).toNat / 8]'(by rw [idx4_1 _ hxn]; omega)).toNat
            = wd ws' (4 * x + 1) := by rw [toNat_getElem, idx4_1 _ hxn, hX]
        have hb0 : (ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            2#64) * 8#64).toNat / 8]'(by rw [idx4_2 _ hxn]; omega)).toNat
            = wd ws' (4 * x + 2) := by rw [toNat_getElem, idx4_2 _ hxn, hX]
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
        clear hsl
        exact p1_4 hAc (hinv := hinv) (htbl := htbl) (hdcl := hdcl) (hfsl := hfsl) (hvsl := hvsl)
            (hsn := hsn) (hinv' := hinv') (hg := hg) (htl' := htl') (hdl' := hdl') (hfl' := hfl')
            (hvl' := hvl') (hco' := hco') (hwl' := hwl') (hcap' := hcap') (hncap' := hncap')
            (hkc' := hkc') (hcc' := hcc') (hkl := hkl) (hcl := hcl) (hfsl' := hfsl')
            (hvsl' := hvsl') (hdcl' := hdcl') (hwl'' := hwl'') (hkk := hkk) (hfrl := hfrl)
            (hfk := hfk) (hvk := hvk) (hfm := hfm) (htop := htop) (hm1 := hm1) (hi1' := hi1')
            (hg1' := hg1') (hn1 := hn1) (ho1 := ho1) (hgA1 := hgA1) (har1 := har1) (hht1 := hht1)
            (htb1 := htb1) (hkc2 := hkc2) (hvc2 := hvc2) (hX := hX) (hxn := hxn) (hxl := hxl)
            (ht0 := ht0) (ha0 := ha0) (hb0 := hb0) (hslot := hslot) (hg0 := hg0) (hg1 := hg1)
            (hg2 := hg2) (hnode := hnode) (hx := hx) (hkne := hkne) (hvll := hvll) (hvm := hvm)
            (hx1 := hx1) (hall1 := hall1) (htg := htg) (hret := hret) (htK := htK) (hq1 := rfl)


theorem iter_ready5 {Γ : Env} (hInterd : Γ.Has "rx_interd" interdSpec)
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
    {cx' : RxCtx} {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)} {Ks : List DCtx} {x : Nat}
        {vals : List Nat}
    (hLS : LoopSt cx ws tbs dcs fss vss p.toNat s.toNat cx' ws' hts' tbs' dcs' fss' vss'
        (DCf.run Ks (.ready x vals))
      fsp.toNat vsp.toNat) (hw : (DCf.run Ks (.ready x vals)).w = n)
    (hml : (Eq (cx'.At c) ⋆ array64 cx.ar ws' ⋆ array64 cx.ht hts' ⋆
      (array64 cx.tb tbs' ⋆ array64 cx.dc dcs' ⋆ array64 cx.fs fss' ⋆ array64 cx.vs vss' ⋆ R)) ml)
    (htK : wd ws' (4 * x) = 5) :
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
  have hfr : (DCf.run Ks (.ready x vals)).fr = ctxsFr Ks ++ [(x, 1)] := rfl
  rw [hfr] at hfrl hfm
  simp only [List.length_append, List.length_cons, List.length_nil] at hfrl
  have hvr : (DCf.run Ks (.ready x vals)).vl = ctxsVl Ks ++ vals := rfl
  rw [hvr] at hvll hvm
  simp only [List.length_append] at hvll
  have htop := hfm.top
  obtain ⟨hch, hK, hx, hkne, hall⟩ := hok
  have hi0 := idx_top fsp (by omega) (by omega)
  have hi1 := idx_top1 fsp (by omega) (by omega)
  have hX : (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat = x := by
    rw [toNat_getElem, hi0, show 2 * (fsp.toNat - 1) = 2 * (ctxsFr Ks).length
        by omega]; exact htop.1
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
    · tactic =>
        rename_i hc
        exfalso
        have := congrArg BitVec.toNat hc
        rw [toNat_getElem, show (2 % 2 ^ 64 * ((2 ^ 64 - 1 % 2 ^ 64 + fsp.toNat) % 2 ^ 64) + 1) % 2
            ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = 2 * (ctxsFr Ks).length + 1 by omega, htop.2] at this
        simp at this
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
        have hK1 : ∀ K ∈ Ks, CtxOk hs1 ws' p.toNat K :=
          ((DCf.Ok.grow (c := .run Ks (.pend x)) hg1' hinv'.arena ⟨hch, hK, hx⟩).2.1)
        have hall1 := AllCor.grow hg1' hall
        have hx1 : x < nOf hs1 := by rw [hn1]; exact hx
        have hnode := hinv'.arena.nodes x hx
        have htg := kids_ne_tag hkne
        have hret : ∀ (V F' VS : BitVec 64) (hs2 : RxCtx)
            (ws2 hts2 tbs2 dcs2 vs2 : List (BitVec 64))
            (m2 : Mem 64), Inv hs2 ws2 hts2 → Grows hs1 ws' hs2 ws2 → tbs2.length = tbs.length →
            dcs2.length = dcs.length → CacheOk ws2 (nOf hs2) dcs2 →
            Cor hs2 ws2 p.toNat x V.toNat → vs2 = vss'.set (ctxsVl Ks).length V →
            F'.toNat = (ctxsFr Ks).length → VS.toNat = (ctxsVl Ks).length + 1 →
            (Eq (hs2.At c) ⋆ (array64 cx.ar ws2 ⋆ (array64 cx.ht hts2 ⋆ (array64 cx.tb tbs2 ⋆
              (array64 cx.dc dcs2 ⋆ (array64 cx.fs fss' ⋆ (array64 cx.vs vs2 ⋆ R))))))) m2 →
            J (F', VS, ()) m2 := by
          intro V F' VS hs2 ws2 hts2 tbs2 dcs2 vs2 m2 hi2 hg2 ht2 hd2 hc2 hcor hvs hF hVS hm2
          have hK2 : ∀ K ∈ Ks, CtxOk hs2 ws2 p.toNat K :=
            ((DCf.Ok.grow (c := .run Ks (.pend x)) hg2 hi1'.arena ⟨hch, hK1, hx1⟩).2.1)
          obtain ⟨c', hLS, hlt⟩ := ret_inv (F := F'.toNat) (V1 := VS.toNat) (W := 1) V vs2 hi2
            ((hg.trans hg1').trans hg2) ht2 hd2 hfl' hvl' hc2 hch hK2 hcor (by omega)
            (by omega) hvsl (hfm.left) (hvm.left) (by omega) hF.symm hVS.symm hvs
          exact ih c'.w (F', VS, ()) m2 (by rw [← hw]; simpa [DCf.w, DFoc.w] using hlt)
            ⟨_, _, _, _, _, _, _, c', hLS, rfl, by framecalc⟩
        have hxn : (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat < 2
            ^ 40 := by rw [hX]; omega
        have hxl : 4 * (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat + 3
            < ws'.length := by rw [hX, hwl']; omega
        have ht0 : (ws'[(4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) *
            8#64).toNat / 8]'(by rw [idx4_0 _ hxn]; omega)).toNat
            = wd ws' (4 * x) := by rw [toNat_getElem, idx4_0 _ hxn, hX]
        have ha0 : (ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            1#64) * 8#64).toNat / 8]'(by rw [idx4_1 _ hxn]; omega)).toNat
            = wd ws' (4 * x + 1) := by rw [toNat_getElem, idx4_1 _ hxn, hX]
        have hb0 : (ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            2#64) * 8#64).toNat / 8]'(by rw [idx4_2 _ hxn]; omega)).toNat
            = wd ws' (4 * x + 2) := by rw [toNat_getElem, idx4_2 _ hxn, hX]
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
        clear hsl
        exact p1_5 hInterd (hinv := hinv) (htbl := htbl) (hdcl := hdcl) (hfsl := hfsl)
            (hvsl := hvsl) (hsn := hsn) (hinv' := hinv') (hg := hg) (htl' := htl') (hdl' := hdl')
            (hfl' := hfl') (hvl' := hvl') (hco' := hco') (hwl' := hwl') (hcap' := hcap')
            (hncap' := hncap') (hkc' := hkc') (hcc' := hcc') (hkl := hkl) (hcl := hcl)
            (hfsl' := hfsl') (hvsl' := hvsl') (hdcl' := hdcl') (hwl'' := hwl'') (hkk := hkk)
            (hfrl := hfrl) (hfk := hfk) (hvk := hvk) (hfm := hfm) (htop := htop) (hm1 := hm1)
            (hi1' := hi1') (hg1' := hg1') (hn1 := hn1) (ho1 := ho1) (hgA1 := hgA1) (har1 := har1)
            (hht1 := hht1) (htb1 := htb1) (hkc2 := hkc2) (hvc2 := hvc2) (hX := hX) (hxn := hxn)
            (hxl := hxl) (ht0 := ht0) (ha0 := ha0) (hb0 := hb0) (hslot := hslot) (hg0 := hg0)
            (hg1 := hg1) (hg2 := hg2) (hnode := hnode) (hx := hx) (hkne := hkne) (hvll := hvll)
            (hvm := hvm) (hx1 := hx1) (hall1 := hall1) (htg := htg) (hret := hret)
            (htK := htK) (hq1 := rfl)


theorem iter_ready6 {Γ : Env} (hCompl : Γ.Has "rx_compl" complSpec)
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
    {cx' : RxCtx} {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)} {Ks : List DCtx} {x : Nat}
        {vals : List Nat}
    (hLS : LoopSt cx ws tbs dcs fss vss p.toNat s.toNat cx' ws' hts' tbs' dcs' fss' vss'
        (DCf.run Ks (.ready x vals))
      fsp.toNat vsp.toNat) (hw : (DCf.run Ks (.ready x vals)).w = n)
    (hml : (Eq (cx'.At c) ⋆ array64 cx.ar ws' ⋆ array64 cx.ht hts' ⋆
      (array64 cx.tb tbs' ⋆ array64 cx.dc dcs' ⋆ array64 cx.fs fss' ⋆ array64 cx.vs vss' ⋆ R)) ml)
    (htK : wd ws' (4 * x) = 6) :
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
  have hfr : (DCf.run Ks (.ready x vals)).fr = ctxsFr Ks ++ [(x, 1)] := rfl
  rw [hfr] at hfrl hfm
  simp only [List.length_append, List.length_cons, List.length_nil] at hfrl
  have hvr : (DCf.run Ks (.ready x vals)).vl = ctxsVl Ks ++ vals := rfl
  rw [hvr] at hvll hvm
  simp only [List.length_append] at hvll
  have htop := hfm.top
  obtain ⟨hch, hK, hx, hkne, hall⟩ := hok
  have hi0 := idx_top fsp (by omega) (by omega)
  have hi1 := idx_top1 fsp (by omega) (by omega)
  have hX : (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat = x := by
    rw [toNat_getElem, hi0, show 2 * (fsp.toNat - 1) = 2 * (ctxsFr Ks).length
        by omega]; exact htop.1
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
    · tactic =>
        rename_i hc
        exfalso
        have := congrArg BitVec.toNat hc
        rw [toNat_getElem, show (2 % 2 ^ 64 * ((2 ^ 64 - 1 % 2 ^ 64 + fsp.toNat) % 2 ^ 64) + 1) % 2
            ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = 2 * (ctxsFr Ks).length + 1 by omega, htop.2] at this
        simp at this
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
        have hK1 : ∀ K ∈ Ks, CtxOk hs1 ws' p.toNat K :=
          ((DCf.Ok.grow (c := .run Ks (.pend x)) hg1' hinv'.arena ⟨hch, hK, hx⟩).2.1)
        have hall1 := AllCor.grow hg1' hall
        have hx1 : x < nOf hs1 := by rw [hn1]; exact hx
        have hnode := hinv'.arena.nodes x hx
        have htg := kids_ne_tag hkne
        have hret : ∀ (V F' VS : BitVec 64) (hs2 : RxCtx)
            (ws2 hts2 tbs2 dcs2 vs2 : List (BitVec 64))
            (m2 : Mem 64), Inv hs2 ws2 hts2 → Grows hs1 ws' hs2 ws2 → tbs2.length = tbs.length →
            dcs2.length = dcs.length → CacheOk ws2 (nOf hs2) dcs2 →
            Cor hs2 ws2 p.toNat x V.toNat → vs2 = vss'.set (ctxsVl Ks).length V →
            F'.toNat = (ctxsFr Ks).length → VS.toNat = (ctxsVl Ks).length + 1 →
            (Eq (hs2.At c) ⋆ (array64 cx.ar ws2 ⋆ (array64 cx.ht hts2 ⋆ (array64 cx.tb tbs2 ⋆
              (array64 cx.dc dcs2 ⋆ (array64 cx.fs fss' ⋆ (array64 cx.vs vs2 ⋆ R))))))) m2 →
            J (F', VS, ()) m2 := by
          intro V F' VS hs2 ws2 hts2 tbs2 dcs2 vs2 m2 hi2 hg2 ht2 hd2 hc2 hcor hvs hF hVS hm2
          have hK2 : ∀ K ∈ Ks, CtxOk hs2 ws2 p.toNat K :=
            ((DCf.Ok.grow (c := .run Ks (.pend x)) hg2 hi1'.arena ⟨hch, hK1, hx1⟩).2.1)
          obtain ⟨c', hLS, hlt⟩ := ret_inv (F := F'.toNat) (V1 := VS.toNat) (W := 1) V vs2 hi2
            ((hg.trans hg1').trans hg2) ht2 hd2 hfl' hvl' hc2 hch hK2 hcor (by omega)
            (by omega) hvsl (hfm.left) (hvm.left) (by omega) hF.symm hVS.symm hvs
          exact ih c'.w (F', VS, ()) m2 (by rw [← hw]; simpa [DCf.w, DFoc.w] using hlt)
            ⟨_, _, _, _, _, _, _, c', hLS, rfl, by framecalc⟩
        have hxn : (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat < 2
            ^ 40 := by rw [hX]; omega
        have hxl : 4 * (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat + 3
            < ws'.length := by rw [hX, hwl']; omega
        have ht0 : (ws'[(4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) *
            8#64).toNat / 8]'(by rw [idx4_0 _ hxn]; omega)).toNat
            = wd ws' (4 * x) := by rw [toNat_getElem, idx4_0 _ hxn, hX]
        have ha0 : (ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            1#64) * 8#64).toNat / 8]'(by rw [idx4_1 _ hxn]; omega)).toNat
            = wd ws' (4 * x + 1) := by rw [toNat_getElem, idx4_1 _ hxn, hX]
        have hb0 : (ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            2#64) * 8#64).toNat / 8]'(by rw [idx4_2 _ hxn]; omega)).toNat
            = wd ws' (4 * x + 2) := by rw [toNat_getElem, idx4_2 _ hxn, hX]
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
        clear hsl
        exact p1_6 hCompl (hinv := hinv) (htbl := htbl) (hdcl := hdcl) (hfsl := hfsl) (hvsl := hvsl)
            (hsn := hsn) (hinv' := hinv') (hg := hg) (htl' := htl') (hdl' := hdl') (hfl' := hfl')
            (hvl' := hvl') (hco' := hco') (hwl' := hwl') (hcap' := hcap') (hncap' := hncap')
            (hkc' := hkc') (hcc' := hcc') (hkl := hkl) (hcl := hcl) (hfsl' := hfsl')
            (hvsl' := hvsl') (hdcl' := hdcl') (hwl'' := hwl'') (hkk := hkk) (hfrl := hfrl)
            (hfk := hfk) (hvk := hvk) (hfm := hfm) (htop := htop) (hm1 := hm1) (hi1' := hi1')
            (hg1' := hg1') (hn1 := hn1) (ho1 := ho1) (hgA1 := hgA1) (har1 := har1) (hht1 := hht1)
            (htb1 := htb1) (hkc2 := hkc2) (hvc2 := hvc2) (hX := hX) (hxn := hxn) (hxl := hxl)
            (ht0 := ht0) (ha0 := ha0) (hb0 := hb0) (hslot := hslot) (hg0 := hg0) (hg1 := hg1)
            (hg2 := hg2) (hnode := hnode) (hx := hx) (hkne := hkne) (hvll := hvll) (hvm := hvm)
            (hx1 := hx1) (hall1 := hall1) (htg := htg) (hret := hret) (htK := htK) (hq1 := rfl)


theorem iter_ready7 {Γ : Env} (hCatd : Γ.Has "rx_catd" catdSpec)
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
    {cx' : RxCtx} {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)} {Ks : List DCtx} {x : Nat}
        {vals : List Nat}
    (hLS : LoopSt cx ws tbs dcs fss vss p.toNat s.toNat cx' ws' hts' tbs' dcs' fss' vss'
        (DCf.run Ks (.ready x vals))
      fsp.toNat vsp.toNat) (hw : (DCf.run Ks (.ready x vals)).w = n)
    (hml : (Eq (cx'.At c) ⋆ array64 cx.ar ws' ⋆ array64 cx.ht hts' ⋆
      (array64 cx.tb tbs' ⋆ array64 cx.dc dcs' ⋆ array64 cx.fs fss' ⋆ array64 cx.vs vss' ⋆ R)) ml)
    (htK : wd ws' (4 * x) = 7) :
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
  have hfr : (DCf.run Ks (.ready x vals)).fr = ctxsFr Ks ++ [(x, 1)] := rfl
  rw [hfr] at hfrl hfm
  simp only [List.length_append, List.length_cons, List.length_nil] at hfrl
  have hvr : (DCf.run Ks (.ready x vals)).vl = ctxsVl Ks ++ vals := rfl
  rw [hvr] at hvll hvm
  simp only [List.length_append] at hvll
  have htop := hfm.top
  obtain ⟨hch, hK, hx, hkne, hall⟩ := hok
  have hi0 := idx_top fsp (by omega) (by omega)
  have hi1 := idx_top1 fsp (by omega) (by omega)
  have hX : (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat = x := by
    rw [toNat_getElem, hi0, show 2 * (fsp.toNat - 1) = 2 * (ctxsFr Ks).length
        by omega]; exact htop.1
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
    · tactic =>
        rename_i hc
        exfalso
        have := congrArg BitVec.toNat hc
        rw [toNat_getElem, show (2 % 2 ^ 64 * ((2 ^ 64 - 1 % 2 ^ 64 + fsp.toNat) % 2 ^ 64) + 1) % 2
            ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = 2 * (ctxsFr Ks).length + 1 by omega, htop.2] at this
        simp at this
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
        have hK1 : ∀ K ∈ Ks, CtxOk hs1 ws' p.toNat K :=
          ((DCf.Ok.grow (c := .run Ks (.pend x)) hg1' hinv'.arena ⟨hch, hK, hx⟩).2.1)
        have hall1 := AllCor.grow hg1' hall
        have hx1 : x < nOf hs1 := by rw [hn1]; exact hx
        have hnode := hinv'.arena.nodes x hx
        have htg := kids_ne_tag hkne
        have hret : ∀ (V F' VS : BitVec 64) (hs2 : RxCtx)
            (ws2 hts2 tbs2 dcs2 vs2 : List (BitVec 64))
            (m2 : Mem 64), Inv hs2 ws2 hts2 → Grows hs1 ws' hs2 ws2 → tbs2.length = tbs.length →
            dcs2.length = dcs.length → CacheOk ws2 (nOf hs2) dcs2 →
            Cor hs2 ws2 p.toNat x V.toNat → vs2 = vss'.set (ctxsVl Ks).length V →
            F'.toNat = (ctxsFr Ks).length → VS.toNat = (ctxsVl Ks).length + 1 →
            (Eq (hs2.At c) ⋆ (array64 cx.ar ws2 ⋆ (array64 cx.ht hts2 ⋆ (array64 cx.tb tbs2 ⋆
              (array64 cx.dc dcs2 ⋆ (array64 cx.fs fss' ⋆ (array64 cx.vs vs2 ⋆ R))))))) m2 →
            J (F', VS, ()) m2 := by
          intro V F' VS hs2 ws2 hts2 tbs2 dcs2 vs2 m2 hi2 hg2 ht2 hd2 hc2 hcor hvs hF hVS hm2
          have hK2 : ∀ K ∈ Ks, CtxOk hs2 ws2 p.toNat K :=
            ((DCf.Ok.grow (c := .run Ks (.pend x)) hg2 hi1'.arena ⟨hch, hK1, hx1⟩).2.1)
          obtain ⟨c', hLS, hlt⟩ := ret_inv (F := F'.toNat) (V1 := VS.toNat) (W := 1) V vs2 hi2
            ((hg.trans hg1').trans hg2) ht2 hd2 hfl' hvl' hc2 hch hK2 hcor (by omega)
            (by omega) hvsl (hfm.left) (hvm.left) (by omega) hF.symm hVS.symm hvs
          exact ih c'.w (F', VS, ()) m2 (by rw [← hw]; simpa [DCf.w, DFoc.w] using hlt)
            ⟨_, _, _, _, _, _, _, c', hLS, rfl, by framecalc⟩
        have hxn : (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat < 2
            ^ 40 := by rw [hX]; omega
        have hxl : 4 * (fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega)).toNat + 3
            < ws'.length := by rw [hX, hwl']; omega
        have ht0 : (ws'[(4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) *
            8#64).toNat / 8]'(by rw [idx4_0 _ hxn]; omega)).toNat
            = wd ws' (4 * x) := by rw [toNat_getElem, idx4_0 _ hxn, hX]
        have ha0 : (ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            1#64) * 8#64).toNat / 8]'(by rw [idx4_1 _ hxn]; omega)).toNat
            = wd ws' (4 * x + 1) := by rw [toNat_getElem, idx4_1 _ hxn, hX]
        have hb0 : (ws'[((4#64 * fss'[(2#64 * (fsp - 1#64) * 8#64).toNat / 8]'(by rw [hi0]; omega) +
            2#64) * 8#64).toNat / 8]'(by rw [idx4_2 _ hxn]; omega)).toNat
            = wd ws' (4 * x + 2) := by rw [toNat_getElem, idx4_2 _ hxn, hX]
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
        clear hsl
        exact p1_7 hCatd (hinv := hinv) (htbl := htbl) (hdcl := hdcl) (hfsl := hfsl) (hvsl := hvsl)
            (hsn := hsn) (hinv' := hinv') (hg := hg) (htl' := htl') (hdl' := hdl') (hfl' := hfl')
            (hvl' := hvl') (hco' := hco') (hwl' := hwl') (hcap' := hcap') (hncap' := hncap')
            (hkc' := hkc') (hcc' := hcc') (hkl := hkl) (hcl := hcl) (hfsl' := hfsl')
            (hvsl' := hvsl') (hdcl' := hdcl') (hwl'' := hwl'') (hkk := hkk) (hfrl := hfrl)
            (hfk := hfk) (hvk := hvk) (hfm := hfm) (htop := htop) (hm1 := hm1) (hi1' := hi1')
            (hg1' := hg1') (hn1 := hn1) (ho1 := ho1) (hgA1 := hgA1) (har1 := har1) (hht1 := hht1)
            (htb1 := htb1) (hkc2 := hkc2) (hvc2 := hvc2) (hX := hX) (hxn := hxn) (hxl := hxl)
            (ht0 := ht0) (ha0 := ha0) (hb0 := hb0) (hslot := hslot) (hg0 := hg0) (hg1 := hg1)
            (hg2 := hg2) (hnode := hnode) (hx := hx) (hkne := hkne) (hvll := hvll) (hvm := hvm)
            (hx1 := hx1) (hall1 := hall1) (htg := htg) (hret := hret) (htK := htK) (hq1 := rfl)

end
end Iter

end Deriv

end RegexC0
