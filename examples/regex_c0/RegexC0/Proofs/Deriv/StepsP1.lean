module

public import RegexC0.Specs
import RegexC0.Lemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import RegexC0.Proofs.Deriv.Frag

/-!
# `RegexC0.Proofs.Deriv.StepsP1`: phase-1 iteration cases (`p1_*`)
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

private theorem p1_pop1 {vss' : List (BitVec 64)} {Ks : List DCtx} {va : Nat} {vsp : BitVec 64}
    {cap : Nat} (hvll : (ctxsVl Ks).length + 1 = vsp.toNat) (hvk : vsp.toNat ≤ cap)
    (hvsl : vss'.length = cap) (hkl : cap < 2 ^ 40) (hvm : VsMem vss' (ctxsVl Ks ++ [va])) :
    ∃ h : ((vsp - 1#64) * 8#64).toNat / 8 < vss'.length,
      (vss'[((vsp - 1#64) * 8#64).toNat / 8]'h).toNat = va := by
  have hlt : 1 ≤ vsp.toNat := by omega
  have hidx : ((vsp - 1#64) * 8#64).toNat / 8 = vsp.toNat - 1 := by bv_omega
  refine ⟨by omega, ?_⟩
  rw [toNat_getElem, show ((vsp - 1#64) * 8#64).toNat / 8 = (ctxsVl Ks).length by omega]
  exact hvm.get (W := [])

private theorem p1_pop2 {vss' : List (BitVec 64)} {Ks : List DCtx} {va vb : Nat}
    {vsp : BitVec 64} {cap : Nat} (hvll : (ctxsVl Ks).length + 2 = vsp.toNat)
    (hvk : vsp.toNat ≤ cap) (hvsl : vss'.length = cap) (hkl : cap < 2 ^ 40)
    (hvm : VsMem vss' (ctxsVl Ks ++ [va, vb])) :
    (∃ h : ((vsp - 2#64) * 8#64).toNat / 8 < vss'.length,
      (vss'[((vsp - 2#64) * 8#64).toNat / 8]'h).toNat = va) ∧
    (∃ h : ((vsp - 1#64) * 8#64).toNat / 8 < vss'.length,
      (vss'[((vsp - 1#64) * 8#64).toNat / 8]'h).toNat = vb) := by
  have hlt : 2 ≤ vsp.toNat := by omega
  have hidx2 : ((vsp - 2#64) * 8#64).toNat / 8 = vsp.toNat - 2 := by bv_omega
  have hidx1 : ((vsp - 1#64) * 8#64).toNat / 8 = vsp.toNat - 1 := by bv_omega
  have hvm2 : VsMem vss' ((ctxsVl Ks ++ [va]) ++ vb :: []) := by simpa using hvm
  refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
  · rw [toNat_getElem, show ((vsp - 2#64) * 8#64).toNat / 8 = (ctxsVl Ks).length by omega]
    exact hvm.get (W := [vb])
  · rw [toNat_getElem, show ((vsp - 1#64) * 8#64).toNat / 8 = (ctxsVl Ks ++ [va]).length
      by simp; omega]
    exact hvm2.get

private theorem p1_ret_cache {c p : BitVec 64} {cx cx' hs1 hsF : RxCtx}
    {ws' wsF htsF tbs tbsF dcs dcs' dcsF fss' vss' vsF : List (BitVec 64)} {Ks : List DCtx}
    {R : Mem 64 → Prop} {J : Cont [i64, i64]} {x : Nat} {k sl kx F' VS : BitVec 64}
    {mF : Mem 64}
    (hret : ∀ (V F' VS : BitVec 64) (hs2 : RxCtx) (ws2 hts2 tbs2 dcs2 vs2 : List (BitVec 64))
      (m2 : Mem 64), Inv hs2 ws2 hts2 → Grows hs1 ws' hs2 ws2 → tbs2.length = tbs.length →
      dcs2.length = dcs.length → CacheOk ws2 (nOf hs2) dcs2 → Cor hs2 ws2 p.toNat x V.toNat →
      vs2 = vss'.set (ctxsVl Ks).length V → F'.toNat = (ctxsFr Ks).length →
      VS.toNat = (ctxsVl Ks).length + 1 → (Eq (hs2.At c) ⋆ (array64 cx.ar ws2 ⋆
      (array64 cx.ht hts2 ⋆ (array64 cx.tb tbs2 ⋆ (array64 cx.dc dcs2 ⋆
      (array64 cx.fs fss' ⋆ (array64 cx.vs vs2 ⋆ R))))))) m2 → J (F', VS, ()) m2)
    (hiF : Inv hsF wsF htsF) (hg2 : Grows hs1 ws' hsF wsF) (htb : tbsF.length = tbs.length)
    (hdl' : dcs'.length = dcs.length) (hdcl : dcs.length = 3 * (cmaskOf cx + 1))
    (hcl : cmaskOf cx < 2 ^ 40) (hslot : sl.toNat ≤ cmaskOf cx)
    (hco' : CacheOk ws' (nOf cx') dcs') (hgF : Grows cx' ws' hsF wsF)
    (hcor : Cor hsF wsF p.toNat x k.toNat)
    (hm : (Eq (hsF.At c) ⋆ (array64 cx.ar wsF ⋆ (array64 cx.ht htsF ⋆
      (array64 cx.tb tbsF ⋆ (array64 cx.dc dcsF ⋆
      (array64 cx.fs fss' ⋆ (array64 cx.vs vsF ⋆ R))))))) mF)
    (hdcsF : dcsF = (((dcs'.set ((3#64 * sl * 8#64).toNat / 8) kx).set
      (((3#64 * sl + 1#64) * 8#64).toNat / 8) p).set
      (((3#64 * sl + 2#64) * 8#64).toNat / 8) k))
    (hoom : hsF.h.oom = 0) (hkx : kx.toNat = x + 1)
    (hvs : vsF = vss'.set (ctxsVl Ks).length k)
    (hF' : F'.toNat = (ctxsFr Ks).length) (hVS' : VS.toNat = (ctxsVl Ks).length + 1) :
    J (F', VS, ()) mF := by
  subst hdcsF
  refine hret k F' VS hsF wsF htsF tbsF _ vsF mF hiF hg2 htb (by simp [hdl']) ?_ hcor
    hvs hF' hVS' hm
  rw [show (3#64 * sl * 8#64).toNat / 8 = 3 * sl.toNat by bv_omega,
    show ((3#64 * sl + 1#64) * 8#64).toNat / 8 = 3 * sl.toNat + 1 by bv_omega,
    show ((3#64 * sl + 2#64) * 8#64).toNat / 8 = 3 * sl.toNat + 2 by bv_omega]
  exact cache_write (CacheOk.grow hgF hco') (by rw [hdl', hdcl]; omega) hkx (oom_of_h hoom) hcor

private theorem p1_ret_skip {c p : BitVec 64} {cx cx' hs1 hsF : RxCtx}
    {ws' wsF htsF tbs tbsF dcs dcs' fss' vss' vsF : List (BitVec 64)} {Ks : List DCtx}
    {R : Mem 64 → Prop} {J : Cont [i64, i64]} {x : Nat} {k F' VS : BitVec 64} {mF : Mem 64}
    (hret : ∀ (V F' VS : BitVec 64) (hs2 : RxCtx) (ws2 hts2 tbs2 dcs2 vs2 : List (BitVec 64))
      (m2 : Mem 64), Inv hs2 ws2 hts2 → Grows hs1 ws' hs2 ws2 → tbs2.length = tbs.length →
      dcs2.length = dcs.length → CacheOk ws2 (nOf hs2) dcs2 → Cor hs2 ws2 p.toNat x V.toNat →
      vs2 = vss'.set (ctxsVl Ks).length V → F'.toNat = (ctxsFr Ks).length →
      VS.toNat = (ctxsVl Ks).length + 1 → (Eq (hs2.At c) ⋆ (array64 cx.ar ws2 ⋆
      (array64 cx.ht hts2 ⋆ (array64 cx.tb tbs2 ⋆ (array64 cx.dc dcs2 ⋆
      (array64 cx.fs fss' ⋆ (array64 cx.vs vs2 ⋆ R))))))) m2 → J (F', VS, ()) m2)
    (hiF : Inv hsF wsF htsF) (hg2 : Grows hs1 ws' hsF wsF) (htb : tbsF.length = tbs.length)
    (hdl' : dcs'.length = dcs.length) (hco' : CacheOk ws' (nOf cx') dcs')
    (hgF : Grows cx' ws' hsF wsF) (hcor : Cor hsF wsF p.toNat x k.toNat)
    (hm : (Eq (hsF.At c) ⋆ (array64 cx.ar wsF ⋆ (array64 cx.ht htsF ⋆
      (array64 cx.tb tbsF ⋆ (array64 cx.dc dcs' ⋆
      (array64 cx.fs fss' ⋆ (array64 cx.vs vsF ⋆ R))))))) mF)
    (hvs : vsF = vss'.set (ctxsVl Ks).length k)
    (hF' : F'.toNat = (ctxsFr Ks).length) (hVS' : VS.toNat = (ctxsVl Ks).length + 1) :
    J (F', VS, ()) mF :=
  hret k F' VS hsF wsF htsF tbsF dcs' vsF mF hiF hg2 htb hdl' (CacheOk.grow hgF hco') hcor
    hvs hF' hVS' hm

theorem p1_3n {Γ : Env} (hAc : Γ.Has "rx_ac" acSpec) (hCatd : Γ.Has "rx_catd" catdSpec)
    {x : Nat} {vals : List Nat}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    {J : Cont [i64, i64]} {cx' hs1 : RxCtx}
    {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)} {Ks : List DCtx}
    {fsp vsp xw tw aw bw sl : BitVec 64} {m1 : Mem 64}
    (S : SplitCtx c s p cx ws hts tbs dcs fss vss R cx' hs1 ws' hts' tbs' dcs' fss' vss' Ks
      fsp vsp xw tw aw bw sl x 1 m1)
    (P : P1Cont c p cx tbs dcs fss vss R J hs1 ws' hts' tbs' dcs' fss' vss' Ks fsp vsp x vals)
    (htK : wd ws' (4 * x) = 3) (hnw : wd ws' (4 * aw.toNat + 3) = 1) {q1 : Tup Val [i64]}
    (hq1 : q1 = (fsp - 1#64, ())) :
    wp Γ Q X (fragP1 (c, s, p, ()) cx.ar cx.dc cx.vs (J, ()) (fsp, vsp, ()) xw tw aw bw
      (sl, ()) q1) m1 := by
  obtain ⟨hinv, htbl, hdcl, hfsl, hvsl, hsn, hinv', hg, htl', hdl', hfl', hvl', hco', hwl',
    hcap', hncap', hkc', hcc', hkl, hcl, hfsl', hvsl', hdcl', hwl'', hkk, hfrl, hfk, hvk, hfm,
    htop, hm1, hi1', hg1', hn1, ho1, hgA1, har1, hht1, htb1, hkc2, hvc2, hX, hxn, hxl, ht0, ha0,
    hb0, hslot, hg0, hg1, hg2, hnode, hx⟩ := S
  obtain ⟨hkne, hvll, hvm, hx1, hall1, htg, hret⟩ := P
  subst hq1; unfold fragP1
  have hK : tw = 3#64 := by apply BitVec.eq_of_toNat_eq; rw [ht0, htK]; rfl
  subst hK
  have h3 : wd ws' (4 * x) = 3 := by rw [← ht0]; rfl
  have hay := (hnode.bin (Or.inl h3)).1
  have han : aw.toNat < 2 ^ 40 := by omega
  have hal : 4 * aw.toNat + 3 < ws'.length := by rw [hwl']; omega
  have hbn : bw.toNat < nOf hs1 := by have := (hnode.bin (Or.inl h3)).2; rw [hn1]; omega
  have htc1 : tbs'.length = tcapOf hs1 := by rw [htl', htbl, ← (hg.trans hg1').tcapOf]
  have hk : kids ws' x = [aw.toNat, bw.toNat] := by
    rw [ha0, hb0]; simp only [kids, h3, ↓reduceIte]; rw [← ha0, hnw]; simp
  rw [hk] at hall1
  rcases vals with _ | ⟨va, _ | ⟨vb, _ | ⟨_, _⟩⟩⟩ <;> simp only [AllCor, and_false,
    and_true] at hall1
  obtain ⟨hca, hcb⟩ := hall1
  simp only [List.length_cons, List.length_nil] at hvll
  obtain ⟨⟨_, hva⟩, ⟨_, hvb⟩⟩ := p1_pop2 hvll hvk hvsl' hkl hvm
  have hvan : va < nOf hs1 := hca.2.1
  have hvbn : vb < nOf hs1 := hcb.2.1
  sym =>
    fsteps
    · fcall hCatd
      ftactic =>
        rename_i k1 hs2 ws2 hts2 tbs2 m2 hi2 hg2 htb2 hk1 hden1 hm2
        unfold ctxMem at hm2
        rw [((hgA1).trans hg2).ar, ((hgA1).trans hg2).ht] at hm2
        try rw [((hgA1).trans hg2).tb] at hm2
        have hvbn2 : vb < nOf hs2 := by have := hg2.n_le; omega
        have htc2 : tbs2.length = tcapOf hs2 := by rw [htb2, htc1, hg2.tcapOf]
      fsteps
      fcall hAc
      ftactic =>
        rename_i k hs3 ws3 hts3 tbs3 m3 hiF hg3 htb3 hk2 hden hm3
        have hcor : Cor hs3 ws3 p.toNat x k.toNat :=
          cor_cat_nul hi1'.arena hx1 h3 ha0.symm hb0.symm hnw hca hcb hg2 hg3 hk2
            (fun ho => by have := hden1 ho; rwa [hva] at this)
            (fun ho => by have := hden ho; rwa [hvb] at this)
        unfold ctxMem at hm3
        rw [(((hgA1).trans hg2).trans hg3).ar, (((hgA1).trans hg2).trans hg3).ht,
          (((hgA1).trans hg2).trans hg3).tb] at hm3
      fsteps
      · tactic =>
          exact p1_ret_cache hret hiF (hg2.trans hg3) (htb3.trans (htb2.trans htl')) hdl' hdcl hcl
            hslot hco' (hg1'.trans (hg2.trans hg3)) hcor ‹_› (by subst_vars; rfl) ‹_›
            (by subst_vars; bv_omega) (by subst_vars; congr 1; bv_omega) (by bv_omega) (by bv_omega)
      · tactic =>
          exact p1_ret_skip hret hiF (hg2.trans hg3) (htb3.trans (htb2.trans htl')) hdl' hco'
            (hg1'.trans (hg2.trans hg3)) hcor ‹_› (by subst_vars; congr 1; bv_omega)
            (by bv_omega) (by bv_omega)
    · tactic =>
        exfalso; apply hc; apply BitVec.eq_of_toNat_eq
        simp only [toNat_getElem]
        rw [wd_idx ws' _ (4 * aw.toNat + 3) (by omega)]; exact hnw

theorem p1_3c {Γ : Env} (hCatd : Γ.Has "rx_catd" catdSpec)
    {x : Nat} {vals : List Nat}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    {J : Cont [i64, i64]} {cx' hs1 : RxCtx}
    {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)} {Ks : List DCtx}
    {fsp vsp xw tw aw bw sl : BitVec 64} {m1 : Mem 64}
    (S : SplitCtx c s p cx ws hts tbs dcs fss vss R cx' hs1 ws' hts' tbs' dcs' fss' vss' Ks
      fsp vsp xw tw aw bw sl x 1 m1)
    (P : P1Cont c p cx tbs dcs fss vss R J hs1 ws' hts' tbs' dcs' fss' vss' Ks fsp vsp x vals)
    (htK : wd ws' (4 * x) = 3) (hnw : ¬ wd ws' (4 * aw.toNat + 3) = 1) {q1 : Tup Val [i64]}
    (hq1 : q1 = (fsp - 1#64, ())) :
    wp Γ Q X (fragP1 (c, s, p, ()) cx.ar cx.dc cx.vs (J, ()) (fsp, vsp, ()) xw tw aw bw
      (sl, ()) q1) m1 := by
  obtain ⟨hinv, htbl, hdcl, hfsl, hvsl, hsn, hinv', hg, htl', hdl', hfl', hvl', hco', hwl',
    hcap', hncap', hkc', hcc', hkl, hcl, hfsl', hvsl', hdcl', hwl'', hkk, hfrl, hfk, hvk, hfm,
    htop, hm1, hi1', hg1', hn1, ho1, hgA1, har1, hht1, htb1, hkc2, hvc2, hX, hxn, hxl, ht0, ha0,
    hb0, hslot, hg0, hg1, hg2, hnode, hx⟩ := S
  obtain ⟨hkne, hvll, hvm, hx1, hall1, htg, hret⟩ := P
  subst hq1; unfold fragP1
  have hK : tw = 3#64 := by apply BitVec.eq_of_toNat_eq; rw [ht0, htK]; rfl
  subst hK
  have h3 : wd ws' (4 * x) = 3 := by rw [← ht0]; rfl
  have hay := (hnode.bin (Or.inl h3)).1
  have han : aw.toNat < 2 ^ 40 := by omega
  have hal : 4 * aw.toNat + 3 < ws'.length := by rw [hwl']; omega
  have hbn : bw.toNat < nOf hs1 := by have := (hnode.bin (Or.inl h3)).2; rw [hn1]; omega
  have htc1 : tbs'.length = tcapOf hs1 := by rw [htl', htbl, ← (hg.trans hg1').tcapOf]
  have hk : kids ws' x = [aw.toNat] := by
    rw [ha0]; simp only [kids, h3, ↓reduceIte]; rw [← ha0]; simp [hnw]
  rw [hk] at hall1
  rcases vals with _ | ⟨va, _ | ⟨_, _⟩⟩ <;> simp only [AllCor, and_false, and_true] at hall1
  have hca := hall1
  simp only [List.length_cons, List.length_nil] at hvll
  obtain ⟨_, hva⟩ := p1_pop1 hvll hvk hvsl' hkl hvm
  have hvan : va < nOf hs1 := hca.2.1
  sym =>
    fsteps
    · tactic =>
        exfalso; apply hnw
        have := congrArg BitVec.toNat hc
        simp only [toNat_getElem] at this
        rw [wd_idx ws' _ (4 * aw.toNat + 3) (by omega)] at this; exact this
    · fcall hCatd
      ftactic =>
        rename_i k hs2 ws2 hts2 tbs2 m2 hiF hg2 htb2 hk2 hden hm2
        have hcor : Cor hs2 ws2 p.toNat x k.toNat := cor_cat hi1'.arena hx1 h3 ha0.symm hb0.symm hnw
          hca hg2 hk2 (fun ho => by have := hden ho; rwa [hva] at this)
        unfold ctxMem at hm2
        rw [((hgA1).trans hg2).ar, ((hgA1).trans hg2).ht] at hm2
        try rw [((hgA1).trans hg2).tb] at hm2
      fsteps
      · tactic =>
          exact p1_ret_cache hret hiF hg2 (htb2.trans htl') hdl' hdcl hcl hslot hco'
            (hg1'.trans hg2) hcor ‹_› (by subst_vars; rfl) ‹_› (by subst_vars; bv_omega)
            (by subst_vars; congr 1; bv_omega) (by bv_omega) (by bv_omega)
      · tactic =>
          exact p1_ret_skip hret hiF hg2 (htb2.trans htl') hdl' hco' (hg1'.trans hg2) hcor ‹_›
            (by subst_vars; congr 1; bv_omega) (by bv_omega) (by bv_omega)

theorem p1_4 {Γ : Env} (hAc : Γ.Has "rx_ac" acSpec)
    {x : Nat} {vals : List Nat}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    {J : Cont [i64, i64]} {cx' hs1 : RxCtx}
    {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)} {Ks : List DCtx}
    {fsp vsp xw tw aw bw sl : BitVec 64} {m1 : Mem 64}
    (S : SplitCtx c s p cx ws hts tbs dcs fss vss R cx' hs1 ws' hts' tbs' dcs' fss' vss' Ks
      fsp vsp xw tw aw bw sl x 1 m1)
    (P : P1Cont c p cx tbs dcs fss vss R J hs1 ws' hts' tbs' dcs' fss' vss' Ks fsp vsp x vals)
    (htK : wd ws' (4 * x) = 4) {q1 : Tup Val [i64]} (hq1 : q1 = (fsp - 1#64, ())) :
    wp Γ Q X (fragP1 (c, s, p, ()) cx.ar cx.dc cx.vs (J, ()) (fsp, vsp, ()) xw tw aw bw
      (sl, ()) q1) m1 := by
  obtain ⟨hinv, htbl, hdcl, hfsl, hvsl, hsn, hinv', hg, htl', hdl', hfl', hvl', hco', hwl',
    hcap', hncap', hkc', hcc', hkl, hcl, hfsl', hvsl', hdcl', hwl'', hkk, hfrl, hfk, hvk, hfm,
    htop, hm1, hi1', hg1', hn1, ho1, hgA1, har1, hht1, htb1, hkc2, hvc2, hX, hxn, hxl, ht0, ha0,
    hb0, hslot, hg0, hg1, hg2, hnode, hx⟩ := S
  obtain ⟨hkne, hvll, hvm, hx1, hall1, htg, hret⟩ := P
  subst hq1; unfold fragP1
  have hK : tw = 4#64 := by apply BitVec.eq_of_toNat_eq; rw [ht0, htK]; rfl
  subst hK
  have h4 : wd ws' (4 * x) = 4 := by rw [← ht0]; rfl
  have hk : kids ws' x = [aw.toNat, bw.toNat] := by rw [ha0, hb0]; simp [kids, h4]
  rw [hk] at hall1
  rcases vals with _ | ⟨va, _ | ⟨vb, _ | ⟨_, _⟩⟩⟩ <;> simp only [AllCor, and_false,
    and_true] at hall1
  obtain ⟨hca, hcb⟩ := hall1
  simp only [List.length_cons, List.length_nil] at hvll
  obtain ⟨⟨_, hva⟩, ⟨_, hvb⟩⟩ := p1_pop2 hvll hvk hvsl' hkl hvm
  have hvan : va < nOf hs1 := hca.2.1
  have hvbn : vb < nOf hs1 := hcb.2.1
  have htc1 : tbs'.length = tcapOf hs1 := by rw [htl', htbl, ← (hg.trans hg1').tcapOf]
  sym =>
    fsteps
    fcall hAc
    ftactic =>
      rename_i k hs2 ws2 hts2 tbs2 m2 hiF hg2 htb2 hk2 hden hm2
      have hcor : Cor hs2 ws2 p.toNat x k.toNat := cor_alt hi1'.arena hx1 h4 ha0.symm hb0.symm hca
        hcb hg2 hk2 (fun ho => by have := hden ho; rwa [hva, hvb] at this)
      unfold ctxMem at hm2
      rw [((hgA1).trans hg2).ar, ((hgA1).trans hg2).ht] at hm2
      try rw [((hgA1).trans hg2).tb] at hm2
    fsteps
    · tactic =>
        exact p1_ret_cache hret hiF hg2 (htb2.trans htl') hdl' hdcl hcl hslot hco' (hg1'.trans hg2)
          hcor ‹_› (by subst_vars; rfl) ‹_› (by subst_vars; bv_omega)
          (by subst_vars; congr 1; bv_omega) (by bv_omega) (by bv_omega)
    · tactic =>
        exact p1_ret_skip hret hiF hg2 (htb2.trans htl') hdl' hco' (hg1'.trans hg2) hcor ‹_›
          (by subst_vars; congr 1; bv_omega) (by bv_omega) (by bv_omega)

theorem p1_5 {Γ : Env} (hInterd : Γ.Has "rx_interd" interdSpec)
    {x : Nat} {vals : List Nat}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    {J : Cont [i64, i64]} {cx' hs1 : RxCtx}
    {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)} {Ks : List DCtx}
    {fsp vsp xw tw aw bw sl : BitVec 64} {m1 : Mem 64}
    (S : SplitCtx c s p cx ws hts tbs dcs fss vss R cx' hs1 ws' hts' tbs' dcs' fss' vss' Ks
      fsp vsp xw tw aw bw sl x 1 m1)
    (P : P1Cont c p cx tbs dcs fss vss R J hs1 ws' hts' tbs' dcs' fss' vss' Ks fsp vsp x vals)
    (htK : wd ws' (4 * x) = 5) {q1 : Tup Val [i64]} (hq1 : q1 = (fsp - 1#64, ())) :
    wp Γ Q X (fragP1 (c, s, p, ()) cx.ar cx.dc cx.vs (J, ()) (fsp, vsp, ()) xw tw aw bw
      (sl, ()) q1) m1 := by
  obtain ⟨hinv, htbl, hdcl, hfsl, hvsl, hsn, hinv', hg, htl', hdl', hfl', hvl', hco', hwl',
    hcap', hncap', hkc', hcc', hkl, hcl, hfsl', hvsl', hdcl', hwl'', hkk, hfrl, hfk, hvk, hfm,
    htop, hm1, hi1', hg1', hn1, ho1, hgA1, har1, hht1, htb1, hkc2, hvc2, hX, hxn, hxl, ht0, ha0,
    hb0, hslot, hg0, hg1, hg2, hnode, hx⟩ := S
  obtain ⟨hkne, hvll, hvm, hx1, hall1, htg, hret⟩ := P
  subst hq1; unfold fragP1
  have hK : tw = 5#64 := by apply BitVec.eq_of_toNat_eq; rw [ht0, htK]; rfl
  subst hK
  have h5 : wd ws' (4 * x) = 5 := by rw [← ht0]; rfl
  have hk : kids ws' x = [aw.toNat, bw.toNat] := by rw [ha0, hb0]; simp [kids, h5]
  rw [hk] at hall1
  rcases vals with _ | ⟨va, _ | ⟨vb, _ | ⟨_, _⟩⟩⟩ <;> simp only [AllCor, and_false,
    and_true] at hall1
  obtain ⟨hca, hcb⟩ := hall1
  simp only [List.length_cons, List.length_nil] at hvll
  obtain ⟨⟨_, hva⟩, ⟨_, hvb⟩⟩ := p1_pop2 hvll hvk hvsl' hkl hvm
  have hvan : va < nOf hs1 := hca.2.1
  have hvbn : vb < nOf hs1 := hcb.2.1
  have htc1 : tbs'.length = tcapOf hs1 := by rw [htl', htbl, ← (hg.trans hg1').tcapOf]
  sym =>
    fsteps
    fcall hInterd
    ftactic =>
      rename_i k hs2 ws2 hts2 tbs2 m2 hiF hg2 htb2 hk2 hden hm2
      have hcor : Cor hs2 ws2 p.toNat x k.toNat := cor_inter hi1'.arena hx1 h5 ha0.symm hb0.symm hca
        hcb hg2 hk2 (fun ho => by have := hden ho; rwa [hva, hvb] at this)
      unfold ctxMem at hm2
      rw [((hgA1).trans hg2).ar, ((hgA1).trans hg2).ht] at hm2
      try rw [((hgA1).trans hg2).tb] at hm2
    fsteps
    · tactic =>
        exact p1_ret_cache hret hiF hg2 (htb2.trans htl') hdl' hdcl hcl hslot hco' (hg1'.trans hg2)
          hcor ‹_› (by subst_vars; rfl) ‹_› (by subst_vars; bv_omega)
          (by subst_vars; congr 1; bv_omega) (by bv_omega) (by bv_omega)
    · tactic =>
        exact p1_ret_skip hret hiF hg2 (htb2.trans htl') hdl' hco' (hg1'.trans hg2) hcor ‹_›
          (by subst_vars; congr 1; bv_omega) (by bv_omega) (by bv_omega)

theorem p1_6 {Γ : Env} (hCompl : Γ.Has "rx_compl" complSpec)
    {x : Nat} {vals : List Nat}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    {J : Cont [i64, i64]} {cx' hs1 : RxCtx}
    {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)} {Ks : List DCtx}
    {fsp vsp xw tw aw bw sl : BitVec 64} {m1 : Mem 64}
    (S : SplitCtx c s p cx ws hts tbs dcs fss vss R cx' hs1 ws' hts' tbs' dcs' fss' vss' Ks
      fsp vsp xw tw aw bw sl x 1 m1)
    (P : P1Cont c p cx tbs dcs fss vss R J hs1 ws' hts' tbs' dcs' fss' vss' Ks fsp vsp x vals)
    (htK : wd ws' (4 * x) = 6) {q1 : Tup Val [i64]} (hq1 : q1 = (fsp - 1#64, ())) :
    wp Γ Q X (fragP1 (c, s, p, ()) cx.ar cx.dc cx.vs (J, ()) (fsp, vsp, ()) xw tw aw bw
      (sl, ()) q1) m1 := by
  obtain ⟨hinv, htbl, hdcl, hfsl, hvsl, hsn, hinv', hg, htl', hdl', hfl', hvl', hco', hwl',
    hcap', hncap', hkc', hcc', hkl, hcl, hfsl', hvsl', hdcl', hwl'', hkk, hfrl, hfk, hvk, hfm,
    htop, hm1, hi1', hg1', hn1, ho1, hgA1, har1, hht1, htb1, hkc2, hvc2, hX, hxn, hxl, ht0, ha0,
    hb0, hslot, hg0, hg1, hg2, hnode, hx⟩ := S
  obtain ⟨hkne, hvll, hvm, hx1, hall1, htg, hret⟩ := P
  subst hq1; unfold fragP1
  have hK : tw = 6#64 := by apply BitVec.eq_of_toNat_eq; rw [ht0, htK]; rfl
  subst hK
  have h6 : wd ws' (4 * x) = 6 := by rw [← ht0]; rfl
  have hk : kids ws' x = [aw.toNat] := by rw [ha0]; simp [kids, h6]
  rw [hk] at hall1
  rcases vals with _ | ⟨va, _ | ⟨_, _⟩⟩ <;> simp only [AllCor, and_false, and_true] at hall1
  have hca := hall1
  simp only [List.length_cons, List.length_nil] at hvll
  obtain ⟨_, hva⟩ := p1_pop1 hvll hvk hvsl' hkl hvm
  have hvan : va < nOf hs1 := hca.2.1
  have htc1 : tbs'.length = tcapOf hs1 := by rw [htl', htbl, ← (hg.trans hg1').tcapOf]
  sym =>
    fsteps
    fcall hCompl
    ftactic =>
      rename_i k hs2 ws2 hts2 m2 hiF hg2 hk2 hden hm2
      have hcor : Cor hs2 ws2 p.toNat x k.toNat := cor_compl hi1'.arena hx1 h6 ha0.symm hca hg2 hk2
        (fun ho => by have := hden ho; rwa [hva] at this)
      unfold ctxMem at hm2
      rw [((hgA1).trans hg2).ar, ((hgA1).trans hg2).ht] at hm2
      try rw [((hgA1).trans hg2).tb] at hm2
    fsteps
    · tactic =>
        exact p1_ret_cache hret hiF hg2 htl' hdl' hdcl hcl hslot hco' (hg1'.trans hg2) hcor ‹_›
          (by subst_vars; rfl) ‹_› (by subst_vars; bv_omega) (by subst_vars; congr 1; bv_omega)
          (by bv_omega) (by bv_omega)
    · tactic =>
        exact p1_ret_skip hret hiF hg2 htl' hdl' hco' (hg1'.trans hg2) hcor ‹_›
          (by subst_vars; congr 1; bv_omega) (by bv_omega) (by bv_omega)

theorem p1_7 {Γ : Env} (hCatd : Γ.Has "rx_catd" catdSpec)
    {x : Nat} {vals : List Nat}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    {J : Cont [i64, i64]} {cx' hs1 : RxCtx}
    {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)} {Ks : List DCtx}
    {fsp vsp xw tw aw bw sl : BitVec 64} {m1 : Mem 64}
    (S : SplitCtx c s p cx ws hts tbs dcs fss vss R cx' hs1 ws' hts' tbs' dcs' fss' vss' Ks
      fsp vsp xw tw aw bw sl x 1 m1)
    (P : P1Cont c p cx tbs dcs fss vss R J hs1 ws' hts' tbs' dcs' fss' vss' Ks fsp vsp x vals)
    (htK : wd ws' (4 * x) = 7) {q1 : Tup Val [i64]} (hq1 : q1 = (fsp - 1#64, ())) :
    wp Γ Q X (fragP1 (c, s, p, ()) cx.ar cx.dc cx.vs (J, ()) (fsp, vsp, ()) xw tw aw bw
      (sl, ()) q1) m1 := by
  obtain ⟨hinv, htbl, hdcl, hfsl, hvsl, hsn, hinv', hg, htl', hdl', hfl', hvl', hco', hwl',
    hcap', hncap', hkc', hcc', hkl, hcl, hfsl', hvsl', hdcl', hwl'', hkk, hfrl, hfk, hvk, hfm,
    htop, hm1, hi1', hg1', hn1, ho1, hgA1, har1, hht1, htb1, hkc2, hvc2, hX, hxn, hxl, ht0, ha0,
    hb0, hslot, hg0, hg1, hg2, hnode, hx⟩ := S
  obtain ⟨hkne, hvll, hvm, hx1, hall1, htg, hret⟩ := P
  subst hq1; unfold fragP1
  have hK : tw = 7#64 := by apply BitVec.eq_of_toNat_eq; rw [ht0, htK]; rfl
  subst hK
  have h7 : wd ws' (4 * x) = 7 := by rw [← ht0]; rfl
  have hk : kids ws' x = [aw.toNat] := by rw [ha0]; simp [kids, h7]
  rw [hk] at hall1
  rcases vals with _ | ⟨va, _ | ⟨_, _⟩⟩ <;> simp only [AllCor, and_false, and_true] at hall1
  have hca := hall1
  simp only [List.length_cons, List.length_nil] at hvll
  obtain ⟨_, hva⟩ := p1_pop1 hvll hvk hvsl' hkl hvm
  have hvan : va < nOf hs1 := hca.2.1
  have htc1 : tbs'.length = tcapOf hs1 := by rw [htl', htbl, ← (hg.trans hg1').tcapOf]
  sym =>
    fsteps
    fcall hCatd
    ftactic =>
      rename_i k hs2 ws2 hts2 tbs2 m2 hiF hg2 htb2 hk2 hden hm2
      have hcor : Cor hs2 ws2 p.toNat x k.toNat := cor_star hi1'.arena hx1 h7 ha0.symm hca hg2 hk2
        (fun ho => by have := hden ho; rwa [hva, hX] at this)
      unfold ctxMem at hm2
      rw [((hgA1).trans hg2).ar, ((hgA1).trans hg2).ht] at hm2
      try rw [((hgA1).trans hg2).tb] at hm2
    fsteps
    · tactic =>
        exact p1_ret_cache hret hiF hg2 (htb2.trans htl') hdl' hdcl hcl hslot hco' (hg1'.trans hg2)
          hcor ‹_› (by subst_vars; rfl) ‹_› (by subst_vars; bv_omega)
          (by subst_vars; congr 1; bv_omega) (by bv_omega) (by bv_omega)
    · tactic =>
        exact p1_ret_skip hret hiF hg2 (htb2.trans htl') hdl' hco' (hg1'.trans hg2) hcor ‹_›
          (by subst_vars; congr 1; bv_omega) (by bv_omega) (by bv_omega)

end
end Iter

end Deriv

end RegexC0
