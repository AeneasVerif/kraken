module

public import RegexC0.Specs
import RegexC0.Lemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import RegexC0.Proofs.Deriv.Frag

/-!
# `RegexC0.Proofs.Deriv.StepsP0`: phase-0 iteration cases (`p0_*`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace RegexC0

open Std LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 RegexSpec
open scoped LeanQbe.T.FC

namespace Deriv

/-! ## One loop iteration, per case

`p0_*` prove the phase-0 code after the cache check (`p0_entry`: the check itself, including a cache
hit), `p1_*` the phase-1 code, per tag. `iter_*` step the common prefix of an iteration (fuel and
capacity checks, loads) and hand over. All of them take the state at the split point as one long
hypothesis list, so not every lemma uses every hypothesis. -/

section Iter
public section
set_option linter.unusedVariables false

theorem p0_leaf {Γ : Env}
    {y : Nat}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    (hinv : Inv cx ws hts)
    (htbl : tbs.length = tcapOf cx)
    (hdcl : dcs.length = 3 * (cmaskOf cx + 1))
    (hfsl : fss.length = 2 * kcapOf cx)
    (hvsl : vss.length = kcapOf cx)
    (hsn : s.toNat < nOf cx)
    {J : Cont [i64, i64]} {cx' : RxCtx} {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)}
        {Ks : List DCtx}
    {f v : BitVec 64}
    (hinv' : Inv cx' ws' hts')
    (hg : Grows cx ws cx' ws')
    (htl' : tbs'.length = tbs.length)
    (hdl' : dcs'.length = dcs.length)
    (hfl' : fss'.length = fss.length)
    (hvl' : vss'.length = vss.length)
    (hco' : CacheOk ws' (nOf cx') dcs')
    (hwl' : ws'.length = 4 * capOf cx')
    (hcap' : capOf cx' < 2 ^ 40)
    (hncap' : nOf cx' ≤ capOf cx')
    (hkc' : kcapOf cx' = kcapOf cx)
    (hcc' : cmaskOf cx' = cmaskOf cx)
    (hkl : kcapOf cx < 2 ^ 40)
    (hcl : cmaskOf cx < 2 ^ 40)
    (hfsl' : fss'.length = 2 * cx.h.kcap.toNat)
    (hvsl' : vss'.length = cx.h.kcap.toNat)
    (hdcl' : dcs'.length = 3 * (cx.h.cmask.toNat + 1))
    (hwl'' : ws'.length = 4 * cx'.h.cap.toNat)
    (hkk : cx'.h.kcap = cx.h.kcap)
    (hfrl : (ctxsFr Ks).length + (0 + 1) = f.toNat)
    (hfk : f.toNat ≤ kcapOf cx)
    (hvk : v.toNat ≤ kcapOf cx)
    (hfm : FsMem fss' (ctxsFr Ks ++ [(y, 0)]))
    (htop : wd fss' (2 * (ctxsFr Ks).length) = (y, 0).fst ∧ wd fss' (2 * (ctxsFr Ks).length + 1)
        = (y, 0).snd)
    {m1 : Mem 64} {hs1 : RxCtx}
    (hm1 : (Eq (hs1.At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
        (array64 cx.vs vss' ⋆ R))))))) m1)
    (hi1' : Inv hs1 ws' hts')
    (hg1' : Grows cx' ws' hs1 ws')
    (hn1 : nOf hs1 = nOf cx')
    (ho1 : oomOf hs1 = oomOf cx')
    (hgA1 : Grows cx ws hs1 ws')
    (har1 : hs1.ar = cx.ar)
    (hht1 : hs1.ht = cx.ht)
    (htb1 : hs1.tb = cx.tb)
    (hkc2 : f.toNat + 2 ≤ kcapOf cx)
    (hvc2 : v.toNat + 1 ≤ kcapOf cx)
    {xw tw aw bw sl : BitVec 64}
    (hX : xw.toNat = y)
    (hxn : xw.toNat < 2 ^ 40)
    (hxl : 4 * xw.toNat + 3 < ws'.length)
    (ht0 : tw.toNat = wd ws' (4 * y))
    (ha0 : aw.toNat = wd ws' (4 * y + 1))
    (hb0 : bw.toNat = wd ws' (4 * y + 2))
    (hslot : sl.toNat ≤ cmaskOf cx)
    (hg0 : (3#64 * sl * 8#64).toNat / 8 < dcs'.length)
    (hg1 : ((3#64 * sl + 1#64) * 8#64).toNat / 8 < dcs'.length)
    (hg2 : ((3#64 * sl + 2#64) * 8#64).toNat / 8 < dcs'.length)
    (hnode : NodeOk ws' y)
    (hy : y < nOf cx')
    (hvl0 : (ctxsVl Ks).length = v.toNat)
    (hvm : VsMem vss' (DCf.run Ks (.pend y)).vl)
    (hok1 : (DCf.run Ks (.pend y)).Ok hs1 ws' p.toNat s.toNat)
    (hret : ∀ (V : BitVec 64) (hs2 : RxCtx) (ws2 hts2 tbs2 dcs2 vs2 : List (BitVec 64))
        (m2 : Mem 64), Inv hs2 ws2 hts2 → Grows hs1 ws' hs2 ws2 → tbs2.length = tbs.length →
        dcs2.length = dcs.length → CacheOk ws2 (nOf hs2) dcs2 → Cor hs2 ws2 p.toNat y V.toNat → vs2
        = vss'.set v.toNat V → (Eq (hs2.At c) ⋆ (array64 cx.ar ws2 ⋆
        (array64 cx.ht hts2 ⋆ (array64 cx.tb tbs2 ⋆ (array64 cx.dc dcs2 ⋆
        (array64 cx.fs fss' ⋆ (array64 cx.vs vs2 ⋆ R))))))) m2 → J (f - 1#64, v + 1#64, ()) m2)
    (hexp : ∀ (c0 : Nat) (rest : List Nat) (fssN : List (BitVec 64)) (F : BitVec 64) (m2 : Mem 64),
        kids ws' y = c0 :: rest → FsMem fssN (ctxsFr Ks ++ (y, 1) :: rest.reverse.map
        (fun r => (r, 0)) ++ [(c0, 0)]) → fssN.length = fss.length → F.toNat = (ctxsFr Ks).length +
        2 + rest.length → (Eq (hs1.At c) ⋆ (array64 cx.ar ws' ⋆
        (array64 cx.ht hts' ⋆ (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆
        (array64 cx.fs fssN ⋆ (array64 cx.vs vss' ⋆ R))))))) m2 → J (F, v, ()) m2)
    (htK : wd ws' (4 * y) ≤ 2) {J' : Cont [i64, i64]} :
    wp Γ Q X (Blocks.get (fragP0B (c, s, p, ()) cx.ar cx.fs cx.vs (J, ()) tw aw bw (J', ())) .here
        (f, v, ())) m1 := by
  unfold fragP0B
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hle2 : wd ws' (4 * y) ≤ 2 := by rw [← ht0]; exact hc
        refine wp_join_group (ts := [i64]) (fun (d, ()) ml => ml = m1 ∧ d.toNat =
          (if wd ws' (4 * y) = 2 ∧ wd ws' (4 * y + 1) ≤ p.toNat ∧
            p.toNat ≤ wd ws' (4 * y + 2) then 1 else 0))
          (fun J'' (d, ()) ml hP => ?_) (fun J'' hJ => ?_)
        · obtain ⟨rfl, hdd⟩ := hP
          sym =>
            fsteps
            tactic =>
              rename_i m2 vs2 hvs2 hvs2l hm2
              exact hret d hs1 ws' hts' tbs' dcs' vs2 m2 hi1' (Grows.refl _ _) htl' hdl'
                (CacheOk.grow hg1' hco')
                (cor_leaf hi1'.arena (by rw [hn1]; exact hy) hle2 hdd)
                (by rw [hvs2]; congr 1; bv_omega) hm2
        · sym =>
            fsteps
            all_goals tactic =>
              refine ⟨rfl, ?_⟩
              rw [← ht0, ← ha0, ← hb0]
              rcases Classical.em (tw = 2) with h2 | h2
              · have h2' : tw.toNat = 2 := by rw [h2]; rfl
                split <;> first | rfl | (exfalso; omega) | (exfalso; exact ‹¬tw = 2› h2)
              · have h2' : tw.toNat ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq h)
                split <;> first | rfl | (exfalso; omega) | (exfalso; exact h2 ‹tw = 2›)


theorem p0_expand3 {Γ : Env}
    {y : Nat}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    (hinv : Inv cx ws hts)
    (htbl : tbs.length = tcapOf cx)
    (hdcl : dcs.length = 3 * (cmaskOf cx + 1))
    (hfsl : fss.length = 2 * kcapOf cx)
    (hvsl : vss.length = kcapOf cx)
    (hsn : s.toNat < nOf cx)
    {J : Cont [i64, i64]} {cx' : RxCtx} {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)}
        {Ks : List DCtx}
    {f v : BitVec 64}
    (hinv' : Inv cx' ws' hts')
    (hg : Grows cx ws cx' ws')
    (htl' : tbs'.length = tbs.length)
    (hdl' : dcs'.length = dcs.length)
    (hfl' : fss'.length = fss.length)
    (hvl' : vss'.length = vss.length)
    (hco' : CacheOk ws' (nOf cx') dcs')
    (hwl' : ws'.length = 4 * capOf cx')
    (hcap' : capOf cx' < 2 ^ 40)
    (hncap' : nOf cx' ≤ capOf cx')
    (hkc' : kcapOf cx' = kcapOf cx)
    (hcc' : cmaskOf cx' = cmaskOf cx)
    (hkl : kcapOf cx < 2 ^ 40)
    (hcl : cmaskOf cx < 2 ^ 40)
    (hfsl' : fss'.length = 2 * cx.h.kcap.toNat)
    (hvsl' : vss'.length = cx.h.kcap.toNat)
    (hdcl' : dcs'.length = 3 * (cx.h.cmask.toNat + 1))
    (hwl'' : ws'.length = 4 * cx'.h.cap.toNat)
    (hkk : cx'.h.kcap = cx.h.kcap)
    (hfrl : (ctxsFr Ks).length + (0 + 1) = f.toNat)
    (hfk : f.toNat ≤ kcapOf cx)
    (hvk : v.toNat ≤ kcapOf cx)
    (hfm : FsMem fss' (ctxsFr Ks ++ [(y, 0)]))
    (htop : wd fss' (2 * (ctxsFr Ks).length) = (y, 0).fst ∧ wd fss' (2 * (ctxsFr Ks).length + 1)
        = (y, 0).snd)
    {m1 : Mem 64} {hs1 : RxCtx}
    (hm1 : (Eq (hs1.At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
        (array64 cx.vs vss' ⋆ R))))))) m1)
    (hi1' : Inv hs1 ws' hts')
    (hg1' : Grows cx' ws' hs1 ws')
    (hn1 : nOf hs1 = nOf cx')
    (ho1 : oomOf hs1 = oomOf cx')
    (hgA1 : Grows cx ws hs1 ws')
    (har1 : hs1.ar = cx.ar)
    (hht1 : hs1.ht = cx.ht)
    (htb1 : hs1.tb = cx.tb)
    (hkc2 : f.toNat + 2 ≤ kcapOf cx)
    (hvc2 : v.toNat + 1 ≤ kcapOf cx)
    {xw tw aw bw sl : BitVec 64}
    (hX : xw.toNat = y)
    (hxn : xw.toNat < 2 ^ 40)
    (hxl : 4 * xw.toNat + 3 < ws'.length)
    (ht0 : tw.toNat = wd ws' (4 * y))
    (ha0 : aw.toNat = wd ws' (4 * y + 1))
    (hb0 : bw.toNat = wd ws' (4 * y + 2))
    (hslot : sl.toNat ≤ cmaskOf cx)
    (hg0 : (3#64 * sl * 8#64).toNat / 8 < dcs'.length)
    (hg1 : ((3#64 * sl + 1#64) * 8#64).toNat / 8 < dcs'.length)
    (hg2 : ((3#64 * sl + 2#64) * 8#64).toNat / 8 < dcs'.length)
    (hnode : NodeOk ws' y)
    (hy : y < nOf cx')
    (hvl0 : (ctxsVl Ks).length = v.toNat)
    (hvm : VsMem vss' (DCf.run Ks (.pend y)).vl)
    (hok1 : (DCf.run Ks (.pend y)).Ok hs1 ws' p.toNat s.toNat)
    (hret : ∀ (V : BitVec 64) (hs2 : RxCtx) (ws2 hts2 tbs2 dcs2 vs2 : List (BitVec 64))
        (m2 : Mem 64), Inv hs2 ws2 hts2 → Grows hs1 ws' hs2 ws2 → tbs2.length = tbs.length →
        dcs2.length = dcs.length → CacheOk ws2 (nOf hs2) dcs2 → Cor hs2 ws2 p.toNat y V.toNat → vs2
        = vss'.set v.toNat V → (Eq (hs2.At c) ⋆ (array64 cx.ar ws2 ⋆
        (array64 cx.ht hts2 ⋆ (array64 cx.tb tbs2 ⋆ (array64 cx.dc dcs2 ⋆
        (array64 cx.fs fss' ⋆ (array64 cx.vs vs2 ⋆ R))))))) m2 → J (f - 1#64, v + 1#64, ()) m2)
    (hexp : ∀ (c0 : Nat) (rest : List Nat) (fssN : List (BitVec 64)) (F : BitVec 64) (m2 : Mem 64),
        kids ws' y = c0 :: rest → FsMem fssN (ctxsFr Ks ++ (y, 1) :: rest.reverse.map
        (fun r => (r, 0)) ++ [(c0, 0)]) → fssN.length = fss.length → F.toNat = (ctxsFr Ks).length +
        2 + rest.length → (Eq (hs1.At c) ⋆ (array64 cx.ar ws' ⋆
        (array64 cx.ht hts' ⋆ (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆
        (array64 cx.fs fssN ⋆ (array64 cx.vs vss' ⋆ R))))))) m2 → J (F, v, ()) m2)
    (htK : wd ws' (4 * y) = 3) {J' : Cont [i64, i64]} :
    wp Γ Q X (Blocks.get (fragP0B (c, s, p, ()) cx.ar cx.fs cx.vs (J, ()) tw aw bw (J', ())) .here
        (f, v, ())) m1 := by
  unfold fragP0B
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hK : tw = 3#64 := by apply BitVec.eq_of_toNat_eq; rw [ht0, htK]; rfl
        have hab := hnode.bin
        have hun := hnode.un
        subst hK
        have h3 : wd ws' (4 * y) = 3 := by rw [← ht0]; rfl
        have hay := (hab (Or.inl h3)).1
        have han : (aw.toNat) < 2 ^ 40 := by omega
        have hal : 4 * aw.toNat + 3 < ws'.length := by rw [hwl']; omega
        by_cases hn : ws'[((4#64 * aw + 3#64) * 8#64).toNat /
            8]'(by rw [idx4_3 _ han]; omega) = 1#64
        · have hnw : wd ws' (4 * wd ws' (4 * y + 1) + 3) = 1 := by
            have := congrArg BitVec.toNat hn
            rw [toNat_getElem, idx4_3 _ han] at this; rw [← ha0]; exact this
          have hk : kids ws' y = [aw.toNat, bw.toNat] := by
            rw [ha0, hb0]; simp only [kids, h3, hnw, ↓reduceIte]
          sym =>
            fsteps
            tactic =>
              refine hexp aw.toNat [bw.toNat] _ (f + 1#64 + 1#64) _ hk ?_ ?_
                  (by simp only [List.length_cons, List.length_nil]; bv_omega) ‹_›
              · subst_vars
                exact FsMem.expand2 _ _ hfm (by omega) (by bv_omega) (by bv_omega) (by bv_omega)
                    (by bv_omega) (by bv_omega)
              · subst_vars; simp only [List.length_set]; exact hfl'
        · have hnw : ¬ wd ws' (4 * wd ws' (4 * y + 1) + 3) = 1 := by
            intro h; apply hn; apply BitVec.eq_of_toNat_eq
            rw [toNat_getElem, idx4_3 _ han, ← ha0] at *; exact h
          have hk : kids ws' y = [aw.toNat] := by
            rw [ha0]; simp only [kids, h3, hnw, ↓reduceIte]
          sym =>
            fsteps
            tactic =>
              refine hexp aw.toNat [] _ (f + 1#64) _ hk ?_ ?_
                  (by simp only [List.length_nil]; bv_omega) ‹_›
              · subst_vars
                exact FsMem.expand1 _ hfm (by omega) (by bv_omega) (by bv_omega) (by bv_omega)
              · subst_vars; simp only [List.length_set]; exact hfl'


theorem p0_expand4 {Γ : Env}
    {y : Nat}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    (hinv : Inv cx ws hts)
    (htbl : tbs.length = tcapOf cx)
    (hdcl : dcs.length = 3 * (cmaskOf cx + 1))
    (hfsl : fss.length = 2 * kcapOf cx)
    (hvsl : vss.length = kcapOf cx)
    (hsn : s.toNat < nOf cx)
    {J : Cont [i64, i64]} {cx' : RxCtx} {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)}
        {Ks : List DCtx}
    {f v : BitVec 64}
    (hinv' : Inv cx' ws' hts')
    (hg : Grows cx ws cx' ws')
    (htl' : tbs'.length = tbs.length)
    (hdl' : dcs'.length = dcs.length)
    (hfl' : fss'.length = fss.length)
    (hvl' : vss'.length = vss.length)
    (hco' : CacheOk ws' (nOf cx') dcs')
    (hwl' : ws'.length = 4 * capOf cx')
    (hcap' : capOf cx' < 2 ^ 40)
    (hncap' : nOf cx' ≤ capOf cx')
    (hkc' : kcapOf cx' = kcapOf cx)
    (hcc' : cmaskOf cx' = cmaskOf cx)
    (hkl : kcapOf cx < 2 ^ 40)
    (hcl : cmaskOf cx < 2 ^ 40)
    (hfsl' : fss'.length = 2 * cx.h.kcap.toNat)
    (hvsl' : vss'.length = cx.h.kcap.toNat)
    (hdcl' : dcs'.length = 3 * (cx.h.cmask.toNat + 1))
    (hwl'' : ws'.length = 4 * cx'.h.cap.toNat)
    (hkk : cx'.h.kcap = cx.h.kcap)
    (hfrl : (ctxsFr Ks).length + (0 + 1) = f.toNat)
    (hfk : f.toNat ≤ kcapOf cx)
    (hvk : v.toNat ≤ kcapOf cx)
    (hfm : FsMem fss' (ctxsFr Ks ++ [(y, 0)]))
    (htop : wd fss' (2 * (ctxsFr Ks).length) = (y, 0).fst ∧ wd fss' (2 * (ctxsFr Ks).length + 1)
        = (y, 0).snd)
    {m1 : Mem 64} {hs1 : RxCtx}
    (hm1 : (Eq (hs1.At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
        (array64 cx.vs vss' ⋆ R))))))) m1)
    (hi1' : Inv hs1 ws' hts')
    (hg1' : Grows cx' ws' hs1 ws')
    (hn1 : nOf hs1 = nOf cx')
    (ho1 : oomOf hs1 = oomOf cx')
    (hgA1 : Grows cx ws hs1 ws')
    (har1 : hs1.ar = cx.ar)
    (hht1 : hs1.ht = cx.ht)
    (htb1 : hs1.tb = cx.tb)
    (hkc2 : f.toNat + 2 ≤ kcapOf cx)
    (hvc2 : v.toNat + 1 ≤ kcapOf cx)
    {xw tw aw bw sl : BitVec 64}
    (hX : xw.toNat = y)
    (hxn : xw.toNat < 2 ^ 40)
    (hxl : 4 * xw.toNat + 3 < ws'.length)
    (ht0 : tw.toNat = wd ws' (4 * y))
    (ha0 : aw.toNat = wd ws' (4 * y + 1))
    (hb0 : bw.toNat = wd ws' (4 * y + 2))
    (hslot : sl.toNat ≤ cmaskOf cx)
    (hg0 : (3#64 * sl * 8#64).toNat / 8 < dcs'.length)
    (hg1 : ((3#64 * sl + 1#64) * 8#64).toNat / 8 < dcs'.length)
    (hg2 : ((3#64 * sl + 2#64) * 8#64).toNat / 8 < dcs'.length)
    (hnode : NodeOk ws' y)
    (hy : y < nOf cx')
    (hvl0 : (ctxsVl Ks).length = v.toNat)
    (hvm : VsMem vss' (DCf.run Ks (.pend y)).vl)
    (hok1 : (DCf.run Ks (.pend y)).Ok hs1 ws' p.toNat s.toNat)
    (hret : ∀ (V : BitVec 64) (hs2 : RxCtx) (ws2 hts2 tbs2 dcs2 vs2 : List (BitVec 64))
        (m2 : Mem 64), Inv hs2 ws2 hts2 → Grows hs1 ws' hs2 ws2 → tbs2.length = tbs.length →
        dcs2.length = dcs.length → CacheOk ws2 (nOf hs2) dcs2 → Cor hs2 ws2 p.toNat y V.toNat → vs2
        = vss'.set v.toNat V → (Eq (hs2.At c) ⋆ (array64 cx.ar ws2 ⋆
        (array64 cx.ht hts2 ⋆ (array64 cx.tb tbs2 ⋆ (array64 cx.dc dcs2 ⋆
        (array64 cx.fs fss' ⋆ (array64 cx.vs vs2 ⋆ R))))))) m2 → J (f - 1#64, v + 1#64, ()) m2)
    (hexp : ∀ (c0 : Nat) (rest : List Nat) (fssN : List (BitVec 64)) (F : BitVec 64) (m2 : Mem 64),
        kids ws' y = c0 :: rest → FsMem fssN (ctxsFr Ks ++ (y, 1) :: rest.reverse.map
        (fun r => (r, 0)) ++ [(c0, 0)]) → fssN.length = fss.length → F.toNat = (ctxsFr Ks).length +
        2 + rest.length → (Eq (hs1.At c) ⋆ (array64 cx.ar ws' ⋆
        (array64 cx.ht hts' ⋆ (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆
        (array64 cx.fs fssN ⋆ (array64 cx.vs vss' ⋆ R))))))) m2 → J (F, v, ()) m2)
    (htK : wd ws' (4 * y) = 4) {J' : Cont [i64, i64]} :
    wp Γ Q X (Blocks.get (fragP0B (c, s, p, ()) cx.ar cx.fs cx.vs (J, ()) tw aw bw (J', ())) .here
        (f, v, ())) m1 := by
  unfold fragP0B
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hK : tw = 4#64 := by apply BitVec.eq_of_toNat_eq; rw [ht0, htK]; rfl
        have hab := hnode.bin
        have hun := hnode.un
        subst hK
        have hk : kids ws' y = [aw.toNat, bw.toNat] := by
          have h4 : wd ws' (4 * y) = 4 := by rw [← ht0]; rfl
          rw [ha0, hb0]; simp [kids, h4]
        sym =>
          fsteps
          tactic =>
            refine hexp aw.toNat [bw.toNat] _ (f + 1#64 + 1#64) _ hk ?_ ?_
                (by simp only [List.length_cons, List.length_nil]; bv_omega) ‹_›
            · subst_vars
              exact FsMem.expand2 _ _ hfm (by omega) (by bv_omega) (by bv_omega) (by bv_omega)
                  (by bv_omega) (by bv_omega)
            · subst_vars; simp only [List.length_set]; exact hfl'


theorem p0_expand5 {Γ : Env}
    {y : Nat}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    (hinv : Inv cx ws hts)
    (htbl : tbs.length = tcapOf cx)
    (hdcl : dcs.length = 3 * (cmaskOf cx + 1))
    (hfsl : fss.length = 2 * kcapOf cx)
    (hvsl : vss.length = kcapOf cx)
    (hsn : s.toNat < nOf cx)
    {J : Cont [i64, i64]} {cx' : RxCtx} {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)}
        {Ks : List DCtx}
    {f v : BitVec 64}
    (hinv' : Inv cx' ws' hts')
    (hg : Grows cx ws cx' ws')
    (htl' : tbs'.length = tbs.length)
    (hdl' : dcs'.length = dcs.length)
    (hfl' : fss'.length = fss.length)
    (hvl' : vss'.length = vss.length)
    (hco' : CacheOk ws' (nOf cx') dcs')
    (hwl' : ws'.length = 4 * capOf cx')
    (hcap' : capOf cx' < 2 ^ 40)
    (hncap' : nOf cx' ≤ capOf cx')
    (hkc' : kcapOf cx' = kcapOf cx)
    (hcc' : cmaskOf cx' = cmaskOf cx)
    (hkl : kcapOf cx < 2 ^ 40)
    (hcl : cmaskOf cx < 2 ^ 40)
    (hfsl' : fss'.length = 2 * cx.h.kcap.toNat)
    (hvsl' : vss'.length = cx.h.kcap.toNat)
    (hdcl' : dcs'.length = 3 * (cx.h.cmask.toNat + 1))
    (hwl'' : ws'.length = 4 * cx'.h.cap.toNat)
    (hkk : cx'.h.kcap = cx.h.kcap)
    (hfrl : (ctxsFr Ks).length + (0 + 1) = f.toNat)
    (hfk : f.toNat ≤ kcapOf cx)
    (hvk : v.toNat ≤ kcapOf cx)
    (hfm : FsMem fss' (ctxsFr Ks ++ [(y, 0)]))
    (htop : wd fss' (2 * (ctxsFr Ks).length) = (y, 0).fst ∧ wd fss' (2 * (ctxsFr Ks).length + 1)
        = (y, 0).snd)
    {m1 : Mem 64} {hs1 : RxCtx}
    (hm1 : (Eq (hs1.At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
        (array64 cx.vs vss' ⋆ R))))))) m1)
    (hi1' : Inv hs1 ws' hts')
    (hg1' : Grows cx' ws' hs1 ws')
    (hn1 : nOf hs1 = nOf cx')
    (ho1 : oomOf hs1 = oomOf cx')
    (hgA1 : Grows cx ws hs1 ws')
    (har1 : hs1.ar = cx.ar)
    (hht1 : hs1.ht = cx.ht)
    (htb1 : hs1.tb = cx.tb)
    (hkc2 : f.toNat + 2 ≤ kcapOf cx)
    (hvc2 : v.toNat + 1 ≤ kcapOf cx)
    {xw tw aw bw sl : BitVec 64}
    (hX : xw.toNat = y)
    (hxn : xw.toNat < 2 ^ 40)
    (hxl : 4 * xw.toNat + 3 < ws'.length)
    (ht0 : tw.toNat = wd ws' (4 * y))
    (ha0 : aw.toNat = wd ws' (4 * y + 1))
    (hb0 : bw.toNat = wd ws' (4 * y + 2))
    (hslot : sl.toNat ≤ cmaskOf cx)
    (hg0 : (3#64 * sl * 8#64).toNat / 8 < dcs'.length)
    (hg1 : ((3#64 * sl + 1#64) * 8#64).toNat / 8 < dcs'.length)
    (hg2 : ((3#64 * sl + 2#64) * 8#64).toNat / 8 < dcs'.length)
    (hnode : NodeOk ws' y)
    (hy : y < nOf cx')
    (hvl0 : (ctxsVl Ks).length = v.toNat)
    (hvm : VsMem vss' (DCf.run Ks (.pend y)).vl)
    (hok1 : (DCf.run Ks (.pend y)).Ok hs1 ws' p.toNat s.toNat)
    (hret : ∀ (V : BitVec 64) (hs2 : RxCtx) (ws2 hts2 tbs2 dcs2 vs2 : List (BitVec 64))
        (m2 : Mem 64), Inv hs2 ws2 hts2 → Grows hs1 ws' hs2 ws2 → tbs2.length = tbs.length →
        dcs2.length = dcs.length → CacheOk ws2 (nOf hs2) dcs2 → Cor hs2 ws2 p.toNat y V.toNat → vs2
        = vss'.set v.toNat V → (Eq (hs2.At c) ⋆ (array64 cx.ar ws2 ⋆
        (array64 cx.ht hts2 ⋆ (array64 cx.tb tbs2 ⋆ (array64 cx.dc dcs2 ⋆
        (array64 cx.fs fss' ⋆ (array64 cx.vs vs2 ⋆ R))))))) m2 → J (f - 1#64, v + 1#64, ()) m2)
    (hexp : ∀ (c0 : Nat) (rest : List Nat) (fssN : List (BitVec 64)) (F : BitVec 64) (m2 : Mem 64),
        kids ws' y = c0 :: rest → FsMem fssN (ctxsFr Ks ++ (y, 1) :: rest.reverse.map
        (fun r => (r, 0)) ++ [(c0, 0)]) → fssN.length = fss.length → F.toNat = (ctxsFr Ks).length +
        2 + rest.length → (Eq (hs1.At c) ⋆ (array64 cx.ar ws' ⋆
        (array64 cx.ht hts' ⋆ (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆
        (array64 cx.fs fssN ⋆ (array64 cx.vs vss' ⋆ R))))))) m2 → J (F, v, ()) m2)
    (htK : wd ws' (4 * y) = 5) {J' : Cont [i64, i64]} :
    wp Γ Q X (Blocks.get (fragP0B (c, s, p, ()) cx.ar cx.fs cx.vs (J, ()) tw aw bw (J', ())) .here
        (f, v, ())) m1 := by
  unfold fragP0B
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hK : tw = 5#64 := by apply BitVec.eq_of_toNat_eq; rw [ht0, htK]; rfl
        have hab := hnode.bin
        have hun := hnode.un
        subst hK
        have hk : kids ws' y = [aw.toNat, bw.toNat] := by
          have h5 : wd ws' (4 * y) = 5 := by rw [← ht0]; rfl
          rw [ha0, hb0]; simp [kids, h5]
        sym =>
          fsteps
          tactic =>
            refine hexp aw.toNat [bw.toNat] _ (f + 1#64 + 1#64) _ hk ?_ ?_
                (by simp only [List.length_cons, List.length_nil]; bv_omega) ‹_›
            · subst_vars
              exact FsMem.expand2 _ _ hfm (by omega) (by bv_omega) (by bv_omega) (by bv_omega)
                  (by bv_omega) (by bv_omega)
            · subst_vars; simp only [List.length_set]; exact hfl'


theorem p0_expand6 {Γ : Env}
    {y : Nat}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    (hinv : Inv cx ws hts)
    (htbl : tbs.length = tcapOf cx)
    (hdcl : dcs.length = 3 * (cmaskOf cx + 1))
    (hfsl : fss.length = 2 * kcapOf cx)
    (hvsl : vss.length = kcapOf cx)
    (hsn : s.toNat < nOf cx)
    {J : Cont [i64, i64]} {cx' : RxCtx} {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)}
        {Ks : List DCtx}
    {f v : BitVec 64}
    (hinv' : Inv cx' ws' hts')
    (hg : Grows cx ws cx' ws')
    (htl' : tbs'.length = tbs.length)
    (hdl' : dcs'.length = dcs.length)
    (hfl' : fss'.length = fss.length)
    (hvl' : vss'.length = vss.length)
    (hco' : CacheOk ws' (nOf cx') dcs')
    (hwl' : ws'.length = 4 * capOf cx')
    (hcap' : capOf cx' < 2 ^ 40)
    (hncap' : nOf cx' ≤ capOf cx')
    (hkc' : kcapOf cx' = kcapOf cx)
    (hcc' : cmaskOf cx' = cmaskOf cx)
    (hkl : kcapOf cx < 2 ^ 40)
    (hcl : cmaskOf cx < 2 ^ 40)
    (hfsl' : fss'.length = 2 * cx.h.kcap.toNat)
    (hvsl' : vss'.length = cx.h.kcap.toNat)
    (hdcl' : dcs'.length = 3 * (cx.h.cmask.toNat + 1))
    (hwl'' : ws'.length = 4 * cx'.h.cap.toNat)
    (hkk : cx'.h.kcap = cx.h.kcap)
    (hfrl : (ctxsFr Ks).length + (0 + 1) = f.toNat)
    (hfk : f.toNat ≤ kcapOf cx)
    (hvk : v.toNat ≤ kcapOf cx)
    (hfm : FsMem fss' (ctxsFr Ks ++ [(y, 0)]))
    (htop : wd fss' (2 * (ctxsFr Ks).length) = (y, 0).fst ∧ wd fss' (2 * (ctxsFr Ks).length + 1)
        = (y, 0).snd)
    {m1 : Mem 64} {hs1 : RxCtx}
    (hm1 : (Eq (hs1.At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
        (array64 cx.vs vss' ⋆ R))))))) m1)
    (hi1' : Inv hs1 ws' hts')
    (hg1' : Grows cx' ws' hs1 ws')
    (hn1 : nOf hs1 = nOf cx')
    (ho1 : oomOf hs1 = oomOf cx')
    (hgA1 : Grows cx ws hs1 ws')
    (har1 : hs1.ar = cx.ar)
    (hht1 : hs1.ht = cx.ht)
    (htb1 : hs1.tb = cx.tb)
    (hkc2 : f.toNat + 2 ≤ kcapOf cx)
    (hvc2 : v.toNat + 1 ≤ kcapOf cx)
    {xw tw aw bw sl : BitVec 64}
    (hX : xw.toNat = y)
    (hxn : xw.toNat < 2 ^ 40)
    (hxl : 4 * xw.toNat + 3 < ws'.length)
    (ht0 : tw.toNat = wd ws' (4 * y))
    (ha0 : aw.toNat = wd ws' (4 * y + 1))
    (hb0 : bw.toNat = wd ws' (4 * y + 2))
    (hslot : sl.toNat ≤ cmaskOf cx)
    (hg0 : (3#64 * sl * 8#64).toNat / 8 < dcs'.length)
    (hg1 : ((3#64 * sl + 1#64) * 8#64).toNat / 8 < dcs'.length)
    (hg2 : ((3#64 * sl + 2#64) * 8#64).toNat / 8 < dcs'.length)
    (hnode : NodeOk ws' y)
    (hy : y < nOf cx')
    (hvl0 : (ctxsVl Ks).length = v.toNat)
    (hvm : VsMem vss' (DCf.run Ks (.pend y)).vl)
    (hok1 : (DCf.run Ks (.pend y)).Ok hs1 ws' p.toNat s.toNat)
    (hret : ∀ (V : BitVec 64) (hs2 : RxCtx) (ws2 hts2 tbs2 dcs2 vs2 : List (BitVec 64))
        (m2 : Mem 64), Inv hs2 ws2 hts2 → Grows hs1 ws' hs2 ws2 → tbs2.length = tbs.length →
        dcs2.length = dcs.length → CacheOk ws2 (nOf hs2) dcs2 → Cor hs2 ws2 p.toNat y V.toNat → vs2
        = vss'.set v.toNat V → (Eq (hs2.At c) ⋆ (array64 cx.ar ws2 ⋆
        (array64 cx.ht hts2 ⋆ (array64 cx.tb tbs2 ⋆ (array64 cx.dc dcs2 ⋆
        (array64 cx.fs fss' ⋆ (array64 cx.vs vs2 ⋆ R))))))) m2 → J (f - 1#64, v + 1#64, ()) m2)
    (hexp : ∀ (c0 : Nat) (rest : List Nat) (fssN : List (BitVec 64)) (F : BitVec 64) (m2 : Mem 64),
        kids ws' y = c0 :: rest → FsMem fssN (ctxsFr Ks ++ (y, 1) :: rest.reverse.map
        (fun r => (r, 0)) ++ [(c0, 0)]) → fssN.length = fss.length → F.toNat = (ctxsFr Ks).length +
        2 + rest.length → (Eq (hs1.At c) ⋆ (array64 cx.ar ws' ⋆
        (array64 cx.ht hts' ⋆ (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆
        (array64 cx.fs fssN ⋆ (array64 cx.vs vss' ⋆ R))))))) m2 → J (F, v, ()) m2)
    (htK : wd ws' (4 * y) = 6) {J' : Cont [i64, i64]} :
    wp Γ Q X (Blocks.get (fragP0B (c, s, p, ()) cx.ar cx.fs cx.vs (J, ()) tw aw bw (J', ())) .here
        (f, v, ())) m1 := by
  unfold fragP0B
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hK : tw = 6#64 := by apply BitVec.eq_of_toNat_eq; rw [ht0, htK]; rfl
        have hab := hnode.bin
        have hun := hnode.un
        subst hK
        have hk : kids ws' y = [aw.toNat] := by
          have h6 : wd ws' (4 * y) = 6 := by rw [← ht0]; rfl
          rw [ha0]; simp [kids, h6]
        sym =>
          fsteps
          tactic =>
            refine hexp aw.toNat [] _ (f + 1#64) _ hk ?_ ?_
                (by simp only [List.length_nil]; bv_omega) ‹_›
            · subst_vars
              exact FsMem.expand1 _ hfm (by omega) (by bv_omega) (by bv_omega) (by bv_omega)
            · subst_vars; simp only [List.length_set]; exact hfl'


theorem p0_expand7 {Γ : Env}
    {y : Nat}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    (hinv : Inv cx ws hts)
    (htbl : tbs.length = tcapOf cx)
    (hdcl : dcs.length = 3 * (cmaskOf cx + 1))
    (hfsl : fss.length = 2 * kcapOf cx)
    (hvsl : vss.length = kcapOf cx)
    (hsn : s.toNat < nOf cx)
    {J : Cont [i64, i64]} {cx' : RxCtx} {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)}
        {Ks : List DCtx}
    {f v : BitVec 64}
    (hinv' : Inv cx' ws' hts')
    (hg : Grows cx ws cx' ws')
    (htl' : tbs'.length = tbs.length)
    (hdl' : dcs'.length = dcs.length)
    (hfl' : fss'.length = fss.length)
    (hvl' : vss'.length = vss.length)
    (hco' : CacheOk ws' (nOf cx') dcs')
    (hwl' : ws'.length = 4 * capOf cx')
    (hcap' : capOf cx' < 2 ^ 40)
    (hncap' : nOf cx' ≤ capOf cx')
    (hkc' : kcapOf cx' = kcapOf cx)
    (hcc' : cmaskOf cx' = cmaskOf cx)
    (hkl : kcapOf cx < 2 ^ 40)
    (hcl : cmaskOf cx < 2 ^ 40)
    (hfsl' : fss'.length = 2 * cx.h.kcap.toNat)
    (hvsl' : vss'.length = cx.h.kcap.toNat)
    (hdcl' : dcs'.length = 3 * (cx.h.cmask.toNat + 1))
    (hwl'' : ws'.length = 4 * cx'.h.cap.toNat)
    (hkk : cx'.h.kcap = cx.h.kcap)
    (hfrl : (ctxsFr Ks).length + (0 + 1) = f.toNat)
    (hfk : f.toNat ≤ kcapOf cx)
    (hvk : v.toNat ≤ kcapOf cx)
    (hfm : FsMem fss' (ctxsFr Ks ++ [(y, 0)]))
    (htop : wd fss' (2 * (ctxsFr Ks).length) = (y, 0).fst ∧ wd fss' (2 * (ctxsFr Ks).length + 1)
        = (y, 0).snd)
    {m1 : Mem 64} {hs1 : RxCtx}
    (hm1 : (Eq (hs1.At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
        (array64 cx.vs vss' ⋆ R))))))) m1)
    (hi1' : Inv hs1 ws' hts')
    (hg1' : Grows cx' ws' hs1 ws')
    (hn1 : nOf hs1 = nOf cx')
    (ho1 : oomOf hs1 = oomOf cx')
    (hgA1 : Grows cx ws hs1 ws')
    (har1 : hs1.ar = cx.ar)
    (hht1 : hs1.ht = cx.ht)
    (htb1 : hs1.tb = cx.tb)
    (hkc2 : f.toNat + 2 ≤ kcapOf cx)
    (hvc2 : v.toNat + 1 ≤ kcapOf cx)
    {xw tw aw bw sl : BitVec 64}
    (hX : xw.toNat = y)
    (hxn : xw.toNat < 2 ^ 40)
    (hxl : 4 * xw.toNat + 3 < ws'.length)
    (ht0 : tw.toNat = wd ws' (4 * y))
    (ha0 : aw.toNat = wd ws' (4 * y + 1))
    (hb0 : bw.toNat = wd ws' (4 * y + 2))
    (hslot : sl.toNat ≤ cmaskOf cx)
    (hg0 : (3#64 * sl * 8#64).toNat / 8 < dcs'.length)
    (hg1 : ((3#64 * sl + 1#64) * 8#64).toNat / 8 < dcs'.length)
    (hg2 : ((3#64 * sl + 2#64) * 8#64).toNat / 8 < dcs'.length)
    (hnode : NodeOk ws' y)
    (hy : y < nOf cx')
    (hvl0 : (ctxsVl Ks).length = v.toNat)
    (hvm : VsMem vss' (DCf.run Ks (.pend y)).vl)
    (hok1 : (DCf.run Ks (.pend y)).Ok hs1 ws' p.toNat s.toNat)
    (hret : ∀ (V : BitVec 64) (hs2 : RxCtx) (ws2 hts2 tbs2 dcs2 vs2 : List (BitVec 64))
        (m2 : Mem 64), Inv hs2 ws2 hts2 → Grows hs1 ws' hs2 ws2 → tbs2.length = tbs.length →
        dcs2.length = dcs.length → CacheOk ws2 (nOf hs2) dcs2 → Cor hs2 ws2 p.toNat y V.toNat → vs2
        = vss'.set v.toNat V → (Eq (hs2.At c) ⋆ (array64 cx.ar ws2 ⋆
        (array64 cx.ht hts2 ⋆ (array64 cx.tb tbs2 ⋆ (array64 cx.dc dcs2 ⋆
        (array64 cx.fs fss' ⋆ (array64 cx.vs vs2 ⋆ R))))))) m2 → J (f - 1#64, v + 1#64, ()) m2)
    (hexp : ∀ (c0 : Nat) (rest : List Nat) (fssN : List (BitVec 64)) (F : BitVec 64) (m2 : Mem 64),
        kids ws' y = c0 :: rest → FsMem fssN (ctxsFr Ks ++ (y, 1) :: rest.reverse.map
        (fun r => (r, 0)) ++ [(c0, 0)]) → fssN.length = fss.length → F.toNat = (ctxsFr Ks).length +
        2 + rest.length → (Eq (hs1.At c) ⋆ (array64 cx.ar ws' ⋆
        (array64 cx.ht hts' ⋆ (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆
        (array64 cx.fs fssN ⋆ (array64 cx.vs vss' ⋆ R))))))) m2 → J (F, v, ()) m2)
    (htK : wd ws' (4 * y) = 7) {J' : Cont [i64, i64]} :
    wp Γ Q X (Blocks.get (fragP0B (c, s, p, ()) cx.ar cx.fs cx.vs (J, ()) tw aw bw (J', ())) .here
        (f, v, ())) m1 := by
  unfold fragP0B
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hK : tw = 7#64 := by apply BitVec.eq_of_toNat_eq; rw [ht0, htK]; rfl
        have hab := hnode.bin
        have hun := hnode.un
        subst hK
        have hk : kids ws' y = [aw.toNat] := by
          have h7 : wd ws' (4 * y) = 7 := by rw [← ht0]; rfl
          rw [ha0]; simp [kids, h7]
        sym =>
          fsteps
          tactic =>
            refine hexp aw.toNat [] _ (f + 1#64) _ hk ?_ ?_
                (by simp only [List.length_nil]; bv_omega) ‹_›
            · subst_vars
              exact FsMem.expand1 _ hfm (by omega) (by bv_omega) (by bv_omega) (by bv_omega)
            · subst_vars; simp only [List.length_set]; exact hfl'


theorem p0_entry {Γ : Env}
    {y : Nat}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    (hinv : Inv cx ws hts)
    (htbl : tbs.length = tcapOf cx)
    (hdcl : dcs.length = 3 * (cmaskOf cx + 1))
    (hfsl : fss.length = 2 * kcapOf cx)
    (hvsl : vss.length = kcapOf cx)
    (hsn : s.toNat < nOf cx)
    {J : Cont [i64, i64]} {cx' : RxCtx} {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)}
        {Ks : List DCtx}
    {fsp vsp : BitVec 64}
    (hinv' : Inv cx' ws' hts')
    (hg : Grows cx ws cx' ws')
    (htl' : tbs'.length = tbs.length)
    (hdl' : dcs'.length = dcs.length)
    (hfl' : fss'.length = fss.length)
    (hvl' : vss'.length = vss.length)
    (hco' : CacheOk ws' (nOf cx') dcs')
    (hwl' : ws'.length = 4 * capOf cx')
    (hcap' : capOf cx' < 2 ^ 40)
    (hncap' : nOf cx' ≤ capOf cx')
    (hkc' : kcapOf cx' = kcapOf cx)
    (hcc' : cmaskOf cx' = cmaskOf cx)
    (hkl : kcapOf cx < 2 ^ 40)
    (hcl : cmaskOf cx < 2 ^ 40)
    (hfsl' : fss'.length = 2 * cx.h.kcap.toNat)
    (hvsl' : vss'.length = cx.h.kcap.toNat)
    (hdcl' : dcs'.length = 3 * (cx.h.cmask.toNat + 1))
    (hwl'' : ws'.length = 4 * cx'.h.cap.toNat)
    (hkk : cx'.h.kcap = cx.h.kcap)
    (hfrl : (ctxsFr Ks).length + (0 + 1) = fsp.toNat)
    (hfk : fsp.toNat ≤ kcapOf cx)
    (hvk : vsp.toNat ≤ kcapOf cx)
    (hfm : FsMem fss' (ctxsFr Ks ++ [(y, 0)]))
    (htop : wd fss' (2 * (ctxsFr Ks).length) = (y, 0).fst ∧ wd fss' (2 * (ctxsFr Ks).length + 1)
        = (y, 0).snd)
    {m1 : Mem 64} {hs1 : RxCtx}
    (hm1 : (Eq (hs1.At c) ⋆ (array64 cx.ar ws' ⋆ (array64 cx.ht hts' ⋆
        (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆ (array64 cx.fs fss' ⋆
        (array64 cx.vs vss' ⋆ R))))))) m1)
    (hi1' : Inv hs1 ws' hts')
    (hg1' : Grows cx' ws' hs1 ws')
    (hn1 : nOf hs1 = nOf cx')
    (ho1 : oomOf hs1 = oomOf cx')
    (hgA1 : Grows cx ws hs1 ws')
    (har1 : hs1.ar = cx.ar)
    (hht1 : hs1.ht = cx.ht)
    (htb1 : hs1.tb = cx.tb)
    (hkc2 : fsp.toNat + 2 ≤ kcapOf cx)
    (hvc2 : vsp.toNat + 1 ≤ kcapOf cx)
    {xw tw aw bw sl : BitVec 64}
    (hX : xw.toNat = y)
    (hxn : xw.toNat < 2 ^ 40)
    (hxl : 4 * xw.toNat + 3 < ws'.length)
    (ht0 : tw.toNat = wd ws' (4 * y))
    (ha0 : aw.toNat = wd ws' (4 * y + 1))
    (hb0 : bw.toNat = wd ws' (4 * y + 2))
    (hslot : sl.toNat ≤ cmaskOf cx)
    (hg0 : (3#64 * sl * 8#64).toNat / 8 < dcs'.length)
    (hg1 : ((3#64 * sl + 1#64) * 8#64).toNat / 8 < dcs'.length)
    (hg2 : ((3#64 * sl + 2#64) * 8#64).toNat / 8 < dcs'.length)
    (hnode : NodeOk ws' y)
    (hy : y < nOf cx')
    (hvl0 : (ctxsVl Ks).length = vsp.toNat)
    (hvm : VsMem vss' (DCf.run Ks (.pend y)).vl)
    (hok1 : (DCf.run Ks (.pend y)).Ok hs1 ws' p.toNat s.toNat)
    (hret : ∀ (V : BitVec 64) (hs2 : RxCtx) (ws2 hts2 tbs2 dcs2 vs2 : List (BitVec 64))
        (m2 : Mem 64), Inv hs2 ws2 hts2 → Grows hs1 ws' hs2 ws2 → tbs2.length = tbs.length →
        dcs2.length = dcs.length → CacheOk ws2 (nOf hs2) dcs2 → Cor hs2 ws2 p.toNat y V.toNat → vs2
        = vss'.set vsp.toNat V → (Eq (hs2.At c) ⋆ (array64 cx.ar ws2 ⋆
        (array64 cx.ht hts2 ⋆ (array64 cx.tb tbs2 ⋆ (array64 cx.dc dcs2 ⋆
        (array64 cx.fs fss' ⋆ (array64 cx.vs vs2 ⋆ R))))))) m2 → J (fsp - 1#64, vsp + 1#64, ()) m2)
    (hexp : ∀ (c0 : Nat) (rest : List Nat) (fssN : List (BitVec 64)) (F : BitVec 64) (m2 : Mem 64),
        kids ws' y = c0 :: rest → FsMem fssN (ctxsFr Ks ++ (y, 1) :: rest.reverse.map
        (fun r => (r, 0)) ++ [(c0, 0)]) → fssN.length = fss.length → F.toNat = (ctxsFr Ks).length +
        2 + rest.length → (Eq (hs1.At c) ⋆ (array64 cx.ar ws' ⋆
        (array64 cx.ht hts' ⋆ (array64 cx.tb tbs' ⋆ (array64 cx.dc dcs' ⋆
        (array64 cx.fs fssN ⋆ (array64 cx.vs vss' ⋆ R))))))) m2 → J (F, vsp, ()) m2)
    {J' : Cont [i64, i64]}
    (hJ : ∀ (xs : Tup Val [i64, i64]) (m : Mem 64),
      (match xs with | (f, v, ()) => m = m1 ∧ f = fsp ∧ v = vsp) → J' xs m) :
    wp Γ Q X (fragP0K (c, s, p, ()) cx.dc cx.vs (J, ()) (fsp, vsp, ()) xw (sl, ())
        (J', ())) m1 := by
  unfold fragP0K
  sym =>
    fsteps
    · tactic =>
        rename_i hkey m2 vs2 hvs2 hvs2l hm2
        have hj : 3 * sl.toNat + 2 < dcs'.length := by rw [hdl', hdcl]; omega
        have k1 := congrArg BitVec.toNat hkey
        simp only [toNat_getElem, BitVec.toNat_add] at k1
        rw [wd_idx dcs' _ (3 * sl.toNat) ?_] at k1
        rotate_left
        · omega
        have k2 := congrArg BitVec.toNat hc
        simp only [toNat_getElem] at k2
        rw [wd_idx dcs' _ (3 * sl.toNat + 1) ?_] at k2
        rotate_left
        · omega
        have hv := cache_hit (hs := hs1) (x := y) hco' hj
          (by rw [k1, hX]; show (y + (1 : BitVec 64).toNat) % 2 ^ 64 = y + 1
              rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega) k2 hn1
        rw [← wd_idx dcs' (((3#64 * sl + 2#64) * 8#64).toNat / 8) (3 * sl.toNat + 2)
          (by bv_omega), ← toNat_getElem _ _ hg2] at hv
        exact hret _ hs1 ws' hts' tbs' dcs' vs2 m2 hi1' (Grows.refl _ _) htl' hdl'
          (CacheOk.grow hg1' hco') hv (by rw [hvs2]; congr 1; bv_omega) hm2
    · tactic => exact ⟨rfl, rfl, rfl⟩
    · tactic => exact ⟨rfl, rfl, rfl⟩

end
end Iter

end Deriv

end RegexC0
