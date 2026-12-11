module

public import RegexC0.Specs
import RegexC0.Lemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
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

/-! ## Phase-0 cases

`p0_*` prove the phase-0 code after the cache check (`p0_entry`: the check itself, including a cache
hit), taking the bundled state `(S : SplitCtx ...)` and phase-0 continuations `(P : P0Cont ...)`. -/

section Iter
public section
set_option linter.unusedVariables false

theorem p0_leaf {Γ : Env} {y : Nat}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    {J : Cont [i64, i64]} {cx' hs1 : RxCtx}
    {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)} {Ks : List DCtx}
    {f v xw tw aw bw sl : BitVec 64} {m1 : Mem 64}
    (S : SplitCtx c s p cx ws hts tbs dcs fss vss R cx' hs1 ws' hts' tbs' dcs' fss' vss' Ks
      f v xw tw aw bw sl y 0 m1)
    (P : P0Cont c s p cx ws tbs dcs fss vss R J hs1 ws' hts' tbs' dcs' fss' vss' Ks f v y)
    (htK : wd ws' (4 * y) ≤ 2) {J' : Cont [i64, i64]} :
    wp Γ Q X (Blocks.get (fragP0B (c, s, p, ()) cx.ar cx.fs cx.vs (J, ()) tw aw bw (J', ()))
      .here (f, v, ())) m1 := by
  obtain ⟨hinv, htbl, hdcl, hfsl, hvsl, hsn, hinv', hg, htl', hdl', hfl', hvl', hco', hwl',
    hcap', hncap', hkc', hcc', hkl, hcl, hfsl', hvsl', hdcl', hwl'', hkk, hfrl, hfk, hvk, hfm,
    htop, hm1, hi1', hg1', hn1, ho1, hgA1, har1, hht1, htb1, hkc2, hvc2, hX, hxn, hxl, ht0, ha0,
    hb0, hslot, hg0, hg1, hg2, hnode, hy⟩ := S
  obtain ⟨hvl0, hvm, hok1, hret, hexp⟩ := P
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

theorem p0_expand3 {Γ : Env} {y : Nat}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    {J : Cont [i64, i64]} {cx' hs1 : RxCtx}
    {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)} {Ks : List DCtx}
    {f v xw tw aw bw sl : BitVec 64} {m1 : Mem 64}
    (S : SplitCtx c s p cx ws hts tbs dcs fss vss R cx' hs1 ws' hts' tbs' dcs' fss' vss' Ks
      f v xw tw aw bw sl y 0 m1)
    (P : P0Cont c s p cx ws tbs dcs fss vss R J hs1 ws' hts' tbs' dcs' fss' vss' Ks f v y)
    (htK : wd ws' (4 * y) = 3) {J' : Cont [i64, i64]} :
    wp Γ Q X (Blocks.get (fragP0B (c, s, p, ()) cx.ar cx.fs cx.vs (J, ()) tw aw bw (J', ()))
      .here (f, v, ())) m1 := by
  obtain ⟨hinv, htbl, hdcl, hfsl, hvsl, hsn, hinv', hg, htl', hdl', hfl', hvl', hco', hwl',
    hcap', hncap', hkc', hcc', hkl, hcl, hfsl', hvsl', hdcl', hwl'', hkk, hfrl, hfk, hvk, hfm,
    htop, hm1, hi1', hg1', hn1, ho1, hgA1, har1, hht1, htb1, hkc2, hvc2, hX, hxn, hxl, ht0, ha0,
    hb0, hslot, hg0, hg1, hg2, hnode, hy⟩ := S
  obtain ⟨hvl0, hvm, hok1, hret, hexp⟩ := P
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

theorem p0_expand45 {Γ : Env} {y : Nat}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    {J : Cont [i64, i64]} {cx' hs1 : RxCtx}
    {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)} {Ks : List DCtx}
    {f v xw tw aw bw sl : BitVec 64} {m1 : Mem 64}
    (S : SplitCtx c s p cx ws hts tbs dcs fss vss R cx' hs1 ws' hts' tbs' dcs' fss' vss' Ks
      f v xw tw aw bw sl y 0 m1)
    (P : P0Cont c s p cx ws tbs dcs fss vss R J hs1 ws' hts' tbs' dcs' fss' vss' Ks f v y)
    (htK : wd ws' (4 * y) = 4 ∨ wd ws' (4 * y) = 5) {J' : Cont [i64, i64]} :
    wp Γ Q X (Blocks.get (fragP0B (c, s, p, ()) cx.ar cx.fs cx.vs (J, ()) tw aw bw (J', ()))
      .here (f, v, ())) m1 := by
  obtain ⟨hinv, htbl, hdcl, hfsl, hvsl, hsn, hinv', hg, htl', hdl', hfl', hvl', hco', hwl',
    hcap', hncap', hkc', hcc', hkl, hcl, hfsl', hvsl', hdcl', hwl'', hkk, hfrl, hfk, hvk, hfm,
    htop, hm1, hi1', hg1', hn1, ho1, hgA1, har1, hht1, htb1, hkc2, hvc2, hX, hxn, hxl, ht0, ha0,
    hb0, hslot, hg0, hg1, hg2, hnode, hy⟩ := S
  obtain ⟨hvl0, hvm, hok1, hret, hexp⟩ := P
  unfold fragP0B
  rcases htK with htK | htK
  · sym =>
      fsteps_nogrp
      · ftactic =>
          have hK : tw = 4#64 := by apply BitVec.eq_of_toNat_eq; rw [ht0, htK]; rfl
          have hab := hnode.bin; have hun := hnode.un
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
  · sym =>
      fsteps_nogrp
      · ftactic =>
          have hK : tw = 5#64 := by apply BitVec.eq_of_toNat_eq; rw [ht0, htK]; rfl
          have hab := hnode.bin; have hun := hnode.un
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

theorem p0_expand67 {Γ : Env} {y : Nat}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    {J : Cont [i64, i64]} {cx' hs1 : RxCtx}
    {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)} {Ks : List DCtx}
    {f v xw tw aw bw sl : BitVec 64} {m1 : Mem 64}
    (S : SplitCtx c s p cx ws hts tbs dcs fss vss R cx' hs1 ws' hts' tbs' dcs' fss' vss' Ks
      f v xw tw aw bw sl y 0 m1)
    (P : P0Cont c s p cx ws tbs dcs fss vss R J hs1 ws' hts' tbs' dcs' fss' vss' Ks f v y)
    (htK : wd ws' (4 * y) = 6 ∨ wd ws' (4 * y) = 7) {J' : Cont [i64, i64]} :
    wp Γ Q X (Blocks.get (fragP0B (c, s, p, ()) cx.ar cx.fs cx.vs (J, ()) tw aw bw (J', ()))
      .here (f, v, ())) m1 := by
  obtain ⟨hinv, htbl, hdcl, hfsl, hvsl, hsn, hinv', hg, htl', hdl', hfl', hvl', hco', hwl',
    hcap', hncap', hkc', hcc', hkl, hcl, hfsl', hvsl', hdcl', hwl'', hkk, hfrl, hfk, hvk, hfm,
    htop, hm1, hi1', hg1', hn1, ho1, hgA1, har1, hht1, htb1, hkc2, hvc2, hX, hxn, hxl, ht0, ha0,
    hb0, hslot, hg0, hg1, hg2, hnode, hy⟩ := S
  obtain ⟨hvl0, hvm, hok1, hret, hexp⟩ := P
  unfold fragP0B
  rcases htK with htK | htK
  · sym =>
      fsteps_nogrp
      · ftactic =>
          have hK : tw = 6#64 := by apply BitVec.eq_of_toNat_eq; rw [ht0, htK]; rfl
          have hab := hnode.bin; have hun := hnode.un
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
  · sym =>
      fsteps_nogrp
      · ftactic =>
          have hK : tw = 7#64 := by apply BitVec.eq_of_toNat_eq; rw [ht0, htK]; rfl
          have hab := hnode.bin; have hun := hnode.un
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

theorem p0_entry {Γ : Env} {y : Nat}
    {Q : Post [i64]} {X : XPost} {c s p : BitVec 64} {cx : RxCtx}
    {ws hts tbs dcs fss vss : List (BitVec 64)} {R : Mem 64 → Prop}
    {J : Cont [i64, i64]} {cx' hs1 : RxCtx}
    {ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)} {Ks : List DCtx}
    {fsp vsp xw tw aw bw sl : BitVec 64} {m1 : Mem 64}
    (S : SplitCtx c s p cx ws hts tbs dcs fss vss R cx' hs1 ws' hts' tbs' dcs' fss' vss' Ks
      fsp vsp xw tw aw bw sl y 0 m1)
    (P : P0Cont c s p cx ws tbs dcs fss vss R J hs1 ws' hts' tbs' dcs' fss' vss' Ks fsp vsp y)
    {J' : Cont [i64, i64]}
    (hJ : ∀ (xs : Tup Val [i64, i64]) (m : Mem 64),
      (match xs with | (f, v, ()) => m = m1 ∧ f = fsp ∧ v = vsp) → J' xs m) :
    wp Γ Q X (fragP0K (c, s, p, ()) cx.dc cx.vs (J, ()) (fsp, vsp, ()) xw (sl, ())
      (J', ())) m1 := by
  obtain ⟨hinv, htbl, hdcl, hfsl, hvsl, hsn, hinv', hg, htl', hdl', hfl', hvl', hco', hwl',
    hcap', hncap', hkc', hcc', hkl, hcl, hfsl', hvsl', hdcl', hwl'', hkk, hfrl, hfk, hvk, hfm,
    htop, hm1, hi1', hg1', hn1, ho1, hgA1, har1, hht1, htb1, hkc2, hvc2, hX, hxn, hxl, ht0, ha0,
    hb0, hslot, hg0, hg1, hg2, hnode, hy⟩ := S
  obtain ⟨hvl0, hvm, hok1, hret, hexp⟩ := P
  unfold fragP0K
  sym =>
    fsteps
    · tactic =>
        rename_i hkey m2 vs2 hvs2 hvs2l hm2
        have hj : 3 * sl.toNat + 2 < dcs'.length := by rw [hdl', hdcl]; omega
        have k1 := congrArg BitVec.toNat hkey
        simp only [toNat_getElem, BitVec.toNat_add] at k1
        rw [wd_idx dcs' _ (3 * sl.toNat) (by omega)] at k1
        have k2 := congrArg BitVec.toNat hc
        simp only [toNat_getElem] at k2
        rw [wd_idx dcs' _ (3 * sl.toNat + 1) (by omega)] at k2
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
