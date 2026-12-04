module

public import RegexC0.Specs
import RegexC0.Lemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# `RegexC0.Proofs.Distrib`: `rx_catd` and `rx_interd` satisfy their contracts
-/

set_option autoImplicit false
set_option framecalc.check true

namespace RegexC0

open Std LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 RegexSpec
open scoped LeanQbe.T.FC

/-! ## Reading node words

`fsteps` leaves the words `ar[4p]`, `ar[4p+1]`, `ar[4p+2]` of the current arena `ws'` as `getElem`s
at byte-offset arithmetic. For an old node `p` they are the words of the original arena `ws`. -/

private theorem rd_of {cx cx' : RxCtx} {ws ws' : List (BitVec 64)}
    (hg : Grows cx ws cx' ws') {i e : Nat}
    (hi : i < 4 * nOf cx) (he : e = i) (h : e < ws'.length) : ws'[e] = ws.getD i 0#64 := by
  subst he
  rw [← hg.ext e hi]; simp [List.getD_eq_getElem?_getD, h]

private theorem rd0 {cx cx' : RxCtx} {ws ws' : List (BitVec 64)} (hg : Grows cx ws cx' ws')
    {p : BitVec 64}
    (hp : p.toNat < nOf cx) (hn : nOf cx < 2 ^ 40) (h) :
    ws'[4 % 2 ^ 64 * p.toNat % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'h = ws.getD (4 * p.toNat) 0#64 :=
  rd_of hg (by omega) (by omega) h

private theorem rd1 {cx cx' : RxCtx} {ws ws' : List (BitVec 64)} (hg : Grows cx ws cx' ws')
    {p : BitVec 64}
    (hp : p.toNat < nOf cx) (hn : nOf cx < 2 ^ 40) (h) :
    ws'[((4#64 * p + 1#64) * 8#64).toNat / 8]'h = ws.getD (4 * p.toNat + 1) 0#64 :=
  rd_of hg (by omega) (by bv_omega) h

private theorem rd2 {cx cx' : RxCtx} {ws ws' : List (BitVec 64)} (hg : Grows cx ws cx' ws')
    {p : BitVec 64}
    (hp : p.toNat < nOf cx) (hn : nOf cx < 2 ^ 40) (h) :
    ws'[((4#64 * p + 2#64) * 8#64).toNat / 8]'h = ws.getD (4 * p.toNat + 2) 0#64 :=
  rd_of hg (by omega) (by bv_omega) h

/-- An alt node `p` of the arena: its children are below it and it denotes their union. -/
private theorem alt_node {ws : List (BitVec 64)} {n cap : Nat} (ha : ArenaOk ws n cap) {p : Nat}
    (hp : p < n) (ht : ws.getD (4 * p) 0#64 = 4#64) :
    (ws.getD (4 * p + 1) 0#64).toNat < p ∧ (ws.getD (4 * p + 2) 0#64).toNat < p ∧
      den ws p = .alt (den ws (ws.getD (4 * p + 1) 0#64).toNat)
        (den ws (ws.getD (4 * p + 2) 0#64).toNat) := by
  have hok := ha.nodes p hp
  have ht' : wd ws (4 * p) = 4 := by simp only [wd, ht]; rfl
  have hb := hok.bin (by omega)
  refine ⟨hb.1, hb.2, ?_⟩
  rw [den_of_record ws p hok, ht']; rfl

/-! ## The distributivity steps -/

private theorem step_cat_alt {T X A C B K : RE} (hT : T.Equiv (.alt X (.cat (.alt A C) B)))
    (hK : K.Equiv (.alt X (.cat A B))) : T.Equiv (.alt K (.cat C B)) :=
  hT.trans <| (RE.Equiv.alt (RE.Equiv.refl _) (cat_alt_left A C B)).trans <|
    (alt_assoc _ _ _).symm.trans (RE.Equiv.alt hK.symm (RE.Equiv.refl _))

private theorem step_last {T X Y K : RE} (hT : T.Equiv (.alt X Y)) (hK : K.Equiv (.alt X Y)) :
    T.Equiv K :=
  hT.trans hK.symm

private theorem ite0 {α : Sort _} (a b : α) : (if (0#64 : BitVec 64) = 0#64 then a else b) = a := by
  simp

private theorem ite1 {α : Sort _} (a b : α) : (if (1#64 : BitVec 64) = 0#64 then a else b) = b := by
  simp

/-- Once `oom` is clear at the end of a chain of calls, it was clear all along. -/
private theorem oom_clear {cx cx' : RxCtx} {ws ws' : List (BitVec 64)} (hg : Grows cx ws cx' ws')
    (h : oomOf cx' = 0) : oomOf cx = 0 :=
  Classical.byContradiction fun hne => hg.oom hne h

/-- The loop invariant of `rx_catd`, on top of `Inv`/`Grows`/memory. -/
private def CatdI (ws : List (BitVec 64)) (u b acc p done : BitVec 64) (cx' : RxCtx)
    (ws' : List (BitVec 64)) :
    Prop :=
  oomOf cx' = 0 → (RE.cat (den ws u.toNat) (den ws b.toNat)).Equiv
    (if done = 0#64 then RE.alt (den ws' acc.toNat) (RE.cat (den ws p.toNat) (den ws b.toNat))
     else den ws' acc.toNat)

public theorem rx_catd_wp (Γ : Env) (hAc : Γ.Has "rx_ac" acSpec) (hCat : Γ.Has "rx_cat" catSpec) :
    ∀ xs m Q X, catdSpec xs m Q X → Func.wp Γ rx_catd_body xs m Q X := by
  rintro ⟨c, u, b, ⟨⟩⟩ mem Q X ⟨cx, ws, hts, tbs, R, hinv, htb, hu, hb, hm, hQ⟩
  unfold Func.wp rx_catd_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (acc, p, done, ()) ml => ∃ (cx' : RxCtx) (ws' hts' tbs' : List (BitVec 64)),
          Inv cx' ws' hts' ∧ Grows cx ws cx' ws' ∧ tbs'.length = tbs.length ∧
          acc.toNat < nOf cx' ∧ p.toNat < nOf cx ∧ CatdI ws u b acc p done cx' ws' ∧
          ctxMem c cx' ws' hts' (array64 cx'.tb tbs' ⋆ R) ml)
        (fun (_, p, done, ()) _ => 2 * p.toNat + (if done = 0#64 then 1 else 0))
        (fun J hJ => ?_) (fun J (acc, p, done, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨cx, ws, hts, tbs, hinv, Grows.refl _ _, rfl, by
              change 0 < nOf cx; have := hinv.arena.two_le; omega, hu, fun _ => by
                show (RE.cat (den ws u.toNat) (den ws b.toNat)).Equiv
                  (if (0#64 : BitVec 64) = 0#64 then
                    RE.alt (den ws (0#64 : BitVec 64).toNat)
                        (RE.cat (den ws u.toNat) (den ws b.toNat))
                   else den ws (0#64 : BitVec 64).toNat)
                rw [ite0, BitVec.toNat_ofNat, Nat.zero_mod, den_zero hinv.arena]
                exact (alt_empty_left _).symm, hm⟩
      · obtain ⟨cx', ws', hts', tbs', hinv', hgr, htbl, hacc, hp, hI, hml⟩ := hi
        have hwl := hinv'.arena.len
        have htl := hinv'.htlen
        have hnc := hinv'.arena.le_cap
        have hc40 := hinv'.arena.cap_lt
        have hnn := hgr.n_le
        have hp4 : 4 * p.toNat + 3 < ws'.length := by omega
        rw [← hgr.ar]
        have hn40 : nOf cx < 2 ^ 40 := by
          have := hinv.arena.le_cap; have := hinv.arena.cap_lt; omega
        sym =>
          fsteps
          · ftactic =>
              simp only [Blocks.get_here]
              rename_i hd0
              obtain rfl : done = 0#64 := hd0
              have ht4 := hc
              simp only [rd0 hgr hp hn40] at ht4
              simp only [rd1 hgr hp hn40, rd2 hgr hp hn40]
              obtain ⟨hpa, hpc, hden⟩ := alt_node hinv.arena hp ht4
              refine wp_call_of_spec _ _ (hCat _ _ _ _ ⟨cx', ws', hts', array64 cx'.tb
                  tbs' ⋆ R, hinv',
                Nat.lt_of_lt_of_le (Nat.lt_trans hpa hp) hnn, Nat.lt_of_lt_of_le hb hnn, hml, ?_⟩)
              intro k1 cx1 ws1 hts1 m1 hinv1 hgr1 hk1 hden1 hm1
              refine wp_call_of_spec _ _ (hAc _ _ _ _ ⟨cx1, ws1, hts1, tbs', R, hinv1,
                by rw [hgr1.tcapOf, hgr.tcapOf, htbl, htb], Or.inl rfl, Nat.lt_of_lt_of_le hacc
                    hgr1.n_le, hk1, by rw [hgr1.tb]; exact hm1, ?_⟩)
              intro k2 cx2 ws2 hts2 tbs2 m2 hinv2 hgr2 htb2 hk2 hden2 hm2
              refine ih (k2, ws.getD (4 * p.toNat + 2) 0#64, 0#64, ()) m2 ?_ ?_
              · show 2 * (ws.getD (4 * p.toNat + 2) 0#64).toNat +
                    (if (0#64 : BitVec 64) = 0#64 then 1 else 0)
                  < 2 * p.toNat + (if (0#64 : BitVec 64) = 0#64 then 1 else 0)
                rw [ite0]; omega
              · refine ⟨cx2, ws2, hts2, tbs2, hinv2, hgr.trans (hgr1.trans hgr2),
                    htb2.trans htbl, hk2,
                  by omega, fun hoom => ?_, hm2⟩
                have hoom1 := oom_clear hgr2 hoom
                have hoom' := oom_clear hgr1 hoom1
                have hT := hI hoom'
                simp only [hden] at hT ⊢
                have h2 : (den ws2 k2.toNat).Equiv (.alt (den ws1 acc.toNat) (den ws1 k1.toNat)) :=
                  hden2 hoom
                have h1 : (den ws1 k1.toNat).Equiv
                    (.cat (den ws' (ws.getD (4 * p.toNat + 1) 0#64).toNat) (den ws' b.toNat)) :=
                  hden1 hoom1
                rw [hgr1.den hacc] at h2
                rw [hgr.den (by omega), hgr.den hb] at h1
                exact step_cat_alt hT (h2.trans (RE.Equiv.alt (RE.Equiv.refl _) h1))
          · ftactic =>
              simp only [Blocks.get_here]
              rename_i hd0
              obtain rfl : done = 0#64 := hd0
              refine wp_call_of_spec _ _ (hCat _ _ _ _ ⟨cx', ws', hts', array64 cx'.tb
                  tbs' ⋆ R, hinv',
                Nat.lt_of_lt_of_le hp hnn, Nat.lt_of_lt_of_le hb hnn, hml, ?_⟩)
              intro k1 cx1 ws1 hts1 m1 hinv1 hgr1 hk1 hden1 hm1
              refine wp_call_of_spec _ _ (hAc _ _ _ _ ⟨cx1, ws1, hts1, tbs', R, hinv1,
                by rw [hgr1.tcapOf, hgr.tcapOf, htbl, htb], Or.inl rfl, Nat.lt_of_lt_of_le hacc
                    hgr1.n_le, hk1, by rw [hgr1.tb]; exact hm1, ?_⟩)
              intro k2 cx2 ws2 hts2 tbs2 m2 hinv2 hgr2 htb2 hk2 hden2 hm2
              refine ih (k2, p, 1#64, ()) m2 ?_ ?_
              · show 2 * p.toNat + (if (1#64 : BitVec 64) = 0#64 then 1 else 0)
                  < 2 * p.toNat + (if (0#64 : BitVec 64) = 0#64 then 1 else 0)
                rw [ite0, ite1]; omega
              · refine ⟨cx2, ws2, hts2, tbs2, hinv2, hgr.trans (hgr1.trans hgr2),
                    htb2.trans htbl, hk2,
                  hp, fun hoom => ?_, hm2⟩
                have hoom1 := oom_clear hgr2 hoom
                have hoom' := oom_clear hgr1 hoom1
                have hT := hI hoom'
                simp only [ite1] at hT ⊢
                have h2 : (den ws2 k2.toNat).Equiv (.alt (den ws1 acc.toNat) (den ws1 k1.toNat)) :=
                  hden2 hoom
                have h1 : (den ws1 k1.toNat).Equiv (.cat (den ws' p.toNat) (den ws' b.toNat)) :=
                  hden1 hoom1
                rw [hgr1.den hacc] at h2
                rw [hgr.den hp, hgr.den hb] at h1
                exact step_last hT (h2.trans (RE.Equiv.alt (RE.Equiv.refl _) h1))
          · tactic =>
              exact hQ acc cx' ws' hts' tbs' ml hinv' hgr htbl hacc (fun hoom => by
                have hT := hI hoom
                rw [ite_eq_right (show ¬done = 0#64 from hc)] at hT
                exact hT.symm) hml

/-- `if d = 0 then K | Z else K`: what is left once the element `K` is accounted for, with the rest
`Z` of the spine still to go unless `d` says the walk is done. -/
private def Ext (d : BitVec 64) (K Z : RE) : RE := if d = 0#64 then RE.alt K Z else K

private theorem Ext_zero (K Z : RE) : Ext 0#64 K Z = .alt K Z := by simp [Ext]

private theorem Ext_ne {d : BitVec 64} (h : d ≠ 0#64) (K Z : RE) : Ext d K Z = K := by
  simp [Ext, h]

private theorem Ext_congr {d : BitVec 64} {K K' : RE} (Z : RE) (h : K.Equiv K') :
    (Ext d K Z).Equiv (Ext d K' Z) := by
  unfold Ext; split
  · exact RE.Equiv.alt h (RE.Equiv.refl _)
  · exact h

private theorem one_ne_zero64 : (1#64 : BitVec 64) ≠ 0#64 := by decide

/-- Splitting an alt element off the spine of `u` (outer loop of `rx_interd`). -/
private theorem split_inter_alt {T X A C V : RE} (hT : T.Equiv (Ext 0#64 X (.inter (.alt A C) V))) :
    T.Equiv (Ext 0#64 (.alt X (.inter A V)) (.inter C V)) := by
  rw [Ext_zero] at hT ⊢
  exact hT.trans <| (RE.Equiv.alt (RE.Equiv.refl _) (inter_alt_left A C V)).trans
    (alt_assoc _ _ _).symm

private theorem split_last {T X Y Z : RE} (hT : T.Equiv (Ext 0#64 X Y)) :
    T.Equiv (Ext 1#64 (.alt X Y) Z) := by
  rw [Ext_zero] at hT; rw [Ext_ne one_ne_zero64]; exact hT

/-- Splitting an alt element off the spine of `v` (inner loop of `rx_interd`). -/
private theorem split_inter_alt_r {T X E F G Z : RE} {d : BitVec 64}
    (hT : T.Equiv (Ext d (Ext 0#64 X (.inter E (.alt F G))) Z)) :
    T.Equiv (Ext d (Ext 0#64 (.alt X (.inter E F)) (.inter E G)) Z) := by
  rw [Ext_zero] at hT ⊢
  exact hT.trans <| Ext_congr Z <| (RE.Equiv.alt (RE.Equiv.refl _) (inter_alt_right E F G)).trans
    (alt_assoc _ _ _).symm

private theorem split_last_r {T X Y W Z : RE} {d : BitVec 64}
    (hT : T.Equiv (Ext d (Ext 0#64 X Y) Z)) :
    T.Equiv (Ext d (Ext 1#64 (.alt X Y) W) Z) := by
  rw [Ext_zero] at hT; rw [Ext_ne one_ne_zero64]; exact hT

private theorem Ext_congr2 {T K K' W Z : RE} {d d2 : BitVec 64}
    (hT : T.Equiv (Ext d (Ext d2 K W) Z))
    (hK : K'.Equiv K) : T.Equiv (Ext d (Ext d2 K' W) Z) :=
  hT.trans (Ext_congr Z (Ext_congr W hK.symm))

private theorem Ext_start {T X Y Z : RE} {d : BitVec 64} (hT : T.Equiv (Ext d (.alt X Y) Z)) :
    T.Equiv (Ext d (Ext 0#64 X Y) Z) := by
  rw [Ext_zero]; exact hT

private def InterdI (ws : List (BitVec 64)) (u v acc p done : BitVec 64) (cx' : RxCtx)
    (ws' : List (BitVec 64)) :
    Prop :=
  oomOf cx' = 0 → (RE.inter (den ws u.toNat) (den ws v.toNat)).Equiv
    (Ext done (den ws' acc.toNat) (RE.inter (den ws p.toNat) (den ws v.toNat)))

public theorem rx_interd_wp (Γ : Env) (hAc : Γ.Has "rx_ac" acSpec) :
    ∀ xs m Q X, interdSpec xs m Q X → Func.wp Γ rx_interd_body xs m Q X := by
  rintro ⟨c, u, v, ⟨⟩⟩ mem Q X ⟨cx, ws, hts, tbs, R, hinv, htb, hu, hv, hm, hQ⟩
  have hn40 : nOf cx < 2 ^ 40 := by
    have := hinv.arena.le_cap; have := hinv.arena.cap_lt; omega
  unfold Func.wp rx_interd_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (acc, p, done, ()) ml => ∃ (cx' : RxCtx) (ws' hts' tbs' : List (BitVec 64)),
          Inv cx' ws' hts' ∧ Grows cx ws cx' ws' ∧ tbs'.length = tbs.length ∧
          acc.toNat < nOf cx' ∧ p.toNat < nOf cx ∧ InterdI ws u v acc p done cx' ws' ∧
          ctxMem c cx' ws' hts' (array64 cx'.tb tbs' ⋆ R) ml)
        (fun (_, p, done, ()) _ => 2 * p.toNat + (if done = 0#64 then 1 else 0))
        (fun J hJ => ?_) (fun J (acc, p, done, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨cx, ws, hts, tbs, hinv, Grows.refl _ _, rfl, by
              change 0 < nOf cx; have := hinv.arena.two_le; omega, hu, fun _ => by
                show (RE.inter (den ws u.toNat) (den ws v.toNat)).Equiv
                  (Ext 0#64 (den ws (0#64 : BitVec 64).toNat)
                      (RE.inter (den ws u.toNat) (den ws v.toNat)))
                rw [Ext_zero, BitVec.toNat_ofNat, Nat.zero_mod, den_zero hinv.arena]
                exact (alt_empty_left _).symm, hm⟩
      · obtain ⟨cx', ws', hts', tbs', hinv', hgr, htbl, hacc, hp, hI, hml⟩ := hi
        have hwl := hinv'.arena.len
        have htl := hinv'.htlen
        have hnc := hinv'.arena.le_cap
        have hc40 := hinv'.arena.cap_lt
        have hnn := hgr.n_le
        have hp4 : 4 * p.toNat + 3 < ws'.length := by omega
        rw [← hgr.ar]
        sym =>
          fsteps_nogrp
          · ftactic =>
              obtain rfl : done = 0#64 := hc
              refine wp_join_group (ts := [i64, i64, i64])
                (fun (p', d', e, ()) ml' => ml' = ml ∧ p'.toNat < nOf cx ∧ e.toNat < nOf cx ∧
                  2 * p'.toNat + (if d' = 0#64 then 1 else 0) < 2 * p.toNat + 1 ∧
                  (oomOf cx' = 0 → (RE.inter (den ws u.toNat) (den ws v.toNat)).Equiv
                    (Ext d' (RE.alt (den ws' acc.toNat) (RE.inter (den ws e.toNat)
                        (den ws v.toNat)))
                      (RE.inter (den ws p'.toNat) (den ws v.toNat)))))
                (fun J (p', d', e, ()) ml' hP => ?_) (fun J hJ => ?_)
              · obtain ⟨rfl, hp', he, hμ, hP⟩ := hP
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_loop_inv (ts := [i64, i64, i64])
                      (fun (acc2, q, done2, ()) ml2 => ∃ (cx'' : RxCtx)
                          (ws'' hts'' tbs'' : List (BitVec 64)),
                        Inv cx'' ws'' hts'' ∧ Grows cx ws cx'' ws'' ∧ tbs''.length = tbs.length ∧
                        acc2.toNat < nOf cx'' ∧ q.toNat < nOf cx ∧
                        (oomOf cx'' = 0 → (RE.inter (den ws u.toNat) (den ws v.toNat)).Equiv
                          (Ext d' (Ext done2 (den ws'' acc2.toNat)
                            (RE.inter (den ws e.toNat) (den ws q.toNat)))
                            (RE.inter (den ws p'.toNat) (den ws v.toNat)))) ∧
                        ctxMem c cx'' ws'' hts'' (array64 cx''.tb tbs'' ⋆ R) ml2)
                      (fun (_, q, done2, ()) _ => 2 * q.toNat + (if done2 = 0#64 then 1 else 0))
                      (fun J2 hJ2 => ?_) (fun J2 (acc2, q, done2, ()) ml2 hi2 ih2 => ?_)
                    · sym =>
                        fsteps
                        tactic =>
                          exact ⟨cx', ws', hts', tbs', hinv', hgr, htbl, hacc, hv,
                            fun hoom => Ext_start (hP hoom), hml⟩
                    · obtain ⟨cx'', ws'', hts'', tbs'', hinv'', hgr'', htb'', hacc2, hq,
                          hI2, hml2⟩ := hi2
                      have hwl2 := hinv''.arena.len
                      have htl2 := hinv''.htlen
                      have hnc2 := hinv''.arena.le_cap
                      have hnn2 := hgr''.n_le
                      have hq4 : 4 * q.toNat + 3 < ws''.length := by omega
                      rw [hgr.ar, ← hgr''.ar]
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            obtain rfl : done2 = 0#64 := hc
                            refine wp_join_group (ts := [i64, i64, i64])
                              (fun (q', d2', f, ()) ml' => ml' = ml2 ∧ q'.toNat < nOf cx ∧
                                f.toNat < nOf cx ∧
                                2 * q'.toNat + (if d2' = 0#64 then 1 else 0) < 2 * q.toNat + 1 ∧
                                (oomOf cx'' = 0 → (RE.inter (den ws u.toNat) (den ws v.toNat)).Equiv
                                  (Ext d' (Ext d2' (RE.alt (den ws'' acc2.toNat)
                                      (RE.inter (den ws e.toNat) (den ws f.toNat)))
                                    (RE.inter (den ws e.toNat) (den ws q'.toNat)))
                                    (RE.inter (den ws p'.toNat) (den ws v.toNat)))))
                              (fun J3 (q', d2', f, ()) ml' hP2 => ?_) (fun J3 hJ3 => ?_)
                            · obtain ⟨rfl, hq', hf, hμ2, hP2⟩ := hP2
                              simp only [Blocks.get_here]
                              refine wp_call_of_spec _ _
                                  (hAc _ _ _ _ ⟨cx'', ws'', hts'', tbs'', R, hinv'',
                                by rw [hgr''.tcapOf, htb'', htb],
                                Or.inr rfl, Nat.lt_of_lt_of_le he hnn2, Nat.lt_of_lt_of_le hf
                                    hnn2, hml2, ?_⟩)
                              intro k1 cx1 ws1 hts1 tbs1 m1 hinv1 hgr1 htb1 hk1 hden1 hm1
                              refine wp_call_of_spec _ _
                                  (hAc _ _ _ _ ⟨cx1, ws1, hts1, tbs1, R, hinv1,
                                by rw [hgr1.tcapOf, hgr''.tcapOf, htb1, htb'', htb],
                                Or.inl rfl, Nat.lt_of_lt_of_le hacc2 hgr1.n_le, hk1, hm1, ?_⟩)
                              intro k2 cx2 ws2 hts2 tbs2 m2 hinv2 hgr2 htb2 hk2 hden2 hm2
                              refine ih2 (k2, q', d2', ()) m2 ?_ ?_
                              · show _ < 2 * q.toNat + (if (0#64 : BitVec 64) = 0#64 then 1 else 0)
                                rw [ite0]; exact hμ2
                              · refine ⟨cx2, ws2, hts2, tbs2, hinv2, hgr''.trans (hgr1.trans hgr2),
                                  htb2.trans (htb1.trans htb''), hk2, hq', fun hoom => ?_, hm2⟩
                                have hoom1 := oom_clear hgr2 hoom
                                have hoom'' := oom_clear hgr1 hoom1
                                have h2 : (den ws2 k2.toNat).Equiv
                                    (.alt (den ws1 acc2.toNat) (den ws1 k1.toNat)) := hden2 hoom
                                have h1 : (den ws1 k1.toNat).Equiv
                                    (.inter (den ws'' e.toNat) (den ws'' f.toNat)) := hden1 hoom1
                                rw [hgr1.den hacc2] at h2
                                rw [hgr''.den he, hgr''.den hf] at h1
                                exact Ext_congr2 (hP2 hoom'')
                                    (h2.trans (RE.Equiv.alt (RE.Equiv.refl _) h1))
                            · sym =>
                                fsteps
                                · tactic =>
                                    simp only [rd0 hgr'' hq hn40] at hc
                                    simp only [rd1 hgr'' hq hn40, rd2 hgr'' hq hn40]
                                    obtain ⟨hqa, hqc, hden⟩ := alt_node hinv.arena hq hc
                                    refine ⟨by trivial, by omega, by omega,
                                        by simp only [↓reduceIte]; omega,
                                      fun hoom => ?_⟩
                                    have hT := hI2 hoom
                                    rw [hden] at hT
                                    exact split_inter_alt_r hT
                                · tactic =>
                                    refine ⟨by trivial, hq, hq, by
                                      show 2 * q.toNat +
                                          (if (1#64 : BitVec 64) = 0#64 then 1 else 0) < _
                                      rw [ite1]; omega, fun hoom => ?_⟩
                                    exact split_last_r (hI2 hoom)
                        · tactic =>
                            show _ < 2 * p.toNat + (if (0#64 : BitVec 64) = 0#64 then 1 else 0)
                            rw [ite0]; exact hμ
                        · tactic =>
                            exact ⟨cx'', ws'', hts'', tbs'', hinv'', hgr'', htb'', hacc2, hp',
                              fun hoom => by
                                have hT := hI2 hoom
                                rw [Ext_ne hc] at hT
                                exact hT, hml2⟩
              · sym =>
                  fsteps
                  · tactic =>
                      simp only [rd0 hgr hp hn40] at hc
                      simp only [rd1 hgr hp hn40, rd2 hgr hp hn40]
                      obtain ⟨hpa, hpc, hden⟩ := alt_node hinv.arena hp hc
                      refine ⟨by trivial, by omega, by omega, by simp only [↓reduceIte]; omega,
                        fun hoom => ?_⟩
                      have hT := hI hoom
                      rw [hden] at hT
                      exact split_inter_alt hT
                  · tactic =>
                      refine ⟨rfl, hp, hp, by
                        show 2 * p.toNat + (if (1#64 : BitVec 64) = 0#64 then 1 else 0) < _
                        rw [ite1]; omega, fun hoom => ?_⟩
                      exact split_last (hI hoom)
          · tactic =>
              exact hQ acc cx' ws' hts' tbs' ml hinv' hgr htbl hacc (fun hoom => by
                have hT := hI hoom
                rw [Ext_ne hc] at hT
                exact hT.symm) hml

end RegexC0
