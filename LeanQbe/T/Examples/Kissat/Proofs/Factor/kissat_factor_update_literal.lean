/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_update_literal
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_count_literal_degree
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_heap_up
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_heap_down
public import LeanQbe.T.Examples.Kissat.Src.Factor
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_factor_update_literal`
(`Proofs.Factor.kissat_factor_update_literal`)

Verifies `Src.Factor.kissat_factor_update_literal_body` against
`Spec.Factor.factorUpdateLiteralSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Src.Factor
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

private abbrev UpdMem (hp : BitVec 64) (h : FullHdr) (wv rp tm tr : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ (array (t := i32) h.watch_vec wv ⋆ (array (t := i32) h.repr rp ⋆
    (array (t := i32) h.tarjan_mark tm ⋆ (array (t := i32) h.tarjan_reach tr ⋆ R))))

private abbrev UpdInv (hp : BitVec 64) (h : FullHdr) (wv : List (BitVec 32))
    (R : Mem 64 → Prop) (hsz' : BitVec 32) (m' : Mem 64) : Prop :=
  ∃ rp' tm' tr',
    rp'.length = 2 * h.max_vars.toNat ∧
    tm'.length = 2 * h.max_vars.toNat ∧
    tr'.length = 2 * h.max_vars.toNat ∧
    hsz'.toNat ≤ 2 * h.cur_vars.toNat ∧
    (∀ i < hsz'.toNat, (tm'[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
    UpdMem hp h wv rp' tm' tr' R m'

private theorem sep_swap2 {P Q R : Mem 64 → Prop} : (P ⋆ (Q ⋆ R)) = (Q ⋆ (P ⋆ R)) := by
  rw [← sep_assoc, sep_comm P Q, sep_assoc]

private theorem updMem_to_heap {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) m) :
    (D ⋆ E ⋆ C ⋆ (A ⋆ (B ⋆ R))) m := by
  rw [sep_swap2 (P := C) (Q := D), sep_swap2 (P := C) (Q := E)] at hm
  rw [sep_swap2 (P := B) (Q := D), sep_swap2 (P := B) (Q := E),
    sep_swap2 (P := B) (Q := C)] at hm
  rw [sep_swap2 (P := A) (Q := D), sep_swap2 (P := A) (Q := E),
    sep_swap2 (P := A) (Q := C)] at hm
  simpa only [sep_assoc] using hm

private theorem updMem_from_heap {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (hm : (D ⋆ E ⋆ C ⋆ (A ⋆ (B ⋆ R))) m) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) m := by
  simp only [sep_assoc] at hm
  rw [sep_swap2 (P := C) (Q := A), sep_swap2 (P := E) (Q := A),
    sep_swap2 (P := D) (Q := A)] at hm
  rw [sep_swap2 (P := C) (Q := B), sep_swap2 (P := E) (Q := B),
    sep_swap2 (P := D) (Q := B)] at hm
  rwa [sep_swap2 (P := E) (Q := C), sep_swap2 (P := D) (Q := C)] at hm

private theorem heapUp_upd {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hUp : Γ.Has "kissat_factor_heap_up" factorHeapUpSpec)
    {hp : BitVec 64} {h : FullHdr} {wv rp tm tr : List (BitVec 32)} {R : Mem 64 → Prop}
    {m' : Mem 64} {p : BitVec 32} {bnd : Nat}
    {k : Tup Val [] → Expr Val Cont rs}
    (hmx : h.max_vars.toNat < 2 * 2 ^ 28) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hrp : rp.length = 2 * h.max_vars.toNat) (htm : tm.length = 2 * h.max_vars.toNat)
    (htr : tr.length = 2 * h.max_vars.toNat) (hbnd : bnd ≤ 2 * h.cur_vars.toNat)
    (hp_lt : p.toNat < bnd) (htm_lt : ∀ i < bnd, (tm[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm : UpdMem hp h wv rp tm tr R m')
    (hk : ∀ tm' tr' m'',
      tm'.length = 2 * h.max_vars.toNat → tr'.length = 2 * h.max_vars.toNat →
      (∀ i < bnd, (tm'[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
      UpdMem hp h wv rp tm' tr' R m'' → wp Γ Q X (k ()) m'') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i32]) (bs := []) "kissat_factor_heap_up"
      (Arg.var h.tarjan_mark, Arg.var h.tarjan_reach, Arg.var h.repr, Arg.var p, ()) k) m' := by
  apply wp_call_of_spec
  dsimp only [vals, Arg.val]
  apply hUp
  refine ⟨2 * h.cur_vars.toNat, tm, tr, rp,
    Eq (h.At hp) ⋆ (array (t := i32) h.watch_vec wv ⋆ R),
    by omega, by omega, by omega, by omega, by omega, ?_, updMem_to_heap hm, ?_⟩
  · intro i hi
    exact htm_lt i (Nat.lt_of_le_of_lt hi hp_lt)
  · intro tm' tr' m'' htm' htr' hperm_lo hperm_hi hm''
    refine hk tm' tr' m'' (htm'.trans htm) (htr'.trans htr) ?_ (updMem_from_heap hm'')
    intro i hi
    by_cases hle : i ≤ p.toNat
    · rcases hperm_lo i hle with ⟨j, hj, hji⟩
      rw [hji]
      exact htm_lt j (Nat.lt_of_le_of_lt hj hp_lt)
    · have hgt : p.toNat < i := Nat.lt_of_not_ge hle
      rw [hperm_hi i hgt]
      exact htm_lt i hi

private theorem heapDown_upd {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hDown : Γ.Has "kissat_factor_heap_down" factorHeapDownSpec)
    {hp : BitVec 64} {h : FullHdr} {wv rp tm tr : List (BitVec 32)} {R : Mem 64 → Prop}
    {m' : Mem 64} {p n : BitVec 32}
    {k : Tup Val [] → Expr Val Cont rs}
    (hmx : h.max_vars.toNat < 2 * 2 ^ 28) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hrp : rp.length = 2 * h.max_vars.toNat) (htm : tm.length = 2 * h.max_vars.toNat)
    (htr : tr.length = 2 * h.max_vars.toNat) (hn : n.toNat ≤ 2 * h.cur_vars.toNat)
    (hp_lt : p.toNat < n.toNat)
    (htm_lt : ∀ i < n.toNat, (tm[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm : UpdMem hp h wv rp tm tr R m')
    (hk : ∀ tm' tr' m'',
      tm'.length = 2 * h.max_vars.toNat → tr'.length = 2 * h.max_vars.toNat →
      (∀ i < n.toNat, (tm'[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
      UpdMem hp h wv rp tm' tr' R m'' → wp Γ Q X (k ()) m'') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i32, i32]) (bs := []) "kissat_factor_heap_down"
      (Arg.var h.tarjan_mark, Arg.var h.tarjan_reach, Arg.var h.repr, Arg.var p, Arg.var n, ())
      k) m' := by
  apply wp_call_of_spec
  dsimp only [vals, Arg.val]
  apply hDown
  refine ⟨2 * h.cur_vars.toNat, tm, tr, rp,
    Eq (h.At hp) ⋆ (array (t := i32) h.watch_vec wv ⋆ R),
    by omega, by omega, by omega, by omega, hp_lt, hn, htm_lt, updMem_to_heap hm, ?_⟩
  intro tm' tr' m'' htm' htr' hperm_lo _ hm''
  refine hk tm' tr' m'' (htm'.trans htm) (htr'.trans htr) ?_ (updMem_from_heap hm'')
  intro i hi
  rcases hperm_lo i hi with ⟨j, hj, hji⟩
  rw [hji]
  exact htm_lt j hj

/-- FrameCalc WP soundness proof for `kissat_factor_update_literal`. -/
public theorem kissat_factor_update_literal_wp (Γ : Env)
    (hCount : Γ.Has "kissat_factor_count_literal_degree" factorCountLitDegSpec)
    (hUp : Γ.Has "kissat_factor_heap_up" factorHeapUpSpec)
    (hDown : Γ.Has "kissat_factor_heap_down" factorHeapDownSpec) :
    ∀ a m Q X, factorUpdateLiteralSpec a m Q X →
      Func.wp Γ kissat_factor_update_literal_body a m Q X := by
  rintro ⟨hp, fp_hp, fp_ps, fp_deg, cur_nl, hsz_tl, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmx, hcv, hlen, rfl, rfl, rfl, hcnl, htl, hhsz, hhp, hm, hQ⟩
  unfold Func.wp kissat_factor_update_literal_body
  have hmx2 : h.max_vars.toNat < 2 * 2 ^ 28 := hmx
  have hdiv : (BitVec.setWidth 32 (hsz_tl >>> 32#64)).toNat = hsz_tl.toNat / 2 ^ 32 := by
    have : hsz_tl.toNat < 2 ^ 64 := hsz_tl.isLt
    simp; omega
  have hmask : BitVec.setWidth 32 (hsz_tl &&& 4294967295) = BitVec.setWidth 32 hsz_tl := by
    rw [BitVec.setWidth_and]
    have : BitVec.setWidth 32 (4294967295 : BitVec 64) = BitVec.allOnes 32 := by decide
    rw [this, BitVec.and_allOnes]
  have hrp_len : vs.repr.length = 2 * h.max_vars.toNat := hlen .repr (by decide)
  have htm_len : vs.tarjan_mark.length = 2 * h.max_vars.toNat := hlen .tarjan_mark (by decide)
  have htr_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hlen .tarjan_reach (by decide)
  sym =>
    fsteps_nogrp
    · ftactic =>
        rw [hmask]
        fcall! hCount
        simp only [factorUpdLitArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp, sep_assoc]
          at hm
        sym =>
          fsteps_nogrp
          · ftactic =>
              apply wp_join_state1 (id : BitVec 32 → BitVec 32)
                (UpdInv hp h vs.watch_vec R)
              · intro J r m' ⟨rp', tm', tr', hrp', htm', htr', hhsz', htm_lt, hm'⟩
                dsimp [Blocks.get, vals]
                refine hQ r rp' tm' tr' m' ?_ hhsz' htm_lt ?_
                · simp only [ArrLensOk, factorUpdLitArrs, List.mem_cons, List.not_mem_nil,
                    or_false]
                  rintro tag (rfl | rfl | rfl | rfl)
                  · exact hlen .watch_vec (by decide)
                  · exact hrp'
                  · exact htm'
                  · exact htr'
                · have harr : ArrSet h factorUpdLitArrs
                      (((vs.set .repr rp').set .tarjan_mark tm').set .tarjan_reach tr') =
                      (array (t := i32) h.watch_vec vs.watch_vec ⋆ (array (t := i32) h.repr rp' ⋆
                        (array (t := i32) h.tarjan_mark tm' ⋆
                          array (t := i32) h.tarjan_reach tr'))) := by
                    simp only [factorUpdLitArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map,
                      sep_emp]
                  rw [harr]
                  simpa only [UpdMem, sep_assoc] using hm'
              · intro J hJ
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      apply wp_join0
                        (UpdInv hp h vs.watch_vec R (BitVec.setWidth 32 (hsz_tl >>> 32#64)))
                      · intro J2 m2 ⟨rp2, tm2, tr2, hrp2, htm2, htr2, hhsz2, htm2_lt, hm2⟩
                        dsimp [Blocks.get]
                        apply wp_join_state1 (id : BitVec 32 → BitVec 32)
                          (UpdInv hp h vs.watch_vec R)
                        · intro J3 r3 m3 hr3
                          dsimp [Blocks.get, vals]
                          exact hJ r3 m3 hr3
                        · intro J3 hJ3
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rename_i _ tm_upd htm_eq htm_len_eq _ _ tr_upd _ htr_len_eq hm_upd
                                have hl_lt := hc
                                have htm_len2 : tm_upd.length = 2 * h.max_vars.toNat :=
                                  htm_len_eq.trans htm2
                                have htr_len2 : tr_upd.length = 2 * h.max_vars.toNat :=
                                  htr_len_eq.trans htr2
                                have htm_lt2 : ∀ i <
                                    (BitVec.setWidth 32 (hsz_tl >>> 32#64)).toNat + 1,
                                    (tm_upd[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat := by
                                  intro i hi
                                  subst htm_eq
                                  by_cases heq : i = hsz_tl.toNat / 2 ^ 32
                                  · subst heq
                                    have hlen_lt : hsz_tl.toNat / 2 ^ 32 < tm2.length := by omega
                                    simp only [List.getElem?_set_self, hlen_lt, Option.getD_some]
                                    exact htl
                                  · rw [List.getElem?_set_ne (h := Ne.symm heq)]
                                    exact htm2_lt i (by omega)
                                have hsh :
                                    (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat))).toNat =
                                      hsz_tl.toNat / 2 ^ 32 := by
                                  have : hsz_tl.toNat < 2 ^ 64 := hsz_tl.isLt
                                  simp; omega
                                have hsz_add :
                                    (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat)) + 1#32).toNat =
                                      (BitVec.setWidth 32 (hsz_tl >>> 32#64)).toNat + 1 := by
                                  rw [BitVec.toNat_add]
                                  have h1 : (1#32).toNat = 1 := rfl
                                  rw [h1, hsh, hdiv]
                                  omega
                                apply heapUp_upd hUp hmx2 hcv hrp2 htm_len2 htr_len2
                                  (bnd := (BitVec.setWidth 32 (hsz_tl >>> 32#64)).toNat + 1)
                                  (by omega) (by rw [hsh, hdiv]; omega) htm_lt2 hm_upd
                                intro tm4 tr4 m4 htm4 htr4 htm4_lt hm4
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      refine ⟨rp2, tm4, tr4, hrp2, htm4, htr4,
                                        by rw [hsz_add]; omega, ?_, hm4⟩
                                      intro i hi
                                      rw [hsz_add] at hi
                                      exact htm4_lt i hi
                            · ftactic =>
                                have hsh :
                                    (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat))).toNat =
                                      hsz_tl.toNat / 2 ^ 32 := by
                                  have : hsz_tl.toNat < 2 ^ 64 := hsz_tl.isLt
                                  simp; omega
                                refine ⟨rp2, tm2, tr2, hrp2, htm2, htr2, ?_, ?_, hm2⟩
                                · change (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat))).toNat ≤
                                    2 * h.cur_vars.toNat
                                  rw [hsh, ← hdiv]; exact hhsz2
                                · intro i hi
                                  change i < (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat))).toNat
                                    at hi
                                  rw [hsh, ← hdiv] at hi
                                  exact htm2_lt i hi
                            · ftactic =>
                                have hsh :
                                    (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat))).toNat =
                                      hsz_tl.toNat / 2 ^ 32 := by
                                  have : hsz_tl.toNat < 2 ^ 64 := hsz_tl.isLt
                                  simp; omega
                                refine ⟨rp2, tm2, tr2, hrp2, htm2, htr2, ?_, ?_, hm2⟩
                                · change (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat))).toNat ≤
                                    2 * h.cur_vars.toNat
                                  rw [hsh, ← hdiv]; exact hhsz2
                                · intro i hi
                                  change i < (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat))).toNat
                                    at hi
                                  rw [hsh, ← hdiv] at hi
                                  exact htm2_lt i hi
                      · intro J2 hJ2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              rename_i _ rp_upd _ hrp_len_eq hm_upd
                              have hrp_upd_len : rp_upd.length = 2 * h.max_vars.toNat :=
                                hrp_len_eq.trans hrp_len
                              apply wp_join0
                                (UpdInv hp h vs.watch_vec R
                                  (BitVec.setWidth 32 (hsz_tl >>> 32#64)))
                              · intro J3 m3 ⟨rp3, tm3, tr3, hrp3, htm3, htr3, hhsz3, htm3_lt, hm3⟩
                                dsimp [Blocks.get]
                                exact hJ2 m3 ⟨rp3, tm3, tr3, hrp3, htm3, htr3, hhsz3, htm3_lt, hm3⟩
                              · intro J3 hJ3
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hpos_lt := hc
                                      apply wp_join0
                                        (UpdInv hp h vs.watch_vec R
                                          (BitVec.setWidth 32 (hsz_tl >>> 32#64)))
                                      · intro J4 m4
                                          ⟨rp4, tm4, tr4, hrp4, htm4, htr4, hhsz4, htm4_lt, hm4⟩
                                        dsimp [Blocks.get]
                                        exact hJ3 m4
                                          ⟨rp4, tm4, tr4, hrp4, htm4, htr4, hhsz4, htm4_lt, hm4⟩
                                      · intro J4 hJ4
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              apply heapUp_upd hUp hmx2 hcv hrp_upd_len htm_len
                                                htr_len hhsz (by rw [hdiv]; exact hpos_lt)
                                                hhp hm_upd
                                              intro tm' tr' m'' htm' htr' htm'_lt hm''
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    exact ⟨rp_upd, tm', tr', hrp_upd_len,
                                                      htm', htr', hhsz, htm'_lt, hm''⟩
                                          · ftactic =>
                                              apply heapDown_upd hDown hmx2 hcv hrp_upd_len htm_len
                                                htr_len hhsz (by rw [hdiv]; exact hpos_lt)
                                                hhp hm_upd
                                              intro tm' tr' m'' htm' htr' htm'_lt hm''
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    exact ⟨rp_upd, tm', tr', hrp_upd_len,
                                                      htm', htr', hhsz, htm'_lt, hm''⟩
                                  · ftactic =>
                                      exact ⟨rp_upd, vs.tarjan_mark, vs.tarjan_reach,
                                        hrp_upd_len, htm_len, htr_len, hhsz, hhp, hm_upd⟩
                          · ftactic =>
                              exact ⟨vs.repr, vs.tarjan_mark, vs.tarjan_reach,
                                hrp_len, htm_len, htr_len, hhsz, hhp, hm⟩
                  · ftactic =>
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            rename_i _ rp_upd _ hrp_len0 hm_upd0
                            have hrp_upd_len : rp_upd.length = 2 * h.max_vars.toNat :=
                              hrp_len0.trans hrp_len
                            apply wp_join_state1 (id : BitVec 32 → BitVec 32)
                              (UpdInv hp h vs.watch_vec R)
                            · intro J2 r2 m2 hr2
                              dsimp [Blocks.get, vals]
                              exact hJ r2 m2 hr2
                            · intro J2 hJ2
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hpos_lt := hc
                                    have hsz_pos : (1#32).toNat ≤
                                        (BitVec.setWidth 32 (hsz_tl >>> 32#64)).toNat := by
                                      have : (1#32).toNat = 1 := rfl
                                      rw [this, hdiv]; omega
                                    have hsub_toNat :
                                        (BitVec.setWidth 32 (hsz_tl >>> 32#64) - 1#32).toNat =
                                          hsz_tl.toNat / 2 ^ 32 - 1 := by
                                      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hsz_pos), hdiv]
                                      rfl
                                    have hsh_sub :
                                        (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat)) - 1#32).toNat =
                                          hsz_tl.toNat / 2 ^ 32 - 1 := by
                                      have hsh :
                                          (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat))).toNat =
                                            hsz_tl.toNat / 2 ^ 32 := by
                                        have : hsz_tl.toNat < 2 ^ 64 := hsz_tl.isLt
                                        simp; omega
                                      have hsz_pos' : (1#32).toNat ≤
                                          (BitVec.setWidth 32 (hsz_tl >>> (32 : Nat))).toNat := by
                                        have : (1#32).toNat = 1 := rfl
                                        rw [this, hsh]; omega
                                      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hsz_pos'), hsh]
                                      rfl
                                    have hlast :
                                        vs.tarjan_mark[hsz_tl.toNat / 2 ^ 32 - 1].toNat <
                                          2 * h.cur_vars.toNat := by
                                      have := hhp (hsz_tl.toNat / 2 ^ 32 - 1) (by rw [hdiv]; omega)
                                      rwa [List.getElem?_eq_getElem (by rw [htm_len]; omega),
                                        Option.getD_some] at this
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          rename_i _ tr_tmp _ htr_tmp_len _ _ tr_upd0 _
                                            htr_upd0_len hm_upd2
                                          have htr_upd0_len' :
                                              tr_upd0.length = 2 * h.max_vars.toNat :=
                                            htr_upd0_len.trans (htr_tmp_len.trans htr_len)
                                          apply wp_join0
                                            (UpdInv hp h vs.watch_vec R
                                              (BitVec.setWidth 32 (hsz_tl >>> 32#64) - 1#32))
                                          · intro J3 m3 ⟨rp3, tm3, tr3, hrp3, htm3, htr3, hhsz3,
                                              htm3_lt, hm3⟩
                                            dsimp [Blocks.get, vals]
                                            refine hJ2 _ m3
                                              ⟨rp3, tm3, tr3, hrp3, htm3, htr3, ?_, ?_, hm3⟩
                                            · rw [hsh_sub, ← hsub_toNat]; exact hhsz3
                                            · intro i hi
                                              rw [hsh_sub, ← hsub_toNat] at hi
                                              exact htm3_lt i hi
                                          · intro J3 hJ3
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  rename_i _ tm_upd htm_eq htm_len_eq _ _ tr_upd2
                                                    _ htr_len_eq hm_upd3
                                                  have hpos_lt2 := hc
                                                  have htl_tr :
                                                      hsz_tl.toNat % 2 ^ 32 <
                                                        vs.tarjan_reach.length := by
                                                    rw [htr_len]
                                                    have :
                                                        (BitVec.setWidth 32 hsz_tl).toNat =
                                                          hsz_tl.toNat % 2 ^ 32 := by simp
                                                    omega
                                                  have htm_upd_len :
                                                      tm_upd.length = 2 * h.max_vars.toNat :=
                                                    htm_len_eq.trans htm_len
                                                  have htr_upd_len :
                                                      tr_upd2.length = 2 * h.max_vars.toNat :=
                                                    htr_len_eq.trans htr_upd0_len'
                                                  have hpos_lt_nat :
                                                      vs.tarjan_reach[hsz_tl.toNat % 2 ^ 32].toNat
                                                        < hsz_tl.toNat / 2 ^ 32 - 1 := by
                                                    omega
                                                  have htm_lt2 : ∀ i <
                                                      (BitVec.setWidth 32
                                                        (hsz_tl >>> 32#64) - 1#32).toNat,
                                                      (tm_upd[i]?.getD 0#32).toNat <
                                                        2 * h.cur_vars.toNat := by
                                                    intro i hi
                                                    subst htm_eq
                                                    let p0 :=
                                                      vs.tarjan_reach[hsz_tl.toNat % 2 ^ 32].toNat
                                                    change
                                                      ((vs.tarjan_mark.set p0 _)[i]?.getD
                                                        0#32).toNat < 2 * h.cur_vars.toNat
                                                    by_cases heq : i = p0
                                                    · subst heq
                                                      have hlen_lt :
                                                          p0 < vs.tarjan_mark.length := by
                                                        rw [htm_len]; rw [hdiv] at hhsz; omega
                                                      simp only [List.getElem?_set_self, hlen_lt,
                                                        Option.getD_some]
                                                      exact hlast
                                                    · rw [List.getElem?_set_ne (h := Ne.symm heq)]
                                                      exact hhp i
                                                        (by rw [hdiv]; rw [hsub_toNat] at hi; omega)
                                                  apply heapUp_upd hUp hmx2 hcv hrp_upd_len
                                                    htm_upd_len htr_upd_len
                                                    (bnd := (BitVec.setWidth 32
                                                      (hsz_tl >>> 32#64) - 1#32).toNat)
                                                    (by rw [hsub_toNat, ← hdiv]
                                                        exact Nat.le_trans (Nat.sub_le _ _) hhsz)
                                                    (by rw [hsub_toNat]; exact hpos_lt_nat)
                                                    htm_lt2 hm_upd3
                                                  intro tm4 tr4 m4 htm4 htr4 htm4_lt hm4
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        apply wp_join0
                                                          (UpdInv hp h vs.watch_vec R
                                                            (BitVec.setWidth 32
                                                              (hsz_tl >>> 32#64) - 1#32))
                                                        · intro J4 m4' ⟨rp4, tm4', tr4', hrp4,
                                                            htm4', htr4', hhsz4, htm4'_lt, hm4'⟩
                                                          dsimp [Blocks.get]
                                                          exact hJ3 m4' ⟨rp4, tm4', tr4', hrp4,
                                                            htm4', htr4', hhsz4, htm4'_lt, hm4'⟩
                                                        · intro J4 hJ4
                                                          sym =>
                                                            fsteps_nogrp
                                                            · ftactic =>
                                                                have hld_lt := hc
                                                                apply heapDown_upd hDown hmx2 hcv
                                                                  hrp_upd_len htm4 htr4
                                                                  (by change
                                                                        (BitVec.setWidth 32
                                                                          (hsz_tl >>> 32#64) -
                                                                          1#32).toNat ≤
                                                                        2 * h.cur_vars.toNat
                                                                      rw [hsub_toNat, ← hdiv]
                                                                      exact Nat.le_trans
                                                                        (Nat.sub_le _ _) hhsz)
                                                                  (by change _ <
                                                                        (BitVec.setWidth 32
                                                                          (hsz_tl >>> 32#64) -
                                                                          1#32).toNat
                                                                      rw [hsub_toNat]
                                                                      rw [hdiv] at hhsz
                                                                      omega)
                                                                  (by intro i hi
                                                                      change i <
                                                                        (BitVec.setWidth 32
                                                                          (hsz_tl >>> 32#64) -
                                                                          1#32).toNat at hi
                                                                      exact htm4_lt i hi)
                                                                  hm4
                                                                intro tm5 tr5 m5 htm5 htr5 htm5_lt
                                                                  hm5
                                                                sym =>
                                                                  fsteps_nogrp
                                                                  · ftactic =>
                                                                      exact ⟨rp_upd, tm5, tr5,
                                                                        hrp_upd_len, htm5, htr5,
                                                                        by rw [hsub_toNat, ← hdiv]
                                                                           exact Nat.le_trans
                                                                             (Nat.sub_le _ _) hhsz,
                                                                        (by rw [hsub_toNat]
                                                                            rw [← hsh_sub]
                                                                            exact htm5_lt),
                                                                        hm5⟩
                                                            · ftactic =>
                                                                exact ⟨rp_upd, tm4, tr4,
                                                                  hrp_upd_len, htm4, htr4,
                                                                  by rw [hsub_toNat, ← hdiv]
                                                                     exact Nat.le_trans
                                                                       (Nat.sub_le _ _) hhsz,
                                                                  htm4_lt, hm4⟩
                                              · ftactic =>
                                                  exact ⟨rp_upd, vs.tarjan_mark, tr_upd0,
                                                    hrp_upd_len, htm_len, htr_upd0_len',
                                                    by rw [hsub_toNat, ← hdiv]
                                                       exact Nat.le_trans (Nat.sub_le _ _) hhsz,
                                                    fun i hi => hhp i (by
                                                      rw [hsub_toNat] at hi; rw [hdiv]; omega),
                                                    hm_upd2⟩
                                · ftactic =>
                                    exact ⟨rp_upd, vs.tarjan_mark, vs.tarjan_reach,
                                      hrp_upd_len, htm_len, htr_len, hhsz, hhp, hm_upd0⟩
