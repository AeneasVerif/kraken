/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_large_watches_dedup
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_defrag_vectors_impl
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.FlushBinHelpers
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

/-!
# WP Soundness Proof for `kissat_flush_large_watches_dedup`
(`Proofs.Collect.kissat_flush_large_watches_dedup`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

private def FldHdrBox (hp : BitVec 64) (h : FullHdr) (wu nb : BitVec 64) : Mem 64 → Prop :=
  Eq (((h.set_wusable wu).set_num_binary nb).At hp)

private theorem fldHdrBox_eq (hp : BitVec 64) (h : FullHdr) (wu nb : BitVec 64) :
    FldHdrBox hp h wu nb = Eq (((h.set_wusable wu).set_num_binary nb).At hp) := rfl

private abbrev FLD_Mem (hp : BitVec 64) (h : FullHdr) (wu nb : BitVec 64)
    (fl : List (BitVec 32)) (lm : List (BitVec 8))
    (wvec wstk wsort : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  FldHdrBox hp h wu nb ⋆
  array (t := i32) h.flags fl ⋆ array (t := i8) h.lit_mark lm ⋆
  array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
  array (t := i32) h.wsort wsort ⋆ R

fc_unfold FLD_Mem

private theorem fld_ofNat64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem fld_shl1_toNat {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat :=
  bv64_shl1_nat_toNat h

private theorem fld_2l_idx {l : Nat} (h : 2 * l + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 l <<< 1).toNat = 2 * l := by
  change (BitVec.ofNat 64 l <<< (1 : Nat)).toNat = 2 * l
  rw [fld_shl1_toNat (by rw [fld_ofNat64 (by omega)]; omega), fld_ofNat64 (by omega)]

private theorem fld_2l1_idx {l : Nat} (h : 2 * l + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 l <<< 1 + 1).toNat = 2 * l + 1 := by
  have h2l := fld_2l_idx h
  rw [BitVec.toNat_add, h2l]; change (2 * l + 1) % 2 ^ 64 = 2 * l + 1
  exact Nat.mod_eq_of_lt h

private theorem fld_off_add_sz_toNat {a b : BitVec 32} :
    (BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
  rw [bv64_add_toNat (by
      rw [bv32_zext64_toNat, bv32_zext64_toNat]; have := a.isLt; have := b.isLt; omega),
    bv32_zext64_toNat, bv32_zext64_toNat]

private theorem fld_hdr_self (h : FullHdr) :
    (h.set_wusable h.wusable).set_num_binary h.num_binary = h := by
  cases h; rfl

private theorem fld_hdr_collect_eq (h : FullHdr) (wu nb : BitVec 64) :
    collectFlushHdr h h.wlen wu nb = (h.set_wusable wu).set_num_binary nb := by
  cases h; rfl

private theorem fld_or_elimC_mask (x : BitVec 32) :
    ((x ||| 0x00000010#32) &&& ~~~flElimCBit) = (x &&& ~~~flElimCBit) := by
  unfold flElimCBit
  rw [BitVec.and_or_distrib_right,
    show (0x00000010#32 &&& ~~~0x00000010#32 : BitVec 32) = 0#32 from rfl, BitVec.or_zero]

private theorem fld_lit_mask_toNat (w : BitVec 32) :
    (w &&& 0x7FFFFFFF#32).toNat = w.toNat % 2 ^ 31 := by
  rw [BitVec.toNat_and, show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem fld_bv32_sub_toNat {q off : Nat} {x : BitVec 32}
    (hx : x.toNat = off) (hq : q < 2 ^ 64) (hoq : off ≤ q) (_hs : q - off < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 q - BitVec.setWidth 64 x) = BitVec.ofNat 32 (q - off) := by
  apply BitVec.eq_of_toNat_eq
  have hsub : (BitVec.ofNat 64 q - BitVec.setWidth 64 x).toNat = q - off := by
    rw [bv64_sub_toNat (by rw [bv32_zext64_toNat, hx, fld_ofNat64 hq]; exact hoq),
      fld_ofNat64 hq, bv32_zext64_toNat, hx]
  rw [BitVec.toNat_setWidth, hsub, BitVec.toNat_ofNat]

private def FlagsOkInv (n : Nat) (fl vs_fl : List (BitVec 32)) : Prop :=
  ∀ v < n, (fl[v]?.getD 0#32 &&& ~~~flElimCBit) = (vs_fl[v]?.getD 0#32 &&& ~~~flElimCBit)

private def LmZeroInv (z : Nat) (lm : List (BitVec 8)) : Prop :=
  ∀ i < z, lm[i]?.getD 0#8 = 0#8

private def LmTailInv (nlits : Nat) (lm vs_lm : List (BitVec 8)) : Prop :=
  ∀ i, nlits ≤ i → lm[i]? = vs_lm[i]?

private def LmWitInv (nlits lo hi : Nat) (lm : List (BitVec 8))
    (wstk : List (BitVec 32)) : Prop :=
  ∀ i < nlits, lm[i]?.getD 0#8 ≠ 0#8 →
    ∃ j, lo ≤ j ∧ j < hi ∧ (wstk[j]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = i

private def SliceOutInv (a b : Nat) (xs xs0 : List (BitVec 32)) : Prop :=
  ∀ idx, idx < a ∨ b ≤ idx → xs[idx]? = xs0[idx]?

private def BinPrefInv (F_cur : List (List Nat)) (cv : Nat) (wstk wvec : List (BitVec 32))
    (l : Nat) : Prop :=
  ∀ j < l, BinOnlyWatchSliceOk F_cur cv wstk j (watchOff wvec j) (watchSize wvec j)

private theorem fld_fl_or_pres {n v : Nat} {fl fl0 : List (BitVec 32)}
    (hv : v < fl.length) (hfl : FlagsOkInv n fl fl0) :
    FlagsOkInv n (fl.set v (fl[v]'hv ||| 0x00000010#32)) fl0 := by
  intro i hi
  by_cases hiv : i = v
  · subst hiv
    rw [List.getElem?_set_self hv, Option.getD_some, fld_or_elimC_mask]
    have hget : fl[i]?.getD 0#32 = fl[i]'hv := by
      rw [List.getElem?_eq_getElem hv, Option.getD_some]
    simpa [hget] using hfl i hi
  · rw [List.getElem?_set_ne (Ne.symm hiv)]; exact hfl i hi

private theorem fld_lm_wit_push {n off q : Nat} {w0 : BitVec 32}
    {lm : List (BitVec 8)} {wstk : List (BitVec 32)}
    (hq_w : q < wstk.length) (_hot_lt : (w0 &&& 0x7FFFFFFF#32).toNat < n)
    (_hot_w : (w0 &&& 0x7FFFFFFF#32).toNat < lm.length)
    (hwit : LmWitInv n off q lm wstk) (hoq : off ≤ q) :
    LmWitInv n off (q + 1) (lm.set (w0 &&& 0x7FFFFFFF#32).toNat 1#8) (wstk.set q w0) := by
  intro i hi hnz
  let ot := (w0 &&& 0x7FFFFFFF#32).toNat
  by_cases hiot : i = ot
  · subst hiot
    refine ⟨q, hoq, Nat.lt_succ_self q, ?_⟩
    rw [List.getElem?_set_self hq_w, Option.getD_some]
  · dsimp only [ot] at hiot; rw [List.getElem?_set_ne (Ne.symm hiot)] at hnz
    obtain ⟨j, hj1, hj2, hjeq⟩ := hwit i hi hnz
    refine ⟨j, hj1, Nat.lt_succ_of_lt hj2, ?_⟩
    rw [List.getElem?_set_ne (by omega)]; exact hjeq

private theorem fld_lm_wit_keep {n off q : Nat} {w0 : BitVec 32}
    {lm : List (BitVec 8)} {wstk : List (BitVec 32)}
    (_hq_w : q < wstk.length) (hwit : LmWitInv n off q lm wstk) :
    LmWitInv n off (q + 1) lm (wstk.set q w0) := by
  intro i hi hnz
  obtain ⟨j, hj1, hj2, hjeq⟩ := hwit i hi hnz
  refine ⟨j, hj1, Nat.lt_succ_of_lt hj2, ?_⟩
  rw [List.getElem?_set_ne (by omega)]; exact hjeq

private theorem fld_lm_wit_zero_step {nlits c q : Nat} {ot : BitVec 32}
    {lmC : List (BitVec 8)} {wstk1 : List (BitVec 32)}
    (hc_w : c < wstk1.length) (hot_w : ot.toNat < lmC.length)
    (hceq : (wstk1[c]'hc_w &&& 0x7FFFFFFF#32) = ot)
    (hwit : LmWitInv nlits c q lmC wstk1) :
    LmWitInv nlits (c + 1) q (lmC.set ot.toNat 0#8) wstk1 := by
  intro i hi hnz
  by_cases hiot : i = ot.toNat
  · subst hiot; rw [List.getElem?_set_self hot_w] at hnz; simp at hnz
  · rw [List.getElem?_set_ne (Ne.symm hiot)] at hnz
    obtain ⟨j, hj1, hj2, hjeq⟩ := hwit i hi hnz
    have hjc : j ≠ c := fun he => by
      subst he; rw [List.getElem?_eq_getElem hc_w, Option.getD_some, hceq] at hjeq
      exact hiot hjeq.symm
    exact ⟨j, by omega, hj2, hjeq⟩

private theorem fld_lm_wit_skip_step {nlits c q : Nat} {ot : BitVec 32}
    {lmC : List (BitVec 8)} {wstk1 : List (BitVec 32)}
    (hc_w : c < wstk1.length) (hot_ge : nlits ≤ ot.toNat)
    (hceq : (wstk1[c]'hc_w &&& 0x7FFFFFFF#32) = ot)
    (hwit : LmWitInv nlits c q lmC wstk1) :
    LmWitInv nlits (c + 1) q lmC wstk1 := by
  intro i hi hnz
  obtain ⟨j, hj1, hj2, hjeq⟩ := hwit i hi hnz
  have hjc : j ≠ c := fun he => by
    subst he; rw [List.getElem?_eq_getElem hc_w, Option.getD_some, hceq] at hjeq
    omega
  exact ⟨j, by omega, hj2, hjeq⟩

private theorem fld_lm_zero_step {z : Nat} {lm : List (BitVec 8)}
    (hz_w : z < lm.length) (hdone : LmZeroInv z lm) :
    LmZeroInv (z + 1) (lm.set z 0#8) := fun i hi => by
  by_cases hiz : i = z
  · subst hiz; rw [List.getElem?_set_self hz_w]; rfl
  · rw [List.getElem?_set_ne (Ne.symm hiz)]; exact hdone i (by omega)

private theorem fld_lm_tail_set {n z : Nat} {v : BitVec 8} {lm vs_lm : List (BitVec 8)}
    (hz : z < n) (htail : LmTailInv n lm vs_lm) : LmTailInv n (lm.set z v) vs_lm :=
  fun i hi => by rw [List.getElem?_set_ne (by omega)]; exact htail i hi

private theorem fld_out_set {a b k : Nat} {v : BitVec 32} {xs xs0 : List (BitVec 32)}
    (hk : a ≤ k ∧ k < b) (hout : SliceOutInv a b xs xs0) : SliceOutInv a b (xs.set k v) xs0 :=
  fun idx hi => by rw [List.getElem?_set_ne (by omega)]; exact hout idx hi

private theorem fld_lm_wit_done {nlits q : Nat}
    {lmC : List (BitVec 8)} {wstk1 : List (BitVec 32)}
    (hwit : LmWitInv nlits q q lmC wstk1) : LmZeroInv nlits lmC := fun i hi => by
  by_cases hnz : lmC[i]?.getD 0#8 = 0#8
  · exact hnz
  · exfalso; obtain ⟨j, hj1, hj2, _⟩ := hwit i hi hnz; omega

private theorem fld_defrag_post_no {hp : BitVec 64} {h : FullHdr}
    {F_cur : List (List Nat)} {alen : Nat} {ar : List (BitVec 32)}
    {vs : ArrVals} {R : Mem 64 → Prop} {Q : Post []}
    {fl : List (BitVec 32)} {lm : List (BitVec 8)}
    {wvec wstk : List (BitVec 32)} {wu nb : BitVec 64} {ml : Mem 64}
    (hb : WatchHdrBounds h) (hwle : h.wlen.toNat ≤ h.wcap.toNat)
    (hfl_l : fl.length = h.max_vars.toNat) (hlm_l : lm.length = 2 * h.max_vars.toNat)
    (hwv_l : wvec.length = 4 * h.max_vars.toNat) (hws_l : wstk.length = h.wcap.toNat)
    (hwsrt0 : vs.wsort.length = 2 * h.max_vars.toNat)
    (hwat_l : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk)
    (hbin_l : BinPrefInv F_cur h.cur_vars.toNat wstk wvec (2 * h.cur_vars.toNat))
    (hfl_ok : FlagsOkInv h.max_vars.toNat fl vs.flags)
    (hlm_ok : LmZeroInv (2 * h.cur_vars.toNat) lm)
    (hlm_tl : LmTailInv (2 * h.cur_vars.toNat) lm vs.lit_mark)
    (hml : FLD_Mem hp h wu nb fl lm wvec wstk vs.wsort R ml)
    (hQ : ∀ (fl' : List (BitVec 32)) (lm' : List (BitVec 8))
        (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wusable' nb' : BitVec 64) (m' : Mem 64),
      let h' := collectFlushHdr h wlen' wusable' nb'
      let vs' := ((((vs.set .flags fl').set .lit_mark lm').set .watch_vec wvec').set
        .watch_stk wstk').set .wsort wsort'
      WatchHdrBounds h' → ArrLensOk h' collectFlushLargeDedupArrs vs' →
      BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
      (∀ v < h.max_vars.toNat,
        (fl'[v]?.getD 0#32 &&& ~~~flElimCBit) = (vs.flags[v]?.getD 0#32 &&& ~~~flElimCBit)) →
      (∀ i < 2 * h.cur_vars.toNat, lm'[i]?.getD 0#8 = 0#8) →
      (∀ i, 2 * h.cur_vars.toNat ≤ i → lm'[i]? = vs.lit_mark[i]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' collectFlushLargeDedupArrs vs' ⋆ R) m' → Q () m') :
    Q () ml := by
  let h' := collectFlushHdr h h.wlen wu nb
  let vs' := ((((vs.set .flags fl).set .lit_mark lm).set .watch_vec wvec).set
    .watch_stk wstk).set .wsort vs.wsort
  have hb' : WatchHdrBounds h' := { hb with wlen_le := hwle }
  have hc : h.CfgEq h' := rfl
  have hlen' : ArrLensOk h' collectFlushLargeDedupArrs vs' := by
    intro a ha; rw [expectedArrLen_congr_hdr hc]
    simp only [collectFlushLargeDedupArrs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact hfl_l
    · exact hlm_l
    · exact hwv_l
    · exact hws_l
    · exact hwsrt0
  have hm' : (Eq (h'.At hp) ⋆ ArrSet h' collectFlushLargeDedupArrs vs' ⋆ R) ml := by
    dsimp only [h', vs']
    rw [fld_hdr_collect_eq]
    simp only [collectFlushLargeDedupArrs, ArrSet.cons, ArrSet.nil, arrset_simp]
    unfold FLD_Mem at hml; rw [fldHdrBox_eq] at hml
    framecalc using hml
  exact hQ fl lm wvec wstk vs.wsort h.wlen wu nb ml hb' hlen'
    ⟨fb_modeWatchesInv_layout hwat_l, hbin_l⟩ hfl_ok hlm_ok hlm_tl hm'

private theorem fld_defrag_call_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {ar : List (BitVec 32)} {vs : ArrVals} {R : Mem 64 → Prop}
    {fl : List (BitVec 32)} {lm : List (BitVec 8)}
    {wvec wstk : List (BitVec 32)} {wu nb : BitVec 64} {m' : Mem 64}
    (hDefrag : Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplSpec)
    (hb : WatchHdrBounds h) (hwle : h.wlen.toNat ≤ h.wcap.toNat)
    (hfl_l : fl.length = h.max_vars.toNat) (hlm_l : lm.length = 2 * h.max_vars.toNat)
    (hwv_l : wvec.length = 4 * h.max_vars.toNat) (hws_l : wstk.length = h.wcap.toNat)
    (hwsrt0 : vs.wsort.length = 2 * h.max_vars.toNat)
    (hwat_l : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk)
    (hbin_l : BinPrefInv F_cur h.cur_vars.toNat wstk wvec (2 * h.cur_vars.toNat))
    (hfl_ok : FlagsOkInv h.max_vars.toNat fl vs.flags)
    (hlm_ok : LmZeroInv (2 * h.cur_vars.toNat) lm)
    (hlm_tl : LmTailInv (2 * h.cur_vars.toNat) lm vs.lit_mark)
    (hm_fld : FLD_Mem hp h wu nb fl lm wvec wstk vs.wsort R m')
    (hQ : ∀ (fl' : List (BitVec 32)) (lm' : List (BitVec 8))
        (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wusable' nb' : BitVec 64) (m' : Mem 64),
      let h' := collectFlushHdr h wlen' wusable' nb'
      let vs' := ((((vs.set .flags fl').set .lit_mark lm').set .watch_vec wvec').set
        .watch_stk wstk').set .wsort wsort'
      WatchHdrBounds h' → ArrLensOk h' collectFlushLargeDedupArrs vs' →
      BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat wvec' wstk' →
      (∀ v < h.max_vars.toNat,
        (fl'[v]?.getD 0#32 &&& ~~~flElimCBit) = (vs.flags[v]?.getD 0#32 &&& ~~~flElimCBit)) →
      (∀ i < 2 * h.cur_vars.toNat, lm'[i]?.getD 0#8 = 0#8) →
      (∀ i, 2 * h.cur_vars.toNat ≤ i → lm'[i]? = vs.lit_mark[i]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' collectFlushLargeDedupArrs vs' ⋆ R) m' → Q () m')
    {Jnext : Cont []}
    (hcont : ∀ m'', Q () m'' → Jnext () m'') :
    wp Γ Q X (.call "kissat_defrag_vectors_impl" (as := [i64]) (bs := []) (Arg.var hp, ())
      (fun _ => .jump Jnext ())) m' := by
  let hPre := (h.set_wusable wu).set_num_binary nb
  let vsPre := ((((vs.set .flags fl).set .lit_mark lm).set .watch_vec wvec).set
    .watch_stk wstk).set .wsort vs.wsort
  have hcPre : h.CfgEq hPre := rfl
  have hbPre : WatchHdrBounds hPre := { hb with wlen_le := hwle }
  have hlenPre : ArrLensOk hPre collectFlushLargeDedupArrs vsPre := by
    intro a ha; rw [expectedArrLen_congr_hdr hcPre]
    simp only [collectFlushLargeDedupArrs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact hfl_l
    · exact hlm_l
    · exact hwv_l
    · exact hws_l
    · exact hwsrt0
  have hm_wp : (Eq (hPre.At hp) ⋆ ArrSet hPre watchPushArrs vsPre ⋆
      (array (t := i32) hPre.flags vsPre.flags ⋆ array (t := i8) hPre.lit_mark vsPre.lit_mark ⋆
        R)) m' := by
    dsimp only [hPre, vsPre]
    simp only [watchPushArrs, ArrSet.cons, ArrSet.nil, arrset_simp]
    unfold FLD_Mem at hm_fld; rw [fldHdrBox_eq] at hm_fld
    framecalc using hm_fld
  refine LeanQbe.T.wp_call_of_spec _ _
    (hDefrag (hp, ()) m' _ X
      ⟨hPre, vsPre,
        array (t := i32) hPre.flags vsPre.flags ⋆ array (t := i8) hPre.lit_mark vsPre.lit_mark ⋆
          R,
        hbPre, col_arrLensOk_mono watchPushArrs_sub_collectFlushLargeDedup hlenPre,
        fb_modeWatchesInv_layout hwat_l, hm_wp,
        fun wvec' wstk' wsort' wlen' m'' hb' hlen' hlay' _ hpres hm'' => ?_⟩)
  · dsimp only
    have hbin' := fb_impl_defrag_post hlay' hpres hbin_l
    have hcfg_eq : defragHdr hPre wlen' = collectFlushHdr h wlen' 0#64 nb := by cases h; rfl
    let vsPost := ((((vs.set .flags fl).set .lit_mark lm).set .watch_vec wvec').set
      .watch_stk wstk').set .wsort wsort'
    have hlen_fin : ArrLensOk (collectFlushHdr h wlen' 0#64 nb)
        collectFlushLargeDedupArrs vsPost := by
      intro a ha
      rw [← hcfg_eq]
      simp only [collectFlushLargeDedupArrs, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · rw [expectedArrLen_congr_hdr (show hPre.CfgEq (defragHdr hPre wlen') from rfl)]
        exact hfl_l
      · rw [expectedArrLen_congr_hdr (show hPre.CfgEq (defragHdr hPre wlen') from rfl)]
        exact hlm_l
      · exact hlen' .watch_vec (by decide)
      · exact hlen' .watch_stk (by decide)
      · exact hlen' .wsort (by decide)
    have hm_fin : (Eq ((collectFlushHdr h wlen' 0#64 nb).At hp) ⋆
        ArrSet (collectFlushHdr h wlen' 0#64 nb) collectFlushLargeDedupArrs vsPost ⋆ R) m'' := by
      rw [← hcfg_eq]
      dsimp only [hPre, vsPre, vsPost] at hm'' ⊢
      simp only [collectFlushLargeDedupArrs, watchPushArrs, ArrSet.cons, ArrSet.nil,
        arrset_simp] at hm'' ⊢
      framecalc using hm''
    rw [hcfg_eq] at hb'
    dsimp only [Func.wp, LeanQbe.T.wp]
    exact hcont m'' (hQ fl lm wvec' wstk' wsort' wlen' 0#64 nb m'' hb' hlen_fin
      hbin' hfl_ok hlm_ok hlm_tl hm_fin)

private theorem fld_modeWatch_relocate {dense : Bool} {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p rem : Nat}
    (h : ModeWatchSliceOk dense F_cur cv al ar wstk lit p rem)
    (hw : ∀ k < rem, wstk'[p + k]? = wstk[p + k]?) :
    ModeWatchSliceOk dense F_cur cv al ar wstk' lit p rem := by
  cases dense <;> simp only [ModeWatchSliceOk, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact fb_watchSliceOk_relocate hw h
  · exact fb_denseWatchSliceOk_relocate hw h

private def FldPLoopInv (h : FullHdr) (F_cur : List (List Nat)) (alen : Nat)
    (ar : List (BitVec 32)) (vs : ArrVals) (wstk : List (BitVec 32))
    (l off sz : Nat) (st : Nat × Nat × BitVec 64 × List (BitVec 32) ×
      List (BitVec 8) × List (BitVec 32)) : Prop :=
  let (p, q, _nb, fl1, lm1, wstk1) := st
  off ≤ q ∧ q ≤ p ∧ p ≤ off + sz ∧
  fl1.length = h.max_vars.toNat ∧ lm1.length = 2 * h.max_vars.toNat ∧
  wstk1.length = h.wcap.toNat ∧
  FlagsOkInv h.max_vars.toNat fl1 vs.flags ∧
  LmWitInv (2 * h.cur_vars.toNat) off q lm1 wstk1 ∧
  LmTailInv (2 * h.cur_vars.toNat) lm1 vs.lit_mark ∧
  SliceOutInv off p wstk1 wstk ∧
  ModeWatchSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat alen ar wstk1
    l p (off + sz - p) ∧
  BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstk1 l off (q - off)

private theorem fld_bin_keep_inv {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {ar : List (BitVec 32)} {vs : ArrVals} {wstk wstk1 : List (BitVec 32)}
    {l off sz p q : Nat} {nb1 : BitVec 64} {fl1 : List (BitVec 32)} {lm1 : List (BitVec 8)}
    {w0 : BitVec 32}
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hinv : FldPLoopInv h F_cur alen ar vs wstk l off sz (p, q, nb1, fl1, lm1, wstk1))
    (hp_lt : p < off + sz) (hq_w : q < wstk1.length)
    (_hw0_at : wstk1[p]? = some w0) (hbin : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hne : w0 ≠ 0xFFFFFFFF#32) (hlt_o : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat)
    (hent_o : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [l, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hrem' : ModeWatchSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat alen ar
      wstk1 l (p + 1) (off + sz - p - 1)) :
    FldPLoopInv h F_cur alen ar vs wstk l off sz
      (p + 1, q + 1, nb1, fl1, lm1.set (w0 &&& 0x7FFFFFFF#32).toNat 1#8, wstk1.set q w0) := by
  rcases hinv with ⟨hoq, hqp, hpe, hfl_l, hlm_l, hws_l, hfl_ok, hlm_wit, hlm_tl,
    hout, _hrem, hpre⟩
  have hot_w : (w0 &&& 0x7FFFFFFF#32).toNat < lm1.length := by omega
  refine ⟨by omega, by omega, by omega, hfl_l, by simp [hlm_l], by simp [hws_l], hfl_ok,
    fld_lm_wit_push hq_w hlt_o hot_w hlm_wit hoq, fld_lm_tail_set hlt_o hlm_tl,
    fun idx hi => by rw [List.getElem?_set_ne (by omega)]; exact hout idx (by omega),
    ?_, ?_⟩
  · rw [show off + sz - (p + 1) = off + sz - p - 1 by omega]
    exact fld_modeWatch_relocate hrem' (fun _ _ => List.getElem?_set_ne (by omega))
  · rw [show q + 1 - off = (q - off) + 1 by omega]
    refine fb_binOnlyWatchSliceOk_append_bin
      (fb_binOnlyWatchSliceOk_relocate (fun _ _ => List.getElem?_set_ne (by omega)) hpre)
      ?_ hbin hne hlt_o hent_o
    rw [show off + (q - off) = q by omega]
    exact List.getElem?_set_self hq_w

private theorem fld_bin_dedup_inv {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {ar : List (BitVec 32)} {vs : ArrVals} {wstk wstk1 : List (BitVec 32)}
    {l off sz p q : Nat} {nb1 nb' : BitVec 64} {fl1 fl' : List (BitVec 32)}
    {lm1 : List (BitVec 8)}
    (hinv : FldPLoopInv h F_cur alen ar vs wstk l off sz (p, q, nb1, fl1, lm1, wstk1))
    (hp_lt : p < off + sz) (hfl'_l : fl'.length = h.max_vars.toNat)
    (hfl'_ok : FlagsOkInv h.max_vars.toNat fl' vs.flags)
    (hrem' : ModeWatchSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat alen ar
      wstk1 l (p + 1) (off + sz - p - 1)) :
    FldPLoopInv h F_cur alen ar vs wstk l off sz (p + 1, q, nb', fl', lm1, wstk1) := by
  rcases hinv with ⟨hoq, hqp, hpe, _hfl_l, hlm_l, hws_l, _hfl_ok, hlm_wit, hlm_tl,
    hout, _hrem, hpre⟩
  refine ⟨hoq, by omega, by omega, hfl'_l, hlm_l, hws_l, hfl'_ok, hlm_wit, hlm_tl,
    fun idx hi => hout idx (by omega), ?_, hpre⟩
  rw [show off + sz - (p + 1) = off + sz - p - 1 by omega]
  exact hrem'

private theorem fld_bin_lg_inv {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {ar : List (BitVec 32)} {vs : ArrVals} {wstk wstk1 : List (BitVec 32)}
    {l off sz p q : Nat} {nb1 : BitVec 64} {fl1 : List (BitVec 32)} {lm1 : List (BitVec 8)}
    (hinv : FldPLoopInv h F_cur alen ar vs wstk l off sz (p, q, nb1, fl1, lm1, wstk1))
    (hp2 : p + 2 ≤ off + sz)
    (hrem' : ModeWatchSliceOk (decide (h.dense_mode ≠ 0#64)) F_cur h.cur_vars.toNat alen ar
      wstk1 l (p + 2) (off + sz - p - 2)) :
    FldPLoopInv h F_cur alen ar vs wstk l off sz (p + 2, q, nb1, fl1, lm1, wstk1) := by
  rcases hinv with ⟨hoq, hqp, _hpe, hfl_l, hlm_l, hws_l, hfl_ok, hlm_wit, hlm_tl,
    hout, _hrem, hpre⟩
  refine ⟨hoq, by omega, hp2, hfl_l, hlm_l, hws_l, hfl_ok, hlm_wit, hlm_tl,
    fun idx hi => hout idx (by omega), ?_, hpre⟩
  rw [show off + sz - (p + 2) = off + sz - p - 2 by omega]
  exact hrem'

private theorem fld_fl_pair_ok {n i1 i2 : Nat} {fl fl0 : List (BitVec 32)}
    (hi1 : i1 < fl.length) (hi2 : i2 < fl.length) (hfl : FlagsOkInv n fl fl0) :
    let fl_a := fl.set i1 (fl[i1]'hi1 ||| 0x00000010#32)
    have hi2' : i2 < fl_a.length := by simp [fl_a, hi2]
    let fl_b := fl_a.set i2 (fl_a[i2]'hi2' ||| 0x00000010#32)
    fl_b.length = fl.length ∧ FlagsOkInv n fl_b fl0 :=
  ⟨by simp, fld_fl_or_pres (by simp [hi2]) (fld_fl_or_pres hi1 hfl)⟩

private theorem fld_jw_zero_step {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {ar : List (BitVec 32)} {wvec wstk wstk1 wstkK : List (BitVec 32)}
    {l off sz q : Nat}
    (hwat_l : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk)
    (hbin_l : BinPrefInv F_cur h.cur_vars.toNat wstk wvec l)
    (hl_lt : l < 2 * h.cur_vars.toNat) (hwv_l : wvec.length = 4 * h.max_vars.toNat)
    (h2l1_lt : 2 * l + 1 < wvec.length) (hoff_w : off = watchOff wvec l)
    (hsz_w : sz = watchSize wvec l) (hoq : off ≤ q) (hqp : q ≤ off + sz)
    (hsz32 : q - off < 2 ^ 32) (hq_eq : q = off)
    (hout1 : SliceOutInv off (off + sz) wstk1 wstk)
    (houtK : SliceOutInv q (off + sz) wstkK wstk1)
    (hpre1 : BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstk1 l off (q - off)) :
    let wvec' := (wvec.set (2 * l) 0#32).set (2 * l + 1) 0#32
    wvec'.length = 4 * h.max_vars.toNat ∧
    ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec' wstkK ∧
    BinPrefInv F_cur h.cur_vars.toNat wstkK wvec' (l + 1) := by
  obtain ⟨hm1_w, hbin1⟩ := fb_impl_step_keep_post hwat_l hbin_l hl_lt h2l1_lt hoff_w hsz_w hoq
    hqp hsz32 hout1 houtK hpre1
  have hsz0 : watchSize (wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))) l = 0 := by
    rw [fb_watchSize_set_size_self h2l1_lt, hq_eq, Nat.sub_self]; decide
  obtain ⟨hm2', hbin2⟩ := fb_impl_zero_off_post hm1_w (fun j hj => hbin1 j (by omega))
    hl_lt (by simp [hwv_l]; omega) hsz0
  have hcomm : (wvec.set (2 * l) 0#32).set (2 * l + 1) 0#32 =
      (wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))).set (2 * l) 0#32 := by
    rw [hq_eq, Nat.sub_self, show BitVec.ofNat 32 0 = 0#32 from rfl]
    exact List.set_comm 0#32 0#32 (by omega)
  exact ⟨by simp [hwv_l], hcomm ▸ hm2', hcomm ▸ hbin2⟩

private theorem fld_jw_pos_step {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {ar : List (BitVec 32)} {wvec wstk wstk1 wstkK : List (BitVec 32)}
    {l off sz q : Nat}
    (hwat_l : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk)
    (hbin_l : BinPrefInv F_cur h.cur_vars.toNat wstk wvec l)
    (hl_lt : l < 2 * h.cur_vars.toNat) (hwv_l : wvec.length = 4 * h.max_vars.toNat)
    (h2l1_lt : 2 * l + 1 < wvec.length) (hoff_w : off = watchOff wvec l)
    (hsz_w : sz = watchSize wvec l) (hoq : off ≤ q) (hqp : q ≤ off + sz)
    (hsz32 : q - off < 2 ^ 32)
    (hout1 : SliceOutInv off (off + sz) wstk1 wstk)
    (houtK : SliceOutInv q (off + sz) wstkK wstk1)
    (hpre1 : BinOnlyWatchSliceOk F_cur h.cur_vars.toNat wstk1 l off (q - off)) :
    let wvec' := wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off))
    wvec'.length = 4 * h.max_vars.toNat ∧
    ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec' wstkK ∧
    BinPrefInv F_cur h.cur_vars.toNat wstkK wvec' (l + 1) := by
  obtain ⟨hwat', hbin'⟩ := fb_impl_step_keep_post hwat_l hbin_l hl_lt h2l1_lt hoff_w hsz_w hoq
    hqp hsz32 hout1 houtK hpre1
  exact ⟨by simp [hwv_l], hwat', hbin'⟩

private noncomputable def fldPBinFlAst (hp : BitVec 64) (l : Nat)
    (h : FullHdr) (ot : BitVec 32)
    (Jd_fl : Cont []) : Expr Val Cont [] :=
  Expr.group (fun (_ : Tup Cont [[]]) => Blocks.cons (fun (_ : Tup Val []) =>
    Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_2 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.lshr i64,
        args := (Arg.var (BitVec.ofNat 64 l), Arg.var p_2.fst, ()) } fun p_3 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64,
        args := (Arg.var p_3.fst, Arg.imm 4, ()) } fun p_4 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var h.flags, Arg.var p_4.fst, ()) } fun p_5 =>
    Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_6 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.lshr i64,
        args := (Arg.var (BitVec.ofNat 64 l), Arg.var p_6.fst, ()) } fun p_7 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64,
        args := (Arg.var p_7.fst, Arg.imm 4, ()) } fun p_8 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var h.flags, Arg.var p_8.fst, ()) } fun p_9 =>
    Expr.load i32 (Arg.var p_9.fst) fun ld =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.or i32,
        args := (Arg.var ld, Arg.imm 16, ()) } fun p_10 =>
    Expr.store (t := i32) (Arg.var p_10.fst) (Arg.var p_5.fst) (
      Expr.let_
        { sig := [i32, i32], code := OpCode.lshr i32,
          args := (Arg.var ot, Arg.imm 1, ()) } fun p_11 =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_11.fst, ()) }
        fun p_12 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_12.fst, Arg.imm 4, ()) } fun p_13 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var h.flags, Arg.var p_13.fst, ()) } fun p_14 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.lshr i32,
          args := (Arg.var ot, Arg.imm 1, ()) } fun p =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var h.flags, Arg.var p.fst, ()) } fun p =>
      Expr.load i32 (Arg.var p.fst) fun ld =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.or i32,
          args := (Arg.var ld, Arg.imm 16, ()) } fun p =>
      Expr.store (t := i32) (Arg.var p.fst) (Arg.var p_14.fst) (Expr.jump Jd_fl ()))) Blocks.nil)
  fun Js =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 504, ()) }
    fun p =>
  Expr.load i64 (Arg.var p.fst) fun ld =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
      args := (Arg.var ld, Arg.imm 0, ()) } fun p =>
  Expr.jnz (Arg.var p.fst)
    (Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var hp, Arg.imm 504, ()) } fun p =>
     Expr.load i64 (Arg.var p.fst) fun ld =>
     Expr.let_
       { sig := [i64, i64], code := OpCode.sub i64,
         args := (Arg.var ld, Arg.imm 1, ()) } fun p =>
     Expr.let_
       { sig := [i64, i64], code := OpCode.add i64,
         args := (Arg.var hp, Arg.imm 504, ()) } fun p_1 =>
     Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_1.fst) (Expr.jump Js.fst ()))
    (Expr.jump Js.fst ())

private theorem fld_p_bin_fl_wp {Γ : Env} {Q : Post []} {X : XPost} {hp : BitVec 64}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {l : Nat} {ot : BitVec 32}
    {wu nb1 : BitVec 64} {fl1 : List (BitVec 32)} {lm1 : List (BitVec 8)}
    {wvec wstk1 : List (BitVec 32)} {m1 : Mem 64} {Jd_fl : Cont []}
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hl_lt : l < 2 * h.cur_vars.toNat)
    (hl64 : l < 2 ^ 64)
    (hot_lt : ot.toNat < 2 * h.cur_vars.toNat) (hfl1_l : fl1.length = h.max_vars.toNat)
    (hfl1_ok : FlagsOkInv h.max_vars.toNat fl1 vs.flags)
    (hm1 : FLD_Mem hp h wu nb1 fl1 lm1 wvec wstk1 vs.wsort R m1)
    (hJd_fl : ∀ m', (∃ nb' fl', fl'.length = h.max_vars.toNat ∧
      FlagsOkInv h.max_vars.toNat fl' vs.flags ∧
      FLD_Mem hp h wu nb' fl' lm1 wvec wstk1 vs.wsort R m') → Jd_fl () m') :
    wp Γ Q X (fldPBinFlAst hp l h ot Jd_fl) m1 := by
  dsimp only [fldPBinFlAst]
  have hl_div : l / 2 < fl1.length := by omega
  have hot_div : ot.toNat / 2 < fl1.length := by omega
  have hl_mod : l % 2 ^ 64 = l := Nat.mod_eq_of_lt hl64
  have hl_mod2 : l % 18446744073709551616 = l := hl_mod
  refine wp_join0 (fun m' => ∃ nb', FLD_Mem hp h wu nb' fl1 lm1 wvec wstk1 vs.wsort R m')
    (fun _ m' ⟨nb', hm'⟩ => by
      rw [Blocks.get_here]
      sym =>
      fsteps
      ftactic =>
        have hok := fld_fl_pair_ok hl_div hot_div hfl1_ok
        simp only [hl_mod] at *
        exact ⟨nb', _, hok.1.trans hfl1_l, hok.2, by framecalc⟩) ?_
  intro Jnb hJnb
  dsimp only [FLD_Mem] at hm1; rw [fldHdrBox_eq] at hm1
  sym =>
  fsteps_nogrp
  · ftactic =>
      sym => fsteps; ftactic =>
        refine ⟨nb1 - 1, ?_⟩; rw [fldHdrBox_eq]; framecalc
  · ftactic =>
      refine ⟨nb1, ?_⟩; rw [fldHdrBox_eq]; exact hm1

private noncomputable def fldPBinDedupAst (hp : BitVec 64) (l q : Nat)
    (h : FullHdr) (ot : BitVec 32)
    (Jbin : Cont [i64]) (Jelse : Cont []) : Expr Val Cont [] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ot, ()) } fun p_1 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
      args := (Arg.var p_1.fst, Arg.var (h.cur_vars <<< (1 : Nat)), ()) } fun p_2 =>
  Expr.jnz (Arg.var p_2.fst)
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ot, ()) } fun p_3 =>
     Expr.let_
       { sig := [i64, i64], code := OpCode.add i64,
         args := (Arg.var h.lit_mark, Arg.var p_3.fst, ()) } fun p_4 =>
     Expr.load i8 (Arg.var p_4.fst) fun ld =>
     Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_5 =>
     Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld, ()) } fun p_6 =>
     Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_5.fst, ()) } fun p_7 =>
     Expr.let_
       { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
         args := (Arg.var p_6.fst, Arg.var p_7.fst, ()) } fun p_8 =>
     Expr.jnz (Arg.var p_8.fst)
       (Expr.group
         (fun (_ : Tup Cont [[]]) =>
            Blocks.cons
              (fun (_ : Tup Val []) => Expr.jump Jbin (Arg.var (BitVec.ofNat 64 q), ()))
              Blocks.nil)
         fun Js =>
         Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ot, ()) } fun p_9 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
             args := (Arg.var (BitVec.ofNat 64 l), Arg.var p_9.fst, ()) } fun p_10 =>
         Expr.jnz (Arg.var p_10.fst) (fldPBinFlAst hp l h ot Js.fst) (Expr.jump Js.fst ()))
       (Expr.jump Jelse ()))
    (Expr.jump Jelse ())

private theorem fld_p_bin_dedup_wp {Γ : Env} {Q : Post []} {X : XPost} {hp : BitVec 64}
    {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat} {ar : List (BitVec 32)}
    {vs : ArrVals} {R : Mem 64 → Prop} {l off sz p q : Nat} {ot : BitVec 32}
    {wu nb1 : BitVec 64} {fl1 : List (BitVec 32)} {lm1 : List (BitVec 8)}
    {wvec wstk wstk1 : List (BitVec 32)} {m1 : Mem 64}
    {Jbin : Cont [i64]} {Jelse : Cont []}
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hl_lt : l < 2 * h.cur_vars.toNat)
    (hl64 : l < 2 ^ 64)
    (hot_lt : ot.toNat < 2 * h.cur_vars.toNat) (hp_lt : p < off + sz)
    (hinv1 : FldPLoopInv h F_cur alen ar vs wstk l off sz (p, q, nb1, fl1, lm1, wstk1))
    (hrem' : ModeWatchSliceOk (decide ¬h.dense_mode = 0#64) F_cur h.cur_vars.toNat alen ar
      wstk1 l (p + 1) (off + sz - p - 1))
    (hm1 : FLD_Mem hp h wu nb1 fl1 lm1 wvec wstk1 vs.wsort R m1)
    (hJbin : ∀ st m',
      (match st with
        | (q', nb', fl', lm', wstk') =>
          FldPLoopInv h F_cur alen ar vs wstk l off sz (p + 1, q', nb', fl', lm', wstk') ∧
          FLD_Mem hp h wu nb' fl' lm' wvec wstk' vs.wsort R m') →
      Jbin (BitVec.ofNat 64 st.1, ()) m')
    (hJelse : ∀ m', m' = m1 → Jelse () m') :
    wp Γ Q X (fldPBinDedupAst hp l q h ot Jbin Jelse) m1 := by
  have ⟨_, _, _, hfl1_l, hlm1_l, _, hfl1_ok, _, _, _, _, _⟩ := hinv1
  dsimp only [fldPBinDedupAst]
  sym =>
  fsteps_nogrp
  · ftactic =>
      refine wp_join0
        (fun m' => ∃ nb' fl', fl'.length = h.max_vars.toNat ∧
          FlagsOkInv h.max_vars.toNat fl' vs.flags ∧
          FLD_Mem hp h wu nb' fl' lm1 wvec wstk1 vs.wsort R m')
        (fun _ m' ⟨nb', fl', hfl'_l, hfl'_ok, hm'⟩ => by
          rw [Blocks.get_here]; sym => fsteps; ftactic =>
            exact hJbin (q, nb', fl', lm1, wstk1) m'
              ⟨fld_bin_dedup_inv hinv1 hp_lt hfl'_l hfl'_ok hrem', hm'⟩) ?_
      intro Jd_fl hJd_fl
      sym =>
      fsteps_nogrp
      · ftactic =>
          exact fld_p_bin_fl_wp hcv hl_lt hl64 hot_lt hfl1_l hfl1_ok hm1 hJd_fl
      · ftactic => exact ⟨nb1, fl1, hfl1_l, hfl1_ok, hm1⟩
  · ftactic => rfl
  · ftactic => rfl

private noncomputable def fldDefragCondAst
    (hp : BitVec 64) (Jif Jd : Cont []) : Expr Val Cont [] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 56, ()) }
    fun p =>
  Expr.load i64 (Arg.var p.fst) fun ld =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
      args := (Arg.var ld, Arg.imm 262144, ()) } fun p =>
  Expr.jnz (Arg.var p.fst) (Expr.jump Jd ())
    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 56, ()) }
      fun p =>
    Expr.load i64 (Arg.var p.fst) fun ld =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var ld, Arg.imm 4, ()) }
      fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 40, ()) }
      fun p_1 =>
    Expr.load i64 (Arg.var p_1.fst) fun ld =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var ld, Arg.imm 3, ()) }
      fun p_2 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
        args := (Arg.var p.fst, Arg.var p_2.fst, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Jd ()) (Expr.jump Jif ()))

private theorem fld_defrag_cond_wp {Γ : Env} {Q : Post []} {X : XPost} {hp : BitVec 64}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {fl : List (BitVec 32)}
    {lm : List (BitVec 8)} {wvec wstk : List (BitVec 32)} {wu nb : BitVec 64} {mL : Mem 64}
    {Jif Jd : Cont []}
    (hJif : ∀ m', Q () m' → Jif () m') (hJd : ∀ m', m' = mL → Jd () m')
    (hmL : FLD_Mem hp h wu nb fl lm wvec wstk vs.wsort R mL) (hpost_nd : Q () mL) :
    wp Γ Q X (fldDefragCondAst hp Jif Jd) mL := by
  dsimp only [fldDefragCondAst]
  unfold FLD_Mem at hmL; rw [fldHdrBox_eq] at hmL
  sym =>
  fsteps_nogrp
  · ftactic => rfl
  · ftactic => rfl

private noncomputable def fldPostPLoopAst
    (hp : BitVec 64) (l q : Nat) (h : FullHdr)
    (wv_off wv_sz : BitVec 32) (J0 : Cont [i64]) : Expr Val Cont [] :=
  Expr.group (fun (Js : Tup Cont [[i64]]) =>
    Blocks.cons (fun (p : Tup Val [i64]) =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
          args := (Arg.var p.fst, Arg.var (BitVec.ofNat 64 q), ()) } fun p_1 =>
      Expr.jnz (Arg.var p_1.fst)
        (Expr.let_
           { sig := [i64, i64], code := OpCode.mul i64,
             args := (Arg.var p.fst, Arg.imm 4, ()) } fun p_2 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var h.watch_stk, Arg.var p_2.fst, ()) } fun p_3 =>
         Expr.load i32 (Arg.var p_3.fst) fun ld =>
         Expr.let_
           { sig := [i32, i32], code := OpCode.and i32,
             args := (Arg.var ld, Arg.imm 2147483647, ()) } fun p_4 =>
         Expr.group (fun (_ : Tup Cont [[]]) =>
           Blocks.cons (fun (_ : Tup Val []) =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
             Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
         Expr.let_
           { sig := [i32], code := OpCode.zext 32 64,
             args := (Arg.var p_4.fst, ()) } fun p =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
             args := (Arg.var p.fst, Arg.var (h.cur_vars <<< (1 : Nat)), ()) } fun p =>
         Expr.jnz (Arg.var p.fst)
           (Expr.let_
              { sig := [i32], code := OpCode.zext 32 64,
                args := (Arg.var p_4.fst, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var h.lit_mark, Arg.var p.fst, ()) } fun p =>
            Expr.let_
              { sig := [i32], code := OpCode.trunc 32 8,
                args := (Arg.imm 0, ()) } fun p_5 =>
            Expr.store (t := i8) (Arg.var p_5.fst) (Arg.var p.fst) (Expr.jump Js.fst ()))
           (Expr.jump Js.fst ()))
        (Expr.group (fun (Js : Tup Cont [[i64]]) =>
           Blocks.cons (fun (p : Tup Val [i64]) =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                 args := (Arg.var p.fst,
                   Arg.var (BitVec.setWidth 64 wv_off + BitVec.setWidth 64 wv_sz), ()) } fun p_2 =>
             Expr.jnz (Arg.var p_2.fst)
               (Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p.fst, Arg.imm 4, ()) } fun p_3 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var h.watch_stk, Arg.var p_3.fst, ()) } fun p_4 =>
                Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p_4.fst) (
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
                  Expr.jump Js.fst (Arg.var p.fst, ())))
               (Expr.group (fun (_ : Tup Cont [[]]) =>
                  Blocks.cons (fun (_ : Tup Val []) =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var hp, Arg.imm 464, ()) } fun p =>
                    Expr.load i64 (Arg.var p.fst) fun ld =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.sub i64,
                        args := (Arg.var (BitVec.setWidth 64 wv_off + BitVec.setWidth 64 wv_sz),
                          Arg.var (BitVec.ofNat 64 q), ()) } fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var ld, Arg.var p.fst, ()) } fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var hp, Arg.imm 464, ()) } fun p_3 =>
                    Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_3.fst) (
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var (BitVec.ofNat 64 l), Arg.imm 1, ()) } fun p =>
                      Expr.jump J0 (Arg.var p.fst, ()))) Blocks.nil) fun Js =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (Arg.var (BitVec.ofNat 64 q), Arg.var (BitVec.setWidth 64 wv_off), ()) }
                  fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.let_
                     { sig := [i32], code := OpCode.sext 32 64,
                       args := (Arg.imm 1, ()) } fun p =>
                   Expr.let_
                     { sig := [i64, i64], code := OpCode.shl i64,
                       args := (Arg.var (BitVec.ofNat 64 l), Arg.var p.fst, ()) } fun p =>
                   Expr.let_
                     { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                   Expr.let_
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var h.watch_vec, Arg.var p.fst, ()) } fun p =>
                   Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst) (
                     Expr.let_
                       { sig := [i32], code := OpCode.sext 32 64,
                         args := (Arg.imm 1, ()) } fun p =>
                     Expr.let_
                       { sig := [i64, i64], code := OpCode.shl i64,
                         args := (Arg.var (BitVec.ofNat 64 l), Arg.var p.fst, ()) } fun p =>
                     Expr.let_
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
                     Expr.let_
                       { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                     Expr.let_
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var h.watch_vec, Arg.var p.fst, ()) } fun p =>
                     Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst) (Expr.jump Js.fst ())))
                  (Expr.let_
                     { sig := [i32], code := OpCode.sext 32 64,
                       args := (Arg.imm 1, ()) } fun p =>
                   Expr.let_
                     { sig := [i64, i64], code := OpCode.shl i64,
                       args := (Arg.var (BitVec.ofNat 64 l), Arg.var p.fst, ()) } fun p =>
                   Expr.let_
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
                   Expr.let_
                     { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                   Expr.let_
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var h.watch_vec, Arg.var p.fst, ()) } fun p =>
                   Expr.let_
                     { sig := [i64, i64], code := OpCode.sub i64,
                       args := (Arg.var (BitVec.ofNat 64 q),
                         Arg.var (BitVec.setWidth 64 wv_off), ()) } fun p_3 =>
                   Expr.let_
                     { sig := [i64], code := OpCode.trunc 64 32,
                       args := (Arg.var p_3.fst, ()) } fun p_4 =>
                   Expr.store (t := i32) (Arg.var p_4.fst) (Arg.var p.fst) (Expr.jump Js.fst ()))))
           Blocks.nil) fun Js =>
         Expr.jump Js.fst (Arg.var (BitVec.ofNat 64 q), ()))) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.var (BitVec.setWidth 64 wv_off), ())

private theorem fld_post_p_loop_wp {Γ : Env} {Q : Post []} {X : XPost} {hp : BitVec 64}
    {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat} {ar : List (BitVec 32)}
    {vs : ArrVals} {R : Mem 64 → Prop} {l off sz q : Nat}
    {wu nb1 : BitVec 64} {fl1 : List (BitVec 32)} {lm1 : List (BitVec 8)}
    {wvec wstk wstk1 : List (BitVec 32)} {m1 : Mem 64} {J0 : Cont [i64]}
    (hmx : h.max_vars.toNat < 2 * 2 ^ 28) (hwc : h.wcap.toNat < 2 * 2 ^ 28)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hwle : h.wlen.toNat ≤ h.wcap.toNat)
    (hl_lt : l < 2 * h.cur_vars.toNat) (hwv_l : wvec.length = 4 * h.max_vars.toNat)
    (h2l_lt : 2 * l < wvec.length) (h2l1_lt : 2 * l + 1 < wvec.length)
    (hoff_w : off = watchOff wvec l) (hsz_w : sz = watchSize wvec l)
    (hoff_eq : (wvec[2 * l]'h2l_lt).toNat = off) (hsz_eq : (wvec[2 * l + 1]'h2l1_lt).toNat = sz)
    (hbd_le : off + sz ≤ h.wlen.toNat)
    (hwat_l : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk)
    (hbin_l : BinPrefInv F_cur h.cur_vars.toNat wstk wvec l)
    (hinv1 : FldPLoopInv h F_cur alen ar vs wstk l off sz (off + sz, q, nb1, fl1, lm1, wstk1))
    (hm1 : FLD_Mem hp h wu nb1 fl1 lm1 wvec wstk1 vs.wsort R m1)
    (hJ0_next : ∀ fl' lm' wvec' wstk' wu' nb' m',
      l + 1 ≤ 2 * h.cur_vars.toNat ∧ fl'.length = h.max_vars.toNat ∧
      lm'.length = 2 * h.max_vars.toNat ∧ wvec'.length = 4 * h.max_vars.toNat ∧
      wstk'.length = h.wcap.toNat ∧
      ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec' wstk' ∧
      BinPrefInv F_cur h.cur_vars.toNat wstk' wvec' (l + 1) ∧
      FlagsOkInv h.max_vars.toNat fl' vs.flags ∧ LmZeroInv (2 * h.cur_vars.toNat) lm' ∧
      LmTailInv (2 * h.cur_vars.toNat) lm' vs.lit_mark ∧
      FLD_Mem hp h wu' nb' fl' lm' wvec' wstk' vs.wsort R m' →
      J0 (BitVec.ofNat 64 (l + 1), ()) m') :
    wp Γ Q X
      (fldPostPLoopAst hp l q h (wvec[2 * l]'h2l_lt) (wvec[2 * l + 1]'h2l1_lt) J0) m1 := by
  have ⟨hoq, hqp, _, hfl1_l, hlm1_l, hws1_l, hfl1_ok, hlm1_wit, hlm1_tl, hout1, _, hpre1⟩ :=
    hinv1
  have h2l1_idx : (BitVec.ofNat 64 l <<< 1 + 1).toNat = 2 * l + 1 := fld_2l1_idx (by omega)
  have hcv2 : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat :=
    fld_shl1_toNat (by omega)
  have hos64 : (BitVec.setWidth 64 (wvec[2 * l]'h2l_lt) +
      BitVec.setWidth 64 (wvec[2 * l + 1]'h2l1_lt)).toNat = off + sz := by
    rw [fld_off_add_sz_toNat, hoff_eq, hsz_eq]
  dsimp only [fldPostPLoopAst]
  refine wp_while_state1 (t := i64) (α := Nat × List (BitVec 8))
    (fun st => BitVec.ofNat 64 st.1) (fun st => q - st.1)
    (fun (c, lmC) mC => off ≤ c ∧ c ≤ q ∧
      lmC.length = 2 * h.max_vars.toNat ∧
      LmWitInv (2 * h.cur_vars.toNat) c q lmC wstk1 ∧
      LmTailInv (2 * h.cur_vars.toNat) lmC vs.lit_mark ∧
      FLD_Mem hp h wu nb1 fl1 lmC wvec wstk1 vs.wsort R mC) ?_ ?_
  · intro Jc0 hJc0; sym => fsteps; ftactic =>
      have hbv_off : BitVec.setWidth 64 (wvec[2 * l]'h2l_lt) =
          BitVec.ofNat 64 off := by
        apply BitVec.eq_of_toNat_eq; rw [bv32_zext64_toNat, hoff_eq, fld_ofNat64 (by omega)]
      rw [hbv_off]
      exact hJc0 (off, lm1) m1 ⟨Nat.le_refl _, hoq, hlm1_l, hlm1_wit, hlm1_tl, hm1⟩
  · intro Jc0 ⟨c, lmC⟩ mC ⟨hoc, hcq, hlmC_l, hlmC_wit, hlmC_tl, hmC⟩ ihc
    dsimp only; rw [Blocks.get_here]; dsimp only
    sym =>
    fsteps_nogrp
    · ftactic =>
        have hc_lt : c < q := by first | omega | bv_omega
        have hc_w : c < wstk1.length := by omega
        let ot := wstk1[c]'hc_w &&& 0x7FFFFFFF#32
        have hot_32 : ot.toNat < 2 ^ 32 := BitVec.isLt _
        refine wp_join0 (fun m' => ∃ lmC',
            lmC'.length = 2 * h.max_vars.toNat ∧
            LmWitInv (2 * h.cur_vars.toNat) (c + 1) q lmC' wstk1 ∧
            LmTailInv (2 * h.cur_vars.toNat) lmC' vs.lit_mark ∧
            FLD_Mem hp h wu nb1 fl1 lmC' wvec wstk1 vs.wsort R m')
          (fun _ m' ⟨lmC', hlen', hwit', htl', hm'⟩ => by
            rw [Blocks.get_here]; sym => fsteps; ftactic =>
              rw [show BitVec.ofNat 64 c + 1 = BitVec.ofNat 64 (c + 1) from
                (BitVec.ofNat_add _ _).symm]
              exact ihc (c + 1, lmC') m' (by omega) ⟨by omega, by omega, hlen', hwit', htl', hm'⟩)
          ?_
        intro Jc_in hJc_in
        sym =>
        fsteps_nogrp
        · ftactic =>
            have hot_lt : ot.toNat < 2 * h.cur_vars.toNat := by
              dsimp only [ot]; rw [fld_lit_mask_toNat]; omega
            have hot_w : ot.toNat < lmC.length := by omega
            sym => fsteps; ftactic =>
              exact ⟨lmC.set ot.toNat 0#8, by simp [hlmC_l],
                fld_lm_wit_zero_step hc_w hot_w rfl hlmC_wit,
                fld_lm_tail_set hot_lt hlmC_tl, by framecalc⟩
        · ftactic =>
            have hot_ge : 2 * h.cur_vars.toNat ≤ ot.toNat := by
              dsimp only [ot]; rw [fld_lit_mask_toNat]; omega
            exact ⟨lmC, hlmC_l, fld_lm_wit_skip_step hc_w hot_ge rfl hlmC_wit, hlmC_tl, hmC⟩
    · ftactic =>
        have hc_ge : q ≤ c := by first | omega | bv_omega
        have hcq_eq : c = q := by omega
        have hlmC_ok : LmZeroInv (2 * h.cur_vars.toNat) lmC :=
          fld_lm_wit_done (hcq_eq ▸ hlmC_wit)
        clear hm1
        refine wp_while_state1 (t := i64) (α := Nat × List (BitVec 32))
          (fun st => BitVec.ofNat 64 st.1) (fun st => off + sz - st.1)
          (fun (k, wstkK) mK => q ≤ k ∧ k ≤ off + sz ∧ wstkK.length = h.wcap.toNat ∧
            SliceOutInv q (off + sz) wstkK wstk1 ∧
            FLD_Mem hp h wu nb1 fl1 lmC wvec wstkK vs.wsort R mK) ?_ ?_
        · intro Jk0 hJk0; sym => fsteps; ftactic =>
            exact hJk0 (q, wstk1) mC ⟨Nat.le_refl _, hqp, hws1_l, fun _ _ => rfl, hmC⟩
        · intro Jk0 ⟨k, wstkK⟩ mK ⟨hqk, hke, hlenK, houtK, hmK⟩ ihk
          dsimp only; rw [Blocks.get_here]; dsimp only
          sym =>
          fsteps_nogrp
          · ftactic =>
              have hk_lt : k < off + sz := by rw [← hoff_eq, ← hsz_eq]; first | omega | bv_omega
              have hk_w : k < wstkK.length := by omega
              sym => fsteps; ftactic =>
                rw [show BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) from
                  (BitVec.ofNat_add _ _).symm]
                refine ihk (k + 1, wstkK.set k 0xFFFFFFFF#32) _ (by omega)
                  ⟨by omega, by omega, by simp [hlenK], fld_out_set ⟨hqk, hk_lt⟩ houtK,
                    by framecalc⟩
          · ftactic =>
              have hk_ge : off + sz ≤ k := by rw [← hoff_eq, ← hsz_eq]; first | omega | bv_omega
              have hk_eq : k = off + sz := by omega
              subst hk_eq; clear hmC
              have hsz32 : q - off < 2 ^ 32 := by
                have := (wvec[2 * l + 1]'h2l1_lt).isLt; omega
              have hwu_bv : wu + (BitVec.setWidth 64 (wvec[2 * l]'h2l_lt) +
                  BitVec.setWidth 64 (wvec[2 * l + 1]'h2l1_lt) - BitVec.ofNat 64 q) =
                  wu + BitVec.ofNat 64 (off + sz - q) := by
                rw [show BitVec.setWidth 64 (wvec[2 * l]'h2l_lt) +
                    BitVec.setWidth 64 (wvec[2 * l + 1]'h2l1_lt) - BitVec.ofNat 64 q =
                    BitVec.ofNat 64 (off + sz - q) from by
                  apply BitVec.eq_of_toNat_eq
                  rw [bv64_sub_toNat (by rw [hos64, fld_ofNat64 (by omega)]; exact hqp),
                    hos64, fld_ofNat64 (by omega), fld_ofNat64 (by omega)]]
              refine wp_join_state (ts := []) (α := List (BitVec 32))
                (fun _ => ()) (fun wvec' mW => wvec'.length = 4 * h.max_vars.toNat ∧
                  ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec'
                    wstkK ∧
                  BinPrefInv F_cur h.cur_vars.toNat wstkK wvec' (l + 1) ∧
                  FLD_Mem hp h wu nb1 fl1 lmC wvec' wstkK vs.wsort R mW) ?_ ?_
              · intro _ wvec' mW ⟨hwv', hwat', hbin', hmW⟩
                dsimp only [FLD_Mem] at hmW; rw [fldHdrBox_eq] at hmW
                rw [Blocks.get_here]; sym => fsteps; ftactic =>
                  rw [show BitVec.ofNat 64 l + 1 = BitVec.ofNat 64 (l + 1) from
                    (BitVec.ofNat_add _ _).symm]
                  refine hJ0_next fl1 lmC wvec' wstkK (wu + BitVec.ofNat 64 (off + sz - q)) nb1 _
                    ⟨by omega, hfl1_l, hlmC_l, hwv', hlenK, hwat', hbin', hfl1_ok, hlmC_ok,
                      hlmC_tl, ?_⟩
                  rw [fldHdrBox_eq, ← hwu_bv]; framecalc
              · intro Jw hJw
                sym =>
                fsteps_nogrp
                · ftactic =>
                    have hq_eq : q = off := by rw [← hoff_eq]; first | omega | bv_omega
                    obtain ⟨hwv', hwat', hbin'⟩ := fld_jw_zero_step hwat_l hbin_l hl_lt hwv_l
                      h2l1_lt hoff_w hsz_w hoq hqp hsz32 hq_eq hout1 houtK hpre1
                    have hwv_eq : (wvec.set (BitVec.ofNat 64 l <<< 1).toNat 0#32).set
                        (BitVec.ofNat 64 l <<< 1 + 1).toNat 0#32 =
                        (wvec.set (2 * l) 0#32).set (2 * l + 1) 0#32 := by
                      rw [fld_2l_idx (by omega), h2l1_idx]
                    refine hJw _ _ ⟨hwv', hwat', hbin', ?_⟩
                    rw [← hwv_eq]; framecalc
                · ftactic =>
                    have hqbv : BitVec.setWidth 32
                        (BitVec.ofNat 64 q - BitVec.setWidth 64 (wvec[2 * l]'h2l_lt)) =
                        BitVec.ofNat 32 (q - off) :=
                      fld_bv32_sub_toNat hoff_eq (by omega) hoq hsz32
                    obtain ⟨hwv', hwat', hbin'⟩ := fld_jw_pos_step hwat_l hbin_l hl_lt hwv_l
                      h2l1_lt hoff_w hsz_w hoq hqp hsz32 hout1 houtK hpre1
                    refine hJw _ _ ⟨hwv', hwat', hbin', ?_⟩
                    have hwv_eq : wvec.set (BitVec.ofNat 64 l <<< 1 + 1).toNat
                        (BitVec.setWidth 32
                          (BitVec.ofNat 64 q - BitVec.setWidth 64 (wvec[2 * l]'h2l_lt))) =
                        wvec.set (2 * l + 1) (BitVec.ofNat 32 (q - off)) := by
                      rw [hqbv, h2l1_idx]
                    rw [← hwv_eq]; framecalc

private c0_subexpr! fldLLoopSub from kissat_flush_large_watches_dedup_body at
  [to_group, body 0, to_jnz, jnzF, to_group]
private c0_subexpr! fldPLoopSub from fldLLoopSub at
  [body 0, to_jnz, jnzT, to_jnz, jnzF, to_group]

private theorem fld_p_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {ar : List (BitVec 32)} {vs : ArrVals} {R : Mem 64 → Prop}
    {l : Nat} {fl : List (BitVec 32)} {lm : List (BitVec 8)}
    {wvec wstk : List (BitVec 32)} {wu nb : BitVec 64} {mL : Mem 64}
    {J0 : Cont [i64]}
    {h2l_lt : 2 * l < wvec.length} {h2l1_lt : 2 * l + 1 < wvec.length}
    (hmx : h.max_vars.toNat < 2 * 2 ^ 28) (hwc : h.wcap.toNat < 2 * 2 ^ 28)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hwle : h.wlen.toNat ≤ h.wcap.toNat)
    (hcv2 : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat)
    (hl_lt : l < 2 * h.cur_vars.toNat)
    (hfl_l : fl.length = h.max_vars.toNat) (hlm_l : lm.length = 2 * h.max_vars.toNat)
    (hwv_l : wvec.length = 4 * h.max_vars.toNat) (hws_l : wstk.length = h.wcap.toNat)
    (hwat_l : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec wstk)
    (hbin_l : BinPrefInv F_cur h.cur_vars.toNat wstk wvec l)
    (hfl_ok : FlagsOkInv h.max_vars.toNat fl vs.flags)
    (hlm_ok : LmZeroInv (2 * h.cur_vars.toNat) lm)
    (hlm_tl : LmTailInv (2 * h.cur_vars.toNat) lm vs.lit_mark)
    (hmL : FLD_Mem hp h wu nb fl lm wvec wstk vs.wsort R mL)
    (hNext : ∀ fl' lm' wvec' wstk' wu' nb' m',
      (l + 1 ≤ 2 * h.cur_vars.toNat ∧ fl'.length = h.max_vars.toNat ∧
        lm'.length = 2 * h.max_vars.toNat ∧ wvec'.length = 4 * h.max_vars.toNat ∧
        wstk'.length = h.wcap.toNat ∧
        ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar wvec' wstk' ∧
        BinPrefInv F_cur h.cur_vars.toNat wstk' wvec' (l + 1) ∧
        FlagsOkInv h.max_vars.toNat fl' vs.flags ∧
        LmZeroInv (2 * h.cur_vars.toNat) lm' ∧
        LmTailInv (2 * h.cur_vars.toNat) lm' vs.lit_mark ∧
        FLD_Mem hp h wu' nb' fl' lm' wvec' wstk' vs.wsort R m') →
      J0 (BitVec.ofNat 64 (l + 1), ()) m') :
    wp Γ Q X
      (fldPLoopSub hp (h.cur_vars <<< (1 : Nat)) h.watch_vec h.watch_stk h.flags h.lit_mark
        (J0, ()) (BitVec.ofNat 64 l) (BitVec.setWidth 64 (wvec[2 * l]'h2l_lt))
        (BitVec.setWidth 64 (wvec[2 * l]'h2l_lt) +
          BitVec.setWidth 64 (wvec[2 * l + 1]'h2l1_lt))) mL := by
  unfold fldPLoopSub
  let off := watchOff wvec l; let sz := watchSize wvec l
  have hbd_le : off + sz ≤ h.wlen.toNat := (fb_modeWatchesInv_layout hwat_l).bounds l hl_lt
  have hoff_w : off = watchOff wvec l := rfl
  have hsz_w : sz = watchSize wvec l := rfl
  have hoff_eq : (wvec[2 * l]'h2l_lt).toNat = off := by
    dsimp only [off]; unfold watchOff; rw [List.getElem?_eq_getElem h2l_lt, Option.getD_some]
  have hsz_eq : (wvec[2 * l + 1]'h2l1_lt).toNat = sz := by
    dsimp only [sz]; unfold watchSize; rw [List.getElem?_eq_getElem h2l1_lt, Option.getD_some]
  have hos64 : (BitVec.setWidth 64 (wvec[2 * l]'h2l_lt) +
      BitVec.setWidth 64 (wvec[2 * l + 1]'h2l1_lt)).toNat = off + sz := by
    rw [fld_off_add_sz_toNat, hoff_eq, hsz_eq]
  have hslice0 := fb_modeWatchesInv_slice hwat_l hl_lt
  refine wp_while_state (ts := [i64, i64])
    (α := Nat × Nat × BitVec 64 × List (BitVec 32) × List (BitVec 8) × List (BitVec 32))
    (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, ()))
    (fun st => off + sz - st.1)
    (fun (p, q, nb1, fl1, lm1, wstk1) m1 =>
      FldPLoopInv h F_cur alen ar vs wstk l off sz (p, q, nb1, fl1, lm1, wstk1) ∧
      FLD_Mem hp h wu nb1 fl1 lm1 wvec wstk1 vs.wsort R m1) ?_ ?_
  · intro Jp0 hJp0; sym => fsteps; ftactic =>
      have hwv_off : BitVec.setWidth 64 (wvec[2 * l]'h2l_lt) = BitVec.ofNat 64 off := by
        apply BitVec.eq_of_toNat_eq
        rw [bv32_zext64_toNat, hoff_eq, fld_ofNat64 (by omega)]
      rw [hwv_off]
      refine hJp0 (off, off, nb, fl, lm, wstk) mL
        ⟨⟨Nat.le_refl _, Nat.le_refl _, Nat.le_add_right _ _, hfl_l, hlm_l, hws_l, hfl_ok,
          fun i hi hnz => absurd (hlm_ok i hi) hnz, hlm_tl, fun _ _ => rfl, ?_,
          by rw [Nat.sub_self]; exact .empty⟩, hmL⟩
      simpa [hoff_w, hsz_w] using hslice0
  · intro Jp0 ⟨p, q, nb1, fl1, lm1, wstk1⟩ m1 ⟨hinv1, hm1⟩ ih1
    dsimp only; rw [Blocks.get_here]; dsimp only
    have ⟨hoq, hqp, hpe, hfl1_l, hlm1_l, hws1_l, hfl1_ok,
      hlm1_wit, hlm1_tl, hout1, hrem1, hpre1⟩ := hinv1
    sym =>
    fsteps_nogrp
    · ftactic =>
        have hp_lt : p < off + sz := by
          rw [← hoff_eq, ← hsz_eq]; first | omega | bv_omega
        have hp_w : p < wstk1.length := by omega
        have hq_w : q < wstk1.length := by omega
        let w0 := wstk1[p]'hp_w
        have hw0_at : wstk1[p]? = some w0 := List.getElem?_eq_getElem hp_w
        have hstep := fb_modeWatchSliceOk_step hrem1 (by omega) hw0_at
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_state (ts := [i64, i64])
            (α := Nat × Nat × BitVec 64 × List (BitVec 32) × List (BitVec 8) × List (BitVec 32))
            (fun st => (BitVec.ofNat 64 st.1, BitVec.ofNat 64 st.2.1, ()))
            (fun (p', q', nb', fl', lm', wstk') m' =>
              off + sz - p' < off + sz - p ∧
              FldPLoopInv h F_cur alen ar vs wstk l off sz (p', q', nb', fl', lm', wstk') ∧
              FLD_Mem hp h wu nb' fl' lm' wvec wstk' vs.wsort R m') ?_ ?_
          · intro _ ⟨p', q', nb', fl', lm', wstk'⟩ m' ⟨hdec', hinv', hm'⟩
            dsimp only; rw [Blocks.get_here]; dsimp only
            sym => fsteps; ftactic =>
              exact ih1 (p', q', nb', fl', lm', wstk') m' hdec' ⟨hinv', hm'⟩
          · intro Js hJs
            sym =>
            fsteps_nogrp
            · ftactic =>
                have hbin : (w0 &&& 0x80000000#32) ≠ 0#32 := by first | assumption | bv_omega
                obtain ⟨hne, hlt_o, hent_o, hrem'⟩ := hstep.1 hbin
                let ot := w0 &&& 0x7FFFFFFF#32
                have hot_mod : ot.toNat = w0.toNat % 2 ^ 31 := fld_lit_mask_toNat w0
                have hot_32 : ot.toNat < 2 ^ 32 := BitVec.isLt _
                have hot_w : ot.toNat < lm1.length := by dsimp only [ot]; omega
                refine wp_join_state (ts := [i64])
                  (α := Nat × BitVec 64 × List (BitVec 32) × List (BitVec 8) × List (BitVec 32))
                  (fun st => (BitVec.ofNat 64 st.1, ()))
                  (fun (q', nb', fl', lm', wstk') m' =>
                    FldPLoopInv h F_cur alen ar vs wstk l off sz (p + 1, q', nb', fl', lm', wstk') ∧
                    FLD_Mem hp h wu nb' fl' lm' wvec wstk' vs.wsort R m')
                  ?_ ?_
                · intro _ ⟨q', nb', fl', lm', wstk'⟩ m' ⟨hinv', hm'⟩
                  dsimp only; rw [Blocks.get_here]; dsimp only
                  sym => fsteps; ftactic =>
                    rw [show BitVec.ofNat 64 p + 1 = BitVec.ofNat 64 (p + 1) from
                      (BitVec.ofNat_add _ _).symm]
                    exact hJs (p + 1, q', nb', fl', lm', wstk') m' ⟨by omega, hinv', hm'⟩
                · intro Jbin hJbin
                  refine wp_join0 (fun m' => m' = m1) (fun _ m' hm' => by
                    subst hm'; rw [Blocks.get_here]
                    refine wp_join0 (fun m'' =>
                        FLD_Mem hp h wu nb1 fl1 (lm1.set ot.toNat 1#8)
                          wvec wstk1 vs.wsort R m'') (fun _ m'' hm'' => by
                        rw [Blocks.get_here]; sym => fsteps; ftactic =>
                          rw [show BitVec.ofNat 64 q + 1 = BitVec.ofNat 64 (q + 1) from
                            (BitVec.ofNat_add _ _).symm]
                          exact hJbin (q + 1, nb1, fl1, lm1.set ot.toNat 1#8, wstk1.set q w0) _
                            ⟨fld_bin_keep_inv hcv hinv1 hp_lt hq_w hw0_at
                              hbin hne hlt_o hent_o hrem', by framecalc⟩) ?_
                    intro Jk_lm hJk_lm
                    simp only [wp_let_zext_eq, wp_let_cmp_eq, liftCmp, CmpOp.evalBits]
                    refine wp_jnz_true ?_ ?_
                    · simp only [Arg.val_var, cast_eq, BitVec.ult,
                        decide_eq_true_eq, BitVec.toNat_setWidth]
                      rw [hcv2]
                      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hlt_o
                    · sym => fsteps; ftactic => framecalc) ?_
                  intro Jelse hJelse
                  exact fld_p_bin_dedup_wp hcv hl_lt (by omega) hlt_o hp_lt
                    hinv1 hrem' hm1 hJbin hJelse
            · ftactic =>
                have hlg : (w0 &&& 0x80000000#32) = 0#32 := by first | assumption | bv_omega
                obtain ⟨h2rem, _, _, _, _, _, hrem'⟩ := hstep.2 hlg
                rw [show BitVec.ofNat 64 p + 2 = BitVec.ofNat 64 (p + 2) from
                  (BitVec.ofNat_add _ _).symm]
                exact hJs (p + 2, q, nb1, fl1, lm1, wstk1) m1
                  ⟨by omega, fld_bin_lg_inv hinv1 (by omega) hrem', hm1⟩
    · ftactic =>
        have hp_ge : off + sz ≤ p := by
          rw [← hoff_eq, ← hsz_eq]; first | omega | bv_omega
        have hp_eq : p = off + sz := by omega
        subst hp_eq; clear hmL
        exact fld_post_p_loop_wp hmx hwc hcv hwle hl_lt hwv_l h2l_lt h2l1_lt
          hoff_w hsz_w hoff_eq hsz_eq hbd_le hwat_l hbin_l hinv1 hm1 hNext

public theorem kissat_flush_large_watches_dedup_wp (Γ : Env)
    (hDefrag : Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplSpec) :
    ∀ xs m Q X, flushLargeWatchesDedupSpec xs m Q X →
      Func.wp Γ kissat_flush_large_watches_dedup_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, F_cur, alen, ar, vs, R, hb, hlen, hwat, hm0, hQ⟩
  change BitVec 64 at hp
  dsimp only [Func.wp, kissat_flush_large_watches_dedup_body]
  have hmx := hb.max_vars_lt; have hwc := hb.wcap_lt; unfold dimacsBound at hmx hwc
  have hcv := hb.cur_vars_le; have hwle := hb.wlen_le
  have hfl0 := hlen .flags (by decide); have hlm0 := hlen .lit_mark (by decide)
  have hwv0 := hlen .watch_vec (by decide); have hws0 := hlen .watch_stk (by decide)
  have hwsrt0 := hlen .wsort (by decide)
  have hcv2 : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat :=
    fld_shl1_toNat (by omega)
  simp only [collectFlushLargeDedupArrs, ArrSet.cons, ArrSet.nil, arrset_simp] at hm0
  sym => fsteps_nogrp; ftactic =>
    have hm0_fld : FLD_Mem hp h h.wusable h.num_binary vs.flags vs.lit_mark vs.watch_vec
        vs.watch_stk vs.wsort R m0 := by
      unfold FLD_Mem; rw [fldHdrBox_eq, fld_hdr_self h]
      framecalc using hm0
    clear hm0
    refine wp_while_state1 (t := i64) (α := Nat × List (BitVec 8))
      (fun st => BitVec.ofNat 64 st.1) (fun st => 2 * h.cur_vars.toNat - st.1)
      (fun (z, lm) mZ => z ≤ 2 * h.cur_vars.toNat ∧ lm.length = 2 * h.max_vars.toNat ∧
        LmZeroInv z lm ∧ LmTailInv (2 * h.cur_vars.toNat) lm vs.lit_mark ∧
        FLD_Mem hp h h.wusable h.num_binary vs.flags lm vs.watch_vec vs.watch_stk vs.wsort
          R mZ) ?_ ?_
    · intro Jz hJz; sym => fsteps; ftactic =>
        exact hJz (0, vs.lit_mark) m0
          ⟨Nat.zero_le _, hlm0, fun _ hi => by omega, fun _ _ => rfl, hm0_fld⟩
    · intro Jz ⟨z, lmZ⟩ mZ ⟨hz_le, hlmZ_l, hdoneZ, htailZ, hmZ⟩ ihZ
      dsimp only; rw [Blocks.get_here]; dsimp only
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hz_lt : z < 2 * h.cur_vars.toNat := by
            have := hcv2; first | omega | bv_omega
          have hz_w : z < lmZ.length := by omega
          sym => fsteps; ftactic =>
            rw [show BitVec.ofNat 64 z + 1 = BitVec.ofNat 64 (z + 1) from
              (BitVec.ofNat_add _ _).symm]
            refine ihZ (z + 1, lmZ.set z 0#8) _ (by omega)
              ⟨by omega, by simp [hlmZ_l], fld_lm_zero_step hz_w hdoneZ,
                fld_lm_tail_set hz_lt htailZ, by framecalc⟩
      · ftactic =>
          have hz_ge : 2 * h.cur_vars.toNat ≤ z := by
            have := hcv2; first | omega | bv_omega
          have hz_eq : z = 2 * h.cur_vars.toNat := by omega
          subst hz_eq; clear hm0_fld; sym => fsteps_nogrp; ftactic =>
            refine wp_while_state1 (t := i64)
              (α := Nat × List (BitVec 32) × List (BitVec 8) × List (BitVec 32) ×
                List (BitVec 32) × BitVec 64 × BitVec 64)
              (fun st => BitVec.ofNat 64 st.1) (fun st => 2 * h.cur_vars.toNat - st.1)
              (fun (l, fl, lm, wvec, wstk, wu, nb) mL =>
                l ≤ 2 * h.cur_vars.toNat ∧ fl.length = h.max_vars.toNat ∧
                lm.length = 2 * h.max_vars.toNat ∧ wvec.length = 4 * h.max_vars.toNat ∧
                wstk.length = h.wcap.toNat ∧
                ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode ar
                  wvec wstk ∧
                BinPrefInv F_cur h.cur_vars.toNat wstk wvec l ∧
                FlagsOkInv h.max_vars.toNat fl vs.flags ∧ LmZeroInv (2 * h.cur_vars.toNat) lm ∧
                LmTailInv (2 * h.cur_vars.toNat) lm vs.lit_mark ∧
                FLD_Mem hp h wu nb fl lm wvec wstk vs.wsort R mL) ?_ ?_
            · intro J0 hJ0; sym => fsteps; ftactic =>
                exact hJ0 (0, vs.flags, lmZ, vs.watch_vec, vs.watch_stk, h.wusable, h.num_binary)
                  mZ ⟨Nat.zero_le _, hfl0, hlmZ_l, hwv0, hws0, hwat, fun _ hj => by omega,
                    fun _ _ => rfl, hdoneZ, htailZ, hmZ⟩
            · intro J0 ⟨l, fl, lm, wvec, wstk, wu, nb⟩ mL
                ⟨hl_le, hfl_l, hlm_l, hwv_l, hws_l, hwat_l, hbin_l, hfl_ok, hlm_ok, hlm_tl, hmL⟩ ihL
              dsimp only; rw [Blocks.get_here]; dsimp only
              sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hl_lt : l < 2 * h.cur_vars.toNat := by
                            have := hcv2; first | omega | bv_omega
                          have h2l_lt : 2 * l < wvec.length := by omega
                          have h2l1_lt : 2 * l + 1 < wvec.length := by omega
                          have h2l_idx : (BitVec.ofNat 64 l <<< 1).toNat = 2 * l :=
                            fld_2l_idx (by omega)
                          have hsz0 : watchSize wvec l = 0 := by
                            have h1 : wvec[2 * l + 1]?.getD 0#32 = wvec[2 * l + 1]'h2l1_lt := by
                              rw [List.getElem?_eq_getElem h2l1_lt, Option.getD_some]
                            unfold watchSize; rw [h1]; first | omega | bv_omega
                          obtain ⟨hwat', hbin'⟩ :=
                            fb_impl_zero_off_post hwat_l hbin_l hl_lt h2l_lt hsz0
                          sym => fsteps; ftactic =>
                            rw [show BitVec.ofNat 64 l + 1 = BitVec.ofNat 64 (l + 1) from
                              (BitVec.ofNat_add _ _).symm]
                            refine ihL (l + 1, fl, lm, wvec.set (2 * l) 0#32, wstk, wu, nb) _
                              (by omega) ⟨by omega, hfl_l, hlm_l, by simp [hwv_l], hws_l, ?_, ?_,
                                hfl_ok, hlm_ok, hlm_tl, by framecalc⟩
                            · simpa [h2l_idx] using hwat'
                            · simpa [BinPrefInv, h2l_idx] using hbin'
                      · ftactic =>
                          have hl_lt : l < 2 * h.cur_vars.toNat := by
                            have := hcv2; first | omega | bv_omega
                          have h2l_lt : 2 * l < wvec.length := by omega
                          have h2l1_lt : 2 * l + 1 < wvec.length := by omega
                          have h2l1_idx :
                              (BitVec.ofNat 64 l <<< 1 + 1).toNat = 2 * l + 1 :=
                            fld_2l1_idx (by omega)
                          exact fld_p_loop_wp hmx hwc hcv hwle hcv2 hl_lt hfl_l hlm_l hwv_l hws_l
                            hwat_l hbin_l hfl_ok hlm_ok hlm_tl hmL
                            fun fl' lm' wvec' wstk' wu' nb' m' hstep' =>
                              ihL (l + 1, fl', lm', wvec', wstk', wu', nb') m' (by omega) hstep'
                      · ftactic =>
                          have hl_ge : 2 * h.cur_vars.toNat ≤ l := by
                            have := hcv2; first | omega | bv_omega
                          have hl_eq : l = 2 * h.cur_vars.toNat := by omega
                          subst hl_eq; clear ihZ ihL hmZ
                          have hpost_nd : Q () mL :=
                            fld_defrag_post_no hb hwle hfl_l hlm_l hwv_l hws_l hwsrt0 hwat_l hbin_l
                              hfl_ok hlm_ok hlm_tl hmL hQ
                          refine wp_join0 (fun m' => Q () m')
                            (fun _ m' hm' => by rw [Blocks.get_here]; sym => fsteps; exact hm') ?_
                          intro Jif hJif
                          refine wp_join0 (fun m' => m' = mL) (fun _ m' hm' => by
                            subst hm'
                            rw [fldHdrBox_eq] at hmL
                            dsimp only; rw [Blocks.get_here]
                            sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rw [← fldHdrBox_eq] at hmL
                                exact fld_defrag_call_wp hDefrag hb hwle hfl_l hlm_l hwv_l hws_l
                                  hwsrt0 hwat_l hbin_l hfl_ok hlm_ok hlm_tl hmL hQ hJif
                            · ftactic => sym => fsteps; exact hpost_nd) ?_
                          intro Jd hJd
                          dsimp only
                          exact fld_defrag_cond_wp hJif hJd hmL hpost_nd

end LeanQbe.T.Examples.Kissat.Proofs.Collect
