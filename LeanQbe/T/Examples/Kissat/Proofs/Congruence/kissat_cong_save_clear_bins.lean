/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_cong_save_clear_bins
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness of `kissat_cong_save_clear_bins`
(`Proofs.Congruence.kissat_cong_save_clear_bins`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence


private theorem scb_modeWatchesInv_cleared {F_cur : List (List Nat)} {h : FullHdr}
    {ar wv' wstk : List (BitVec 32)} {wlen' nb_bin' oom' : BitVec 64}
    (hw0 : ∀ l < 2 * h.cur_vars.toNat, watchOff wv' l = 0 ∧ watchSize wv' l = 0) :
    let h' := (((h.set_wlen wlen').set_wusable 0#64).set_num_binary nb_bin').set_oom oom'
    ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
      ar wv' wstk := by
  intro h'
  have hcv : h'.cur_vars.toNat = h.cur_vars.toNat := rfl
  have hlay : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wv' wstk :=
    { bounds := fun l hl => by
        obtain ⟨ho, hs⟩ := hw0 l (hcv ▸ hl); rw [ho, hs]; omega
      pos_off := fun l hl hpos => by
        obtain ⟨_, hs⟩ := hw0 l (hcv ▸ hl); omega
      disjoint := fun l1 _ hl1 _ _ hpos1 _ => by
        obtain ⟨_, hs⟩ := hw0 l1 (hcv ▸ hl1); omega
      no_sentinel := fun l hl idx hidx => by
        obtain ⟨_, hs⟩ := hw0 l (hcv ▸ hl); omega }
  by_cases hdm : h'.dense_mode = 0#64
  · simp only [ModeWatchesInv, hdm, ↓reduceIte]
    refine ⟨hlay, fun l hl => ?_⟩
    obtain ⟨_, hs⟩ := hw0 l (hcv ▸ hl); rw [hs]; exact .empty
  · simp only [ModeWatchesInv, hdm, ↓reduceIte]
    refine ⟨hlay, fun l hl => ?_⟩
    obtain ⟨_, hs⟩ := hw0 l (hcv ▸ hl); rw [hs]; exact .empty

private theorem scb_lm_zero_step {mv : Nat} {lm : List (BitVec 8)} {zi : Nat}
    (hmk : CongLitMarksClear mv lm) (hzi : zi < 2 * mv) (hlen : lm.length = 2 * mv) :
    CongLitMarksClear mv (lm.set zi 0#8) := by
  intro q hq
  by_cases hqz : q = zi
  · subst hqz; rw [List.getElem?_set_self (by omega), Option.getD_some]
  · rw [List.getElem?_set_ne (by omega)]; exact hmk q hq

private theorem scb_lm_mark_step {mv woff wend wp : Nat}
    {wstk : List (BitVec 32)} {lm : List (BitVec 8)} {ot : BitVec 32}
    (hwp_lo : woff ≤ wp) (hwp_lt : wp < wend)
    (hwstk : wstk[wp]? = some ot) (_hot_lt : (ot &&& 0x7FFFFFFF#32).toNat < lm.length)
    (hbin : (ot &&& 0x80000000#32) ≠ 0#32)
    (hlm : ∀ q < 2 * mv, lm[q]?.getD 0#8 = 0#8 ∨
      ∃ p, woff ≤ p ∧ p < wend ∧ (wstk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
        (wstk[p]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = q) :
    ∀ q < 2 * mv, (lm.set (ot &&& 0x7FFFFFFF#32).toNat 1#8)[q]?.getD 0#8 = 0#8 ∨
      ∃ p, woff ≤ p ∧ p < wend ∧ (wstk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
        (wstk[p]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = q := by
  intro q hq
  by_cases hqo : q = (ot &&& 0x7FFFFFFF#32).toNat
  · right; refine ⟨wp, hwp_lo, hwp_lt, ?_, ?_⟩
    · rw [hwstk, Option.getD_some]; exact hbin
    · rw [hwstk, Option.getD_some, hqo]
  · rw [List.getElem?_set_ne (by omega)]; exact hlm q hq

private theorem scb_lm_clear_bin {mv wend wp ot : Nat}
    {wstk : List (BitVec 32)} {lm : List (BitVec 8)}
    (hot_lt : ot < lm.length)
    (hlm : ∀ q < 2 * mv, lm[q]?.getD 0#8 = 0#8 ∨
      ∃ p, wp ≤ p ∧ p < wend ∧ (wstk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
        (wstk[p]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = q)
    (hwp_eq : (wstk[wp]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = ot) :
    ∀ q < 2 * mv, (lm.set ot 0#8)[q]?.getD 0#8 = 0#8 ∨
      ∃ p, wp + 1 ≤ p ∧ p < wend ∧ (wstk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
        (wstk[p]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = q := by
  intro q hq
  by_cases hqo : q = ot
  · left; subst hqo; rw [List.getElem?_set_self hot_lt, Option.getD_some]
  · rw [List.getElem?_set_ne (by omega)]
    rcases hlm q hq with h0 | ⟨p, hp1, hp2, hb, heq⟩
    · exact Or.inl h0
    · right; exact ⟨p, by
        by_cases hpw : p = wp
        · subst hpw; exact absurd (heq.symm.trans hwp_eq) hqo
        · omega, hp2, hb, heq⟩

private theorem scb_lm_clear_large {mv wend wp : Nat}
    {wstk : List (BitVec 32)} {lm : List (BitVec 8)} {w0 cref : BitVec 32}
    (hw0 : wstk[wp]? = some w0) (hcr : wstk[wp + 1]? = some cref)
    (hw0_0 : (w0 &&& 0x80000000#32) = 0#32) (hcr_lt : cref.toNat < 0x80000000)
    (hlm : ∀ q < 2 * mv, lm[q]?.getD 0#8 = 0#8 ∨
      ∃ p, wp ≤ p ∧ p < wend ∧ (wstk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
        (wstk[p]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = q) :
    ∀ q < 2 * mv, lm[q]?.getD 0#8 = 0#8 ∨
      ∃ p, wp + 2 ≤ p ∧ p < wend ∧ (wstk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
        (wstk[p]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = q := by
  intro q hq
  rcases hlm q hq with h0 | ⟨p, hp1, hp2, hb, heq⟩
  · exact Or.inl h0
  · right
    have hcr_0 : (cref &&& 0x80000000#32) = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 from rfl,
        show (0#32 : BitVec 32).toNat = 0 from rfl]
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and]
      by_cases hk : k = 31
      · subst hk; simp [Nat.testBit_lt_two_pow (show cref.toNat < 2 ^ 31 from hcr_lt)]
      · have htb : Nat.testBit (2 ^ 31) k = false := by
          rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hk)
        simp [htb]
    refine ⟨p, ?_, hp2, hb, heq⟩
    by_cases hp0 : p = wp
    · subst hp0; rw [hw0, Option.getD_some] at hb; exact absurd hw0_0 hb
    · by_cases hp1' : p = wp + 1
      · subst hp1'; rw [hcr, Option.getD_some] at hb; exact absurd hcr_0 hb
      · omega

private theorem scb_slice_of_wv_agree {F_cur : List (List Nat)} {h : FullHdr}
    {ar wv wstk : List (BitVec 32)} {l : Nat}
    (hmw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      ar wv wstk) (hl : l < 2 * h.cur_vars.toNat) :
    if h.dense_mode = 0#64 then
      WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk l
        (watchOff wv l) (watchSize wv l)
    else
      DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk l
        (watchOff wv l) (watchSize wv l) := by
  unfold ModeWatchesInv at hmw
  by_cases hdm : h.dense_mode = 0#64 <;> simp only [hdm, ↓reduceIte] at hmw ⊢
  · exact hmw.slices l hl
  · exact hmw.slices l hl

private theorem scb_watch_bounds_of_mw {F_cur : List (List Nat)} {h : FullHdr}
    {ar wv wstk : List (BitVec 32)} {l : Nat}
    (hmw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      ar wv wstk) (hl : l < 2 * h.cur_vars.toNat) :
    watchOff wv l + watchSize wv l ≤ h.wlen.toNat := by
  unfold ModeWatchesInv at hmw
  by_cases hdm : h.dense_mode = 0#64 <;> simp only [hdm] at hmw
  · exact hmw.layout.bounds l hl
  · exact hmw.layout.bounds l hl

private theorem scb_hdr_comm (h : FullHdr) (wlen' nb oom : BitVec 64) :
    (((h.set_num_binary nb).set_oom oom).set_wlen wlen').set_wusable 0#64 =
      (((h.set_wlen wlen').set_wusable 0#64).set_num_binary nb).set_oom oom := by
  rfl

private theorem scb_slice_bin_lt {F_cur : List (List Nat)} {h : FullHdr}
    {ar wstk : List (BitVec 32)} {l wp rem : Nat} {w0 : BitVec 32}
    (hrem : 0 < rem)
    (hslice : if h.dense_mode = 0#64 then
      WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk l wp rem
     else DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk l wp rem)
    (hw0_get : wstk[wp]? = some w0) (hf_ne : (w0 &&& 0x80000000#32) ≠ 0#32) :
    (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat := by
  by_cases hdm : h.dense_mode = 0#64 <;> simp only [hdm, ↓reduceIte] at hslice
  · cases hslice with
    | empty => omega
    | bin h1 _ _ hlt _ _ => rw [hw0_get] at h1; cases h1; exact hlt
    | large h1 _ h0 _ _ _ => rw [hw0_get] at h1; cases h1; exact absurd h0 hf_ne
  · cases hslice with
    | empty => omega
    | bin h1 _ _ hlt _ _ => rw [hw0_get] at h1; cases h1; exact hlt
    | occ h1 _ h0 _ _ _ _ => rw [hw0_get] at h1; cases h1; exact absurd h0 hf_ne

private theorem scb_slice_bin_ent {F_cur : List (List Nat)} {h : FullHdr}
    {ar wstk : List (BitVec 32)} {l wp rem : Nat} {w0 : BitVec 32}
    (hrem : 0 < rem)
    (hslice : if h.dense_mode = 0#64 then
      WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk l wp rem
     else DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk l wp rem)
    (hw0_get : wstk[wp]? = some w0) (hf_ne : (w0 &&& 0x80000000#32) ≠ 0#32) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l, (w0 &&& 0x7FFFFFFF#32).toNat]) := by
  by_cases hdm : h.dense_mode = 0#64 <;> simp only [hdm, ↓reduceIte] at hslice
  · cases hslice with
    | empty => omega
    | bin h1 _ _ _ hent _ => rw [hw0_get] at h1; cases h1; exact hent
    | large h1 _ h0 _ _ _ => rw [hw0_get] at h1; cases h1; exact absurd h0 hf_ne
  · cases hslice with
    | empty => omega
    | bin h1 _ _ _ hent _ => rw [hw0_get] at h1; cases h1; exact hent
    | occ h1 _ h0 _ _ _ _ => rw [hw0_get] at h1; cases h1; exact absurd h0 hf_ne

private theorem scb_slice_cref_lt {F_cur : List (List Nat)} {h : FullHdr}
    {ar wstk : List (BitVec 32)} {l wp rem : Nat} {w0 cr : BitVec 32}
    (hrem : 0 < rem)
    (hslice : if h.dense_mode = 0#64 then
      WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk l wp rem
     else DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk l wp rem)
    (hw0_get : wstk[wp]? = some w0) (hcr_get : wstk[wp + 1]? = some cr)
    (hf0 : (w0 &&& 0x80000000#32) = 0#32) :
    cr.toNat < 0x80000000 := by
  by_cases hdm : h.dense_mode = 0#64 <;> simp only [hdm, ↓reduceIte] at hslice
  · cases hslice with
    | empty => omega
    | bin h1 hf _ _ _ _ => rw [hw0_get] at h1; cases h1; exact absurd hf0 hf
    | large h1 h2 _ hc _ _ => rw [hw0_get] at h1; rw [hcr_get] at h2; cases h1; cases h2; exact hc
  · cases hslice with
    | empty => omega
    | bin h1 hf _ _ _ _ => rw [hw0_get] at h1; cases h1; exact absurd hf0 hf
    | occ h1 h2 _ _ hc _ _ => rw [hw0_get] at h1; rw [hcr_get] at h2; cases h1; cases h2; exact hc

private theorem scb_clear_marks_loop_wp {Γ : Env} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {ar : List (BitVec 32)}
    {wv1 : List (BitVec 32)} {lm2 : List (BitVec 8)} {buf2 : List (BitVec 32)}
    {hp buf_p : BitVec 64} {nb_bin2 oom2 nb' : BitVec 64}
    {l woff wsz : BitVec 64} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post [i64]} {X : XPost} {J2 : Cont [i64]}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hmx : h.max_vars.toNat < 2 * 2 ^ 28) (hwc : h.wcap.toNat < 2 * 2 ^ 28)
    (hwl_le : h.wlen.toNat ≤ h.wcap.toNat)
    (hwstl : vs.watch_stk.length = h.wcap.toNat) (hlm2l : lm2.length = 2 * h.max_vars.toNat)
    (hoff_n : woff.toNat = watchOff vs.watch_vec l.toNat)
    (hwsz_n : wsz.toNat = watchSize vs.watch_vec l.toNat)
    (hwbd : watchOff vs.watch_vec l.toNat + watchSize vs.watch_vec l.toNat ≤ h.wlen.toNat)
    (hwend_n : (woff + wsz).toNat = woff.toNat + wsz.toNat)
    (hslice0 : if h.dense_mode = 0#64 then
        WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar vs.watch_stk l.toNat
          (watchOff vs.watch_vec l.toNat) (watchSize vs.watch_vec l.toNat)
      else DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar vs.watch_stk l.toNat
          (watchOff vs.watch_vec l.toNat) (watchSize vs.watch_vec l.toNat))
    (hlm2_cov : ∀ q < 2 * h.max_vars.toNat, lm2[q]?.getD 0#8 = 0#8 ∨
      ∃ p, woff.toNat ≤ p ∧ p < (woff + wsz).toNat ∧
        (vs.watch_stk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
        (vs.watch_stk[p]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = q)
    (hm1 : (Eq ((h.set_num_binary nb_bin2).set_oom oom2 |>.At hp) ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec wv1 ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i8) h.lit_mark lm2 ⋆
      array (t := i32) buf_p buf2 ⋆ R) m1)
    (hcont : ∀ lm3 : List (BitVec 8), ∀ m2 : Mem 64,
      lm3.length = 2 * h.max_vars.toNat → CongLitMarksClear h.max_vars.toNat lm3 →
      (Eq ((h.set_num_binary nb_bin2).set_oom oom2 |>.At hp) ⋆
        array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec wv1 ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i8) h.lit_mark lm3 ⋆
        array (t := i32) buf_p buf2 ⋆ R) m2 →
      wp Γ Q X (.jump J2 (.var nb', ())) m2) :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun Js => .cons (fun wp2 =>
          .let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool (by decide),
                   args := (.var wp2.1, .var (woff + wsz), ()) } fun cond =>
            .jnz (.var cond.1)
              (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                       args := (.var wp2.1, .imm 4, ()) } fun off =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (.var h.watch_stk, .var off.1, ()) } fun addr =>
                  .load i32 (.var addr.1) fun w0 =>
                    .group (sig := [[i64]])
                      (fun _Js1 => .cons (fun p => .jump Js.1 (.var p.1, ())) .nil)
                      fun Js =>
                      .let_ { sig := [i32, i32], code := OpCode.and i32,
                              args := (.var w0, .imm 0x80000000, ()) } fun bf =>
                        .let_ { sig := [i32, i32], code := OpCode.cmp .ne i32 .bool (by decide),
                                args := (.var bf.1, .imm 0, ()) } fun is_bin =>
                          .jnz (.var is_bin.1)
                            (.let_ { sig := [i32, i32], code := OpCode.and i32,
                                     args := (.var w0, .imm 0x7FFFFFFF, ()) } fun ot =>
                              .group (sig := [[]])
                                (fun _Js2 => .cons (fun _ =>
                                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                                          args := (.var wp2.1, .imm 1, ()) } fun wp2' =>
                                    .jump Js.1 (.var wp2'.1, ())) .nil)
                                fun Js2 =>
                                .let_ { sig := [i32], code := OpCode.zext 32 64,
                                        args := (.var ot.1, ()) } fun ot64 =>
                                  .let_ { sig := [i64, i64],
                                           code := OpCode.cmp .ult i64 .bool (by decide),
                                           args := (.var ot64.1, .var (h.cur_vars <<< 1#64), ()) }
                                    fun in_bd =>
                                    .jnz (.var in_bd.1)
                                      (.let_ { sig := [i32], code := OpCode.zext 32 64,
                                               args := (.var ot.1, ()) } fun ot64b =>
                                        .let_ { sig := [i64, i64], code := OpCode.add i64,
                                                args := (.var h.lit_mark, .var ot64b.1, ()) }
                                          fun lm_a =>
                                          .let_ { sig := [i32], code := OpCode.trunc 32 8,
                                                  args := (.imm 0, ()) } fun z8 =>
                                            .store (.var z8.1) (.var lm_a.1) (.jump Js2.1 ()))
                                      (.jump Js2.1 ()))
                            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                     args := (.var wp2.1, .imm 2, ()) } fun wp2' =>
                              .jump Js.1 (.var wp2'.1, ())))
              (.jump J2 (.var nb', ()))) .nil)
        fun Js => .jump Js.1 (.var woff, ())) m1 := by
  refine wp_loop_inv (ts := [i64])
    (fun (wp2, ()) m2 => woff.toNat ≤ wp2.toNat ∧ wp2.toNat ≤ (woff + wsz).toNat ∧
      ∃ (rem2 : Nat) (lm3 : List (BitVec 8)),
        wp2.toNat + rem2 = (woff + wsz).toNat ∧
        (if h.dense_mode = 0#64 then
          WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar vs.watch_stk
            l.toNat wp2.toNat rem2
         else DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar
            vs.watch_stk l.toNat wp2.toNat rem2) ∧
        lm3.length = 2 * h.max_vars.toNat ∧
        (∀ q < 2 * h.max_vars.toNat, lm3[q]?.getD 0#8 = 0#8 ∨
          ∃ p, wp2.toNat ≤ p ∧ p < (woff + wsz).toNat ∧
            (vs.watch_stk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
            (vs.watch_stk[p]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = q) ∧
        (Eq ((h.set_num_binary nb_bin2).set_oom oom2 |>.At hp) ⋆
          array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec wv1 ⋆
          array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i8) h.lit_mark lm3 ⋆
          array (t := i32) buf_p buf2 ⋆ R) m2)
    (fun (wp2, ()) _ => (woff + wsz).toNat - wp2.toNat)
    (fun Jw2 hJw2 => by
      sym =>
        fsteps
        ftactic =>
          exact ⟨Nat.le_refl _, by omega, wsz.toNat, lm2, hwend_n.symm,
            by rwa [hoff_n, hwsz_n], hlm2l, hlm2_cov, hm1⟩)
    (fun Jw2 (wp2, ()) m2
      ⟨hwp2_lo, hwp2_hi, rem2, lm3, hrem2_eq, hslice2, hlm3l, hlm3_cov, hm2⟩ ihw2 => ?_)
  rw [Blocks.get_here]; dsimp only
  sym =>
    fstep; fstep
    · ftactic => {
    have hwp2_lt : wp2.toNat < (woff + wsz).toNat := by bv_omega
    have hrem2_pos : 0 < rem2 := by omega
    obtain ⟨w0', hw0'_get, hpop'⟩ := cg_slice_pop_step hslice2 hrem2_pos
    have hwp2_arr : wp2.toNat < vs.watch_stk.length := by omega
    have hw0'_eq : vs.watch_stk[wp2.toNat]'hwp2_arr = w0' := by
      rw [List.getElem?_eq_getElem hwp2_arr] at hw0'_get; exact Option.some.inj hw0'_get
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine wp_join_group (ts := [i64])
            (fun (wp2', ()) m3 => wp2'.toNat > wp2.toNat ∧ woff.toNat ≤ wp2'.toNat ∧
              wp2'.toNat ≤ (woff + wsz).toNat ∧
              ∃ (rem3 : Nat) (lm4 : List (BitVec 8)),
                wp2'.toNat + rem3 = (woff + wsz).toNat ∧
                (if h.dense_mode = 0#64 then
                  WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar vs.watch_stk
                    l.toNat wp2'.toNat rem3
                 else DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar
                    vs.watch_stk l.toNat wp2'.toNat rem3) ∧
                lm4.length = 2 * h.max_vars.toNat ∧
                (∀ q < 2 * h.max_vars.toNat, lm4[q]?.getD 0#8 = 0#8 ∨
                  ∃ p, wp2'.toNat ≤ p ∧ p < (woff + wsz).toNat ∧
                    (vs.watch_stk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
                    (vs.watch_stk[p]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = q) ∧
                (Eq ((h.set_num_binary nb_bin2).set_oom oom2 |>.At hp) ⋆
                  array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec wv1 ⋆
                  array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i8) h.lit_mark lm4 ⋆
                  array (t := i32) buf_p buf2 ⋆ R) m3)
            ?_ ?_
          · rintro _ ⟨wp2', ⟨⟩⟩ m3
              ⟨hwp_gt, hlo3, hhi3, rem3, lm4, hrem3, hslice3, hlm4l, hlm4_cov, hm3⟩
            sym =>
              fsteps
              · ftactic => omega
              · ftactic => exact ⟨hlo3, hhi3, rem3, lm4, hrem3, hslice3, hlm4l, hlm4_cov, hm3⟩
          · rintro J _
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rcases hpop' with ⟨hf_ne', _, hrest'⟩ | ⟨hf0', _⟩
                  · have hwp2_1 : (wp2 + 1 : BitVec 64).toNat = wp2.toNat + 1 := by bv_omega
                    have hot_lt : (w0' &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat :=
                      scb_slice_bin_lt hrem2_pos hslice2 hw0'_get hf_ne'
                    have hot_lm : (w0' &&& 0x7FFFFFFF#32).toNat < lm3.length := by omega
                    have hidx_eq : (vs.watch_stk[wp2.toNat]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat =
                        vs.watch_stk[wp2.toNat].toNat % 2 ^ 31 := by
                      rw [hw0'_get, Option.getD_some, hw0'_eq, BitVec.toNat_and]
                      exact Nat.and_two_pow_sub_one_eq_mod _ 31
                    have hcv_bd : h.cur_vars.toNat < 2 * 2 ^ 28 := by omega
                    have hshl_cv : (h.cur_vars <<< 1#64).toNat = 2 * h.cur_vars.toNat := by
                      change (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat
                      rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
                    have hin_bd : (BitVec.setWidth 64 (vs.watch_stk[wp2.toNat] &&& 2147483647)).ult
                        (h.cur_vars <<< 1#64) = true := by
                      rw [hw0'_eq]; simp only [BitVec.ult, decide_eq_true_eq]
                      rw [hshl_cv]; bv_omega
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine wp_join_group (ts := []) (fun _ m3 => ∃ lm4 : List (BitVec 8),
                            lm4.length = 2 * h.max_vars.toNat ∧
                            (∀ q < 2 * h.max_vars.toNat, lm4[q]?.getD 0#8 = 0#8 ∨
                              ∃ p, wp2.toNat + 1 ≤ p ∧ p < (woff + wsz).toNat ∧
                                (vs.watch_stk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
                                (vs.watch_stk[p]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = q) ∧
                            (Eq ((h.set_num_binary nb_bin2).set_oom oom2 |>.At hp) ⋆
                              array (t := i8) h.values vs.values ⋆
                              array (t := i32) h.watch_vec wv1 ⋆
                              array (t := i32) h.watch_stk vs.watch_stk ⋆
                              array (t := i8) h.lit_mark lm4 ⋆ array (t := i32) buf_p buf2 ⋆ R) m3)
                            ?_ ?_
                          · rintro _ ⟨⟩ m3 ⟨lm4, hlm4l, hlm4_cov, hm3⟩
                            sym =>
                              fsteps
                              ftactic =>
                                exact ⟨by rw [hwp2_1]; omega, by rw [hwp2_1]; omega,
                                  by rw [hwp2_1]; omega, rem2 - 1, lm4, by rw [hwp2_1]; omega,
                                  by rwa [hwp2_1], hlm4l,
                                  by simp only [hwp2_1]; exact hlm4_cov, hm3⟩
                          · rintro Js2 hJs2
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rename_i _ pk pk_h hpk hm'
                                rw [pk_h] at hpk hm'
                                have hcov' := scb_lm_clear_bin
                                  (by rw [← hidx_eq, hw0'_get, Option.getD_some]; exact hot_lm)
                                  hlm3_cov hidx_eq
                                exact ⟨_, hpk.trans hlm3l, hcov', sep_cast hm' (by ac_rfl)⟩
                  · exact absurd (hw0'_eq ▸ hf0') ‹_›
              · ftactic =>
                  rcases hpop' with ⟨hf_ne', _⟩ | ⟨hf0', _, cr', hcr'_get, _, hrest'⟩
                  · exact absurd (hw0'_eq ▸ ‹_›) hf_ne'
                  · have hwp2_2 : (wp2 + 2 : BitVec 64).toNat = wp2.toNat + 2 := by bv_omega
                    have hcr'_lt : cr'.toNat < 0x80000000 :=
                      scb_slice_cref_lt hrem2_pos hslice2 hw0'_get hcr'_get hf0'
                    sym =>
                      fsteps
                      ftactic =>
                        exact ⟨by rw [hwp2_2]; omega, by rw [hwp2_2]; omega,
                          by rw [hwp2_2]; omega, rem2 - 2, lm3, by rw [hwp2_2]; omega,
                          by rwa [hwp2_2], hlm3l,
                          by
                            simp only [hwp2_2]
                            exact scb_lm_clear_large hw0'_get hcr'_get hf0' hcr'_lt hlm3_cov,
                          hm2⟩
      }
    · ftactic => {
    have hwp2_eq : wp2.toNat = (woff + wsz).toNat := by omega
    have hmk3 : CongLitMarksClear h.max_vars.toNat lm3 := fun q hq => by
      rcases hlm3_cov q hq with h0 | ⟨p, hp1, hp2, _⟩
      · exact h0
      · omega
    exact hcont lm3 m2 hlm3l hmk3 hm2
      }

private theorem scb_buf_ok_set2 {F_cur : List (List Nat)} {cv nb : Nat}
    {l64 : BitVec 64} {ot : BitVec 32} {buf2 : List (BitVec 32)}
    (hl_lt : l64.toNat < 2 * cv) (hot_lt : ot.toNat < 2 * cv) (hcv_bd : 2 * cv < 2 ^ 32)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l64.toNat, ot.toNat]))
    (hnb_even : nb % 2 = 0) (hnb_bd : nb + 2 ≤ buf2.length)
    (hbuf_ok : ∀ k, 2 * k + 1 < nb →
      (buf2[2 * k]?.getD 0#32).toNat < 2 * cv ∧
      (buf2[2 * k + 1]?.getD 0#32).toNat < 2 * cv ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(buf2[2 * k]?.getD 0#32).toNat, (buf2[2 * k + 1]?.getD 0#32).toNat])) :
    let buf3 := (buf2.set nb (l64.truncate 32)).set (nb + 1) ot
    ∀ k, 2 * k + 1 < nb + 2 →
      (buf3[2 * k]?.getD 0#32).toNat < 2 * cv ∧
      (buf3[2 * k + 1]?.getD 0#32).toNat < 2 * cv ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(buf3[2 * k]?.getD 0#32).toNat, (buf3[2 * k + 1]?.getD 0#32).toNat]) := by
  intro buf3 k hk
  by_cases hlt : 2 * k + 1 < nb
  · have hne1 : nb ≠ 2 * k := by omega
    have hne2 : nb + 1 ≠ 2 * k := by omega
    have hne3 : nb ≠ 2 * k + 1 := by omega
    have hne4 : nb + 1 ≠ 2 * k + 1 := by omega
    simp only [buf3, List.getElem?_set_ne hne2, List.getElem?_set_ne hne1,
      List.getElem?_set_ne hne4, List.getElem?_set_ne hne3]
    exact hbuf_ok k hlt
  · have hk_eq : 2 * k = nb := by omega
    have hk1_eq : 2 * k + 1 = nb + 1 := by omega
    have hlen1 : nb < (buf2.set nb (l64.truncate 32)).length := by simp; omega
    have hlen2 : nb + 1 < (buf2.set nb (l64.truncate 32)).length := by simp; omega
    have hb0 : buf3[2 * k]? = some (l64.truncate 32) := by
      rw [hk_eq]; simp only [buf3, List.getElem?_set_ne (by omega : nb + 1 ≠ nb),
        List.getElem?_set_self (by omega : nb < buf2.length)]
    have hb1 : buf3[2 * k + 1]? = some ot := by
      rw [hk1_eq]; simp only [buf3, List.getElem?_set_self hlen2]
    have hl_tr : (l64.truncate 32).toNat = l64.toNat := by
      change (l64.setWidth 32).toNat = l64.toNat
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    rw [hb0, hb1, Option.getD_some, Option.getD_some, hl_tr]
    exact ⟨hl_lt, hot_lt, hent⟩

private theorem scb_hdr_nb_comm (h : FullHdr) (nb nb' oom : BitVec 64) :
    ((h.set_num_binary nb).set_oom oom).set_num_binary nb' =
      (h.set_num_binary nb').set_oom oom := rfl

@[reducible] private noncomputable def scb_dec_nb_expr {rs : List Ty} (hp nb' l : BitVec 64)
    (ot : BitVec 32)
    (Jnb : Cont [i64]) : Expr Val Cont rs :=
  .group (sig := [[]])
    (fun _Js => .cons (fun _ => .jump Jnb (.var nb', ())) .nil)
    fun Js =>
      .let_ { sig := [i32], code := OpCode.zext 32 64, args := (.var ot, ()) } fun ot64 =>
        .let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool (by decide),
                args := (.var l, .var ot64.1, ()) } fun is_lt =>
          .jnz (.var is_lt.1)
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (.var hp, .imm 504, ()) } fun pa =>
              .load i64 (.var pa.1) fun nb_v =>
                .let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool (by decide),
                        args := (.var nb_v, .imm 0, ()) } fun pos =>
                  .jnz (.var pos.1)
                    (.let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (.var hp, .imm 504, ()) } fun pa2 =>
                      .load i64 (.var pa2.1) fun nb_v2 =>
                        .let_ { sig := [i64, i64], code := OpCode.sub i64,
                                args := (.var nb_v2, .imm 1, ()) } fun nb_d =>
                          .let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (.var hp, .imm 504, ()) } fun pa3 =>
                            .store (.var nb_d.1) (.var pa3.1) (.jump Js.1 ()))
                    (.jump Js.1 ()))
            (.jump Js.1 ())

private theorem scb_dec_nb_wp {Γ : Env} {h : FullHdr} {vs : ArrVals}
    {wv1 : List (BitVec 32)} {lm2 : List (BitVec 8)} {buf2 : List (BitVec 32)}
    {hp buf_p nb_bin2 oom2 nb' l : BitVec 64} {ot : BitVec 32}
    {R : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i64]} {X : XPost} {Jnb : Cont [i64]}
    (hm2 : (Eq ((h.set_num_binary nb_bin2).set_oom oom2 |>.At hp) ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec wv1 ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i8) h.lit_mark lm2 ⋆
      array (t := i32) buf_p buf2 ⋆ R) m2)
    (hcont : ∀ nb_bin3 : BitVec 64, ∀ m3 : Mem 64,
      (Eq ((h.set_num_binary nb_bin3).set_oom oom2 |>.At hp) ⋆
        array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec wv1 ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i8) h.lit_mark lm2 ⋆
        array (t := i32) buf_p buf2 ⋆ R) m3 →
      wp Γ Q X (.jump Jnb (.var nb', ())) m3) :
    wp Γ Q X (scb_dec_nb_expr hp nb' l ot Jnb) m2 := by
  refine wp_join_group (ts := []) (fun _ m3 => ∃ nb_bin3 : BitVec 64,
    (Eq ((h.set_num_binary nb_bin3).set_oom oom2 |>.At hp) ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec wv1 ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i8) h.lit_mark lm2 ⋆
      array (t := i32) buf_p buf2 ⋆ R) m3) ?_ ?_
  · rintro _ ⟨⟩ m3 ⟨nb_bin3, hm3⟩
    exact hcont nb_bin3 m3 hm3
  · rintro _Js hJs
    sym =>
      fsteps
      · ftactic =>
          rename_i hm3
          rw [scb_hdr_nb_comm] at hm3
          exact ⟨nb_bin2 - 1#64, sep_cast hm3 (by ac_rfl)⟩
      · ftactic => exact ⟨nb_bin2, hm2⟩
      · ftactic => exact ⟨nb_bin2, hm2⟩

@[reducible] private noncomputable def scb_mark_bins_emit_expr {rs : List Ty}
    (hp buf_p cap nb' l : BitVec 64)
    (ot : BitVec 32) (Jnb : Cont [i64]) : Expr Val Cont rs :=
  .group (sig := [[i64]])
    (fun _Js => .cons (fun p => .jump Jnb (.var p.1, ())) .nil)
    fun Js =>
      .let_ { sig := [i32], code := OpCode.zext 32 64, args := (.var ot, ()) } fun ot64 =>
        .let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool (by decide),
                args := (.var l, .var ot64.1, ()) } fun is_lt =>
          .jnz (.var is_lt.1)
            (.group (sig := [[i64]])
              (fun _Js2 => .cons (fun p => .jump Js.1 (.var p.1, ())) .nil)
              fun Js2 =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (.var nb', .imm 2, ()) } fun nb2 =>
                  .let_ { sig := [i64, i64], code := OpCode.cmp .ule i64 .bool (by decide),
                          args := (.var nb2.1, .var cap, ()) } fun fits =>
                    .jnz (.var fits.1)
                      (.let_ { sig := [i64, i64], code := OpCode.mul i64,
                               args := (.var nb', .imm 4, ()) } fun off0 =>
                        .let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (.var buf_p, .var off0.1, ()) } fun p0 =>
                          .let_ { sig := [i64], code := OpCode.trunc 64 32,
                                  args := (.var l, ()) } fun l32 =>
                            .store (.var l32.1) (.var p0.1)
                              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                       args := (.var nb', .imm 1, ()) } fun nb1 =>
                                .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                         args := (.var nb1.1, .imm 4, ()) } fun off1 =>
                                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                                           args := (.var buf_p, .var off1.1, ()) } fun p1 =>
                                    .store (t := i32) (.var ot) (.var p1.1)
                                      (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                               args := (.var nb', .imm 2, ()) } fun nb2b =>
                                        .jump Js2.1 (.var nb2b.1, ()))))
                      (.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (.var hp, .imm 760, ()) } fun poom =>
                        .store (t := i64) (.imm 1) (.var poom.1)
                          (.jump Js2.1 (.var nb', ()))))
            (.jump Js.1 (.var nb', ()))

private theorem scb_mark_bins_emit_wp {Γ : Env} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    {wv1 : List (BitVec 32)} {lm3 : List (BitVec 8)} {buf2 : List (BitVec 32)}
    {hp buf_p cap nb_bin2 oom2 nb' l : BitVec 64} {ot : BitVec 32}
    {R : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i64]} {X : XPost} {Jnb : Cont [i64]}
    (hcv_bd : 2 * h.cur_vars.toNat < 2 ^ 32)
    (hl_lt : l.toNat < 2 * h.cur_vars.toNat) (hot_lt : ot.toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l.toNat, ot.toNat]))
    (hcap_le : cap.toNat ≤ buf2.length) (hbuf_bd : buf2.length < 2 ^ 61)
    (hnb'_le : nb'.toNat ≤ cap.toNat) (hnb'_even : nb'.toNat % 2 = 0)
    (hbuf2_ok : ∀ k, 2 * k + 1 < nb'.toNat →
      (buf2[2 * k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (buf2[2 * k + 1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(buf2[2 * k]?.getD 0#32).toNat, (buf2[2 * k + 1]?.getD 0#32).toNat]))
    (hm2 : (Eq ((h.set_num_binary nb_bin2).set_oom oom2 |>.At hp) ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec wv1 ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i8) h.lit_mark lm3 ⋆
      array (t := i32) buf_p buf2 ⋆ R) m2)
    (hcont : ∀ (nb'' oom3 : BitVec 64) (buf3 : List (BitVec 32)) (m3 : Mem 64),
      nb''.toNat ≤ cap.toNat → nb''.toNat % 2 = 0 → buf3.length = buf2.length →
      (∀ k, 2 * k + 1 < nb''.toNat →
        (buf3[2 * k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
        (buf3[2 * k + 1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause [(buf3[2 * k]?.getD 0#32).toNat, (buf3[2 * k + 1]?.getD 0#32).toNat])) →
      (Eq ((h.set_num_binary nb_bin2).set_oom oom3 |>.At hp) ⋆
        array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec wv1 ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i8) h.lit_mark lm3 ⋆
        array (t := i32) buf_p buf3 ⋆ R) m3 →
      wp Γ Q X (.jump Jnb (.var nb'', ())) m3) :
    wp Γ Q X (scb_mark_bins_emit_expr hp buf_p cap nb' l ot Jnb) m2 := by
  let P_emit : Tup Val [i64] → Mem 64 → Prop := fun (nb'', ()) m3 =>
    nb''.toNat ≤ cap.toNat ∧ nb''.toNat % 2 = 0 ∧
    ∃ (oom3 : BitVec 64) (buf3 : List (BitVec 32)),
      buf3.length = buf2.length ∧
      (∀ k, 2 * k + 1 < nb''.toNat →
        (buf3[2 * k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
        (buf3[2 * k + 1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause [(buf3[2 * k]?.getD 0#32).toNat, (buf3[2 * k + 1]?.getD 0#32).toNat])) ∧
      (Eq ((h.set_num_binary nb_bin2).set_oom oom3 |>.At hp) ⋆
        array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec wv1 ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i8) h.lit_mark lm3 ⋆
        array (t := i32) buf_p buf3 ⋆ R) m3
  refine wp_join_group (ts := [i64]) P_emit ?_ ?_
  · rintro _ ⟨nb'', ⟨⟩⟩ m3 ⟨hnb3_le, hnb3_even, oom3, buf3, hbuf3l, hbuf3_ok, hm3⟩
    exact hcont nb'' oom3 buf3 m3 hnb3_le hnb3_even hbuf3l hbuf3_ok hm3
  · rintro _Js hJs
    sym =>
      fstep; fstep; fstep
      · ftactic => {
      refine wp_join_group (ts := [i64]) P_emit ?_ ?_
      · rintro _ ⟨nb'', ⟨⟩⟩ m3 hP
        exact hJs (nb'', ()) m3 hP
      · rintro _Js2 hJs2
        sym =>
          fstep; fstep; fstep
          · ftactic => {
          have hnb_2 : (nb' + 2 : BitVec 64).toNat = nb'.toNat + 2 := by bv_omega
          have hfits : nb'.toNat + 2 ≤ cap.toNat := hc
          have hbuf_0bd : nb'.toNat < buf2.length := by omega
          have hbuf_1bd : nb'.toNat + 1 < buf2.length := by omega
          sym =>
            fsteps
            ftactic =>
              rename_i _ pk2 pk2_h hpk2 _ pk1 pk1_h hpk1 hm3
              subst pk1; subst pk2
              have hbuf3_ok : ∀ k, 2 * k + 1 < (nb' + 2).toNat →
                  ((buf2.set nb'.toNat (l.truncate 32) |>.set (nb'.toNat + 1) ot)[2 * k]?.getD
                    0#32).toNat < 2 * h.cur_vars.toNat ∧
                  ((buf2.set nb'.toNat (l.truncate 32) |>.set (nb'.toNat + 1) ot)[2 * k + 1]?.getD
                    0#32).toNat < 2 * h.cur_vars.toNat ∧
                  (cnfOfClauses F_cur).EntailsClause
                    (cnfClause [
                      ((buf2.set nb'.toNat (l.truncate 32) |>.set (nb'.toNat + 1) ot)[2 * k]?.getD
                        0#32).toNat,
                      ((buf2.set nb'.toNat (l.truncate 32) |>.set (nb'.toNat + 1) ot)[
                        2 * k + 1]?.getD 0#32).toNat]) := by
                rw [hnb_2]
                exact scb_buf_ok_set2 hl_lt hot_lt hcv_bd hent hnb'_even (by omega) hbuf2_ok
              exact ⟨by rw [hnb_2]; omega, by rw [hnb_2]; omega, oom2, _,
                by simp only [List.length_set], hbuf3_ok, sep_cast hm3 (by ac_rfl)⟩
            }
          · ftactic => {
          sym =>
            fsteps
            ftactic =>
              rename_i hm3
              exact ⟨hnb'_le, hnb'_even, 1#64, buf2, rfl, hbuf2_ok, sep_cast hm3 (by ac_rfl)⟩
            }
        }
      · fsteps
        ftactic => exact ⟨hnb'_le, hnb'_even, oom2, buf2, rfl, hbuf2_ok, hm2⟩

@[reducible] private noncomputable def scb_mark_bins_step_expr
    (h : FullHdr) (hp buf_p cap nb' wp0 l : BitVec 64) (lfix : Bool)
    (Jw1 : Cont [i64, i64]) : Expr Val Cont [i64] :=
  .let_ { sig := [i64, i64], code := OpCode.mul i64, args := (.var wp0, .imm 4, ()) } fun off =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (.var h.watch_stk, .var off.1, ()) } fun addr =>
      .load i32 (.var addr.1) fun w0 =>
        .group (sig := [[i64, i64]])
          (fun _Js => .cons (fun q => .jump Jw1 (.var q.1, .var q.2.1, ())) .nil)
          fun Js =>
            .let_ { sig := [i32, i32], code := OpCode.and i32,
                    args := (.var w0, .imm 0x80000000, ()) } fun bf =>
              .let_ { sig := [i32, i32], code := OpCode.cmp .ne i32 .bool (by decide),
                      args := (.var bf.1, .imm 0, ()) } fun is_bin =>
                .jnz (.var is_bin.1)
                  (.let_ { sig := [i32, i32], code := OpCode.and i32,
                           args := (.var w0, .imm 0x7FFFFFFF, ()) } fun ot =>
                    .group (sig := [[Ty.bool]])
                      (fun _Js1 => .cons (fun p_of =>
                        .group (sig := [[i64]])
                          (fun _Js2 => .cons (fun p_nb =>
                            .let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (.var wp0, .imm 1, ()) } fun wp1 =>
                              .jump Js.1 (.var p_nb.1, .var wp1.1, ())) .nil)
                          fun Js_nb =>
                            .group (sig := [[]])
                              (fun _Js3 => .cons (fun _ =>
                                scb_dec_nb_expr hp nb' l ot.1 Js_nb.1) .nil)
                              fun Js_dec =>
                                .jnz (.var lfix) (.jump Js_dec.1 ())
                                  (.jnz (.var p_of.1) (.jump Js_dec.1 ())
                                    (.group (sig := [[i64]])
                                      (fun _Js4 => .cons (fun p_e =>
                                        .jump Js_nb.1 (.var p_e.1, ())) .nil)
                                      fun Js_e =>
                                        .group (sig := [[]])
                                          (fun _Js5 => .cons (fun _ =>
                                            .group (sig := [[]])
                                              (fun _Js6 => .cons (fun _ =>
                                                scb_mark_bins_emit_expr
                                                  hp buf_p cap nb' l ot.1 Js_e.1) .nil)
                                              fun Js_mk =>
                                                .let_ { sig := [i32], code := OpCode.zext 32 64,
                                                        args := (.var ot.1, ()) } fun ot64 =>
                                                  .let_ { sig := [i64, i64],
                                                          code := OpCode.cmp .ult i64 .bool
                                                            (by decide),
                                                          args := (.var ot64.1,
                                                            .var (h.cur_vars <<< 1#64), ()) }
                                                    fun in_bd =>
                                                      .jnz (.var in_bd.1)
                                                        (.let_ { sig := [i32],
                                                                 code := OpCode.zext 32 64,
                                                                 args := (.var ot.1, ()) }
                                                          fun ot64b =>
                                                          .let_ { sig := [i64, i64],
                                                                  code := OpCode.add i64,
                                                                  args := (.var h.lit_mark,
                                                                    .var ot64b.1, ()) } fun lma =>
                                                            .let_ { sig := [i32],
                                                                    code := OpCode.trunc 32 8,
                                                                    args := (.imm 1, ()) } fun o8 =>
                                                              .store (.var o8.1) (.var lma.1)
                                                                (.jump Js_mk.1 ()))
                                                        (.jump Js_mk.1 ())) .nil)
                                          fun Js_m =>
                                            .let_ { sig := [i32], code := OpCode.zext 32 64,
                                                    args := (.var ot.1, ()) } fun ot64 =>
                                              .let_ { sig := [i64, i64],
                                                      code := OpCode.cmp .ult i64 .bool (by decide),
                                                      args := (.var ot64.1,
                                                        .var (h.cur_vars <<< 1#64), ()) }
                                                fun in_bd =>
                                                  .jnz (.var in_bd.1)
                                                    (.let_ { sig := [i32],
                                                             code := OpCode.zext 32 64,
                                                             args := (.var ot.1, ()) } fun ot64b =>
                                                      .let_ { sig := [i64, i64],
                                                              code := OpCode.add i64,
                                                              args := (.var h.lit_mark,
                                                                .var ot64b.1, ()) } fun lma =>
                                                        .load i8 (.var lma.1) fun lm_v =>
                                                          .let_ { sig := [i32],
                                                                  code := OpCode.trunc 32 8,
                                                                  args := (.imm 0, ()) } fun z8 =>
                                                            .let_ { sig := [i8],
                                                                    code := OpCode.zext 8 32,
                                                                    args := (.var lm_v, ()) }
                                                              fun lm32 =>
                                                              .let_ { sig := [i8],
                                                                      code := OpCode.zext 8 32,
                                                                      args := (.var z8.1, ()) }
                                                                fun z32 =>
                                                                .let_ { sig := [i32, i32],
                                                                        code := OpCode.cmp .ne i32
                                                                          .bool (by decide),
                                                                        args := (.var lm32.1,
                                                                          .var z32.1, ()) }
                                                                  fun lmnz =>
                                                                    .jnz (.var lmnz.1)
                                                                      (scb_dec_nb_expr hp nb' l
                                                                        ot.1 Js_e.1)
                                                                      (.jump Js_m.1 ()))
                                                    (.jump Js_m.1 ())))) .nil)
                      fun Js_of =>
                        .let_ { sig := [i32], code := OpCode.zext 32 64,
                                args := (.var ot.1, ()) } fun ot64 =>
                          .let_ { sig := [i64, i64],
                                  code := OpCode.cmp .ult i64 .bool (by decide),
                                  args := (.var ot64.1, .var (h.cur_vars <<< 1#64), ()) }
                            fun in_bd =>
                            .jnz (.var in_bd.1)
                              (.let_ { sig := [i32], code := OpCode.zext 32 64,
                                       args := (.var ot.1, ()) } fun ot64b =>
                                .let_ { sig := [i64, i64], code := OpCode.add i64,
                                        args := (.var h.values, .var ot64b.1, ()) } fun va =>
                                  .load i8 (.var va.1) fun vv =>
                                    .let_ { sig := [i32], code := OpCode.trunc 32 8,
                                            args := (.imm 0, ()) } fun z8 =>
                                      .let_ { sig := [i8], code := OpCode.sext 8 32,
                                              args := (.var vv, ()) } fun v32 =>
                                        .let_ { sig := [i8], code := OpCode.sext 8 32,
                                                args := (.var z8.1, ()) } fun z32 =>
                                          .let_ { sig := [i32, i32],
                                                  code := OpCode.cmp .ne i32 .bool (by decide),
                                                  args := (.var v32.1, .var z32.1, ()) } fun vnz =>
                                            .jnz (.var vnz.1) (.jump Js_of.1 (.imm true, ()))
                                              (.jump Js_of.1 (.imm false, ())))
                              (.jump Js_of.1 (.imm false, ())))
                  (.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (.var wp0, .imm 2, ()) } fun wp2 =>
                    .jump Js.1 (.var nb', .var wp2.1, ()))

private theorem scb_mark_bins_step_wp {Γ : Env} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {ar : List (BitVec 32)}
    {wv1 : List (BitVec 32)} {lm2 : List (BitVec 8)} {buf2 : List (BitVec 32)}
    {hp buf_p cap nb_bin2 oom2 nb' wp0 l woff wsz : BitVec 64} {lfix : Bool} {rem : Nat}
    {R : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i64]} {X : XPost} {Jw1 : Cont [i64, i64]}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hmx : h.max_vars.toNat < 2 * 2 ^ 28) (hwc : h.wcap.toNat < 2 * 2 ^ 28)
    (hwl_le : h.wlen.toNat ≤ h.wcap.toNat)
    (hvll : vs.values.length = 2 * h.max_vars.toNat)
    (hwstl : vs.watch_stk.length = h.wcap.toNat) (hlm2l : lm2.length = 2 * h.max_vars.toNat)
    (hcap_le : cap.toNat ≤ buf2.length) (hbuf_bd : buf2.length < 2 ^ 61)
    (hl_lt : l.toNat < 2 * h.cur_vars.toNat)
    (hoff_n : woff.toNat = watchOff vs.watch_vec l.toNat)
    (hwsz_n : wsz.toNat = watchSize vs.watch_vec l.toNat)
    (hwbd : watchOff vs.watch_vec l.toNat + watchSize vs.watch_vec l.toNat ≤ h.wlen.toNat)
    (hwend_n : (woff + wsz).toNat = woff.toNat + wsz.toNat)
    (hwp_lo : woff.toNat ≤ wp0.toNat) (hwp_lt : wp0.toNat < (woff + wsz).toNat)
    (hrem_eq : wp0.toNat + rem = (woff + wsz).toNat)
    (hslice : if h.dense_mode = 0#64 then
        WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar vs.watch_stk l.toNat wp0.toNat rem
      else DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar vs.watch_stk l.toNat
          wp0.toNat rem)
    (hlm2_cov : ∀ q < 2 * h.max_vars.toNat, lm2[q]?.getD 0#8 = 0#8 ∨
      ∃ p, woff.toNat ≤ p ∧ p < (woff + wsz).toNat ∧
        (vs.watch_stk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
        (vs.watch_stk[p]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = q)
    (hnb'_le : nb'.toNat ≤ cap.toNat) (hnb'_even : nb'.toNat % 2 = 0)
    (hbuf2_ok : ∀ k, 2 * k + 1 < nb'.toNat →
      (buf2[2 * k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (buf2[2 * k + 1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(buf2[2 * k]?.getD 0#32).toNat, (buf2[2 * k + 1]?.getD 0#32).toNat]))
    (hm2 : (Eq ((h.set_num_binary nb_bin2).set_oom oom2 |>.At hp) ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec wv1 ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i8) h.lit_mark lm2 ⋆
      array (t := i32) buf_p buf2 ⋆ R) m2)
    (hstep : ∀ (nb'' wp'' nb_bin3 oom3 : BitVec 64) (rem' : Nat)
      (lm3 : List (BitVec 8)) (buf3 : List (BitVec 32)) (m3 : Mem 64),
      wp''.toNat > wp0.toNat →
      woff.toNat ≤ wp''.toNat → wp''.toNat ≤ (woff + wsz).toNat →
      nb''.toNat ≤ cap.toNat → nb''.toNat % 2 = 0 →
      wp''.toNat + rem' = (woff + wsz).toNat →
      (if h.dense_mode = 0#64 then
        WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar vs.watch_stk
          l.toNat wp''.toNat rem'
       else
        DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar vs.watch_stk
          l.toNat wp''.toNat rem') →
      lm3.length = 2 * h.max_vars.toNat →
      (∀ q < 2 * h.max_vars.toNat, lm3[q]?.getD 0#8 = 0#8 ∨
        ∃ p, woff.toNat ≤ p ∧ p < (woff + wsz).toNat ∧
          (vs.watch_stk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
          (vs.watch_stk[p]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = q) →
      buf3.length = buf2.length →
      (∀ k, 2 * k + 1 < nb''.toNat →
        (buf3[2 * k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
        (buf3[2 * k + 1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause [(buf3[2 * k]?.getD 0#32).toNat, (buf3[2 * k + 1]?.getD 0#32).toNat])) →
      (Eq ((h.set_num_binary nb_bin3).set_oom oom3 |>.At hp) ⋆
        array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec wv1 ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i8) h.lit_mark lm3 ⋆
        array (t := i32) buf_p buf3 ⋆ R) m3 →
      wp Γ Q X (.jump Jw1 (.var nb'', .var wp'', ())) m3) :
    wp Γ Q X (scb_mark_bins_step_expr h hp buf_p cap nb' wp0 l lfix Jw1) m2 := by
  have hrem_pos : 0 < rem := by omega
  obtain ⟨w0', hw0'_get, hpop⟩ := cg_slice_pop_step hslice hrem_pos
  have hwp_arr : wp0.toNat < vs.watch_stk.length := by omega
  have hw0'_eq : vs.watch_stk[wp0.toNat]'hwp_arr = w0' := by
    rw [List.getElem?_eq_getElem hwp_arr] at hw0'_get; exact Option.some.inj hw0'_get
  have hcv_bd : 2 * h.cur_vars.toNat < 2 ^ 32 := by omega
  have hshl_cv : (h.cur_vars <<< 1#64).toNat = 2 * h.cur_vars.toNat := by
    change (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat
    rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join_group (ts := [i64, i64])
          (fun (nb'', wp'', ()) m3 => wp''.toNat > wp0.toNat ∧
            woff.toNat ≤ wp''.toNat ∧ wp''.toNat ≤ (woff + wsz).toNat ∧
            nb''.toNat ≤ cap.toNat ∧ nb''.toNat % 2 = 0 ∧
            ∃ (rem' : Nat) (lm3 : List (BitVec 8)) (buf3 : List (BitVec 32))
              (nb_bin3 oom3 : BitVec 64),
              wp''.toNat + rem' = (woff + wsz).toNat ∧
              (if h.dense_mode = 0#64 then
                WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar vs.watch_stk l.toNat
                  wp''.toNat rem'
               else DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar vs.watch_stk
                  l.toNat wp''.toNat rem') ∧
              lm3.length = 2 * h.max_vars.toNat ∧
              (∀ q < 2 * h.max_vars.toNat, lm3[q]?.getD 0#8 = 0#8 ∨
                ∃ p, woff.toNat ≤ p ∧ p < (woff + wsz).toNat ∧
                  (vs.watch_stk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
                  (vs.watch_stk[p]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = q) ∧
              buf3.length = buf2.length ∧
              (∀ k, 2 * k + 1 < nb''.toNat →
                (buf3[2 * k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
                (buf3[2 * k + 1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
                (cnfOfClauses F_cur).EntailsClause
                  (cnfClause [(buf3[2 * k]?.getD 0#32).toNat,
                    (buf3[2 * k + 1]?.getD 0#32).toNat])) ∧
              (Eq ((h.set_num_binary nb_bin3).set_oom oom3 |>.At hp) ⋆
                array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec wv1 ⋆
                array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i8) h.lit_mark lm3 ⋆
                array (t := i32) buf_p buf3 ⋆ R) m3)
          ?_ ?_
        · rintro _ ⟨nb'', wp'', ⟨⟩⟩ m3 ⟨hwp_gt, hlo, hhi, hnb_le3, hnb_ev3, rem', lm3, buf3,
            nb_bin3, oom3, hrem3, hslice3, hlm3l, hlm3_cov, hbuf3l, hbuf3_ok, hm3⟩
          exact hstep nb'' wp'' nb_bin3 oom3 rem' lm3 buf3 m3 hwp_gt hlo hhi hnb_le3 hnb_ev3 hrem3
            hslice3 hlm3l hlm3_cov hbuf3l hbuf3_ok hm3
        · rintro Js _
          sym =>
            fsteps_nogrp
            · ftactic =>
                rcases hpop with ⟨hf_ne', _, hrest'⟩ | ⟨hf0', _⟩
                · have hwp_1 : (wp0 + 1 : BitVec 64).toNat = wp0.toNat + 1 := by bv_omega
                  have hot_lt : (w0' &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat :=
                    scb_slice_bin_lt hrem_pos hslice hw0'_get hf_ne'
                  have hent : (cnfOfClauses F_cur).EntailsClause
                      (cnfClause [l.toNat, (w0' &&& 0x7FFFFFFF#32).toNat]) :=
                    scb_slice_bin_ent hrem_pos hslice hw0'_get hf_ne'
                  have hot_lm : (w0' &&& 0x7FFFFFFF#32).toNat < lm2.length := by omega
                  have hot_arr :
                      (vs.watch_stk[wp0.toNat] &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat := by
                    rw [hw0'_eq]; exact hot_lt
                  have hin_bd : (BitVec.setWidth 64 (vs.watch_stk[wp0.toNat] &&& 2147483647)).ult
                      (h.cur_vars <<< 1#64) = true := by
                    rw [hw0'_eq]; simp only [BitVec.ult, decide_eq_true_eq]
                    rw [hshl_cv]; bv_omega
                  refine wp_join_group (ts := [Ty.bool]) (fun _ m_of => m_of = m2) ?_ ?_
                  · rintro _ ⟨p_of, ⟨⟩⟩ m_of hm_of
                    subst m_of
                    refine wp_join_group (ts := [i64]) (fun (nb'', ()) m3 =>
                      nb''.toNat ≤ cap.toNat ∧ nb''.toNat % 2 = 0 ∧
                      ∃ (lm3 : List (BitVec 8)) (buf3 : List (BitVec 32))
                        (nb_bin3 oom3 : BitVec 64),
                        lm3.length = 2 * h.max_vars.toNat ∧
                        (∀ q < 2 * h.max_vars.toNat, lm3[q]?.getD 0#8 = 0#8 ∨
                          ∃ p, woff.toNat ≤ p ∧ p < (woff + wsz).toNat ∧
                            (vs.watch_stk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
                            (vs.watch_stk[p]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = q) ∧
                        buf3.length = buf2.length ∧
                        (∀ k, 2 * k + 1 < nb''.toNat →
                          (buf3[2 * k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
                          (buf3[2 * k + 1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
                          (cnfOfClauses F_cur).EntailsClause
                            (cnfClause [(buf3[2 * k]?.getD 0#32).toNat,
                              (buf3[2 * k + 1]?.getD 0#32).toNat])) ∧
                        (Eq ((h.set_num_binary nb_bin3).set_oom oom3 |>.At hp) ⋆
                          array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec wv1 ⋆
                          array (t := i32) h.watch_stk vs.watch_stk ⋆
                          array (t := i8) h.lit_mark lm3 ⋆
                          array (t := i32) buf_p buf3 ⋆ R) m3)
                      ?_ ?_
                    · rintro _ ⟨nb'', ⟨⟩⟩ m3 ⟨hnb_le3, hnb_ev3, lm3, buf3, nb_bin3, oom3,
                        hlm3l, hlm3_cov, hbuf3l, hbuf3_ok, hm3⟩
                      sym =>
                        fsteps
                        ftactic =>
                          exact ⟨by rw [hwp_1]; omega, by rw [hwp_1]; omega,
                            by rw [hwp_1]; omega, hnb_le3, hnb_ev3, rem - 1, lm3, buf3, nb_bin3,
                            oom3, by rw [hwp_1]; omega, by rwa [hwp_1], hlm3l, hlm3_cov,
                            hbuf3l, hbuf3_ok, hm3⟩
                    · rintro Js_nb hJs_nb
                      refine wp_join_group (ts := []) (fun _ m3 => m3 = m2) ?_ ?_
                      · rintro _ ⟨⟩ m3 hm3
                        subst m3
                        exact scb_dec_nb_wp hm2 (fun nb_bin3 m3 hm3 =>
                          hJs_nb (nb', ()) m3 ⟨hnb'_le, hnb'_even, lm2, buf2, nb_bin3, oom2,
                            hlm2l, hlm2_cov, rfl, hbuf2_ok, hm3⟩)
                      · rintro Js_dec hJs_dec
                        dsimp only
                        sym =>
                          fstep; fstep
                          · fsteps
                            ftactic => rfl
                          · fstep; fstep
                            · fsteps
                              ftactic => rfl
                            · ftactic => {
                            refine wp_join_group (ts := [i64]) (fun (nb'', ()) m3 =>
                              nb''.toNat ≤ cap.toNat ∧ nb''.toNat % 2 = 0 ∧
                              ∃ (lm3 : List (BitVec 8)) (buf3 : List (BitVec 32))
                                (nb_bin3 oom3 : BitVec 64),
                                lm3.length = 2 * h.max_vars.toNat ∧
                                (∀ q < 2 * h.max_vars.toNat, lm3[q]?.getD 0#8 = 0#8 ∨
                                  ∃ p, woff.toNat ≤ p ∧ p < (woff + wsz).toNat ∧
                                    (vs.watch_stk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
                                    (vs.watch_stk[p]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = q) ∧
                                buf3.length = buf2.length ∧
                                (∀ k, 2 * k + 1 < nb''.toNat →
                                  (buf3[2 * k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
                                  (buf3[2 * k + 1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
                                  (cnfOfClauses F_cur).EntailsClause
                                    (cnfClause [(buf3[2 * k]?.getD 0#32).toNat,
                                      (buf3[2 * k + 1]?.getD 0#32).toNat])) ∧
                                (Eq ((h.set_num_binary nb_bin3).set_oom oom3 |>.At hp) ⋆
                                  array (t := i8) h.values vs.values ⋆
                                  array (t := i32) h.watch_vec wv1 ⋆
                                  array (t := i32) h.watch_stk vs.watch_stk ⋆
                                  array (t := i8) h.lit_mark lm3 ⋆
                                  array (t := i32) buf_p buf3 ⋆ R) m3)
                              ?_ ?_
                            · rintro _ ⟨nb'', ⟨⟩⟩ m3 ⟨hnb_le3, hnb_ev3, lm3, buf3, nb_bin3, oom3,
                                hlm3l, hlm3_cov, hbuf3l, hbuf3_ok, hm3⟩
                              exact hJs_nb (nb'', ()) m3
                                ⟨hnb_le3, hnb_ev3, lm3, buf3, nb_bin3, oom3,
                                 hlm3l, hlm3_cov, hbuf3l, hbuf3_ok, hm3⟩
                            · rintro Js_e hJs_e
                              refine wp_join_group (ts := []) (fun _ m3 => m3 = m2) ?_ ?_
                              · rintro _ ⟨⟩ m3 hm3
                                subst m3
                                refine wp_join_group (ts := []) (fun _ m3 =>
                                  ∃ lm3 : List (BitVec 8), lm3.length = 2 * h.max_vars.toNat ∧
                                    (∀ q < 2 * h.max_vars.toNat, lm3[q]?.getD 0#8 = 0#8 ∨
                                      ∃ p, woff.toNat ≤ p ∧ p < (woff + wsz).toNat ∧
                                        (vs.watch_stk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
                                        (vs.watch_stk[p]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = q) ∧
                                    (Eq ((h.set_num_binary nb_bin2).set_oom oom2 |>.At hp) ⋆
                                      array (t := i8) h.values vs.values ⋆
                                      array (t := i32) h.watch_vec wv1 ⋆
                                      array (t := i32) h.watch_stk vs.watch_stk ⋆
                                      array (t := i8) h.lit_mark lm3 ⋆
                                      array (t := i32) buf_p buf2 ⋆ R) m3)
                                  ?_ ?_
                                · rintro _ ⟨⟩ m3 ⟨lm3, hlm3l, hlm3_cov, hm3⟩
                                  have hot_lt' : (vs.watch_stk[wp0.toNat] &&& 0x7FFFFFFF#32).toNat <
                                      2 * h.cur_vars.toNat := hot_arr
                                  have hent' : (cnfOfClauses F_cur).EntailsClause
                                      (cnfClause [l.toNat,
                                        (vs.watch_stk[wp0.toNat] &&& 0x7FFFFFFF#32).toNat]) := by
                                    rw [hw0'_eq]; exact hent
                                  exact scb_mark_bins_emit_wp hcv_bd hl_lt hot_lt' hent'
                                    hcap_le hbuf_bd hnb'_le hnb'_even hbuf2_ok hm3
                                    (fun nb'' oom3 buf3 m4 hnb4 hnev4 hb4l hb4ok hm4 =>
                                      hJs_e (nb'', ()) m4 ⟨hnb4, hnev4, lm3, buf3, nb_bin2, oom3,
                                        hlm3l, hlm3_cov, hb4l, hb4ok, hm4⟩)
                                · rintro Js_mk hJs_mk
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      rename_i _ pk pk_h hpk hm3
                                      rw [pk_h] at hpk hm3
                                      have hcov_m :=
                                        scb_lm_mark_step hwp_lo hwp_lt hw0'_get hot_lm hf_ne'
                                          hlm2_cov
                                      rw [← hw0'_eq, BitVec.toNat_and,
                                        show (2147483647#32 : BitVec 32).toNat = 2 ^ 31 - 1
                                          from rfl,
                                        Nat.and_two_pow_sub_one_eq_mod _ 31] at hcov_m
                                      exact ⟨_, hpk.trans hlm2l, hcov_m, sep_cast hm3 (by ac_rfl)⟩
                              · rintro Js_m hJs_m
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact scb_dec_nb_wp hm2 (fun nb_bin3 m3 hm3 =>
                                        hJs_e (nb', ()) m3
                                          ⟨hnb'_le, hnb'_even, lm2, buf2, nb_bin3, oom2,
                                           hlm2l, hlm2_cov, rfl, hbuf2_ok, hm3⟩)
                                  · ftactic => rfl
                            }
                  · rintro Js_of hJs_of
                    sym =>
                      fsteps_nogrp <;> ftactic => rfl
                · exact absurd (hw0'_eq ▸ hf0') ‹_›
            · ftactic =>
                rcases hpop with ⟨hf_ne', _⟩ | ⟨hf0', _, cr', hcr'_get, _, hrest'⟩
                · exact absurd (hw0'_eq ▸ ‹_›) hf_ne'
                · have hwp_2 : (wp0 + 2 : BitVec 64).toNat = wp0.toNat + 2 := by bv_omega
                  have hcr'_lt : cr'.toNat < 0x80000000 :=
                    scb_slice_cref_lt hrem_pos hslice hw0'_get hcr'_get hf0'
                  sym =>
                    fsteps
                    ftactic =>
                      exact ⟨by rw [hwp_2]; omega, by rw [hwp_2]; omega,
                        by rw [hwp_2]; omega, hnb'_le, hnb'_even, rem - 2, lm2, buf2, nb_bin2,
                        oom2, by rw [hwp_2]; omega, by rwa [hwp_2], hlm2l, hlm2_cov, rfl,
                        hbuf2_ok, hm2⟩

public theorem kissat_cong_save_clear_bins_wp (Γ : Env) :
    ∀ a m Q X, congSaveClearBinsSpec a m Q X →
      Func.wp Γ kissat_cong_save_clear_bins_body a m Q X := by
  rintro ⟨hp, buf_p, cap, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, ar, buf, R, hwb, har_cap, har_len, hlen, hmw, hvals, hlm_clr, hlvl,
      hcap_le, hbuf_bd, hm, hQ⟩
  unfold dimacsBound at har_cap
  have hcv_le := hwb.cur_vars_le
  have hmx : h.max_vars.toNat < 2 * 2 ^ 28 := hwb.max_vars_lt
  have hwc : h.wcap.toNat < 2 * 2 ^ 28 := hwb.wcap_lt
  have hwl_le := hwb.wlen_le
  have hvll : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hwvl : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hwstl : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hlml : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hm_arr : (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
      array (t := i8) h.lit_mark vs.lit_mark ⋆ array (t := i32) buf_p buf ⋆ R) m := by
    simp only [congSaveClearBinsArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp] at hm
    exact sep_cast hm (by ac_rfl)
  clear hm
  have hnlits : (h.cur_vars <<< 1#64).toNat = 2 * h.cur_vars.toNat := by
    change (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat
    rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
  dsimp only [Func.wp, kissat_cong_save_clear_bins_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_loop_inv (ts := [i64])
          (fun (zi, ()) m0 => zi.toNat ≤ 2 * h.cur_vars.toNat ∧
            ∃ lm0 : List (BitVec 8), lm0.length = 2 * h.max_vars.toNat ∧
              CongLitMarksClear h.max_vars.toNat lm0 ∧
              (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
                array (t := i32) h.watch_vec vs.watch_vec ⋆
                array (t := i32) h.watch_stk vs.watch_stk ⋆
                array (t := i8) h.lit_mark lm0 ⋆ array (t := i32) buf_p buf ⋆ R) m0)
          (fun (zi, ()) _ => 2 * h.cur_vars.toNat - zi.toNat)
          (fun Jzi hJzi => by
            sym =>
              fsteps
              ftactic => exact ⟨Nat.zero_le _, vs.lit_mark, hlml, hlm_clr, hm_arr⟩)
          (fun Jzi (zi, ()) m0 ⟨hzi_le, lm0, hlm0l, hmk0, hm0⟩ ihzi => ?_)
        rw [Blocks.get_here]; dsimp only
        sym =>
          fstep; fstep
          · ftactic => {
          have hzi_lt : zi.toNat < 2 * h.cur_vars.toNat := by assumption
          have hzi_lm : zi.toNat < lm0.length := by omega
          have hzi_1 : (zi + 1 : BitVec 64).toNat = zi.toNat + 1 := by bv_omega
          sym =>
            fsteps
            · ftactic => rw [hzi_1]; omega
            · ftactic =>
                rename_i _ pk pk_h _ hm'
                rw [pk_h] at hm'
                exact ⟨by rw [hzi_1]; omega, _, by simp [hlm0l],
                  scb_lm_zero_step hmk0
                    (Nat.lt_of_lt_of_le hzi_lt (Nat.mul_le_mul_left 2 hcv_le)) hlm0l,
                  sep_cast hm' (by ac_rfl)⟩
            }
          · ftactic => {
          clear ihzi hzi_le hlml hlm_clr hm_arr
          have h_self : (h.set_num_binary h.num_binary).set_oom h.oom = h := by
            cases h; rfl
          refine wp_loop_inv (ts := [i64, i64])
            (fun (nb, l, ()) m1 => l.toNat ≤ 2 * h.cur_vars.toNat ∧
              nb.toNat ≤ cap.toNat ∧ nb.toNat % 2 = 0 ∧
              ∃ (wv1 buf1 : List (BitVec 32)) (lm1 : List (BitVec 8)) (nb_bin1 oom1 : BitVec 64),
                wv1.length = 4 * h.max_vars.toNat ∧
                (∀ q < l.toNat, watchOff wv1 q = 0 ∧ watchSize wv1 q = 0) ∧
                (∀ q, l.toNat ≤ q → q < 2 * h.cur_vars.toNat →
                  wv1[2 * q]? = vs.watch_vec[2 * q]? ∧ wv1[2 * q + 1]? = vs.watch_vec[2 * q + 1]?) ∧
                lm1.length = 2 * h.max_vars.toNat ∧
                CongLitMarksClear h.max_vars.toNat lm1 ∧
                buf1.length = buf.length ∧
                (∀ k, 2 * k + 1 < nb.toNat →
                  (buf1[2 * k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
                  (buf1[2 * k + 1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
                  (cnfOfClauses F_cur).EntailsClause
                    (cnfClause [(buf1[2 * k]?.getD 0#32).toNat,
                      (buf1[2 * k + 1]?.getD 0#32).toNat])) ∧
                (Eq ((h.set_num_binary nb_bin1).set_oom oom1 |>.At hp) ⋆
                  array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec wv1 ⋆
                  array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i8) h.lit_mark lm1 ⋆
                  array (t := i32) buf_p buf1 ⋆ R) m1)
            (fun (_, l, ()) _ => 2 * h.cur_vars.toNat - l.toNat)
            (fun Jl hJl => by
              sym =>
                fsteps
                ftactic =>
                  exact ⟨by change (0#64).toNat ≤ _; simp,
                    by change (0#64).toNat ≤ _; simp,
                    by change (0#64).toNat % 2 = 0; decide,
                    vs.watch_vec, buf, lm0, h.num_binary, h.oom, hwvl,
                    fun q hq => by change q < (0#64).toNat at hq; simp at hq,
                    fun _ _ _ => ⟨rfl, rfl⟩,
                    hlm0l, hmk0, rfl,
                    fun k hk => by change 2 * k + 1 < (0#64).toNat at hk; simp at hk,
                    by simpa only [h_self] using hm0⟩)
            (fun Jl (nb, l, ()) m1
              ⟨hl_le, hnb_le, hnb_even, wv1, buf1, lm1, nb_bin1, oom1,
                hwv1l, hcleared, hpreserved, hlm1l, hmk1, hbuf1l, hbuf_ok, hm1⟩ ihl => ?_)
          rw [Blocks.get_here]; dsimp only
          sym =>
            fstep; fstep
            · ftactic => {
            have hl_lt : l.toNat < 2 * h.cur_vars.toNat := by assumption
            have hl_max : l.toNat < 2 * h.max_vars.toNat := by omega
            have hl2_0 : (l <<< 1#64).toNat = 2 * l.toNat := by
              change (l <<< (1 : Nat)).toNat = 2 * l.toNat
              rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
            have hl2_1 : ((l <<< 1#64) + 1#64).toNat = 2 * l.toNat + 1 := by bv_omega
            have hwv_0_bd : 2 * l.toNat < wv1.length := by omega
            have hwv_1_bd : 2 * l.toNat + 1 < wv1.length := by omega
            have hslice0 : if h.dense_mode = 0#64 then
                WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar vs.watch_stk l.toNat
                  (watchOff vs.watch_vec l.toNat) (watchSize vs.watch_vec l.toNat)
              else DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar vs.watch_stk
                  l.toNat (watchOff vs.watch_vec l.toNat) (watchSize vs.watch_vec l.toNat) :=
              scb_slice_of_wv_agree hmw hl_lt
            have hwbd0 :
                watchOff vs.watch_vec l.toNat + watchSize vs.watch_vec l.toNat ≤ h.wlen.toNat :=
              scb_watch_bounds_of_mw hmw hl_lt
            obtain ⟨hw_ag0, hw_ag1⟩ := hpreserved l.toNat (Nat.le_refl _) hl_lt
            have hw_ag0' : wv1[2 * l.toNat]'hwv_0_bd = vs.watch_vec[2 * l.toNat]'(by omega) := by
              have := hw_ag0
              rwa [List.getElem?_eq_getElem hwv_0_bd, List.getElem?_eq_getElem (by omega),
                Option.some.injEq] at this
            have hw_ag1' :
                wv1[2 * l.toNat + 1]'hwv_1_bd = vs.watch_vec[2 * l.toNat + 1]'(by omega) := by
              have := hw_ag1
              rwa [List.getElem?_eq_getElem hwv_1_bd, List.getElem?_eq_getElem (by omega),
                Option.some.injEq] at this
            let woff : BitVec 64 := (wv1[2 * l.toNat]'hwv_0_bd).setWidth 64
            let wsz : BitVec 64 := (wv1[2 * l.toNat + 1]'hwv_1_bd).setWidth 64
            have hl_vals : l.toNat < vs.values.length := by omega
            have hoff_n : woff.toNat = watchOff vs.watch_vec l.toNat := by
              dsimp only [woff, watchOff]
              rw [hw_ag0', List.getElem?_eq_getElem (by omega : 2 * l.toNat < vs.watch_vec.length)]
              simp only [Option.getD_some, BitVec.toNat_setWidth]; bv_omega
            have hwsz_n : wsz.toNat = watchSize vs.watch_vec l.toNat := by
              dsimp only [wsz, watchSize]
              rw [hw_ag1',
                List.getElem?_eq_getElem (by omega : 2 * l.toNat + 1 < vs.watch_vec.length)]
              simp only [Option.getD_some, BitVec.toNat_setWidth]; bv_omega
            have hwend_n : (woff + wsz).toNat = woff.toNat + wsz.toNat := by bv_omega
            have hwend_wv : (wv1[2 * l.toNat].toNat + wv1[2 * l.toNat + 1].toNat) % 2 ^ 64 =
                (woff + wsz).toNat := by
              dsimp only [woff, wsz]
              simp only [BitVec.toNat_add, BitVec.toNat_setWidth]
              bv_omega
            clear hw_ag0 hw_ag1 hw_ag0' hw_ag1'
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group (ts := [i64])
                  (fun (nb', ()) m2 => nb'.toNat ≤ cap.toNat ∧ nb'.toNat % 2 = 0 ∧
                    ∃ (buf2 : List (BitVec 32)) (lm2 : List (BitVec 8)) (nb_bin2 oom2 : BitVec 64),
                      lm2.length = 2 * h.max_vars.toNat ∧
                      CongLitMarksClear h.max_vars.toNat lm2 ∧
                      buf2.length = buf.length ∧
                      (∀ k, 2 * k + 1 < nb'.toNat →
                        (buf2[2 * k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
                        (buf2[2 * k + 1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
                        (cnfOfClauses F_cur).EntailsClause
                          (cnfClause [(buf2[2 * k]?.getD 0#32).toNat,
                            (buf2[2 * k + 1]?.getD 0#32).toNat])) ∧
                      (Eq ((h.set_num_binary nb_bin2).set_oom oom2 |>.At hp) ⋆
                        array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec wv1 ⋆
                        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i8) h.lit_mark lm2 ⋆
                        array (t := i32) buf_p buf2 ⋆ R) m2)
                  ?_ ?_
                · rintro _ ⟨nb', ⟨⟩⟩ m2 ⟨hnb'_le, hnb'_even, buf2, lm2, nb_bin2, oom2,
                    hlm2l, hmk2, hbuf2l, hbuf2_ok, hm2⟩
                  have hl_1 : (l + 1 : BitVec 64).toNat = l.toNat + 1 := by bv_omega
                  sym =>
                    fsteps
                    · ftactic => rw [hl_1]; omega
                    · ftactic =>
                        rename_i pk1 hpk1_eq _ _ _ pk2 hpk2_eq _ hm'
                        subst pk1; subst pk2
                        refine ⟨by rw [hl_1]; omega, hnb'_le, hnb'_even,
                          (wv1.set (l.toNat * 2) 0#32).set (1 + l.toNat * 2) 0#32, buf2, lm2,
                          nb_bin2, oom2, by simp only [List.length_set, hwv1l], ?_, ?_,
                          hlm2l, hmk2, hbuf2l, hbuf2_ok, sep_cast hm' (by ac_rfl)⟩
                        · intro q hq
                          by_cases hql : q = l.toNat
                          · subst hql
                            simp only [watchOff, watchSize]
                            rw [show 2 * l.toNat + 1 = 1 + l.toNat * 2 from by omega,
                              show 2 * l.toNat = l.toNat * 2 from by omega,
                              List.getElem?_set_ne (by omega : 1 + l.toNat * 2 ≠ l.toNat * 2),
                              List.getElem?_set_self (by simp only [hwv1l]; omega),
                              List.getElem?_set_self (by simp only [List.length_set, hwv1l]; omega)]
                            exact ⟨rfl, rfl⟩
                          · obtain ⟨ho, hs⟩ := hcleared q (by rw [hl_1] at hq; omega)
                            simp only [watchOff, watchSize] at ho hs ⊢
                            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                              List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                            exact ⟨ho, hs⟩
                        · intro q hq1 hq2
                          rw [hl_1] at hq1
                          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                            List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                          exact hpreserved q (by omega) hq2
                · rintro J hJ
                  sym =>
                    fstep; fstep
                    · ftactic => {
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine wp_loop_inv (ts := [i64, i64])
                            (fun (nb', wp, ()) m2 =>
                              woff.toNat ≤ wp.toNat ∧ wp.toNat ≤ (woff + wsz).toNat ∧
                              nb'.toNat ≤ cap.toNat ∧ nb'.toNat % 2 = 0 ∧
                              ∃ (rem : Nat) (lm2 : List (BitVec 8)) (buf2 : List (BitVec 32))
                                (nb_bin2 oom2 : BitVec 64),
                                wp.toNat + rem = (woff + wsz).toNat ∧
                                (if h.dense_mode = 0#64 then
                                  WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar
                                    vs.watch_stk l.toNat wp.toNat rem
                                 else DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar
                                    vs.watch_stk l.toNat wp.toNat rem) ∧
                                lm2.length = 2 * h.max_vars.toNat ∧
                                (∀ q < 2 * h.max_vars.toNat, lm2[q]?.getD 0#8 = 0#8 ∨
                                  ∃ p, woff.toNat ≤ p ∧ p < (woff + wsz).toNat ∧
                                    (vs.watch_stk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
                                    (vs.watch_stk[p]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = q) ∧
                                buf2.length = buf.length ∧
                                (∀ k, 2 * k + 1 < nb'.toNat →
                                  (buf2[2 * k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
                                  (buf2[2 * k + 1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
                                  (cnfOfClauses F_cur).EntailsClause
                                    (cnfClause [(buf2[2 * k]?.getD 0#32).toNat,
                                      (buf2[2 * k + 1]?.getD 0#32).toNat])) ∧
                                (Eq ((h.set_num_binary nb_bin2).set_oom oom2 |>.At hp) ⋆
                                  array (t := i8) h.values vs.values ⋆
                                  array (t := i32) h.watch_vec wv1 ⋆
                                  array (t := i32) h.watch_stk vs.watch_stk ⋆
                                  array (t := i8) h.lit_mark lm2 ⋆
                                  array (t := i32) buf_p buf2 ⋆ R) m2)
                            (fun (_, wp, ()) _ => (woff + wsz).toNat - wp.toNat)
                            (fun Jw1 hJw1 => by
                              sym =>
                                fsteps
                                ftactic =>
                                  exact ⟨Nat.le_refl _, by rw [hwend_n]; exact Nat.le_add_right _ _,
                                    hnb_le, hnb_even, wsz.toNat,
                                    lm1, buf1, nb_bin1, oom1, hwend_n.symm,
                                    by rwa [hoff_n, hwsz_n], hlm1l,
                                    fun q hq => Or.inl (hmk1 q hq), hbuf1l, hbuf_ok, hm1⟩)
                            (fun Jw1 (nb', wp, ()) m2
                              ⟨hwp_lo, hwp_hi, hnb'_le, hnb'_even, rem, lm2, buf2, nb_bin2, oom2,
                                hrem_eq, hslice, hlm2l, hlm2_cov, hbuf2l, hbuf2_ok, hm2⟩ ihw1 => ?_)
                          clear ihl hcleared hpreserved hmk1 hm1 hl2_0 hl2_1
                          rw [Blocks.get_here]; dsimp only
                          sym =>
                            fstep; fstep
                            · ftactic => {
                            have hwp_lt : wp.toNat < (woff + wsz).toNat := by
                              rename_i hc
                              rw [← hwend_wv, Nat.mod_eq_of_lt (by omega)]
                              exact hc
                            exact scb_mark_bins_step_wp hcv_le hmx hwc hwl_le hvll hwstl hlm2l
                              (by omega) (by omega) hl_lt hoff_n hwsz_n hwbd0 hwend_n hwp_lo
                              hwp_lt hrem_eq hslice hlm2_cov hnb'_le hnb'_even hbuf2_ok hm2
                              (fun nb'' wp'' nb_bin3 oom3 rem' lm3 buf3 m3 hgt hlo3 hhi3 hnb3
                                hnev3 hrem3 hslice3 hlm3l hlm3_cov hbuf3l hbuf3_ok hm3 =>
                                ihw1 (nb'', wp'', ()) m3 (by dsimp only; omega)
                                  ⟨hlo3, hhi3, hnb3, hnev3, rem', lm3, buf3, nb_bin3, oom3,
                                    hrem3, hslice3, hlm3l, hlm3_cov, by rw [hbuf3l, hbuf2l],
                                    hbuf3_ok, hm3⟩)
                              }
                            · ftactic => {
                            have hwp_eq : wp.toNat = (woff + wsz).toNat := by
                              rw [← hwend_wv, Nat.mod_eq_of_lt (by omega)] at hwp_hi
                              omega
                            exact scb_clear_marks_loop_wp hcv_le hmx hwc hwl_le hwstl hlm2l
                              hoff_n hwsz_n hwbd0 hwend_n hslice0 hlm2_cov hm2
                              (fun lm3 m3 hlm3l hmk3 hm3 =>
                                hJ (nb', ()) m3 ⟨hnb'_le, hnb'_even, buf2, lm3, nb_bin2, oom2,
                                  hlm3l, hmk3, hbuf2l, hbuf2_ok, hm3⟩)
                              }
                      }
                    · ftactic => {
                    sym =>
                      fsteps
                      ftactic =>
                        exact ⟨hnb_le, hnb_even, buf1, lm1, nb_bin1, oom1,
                          hlm1l, hmk1, hbuf1l, hbuf_ok, hm1⟩
                      }
              }
            · ftactic => {
            have hl_eq : l.toNat = 2 * h.cur_vars.toNat := by omega
            let wlen' : BitVec 64 := if 0 < h.wcap.toNat then 1#64 else 0#64
            let h' := (((h.set_wlen wlen').set_wusable 0#64).set_num_binary nb_bin1).set_oom oom1
            have hcfg : h.CfgEq h' := rfl
            have hfin : ∀ m', (Eq ((((h.set_num_binary nb_bin1).set_oom oom1).set_wlen
                  wlen').set_wusable 0#64 |>.toBytes.At hp) ⋆
                (array (t := i8) h.values vs.values ⋆
                  (array (t := i32) h.watch_vec wv1 ⋆
                    (array (t := i32) h.watch_stk vs.watch_stk ⋆
                      (array (t := i8) h.lit_mark lm1 ⋆
                        (array (t := i32) buf_p buf1 ⋆ R)))))) m' →
                Q (nb, ()) m' := by
              intro m' hm_fin
              refine hQ nb nb_bin1 oom1 wv1 lm1 buf1 m' ?_ ?_ hmk1 hbuf1l hnb_le hnb_even hbuf_ok ?_
              · refine cg_arrLensOk_set (cg_arrLensOk_set ?_ ?_) ?_
                · intro a ha
                  rw [expectedArrLen_congr_hdr hcfg]
                  exact hlen a ha
                · rw [expectedArrLen_congr_hdr hcfg]; exact hwv1l
                · rw [expectedArrLen_congr_hdr hcfg]; exact hlm1l
              · exact scb_modeWatchesInv_cleared (fun q hq => hcleared q (hl_eq ▸ hq))
              · rw [← ArrSet.congr_hdr hcfg]
                simp only [congSaveClearBinsArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp,
                  Std.ExtHashMap.sep_emp]
                rw [scb_hdr_comm h wlen' nb_bin1 oom1] at hm_fin
                have h_perm : ∀ A B C D E F G : Mem 64 → Prop,
                    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ G)))))) =
                      (A ⋆ (B ⋆ (C ⋆ (D ⋆ E))) ⋆ F ⋆ G) := by
                  intro A B C D E F G; ac_rfl
                exact sep_cast hm_fin (h_perm _ _ _ _ _ _ _)
            by_cases hwc_pos : 0 < h.wcap.toNat
            · have hwlen'_eq : wlen' = 1#64 := by simp [wlen', hwc_pos]
              sym =>
                fsteps
                ftactic =>
                  apply hfin; rw [hwlen'_eq]; assumption
            · have hwlen'_eq : wlen' = 0#64 := by simp [wlen', hwc_pos]
              sym =>
                fsteps
                ftactic =>
                  apply hfin; rw [hwlen'_eq]; assumption
            }
          }

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
