/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_sort_binary_watches
public import LeanQbe.T.Examples.Kissat.Src.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# FrameCalc WP Soundness Proof for `kissat_sort_binary_watches`
(`Proofs.Watch.kissat_sort_binary_watches`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

private abbrev SbwMem (hp : BitVec 64) (h : FullHdr)
    (wvec wstk : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
    array (t := i32) h.watch_stk wstk ⋆ R

fc_unfold SbwMem

private theorem sbwMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h watchBaseArrs vs ⋆ R) m) :
    SbwMem hp h vs.watch_vec vs.watch_stk R m := by
  simpa only [SbwMem, watchBaseArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp,
    sep_assoc] using hm

private theorem sbwMem_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {wstk' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : SbwMem hp h vs.watch_vec wstk' R m) :
    (Eq (h.At hp) ⋆ ArrSet h watchBaseArrs (vs.set .watch_stk wstk') ⋆ R) m := by
  have harr : ArrSet h watchBaseArrs (vs.set .watch_stk wstk') =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk wstk') := by
    simp only [watchBaseArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp]
  rw [harr]
  simpa only [SbwMem, sep_assoc] using hm

private def SbwPrefixPerm (wstk0 wstk : List (BitVec 32)) (off bn len : Nat) : Prop :=
  wstk.length = len ∧
  (∀ i, i < off ∨ off + bn ≤ i → wstk[i]? = wstk0[i]?) ∧
  (∀ j < bn, ∃ k < bn, wstk[off + j]? = wstk0[off + k]?)

private theorem sbwPrefixPerm_refl (wstk : List (BitVec 32)) (off bn : Nat) :
    SbwPrefixPerm wstk wstk off bn wstk.length :=
  ⟨rfl, fun _ _ => rfl, fun j hj => ⟨j, hj, rfl⟩⟩

private theorem sbwPrefixPerm_swap {wstk0 wstk : List (BitVec 32)} {off bn len i j : Nat}
    (hp : SbwPrefixPerm wstk0 wstk off bn len)
    (hi : i < bn) (hj : j < bn) (hbd : off + bn ≤ len) :
    let vi := wstk[off + i]'(by rw [hp.1]; omega)
    let vj := wstk[off + j]'(by rw [hp.1]; omega)
    SbwPrefixPerm wstk0 ((wstk.set (off + i) vj).set (off + j) vi) off bn len := by
  dsimp only
  have hlen := hp.1
  have hoi : off + i < wstk.length := by omega
  have hoj : off + j < wstk.length := by omega
  have hoi1 : off + i < (wstk.set (off + i) wstk[off + j]).length := by
    rw [List.length_set]; exact hoi
  refine ⟨by rw [List.length_set, List.length_set, hlen], ?_, ?_⟩
  · intro idx hidx
    have hne_i : off + i ≠ idx := by omega
    have hne_j : off + j ≠ idx := by omega
    rw [List.getElem?_set_ne hne_j, List.getElem?_set_ne hne_i]
    exact hp.2.1 idx hidx
  · intro m hm
    by_cases hmj : m = j
    · subst hmj
      rw [List.getElem?_set_self (by rw [List.length_set]; exact hoj)]
      rcases hp.2.2 i hi with ⟨k, hk, hwk⟩
      refine ⟨k, hk, ?_⟩
      rw [← hwk, List.getElem?_eq_getElem hoi]
    · rw [List.getElem?_set_ne (by omega)]
      by_cases hmi : m = i
      · subst hmi
        rw [List.getElem?_set_self hoi]
        rcases hp.2.2 j hj with ⟨k, hk, hwk⟩
        refine ⟨k, hk, ?_⟩
        rw [← hwk, List.getElem?_eq_getElem hoj]
      · rw [List.getElem?_set_ne (by omega)]
        exact hp.2.2 m hm

private theorem sbw_layout_of_perm {cur_vars wlen : Nat} {wvec wstk0 wstk : List (BitVec 32)}
    (hlay : WatchStackLayout cur_vars wlen wvec wstk0)
    (hperm : ∀ l < 2 * cur_vars,
      let off := watchOff wvec l
      let sz := watchSize wvec l
      ∃ bn ≤ sz,
        (∀ j < bn,
          (wstk0[off + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
          ∃ k < bn, wstk[off + j]? = wstk0[off + k]?) ∧
        (∀ j, bn ≤ j → j < sz → wstk[off + j]? = wstk0[off + j]?)) :
    WatchStackLayout cur_vars wlen wvec wstk := by
  refine ⟨hlay.bounds, hlay.pos_off, hlay.disjoint, fun l hl idx hidx => ?_⟩
  rcases hperm l hl with ⟨bn, hbn, hp1, hp2⟩
  by_cases hlt : idx < bn
  · rcases (hp1 idx hlt).2 with ⟨k, hk, hwk⟩
    rw [hwk]
    exact hlay.no_sentinel l hl k (by omega)
  · rw [hp2 idx (by omega) hidx]
    exact hlay.no_sentinel l hl idx hidx

private theorem wp_eq_expr {Γ : Env} {bs : List Ty} {Q : Post bs}
    {X : String → (as : List Ty) → Tup Val as → Std.ExtHashMap (BitVec 64) UInt8 → Prop}
    {e1 e2 : Expr Val (Tup Val · → Std.ExtHashMap (BitVec 64) UInt8 → Prop) bs}
    {m : Std.ExtHashMap (BitVec 64) UInt8}
    (he : e1 = e2) (h : wp Γ Q X e1 m) : wp Γ Q X e2 m := he ▸ h

private theorem sbw_sift_wp {Γ : Env} {bs : List Ty}
    {Q : Post bs}
    {X : String → (as : List Ty) → Tup Val as → Std.ExtHashMap (BitVec 64) UInt8 → Prop}
    {Jbrk : Tup Val [i64] → Std.ExtHashMap (BitVec 64) UInt8 → Prop}
    (hp : BitVec 64) (h : FullHdr) (wvec wstk0 : List (BitVec 32))
    (R : Std.ExtHashMap (BitVec 64) UInt8 → Prop)
    (off bn : Nat) (h_wc : h.wcap.toNat < 2 * 2 ^ 28) (hbn_bd : off + bn ≤ h.wcap.toNat)
    (bound : Nat) (h_bd : bound ≤ bn) (root0 : Nat) (hrt_lt : root0 < bound)
    (root0Arg : Arg Val i64)
    (hroot0 : (root0Arg = Arg.imm 0 ∧ root0 = 0) ∨
      root0Arg = Arg.var (BitVec.ofNat 64 root0))
    (brkArg : BitVec 64)
    (wstk_init : List (BitVec 32)) (m_init : Std.ExtHashMap (BitVec 64) UInt8)
    (hm_init : SbwMem hp h wvec wstk_init R m_init)
    (hp_init : SbwPrefixPerm wstk0 wstk_init off bn h.wcap.toNat)
    (hJbrk : ∀ wstk' m', SbwMem hp h wvec wstk' R m' →
      SbwPrefixPerm wstk0 wstk' off bn h.wcap.toNat →
      wp Γ Q X (Expr.jump Jbrk (Arg.var brkArg, ())) m') :
    wp Γ Q X
      (Expr.group
        (fun _ => Blocks.cons
          (fun (_ : Tup Val [i64]) => Expr.jump Jbrk (Arg.var brkArg, ())) Blocks.nil)
        fun Js =>
        Expr.group
          (fun Js_1 =>
            Blocks.cons
              (fun (p : Tup Val [i64]) =>
                Expr.jnz (Arg.imm true)
                  (Expr.let_ ⟨.sext 32 64, (Arg.imm 1, ())⟩
                    fun p_1 =>
                    Expr.let_ ⟨.shl i64, (Arg.var p.fst, Arg.var p_1.fst, ())⟩ fun p_2 =>
                    Expr.let_ ⟨.add i64, (Arg.var p_2.fst, Arg.imm 1, ())⟩ fun p_3 =>
                    Expr.let_ ⟨.cmp .uge i64 .bool (by decide),
                        (Arg.var p_3.fst, Arg.var (BitVec.ofNat 64 bound), ())⟩
                      fun p_4 =>
                    Expr.jnz (Arg.var p_4.fst) (Expr.jump Js.fst (Arg.var p.fst, ()))
                      (Expr.group
                        (fun _ =>
                          Blocks.cons
                            (fun (p_5 : Tup Val [i64]) =>
                              Expr.group
                                (fun _ =>
                                  Blocks.cons
                                    (fun (p_6 : Tup Val [i64]) =>
                                      Expr.let_ ⟨.cmp .eq i64 .bool (by decide),
                                          (Arg.var p_6.fst, Arg.var p.fst, ())⟩
                                        fun p_7 =>
                                      Expr.jnz (Arg.var p_7.fst)
                                        (Expr.jump Js.fst (Arg.var p.fst, ()))
                                        (Expr.let_ ⟨.add i64,
                                            (Arg.var (BitVec.ofNat 64 off),
                                              Arg.var p.fst, ())⟩ fun p_8 =>
                                        Expr.let_ ⟨.mul i64,
                                            (Arg.var p_8.fst, Arg.imm 4, ())⟩ fun p_9 =>
                                        Expr.let_ ⟨.add i64,
                                            (Arg.var h.watch_stk, Arg.var p_9.fst, ())⟩
                                          fun p_10 =>
                                        Expr.load i32 (Arg.var p_10.fst) fun ld =>
                                        Expr.let_ ⟨.add i64,
                                            (Arg.var (BitVec.ofNat 64 off),
                                              Arg.var p.fst, ())⟩ fun p_11 =>
                                        Expr.let_ ⟨.mul i64,
                                            (Arg.var p_11.fst, Arg.imm 4, ())⟩ fun p_12 =>
                                        Expr.let_ ⟨.add i64,
                                            (Arg.var h.watch_stk, Arg.var p_12.fst, ())⟩
                                          fun p_13 =>
                                        Expr.let_ ⟨.add i64,
                                            (Arg.var (BitVec.ofNat 64 off),
                                              Arg.var p_6.fst, ())⟩ fun p_14 =>
                                        Expr.let_ ⟨.mul i64,
                                            (Arg.var p_14.fst, Arg.imm 4, ())⟩ fun p_15 =>
                                        Expr.let_ ⟨.add i64,
                                            (Arg.var h.watch_stk, Arg.var p_15.fst, ())⟩
                                          fun p_16 =>
                                        Expr.load i32 (Arg.var p_16.fst) fun ld_1 =>
                                        Expr.store (Arg.var ld_1) (Arg.var p_13.fst)
                                          (Expr.let_ ⟨.add i64,
                                              (Arg.var (BitVec.ofNat 64 off),
                                                Arg.var p_6.fst, ())⟩ fun p_17 =>
                                          Expr.let_ ⟨.mul i64,
                                              (Arg.var p_17.fst, Arg.imm 4, ())⟩
                                            fun p_18 =>
                                          Expr.let_ ⟨.add i64,
                                              (Arg.var h.watch_stk, Arg.var p_18.fst, ())⟩
                                            fun p_19 =>
                                          Expr.store (Arg.var ld) (Arg.var p_19.fst)
                                            (Expr.jump Js_1.fst (Arg.var p_6.fst, ())))))
                                    Blocks.nil)
                                fun Js_b2 =>
                                Expr.let_ ⟨.add i64, (Arg.var p_3.fst, Arg.imm 1, ())⟩ fun p_ch2 =>
                                Expr.let_ ⟨.cmp .ult i64 .bool (by decide),
                                    (Arg.var p_ch2.fst,
                                      Arg.var (BitVec.ofNat 64 bound), ())⟩ fun p_ult =>
                                Expr.jnz (Arg.var p_ult.fst)
                                  (Expr.let_ ⟨.add i64,
                                      (Arg.var (BitVec.ofNat 64 off),
                                        Arg.var p_3.fst, ())⟩ fun p_20 =>
                                  Expr.let_ ⟨.add i64,
                                      (Arg.var p_20.fst, Arg.imm 1, ())⟩ fun p_21 =>
                                  Expr.let_ ⟨.mul i64,
                                      (Arg.var p_21.fst, Arg.imm 4, ())⟩ fun p_22 =>
                                  Expr.let_ ⟨.add i64,
                                      (Arg.var h.watch_stk, Arg.var p_22.fst, ())⟩
                                    fun p_23 =>
                                  Expr.load i32 (Arg.var p_23.fst) fun ld =>
                                  Expr.let_ ⟨.and i32,
                                      (Arg.var ld, Arg.imm 2147483647, ())⟩ fun p_val =>
                                  Expr.let_ ⟨.add i64,
                                      (Arg.var (BitVec.ofNat 64 off),
                                        Arg.var p_5.fst, ())⟩ fun p_24 =>
                                  Expr.let_ ⟨.mul i64,
                                      (Arg.var p_24.fst, Arg.imm 4, ())⟩ fun p_25 =>
                                  Expr.let_ ⟨.add i64,
                                      (Arg.var h.watch_stk, Arg.var p_25.fst, ())⟩
                                    fun p_26 =>
                                  Expr.load i32 (Arg.var p_26.fst) fun ld =>
                                  Expr.let_ ⟨.and i32,
                                      (Arg.var ld, Arg.imm 2147483647, ())⟩ fun p_27 =>
                                  Expr.let_ ⟨.cmp .ugt i32 .bool (by decide),
                                      (Arg.var p_val.fst, Arg.var p_27.fst, ())⟩
                                    fun p_28 =>
                                  Expr.jnz (Arg.var p_28.fst)
                                    (Expr.let_ ⟨.add i64, (Arg.var p_3.fst, Arg.imm 1, ())⟩
                                      fun p_29 =>
                                      Expr.jump Js_b2.fst (Arg.var p_29.fst, ()))
                                    (Expr.jump Js_b2.fst (Arg.var p_5.fst, ())))
                                  (Expr.jump Js_b2.fst (Arg.var p_5.fst, ())))
                            Blocks.nil)
                        fun Js_b1 =>
                        Expr.let_ ⟨.add i64,
                            (Arg.var (BitVec.ofNat 64 off), Arg.var p_3.fst, ())⟩
                          fun p_29 =>
                        Expr.let_ ⟨.mul i64,
                            (Arg.var p_29.fst, Arg.imm 4, ())⟩ fun p_30 =>
                        Expr.let_ ⟨.add i64,
                            (Arg.var h.watch_stk, Arg.var p_30.fst, ())⟩ fun p_31 =>
                        Expr.load i32 (Arg.var p_31.fst) fun ld =>
                        Expr.let_ ⟨.and i32,
                            (Arg.var ld, Arg.imm 2147483647, ())⟩ fun p_32 =>
                        Expr.let_ ⟨.add i64,
                            (Arg.var (BitVec.ofNat 64 off), Arg.var p.fst, ())⟩ fun p_33 =>
                        Expr.let_ ⟨.mul i64,
                            (Arg.var p_33.fst, Arg.imm 4, ())⟩ fun p_34 =>
                        Expr.let_ ⟨.add i64,
                            (Arg.var h.watch_stk, Arg.var p_34.fst, ())⟩ fun p_35 =>
                        Expr.load i32 (Arg.var p_35.fst) fun ld =>
                        Expr.let_ ⟨.and i32,
                            (Arg.var ld, Arg.imm 2147483647, ())⟩ fun p_36 =>
                        Expr.let_ ⟨.cmp .ugt i32 .bool (by decide),
                            (Arg.var p_32.fst, Arg.var p_36.fst, ())⟩ fun p_37 =>
                        Expr.jnz (Arg.var p_37.fst)
                          (Expr.jump Js_b1.fst (Arg.var p_3.fst, ()))
                          (Expr.jump Js_b1.fst (Arg.var p.fst, ()))))
                  (Expr.jump Js.fst (Arg.var p.fst, ())))
              Blocks.nil)
          fun Js_w => Expr.jump Js_w.fst (root0Arg, ()))
      m_init := by
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state (ts := [i64]) (α := BitVec 64 × List (BitVec 32))
        (fun st => (st.1, ()))
        (fun st m' => SbwMem hp h wvec st.2 R m' ∧
          SbwPrefixPerm wstk0 st.2 off bn h.wcap.toNat) ?_ ?_
      · intro _ ⟨_, wstk'⟩ m' ⟨hm', hp'⟩
        rw [Blocks.get_here]
        sym => fsteps_nogrp; ftactic => exact hJbrk wstk' m' hm' hp'
      · intro Js_out hJs_out
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_while_state (ts := [i64]) (α := Nat × List (BitVec 32))
              (fun st => (BitVec.ofNat 64 st.1, ()))
              (fun st => bound - st.1)
              (fun st m' => st.1 < bound ∧
                SbwMem hp h wvec st.2 R m' ∧
                SbwPrefixPerm wstk0 st.2 off bn h.wcap.toNat) ?_ ?_
            · intro Jw hJw
              rcases hroot0 with ⟨rfl, rfl⟩ | rfl <;>
                (sym => fsteps; ftactic => exact hJw (_, wstk_init) _ ⟨hrt_lt, hm_init, hp_init⟩)
            · intro Jw ⟨root, wstk_r⟩ mr ⟨hrt, hmr, hpr⟩ ihr
              rw [Blocks.get_here]; dsimp only
              have hch_eq : ((BitVec.ofNat 64 root <<< (1 : Nat)) + 1#64).toNat =
                  2 * root + 1 := by
                simp [BitVec.toNat_add, BitVec.toNat_shiftLeft]
                have hbd32 : root < 2 ^ 32 := by omega
                omega
              sym =>
                fsteps_nogrp
                · ftactic => exact hJs_out (BitVec.ofNat 64 root, wstk_r) mr ⟨hmr, hpr⟩
                · ftactic =>
                    have hch_lt : 2 * root + 1 < bound := by omega
                    have hw_ch : off + (2 * root + 1) < wstk_r.length := by
                      rw [hpr.1]; omega
                    have hw_rt : off + root < wstk_r.length := by
                      rw [hpr.1]; omega
                    refine wp_join_state_pure (ts := [i64]) (α := Nat)
                      (fun b => (BitVec.ofNat 64 b, ()))
                      (fun b => (b = root ∨ b = 2 * root + 1) ∧ b < bound) ?_ ?_
                    · intro _ best1 ⟨hb1_eq, hb1_lt⟩
                      rw [Blocks.get_here]; dsimp only
                      refine wp_join_state_pure (ts := [i64]) (α := Nat)
                        (fun b => (BitVec.ofNat 64 b, ()))
                        (fun b => (b = root ∨ b = 2 * root + 1 ∨ b = 2 * root + 2) ∧
                          b < bound) ?_ ?_
                      · intro _ best2 ⟨hb2_eq, hb2_lt⟩
                        rw [Blocks.get_here]; dsimp only
                        have hw_b2 : off + best2 < wstk_r.length := by
                          rw [hpr.1]; omega
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              exact hJs_out (BitVec.ofNat 64 root, wstk_r) mr ⟨hmr, hpr⟩
                          · ftactic =>
                              have hne : best2 ≠ root := by
                                intro heq
                                have h1 : BitVec.ofNat 64 best2 ≠ BitVec.ofNat 64 root := by
                                  bv_alg
                                apply h1; subst heq; rfl
                              have hgt : root < best2 := by omega
                              have h_sw : SbwPrefixPerm wstk0
                                  ((wstk_r.set (off + root) wstk_r[off + best2]).set
                                    (off + best2) wstk_r[off + root])
                                  off bn h.wcap.toNat := by
                                refine sbwPrefixPerm_swap hpr (by omega) (by omega) hbn_bd
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine ihr (best2, _) _ (by dsimp only; omega)
                                    ⟨hb2_lt, ?_, h_sw⟩
                                  dsimp only
                                  have hpk1 : _ := ‹_ = (root, wstk_r).snd.set (off + root)
                                    wstk_r[off + best2]›
                                  have hpk2 : _ := ‹_ = List.set _ (off + best2)
                                    wstk_r[off + root]›
                                  have hm' := ‹(Eq (h.toBytes.At hp) ⋆ _) _›
                                  rw [hpk2, hpk1] at hm'
                                  simpa only [sep_assoc] using hm'
                      · intro Jb2 hJb2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hch2_lt : 2 * root + 2 < bound := by omega
                              have hw_ch2 : off + (2 * root + 2) < wstk_r.length := by
                                rw [hpr.1]; omega
                              have hw_b1 : off + best1 < wstk_r.length := by
                                rw [hpr.1]; omega
                              have hch2_eq : ((BitVec.ofNat 64 root <<< OfNat.ofNat 1 + 1).toNat +
                                  BitVec.toNat (1 : BitVec 64)) = 2 * root + 2 := by
                                rw [show (BitVec.ofNat 64 root <<< OfNat.ofNat 1 + 1).toNat =
                                    2 * root + 1 from hch_eq]
                                rfl
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    rw [hch2_eq]
                                    exact ⟨Or.inr (Or.inr rfl), hch2_lt⟩
                                · ftactic => exact ⟨hb1_eq.imp id Or.inl, hb1_lt⟩
                          · ftactic => exact ⟨hb1_eq.imp id Or.inl, hb1_lt⟩
                    · intro Jb1 hJb1
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hch1_eq : ((BitVec.ofNat 64 root <<< OfNat.ofNat 1).toNat +
                                BitVec.toNat (1 : BitVec 64)) = 2 * root + 1 := by
                              have hrt_bd : root < 2 ^ 32 := by omega
                              have hsh : (BitVec.ofNat 64 root <<< (1 : Nat)).toNat =
                                  2 * root := by
                                simp [BitVec.toNat_shiftLeft]
                                omega
                              rw [show OfNat.ofNat 1 = (1 : Nat) from rfl, hsh]; rfl
                            rw [hch1_eq]
                            exact ⟨Or.inr rfl, hch_lt⟩
                        · ftactic => exact ⟨Or.inl rfl, hrt⟩

/-- FrameCalc WP soundness proof for `kissat_sort_binary_watches` against
`Spec.Watch.sortBinaryWatchesSpec`. -/
public theorem kissat_sort_binary_watches_wp (Γ : Env) :
    ∀ a m Q X, sortBinaryWatchesSpec a m Q X →
      Func.wp Γ kissat_sort_binary_watches_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, vs, R, hb, hlen, hlay, hm0, hQ⟩
  have hmem0 := sbwMem_of_arrSet hm0
  clear hm0
  have hmx := hb.max_vars_lt; have hwc := hb.wcap_lt
  unfold dimacsBound at hmx hwc
  have hcv := hb.cur_vars_le; have hwle := hb.wlen_le
  have hwv := hlen .watch_vec (by decide)
  have hwl := hlen .watch_stk (by decide)
  change vs.watch_vec.length = 4 * h.max_vars.toNat at hwv
  change vs.watch_stk.length = h.wcap.toNat at hwl
  dsimp only [Func.wp, kissat_sort_binary_watches_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (t := i64)
        (α := Nat × List (BitVec 32))
        (fun st => BitVec.ofNat 64 st.1)
        (fun st => 2 * h.cur_vars.toNat - st.1)
        (fun (l, wstk_l) ml =>
          SbwMem hp h vs.watch_vec wstk_l R ml ∧
          l ≤ 2 * h.cur_vars.toNat ∧
          wstk_l.length = h.wcap.toNat ∧
          (∀ l' < 2 * h.cur_vars.toNat,
            let off := watchOff vs.watch_vec l'
            let sz := watchSize vs.watch_vec l'
            if l' < l then
              ∃ bn ≤ sz,
                (∀ j < bn,
                  (vs.watch_stk[off + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
                  ∃ k < bn, wstk_l[off + j]? = vs.watch_stk[off + k]?) ∧
                (∀ j, bn ≤ j → j < sz → wstk_l[off + j]? = vs.watch_stk[off + j]?)
            else
              ∀ j < sz, wstk_l[off + j]? = vs.watch_stk[off + j]?)) ?_ ?_
      · intro J hJ
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hJ (0, vs.watch_stk) m0
              ⟨hmem0, Nat.zero_le _, hwl, fun l' _ => by
                dsimp only
                rw [ite_eq_right_iff.mpr fun h => absurd h (Nat.not_lt_zero _)]
                intro _ _; rfl⟩
      · intro J ⟨l, wstk_l⟩ ml ⟨hml, hl_le, hwll, hinv_l⟩ ih
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hl_lt : l < 2 * h.cur_vars.toNat := by assumption
              have hwv0 : 2 * l < vs.watch_vec.length := by omega
              have hwv1 : 2 * l + 1 < vs.watch_vec.length := by omega
              have hbd := hlay.bounds l hl_lt
              let off := watchOff vs.watch_vec l
              let sz := watchSize vs.watch_vec l
              have hoff_eq : off = vs.watch_vec[2 * l].toNat := by
                unfold off watchOff
                rw [List.getElem?_eq_getElem hwv0, Option.getD_some]
              have hsz_eq : sz = vs.watch_vec[2 * l + 1].toNat := by
                unfold sz watchSize
                rw [List.getElem?_eq_getElem hwv1, Option.getD_some]
              have h_step : ∀ (wstk' : List (BitVec 32)) (m' : Mem 64),
                  SbwMem hp h vs.watch_vec wstk' R m' →
                  (∃ bn ≤ sz, SbwPrefixPerm wstk_l wstk' off bn h.wcap.toNat ∧
                    ∀ j < bn, (wstk_l[off + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32) →
                  J (BitVec.ofNat 64 l + 1#64, ()) m' := by
                intro wstk' m' hm' ⟨bn, hbn_le, hp', hbin'⟩
                have hl1_n : (BitVec.ofNat 64 l + 1#64).toNat = l + 1 := by bv_alg
                rw [show BitVec.ofNat 64 l + 1#64 = BitVec.ofNat 64 (l + 1) from by bv_alg]
                refine ih (l + 1, wstk') m' (by dsimp only; omega)
                  ⟨hm', by omega, hp'.1, fun l' hl' => ?_⟩
                dsimp only
                by_cases hlt' : l' < l
                · simp only [show l' < l + 1 by omega, ite_true]
                  have hprev := hinv_l l' hl'
                  simp only [hlt', ite_true] at hprev
                  rcases hprev with ⟨bn', hbn'le, h1', h2'⟩
                  have hdisj := hlay.disjoint l' l hl' hl_lt (by omega)
                  refine ⟨bn', hbn'le, fun j hj => ⟨(h1' j hj).1, ?_⟩, fun j hj1 hj2 => ?_⟩
                  · rcases (h1' j hj).2 with ⟨k, hk, hwk⟩
                    refine ⟨k, hk, ?_⟩
                    rw [← hwk]
                    apply hp'.2.1
                    by_cases hsz0 : sz = 0
                    · omega
                    · by_cases hsz'0 : watchSize vs.watch_vec l' = 0
                      · omega
                      · rcases hdisj (Nat.pos_of_ne_zero hsz'0) (Nat.pos_of_ne_zero hsz0) with
                          h_le | h_le <;> omega
                  · rw [← h2' j hj1 hj2]
                    apply hp'.2.1
                    by_cases hsz0 : sz = 0
                    · omega
                    · by_cases hsz'0 : watchSize vs.watch_vec l' = 0
                      · omega
                      · rcases hdisj (Nat.pos_of_ne_zero hsz'0) (Nat.pos_of_ne_zero hsz0) with
                          h_le | h_le <;> omega
                · by_cases heq : l' = l
                  · subst heq
                    simp only [Nat.lt_succ_self, ite_true]
                    have hprev := hinv_l l' hl'
                    simp only [Nat.lt_irrefl, ite_false] at hprev
                    refine ⟨bn, hbn_le, fun j hj => ?_, fun j hj1 hj2 => ?_⟩
                    · refine ⟨?_, ?_⟩
                      · have hj_w := hbin' j hj
                        have heq_j := hprev j (by omega)
                        rwa [← heq_j]
                      · rcases hp'.2.2 j hj with ⟨k, hk, hwk⟩
                        refine ⟨k, hk, ?_⟩
                        rw [hwk, hprev k (by omega)]
                    · rw [hp'.2.1 _ (Or.inr (by omega)), hprev j hj2]
                  · simp only [show ¬(l' < l + 1) by omega, ite_false]
                    have hprev := hinv_l l' hl'
                    simp only [show ¬(l' < l) by omega, ite_false] at hprev
                    intro j hj
                    rw [← hprev j hj]
                    apply hp'.2.1
                    by_cases hsz0 : sz = 0
                    · omega
                    · by_cases hsz'0 : watchSize vs.watch_vec l' = 0
                      · omega
                      · rcases hlay.disjoint l' l hl' hl_lt (by omega)
                          (Nat.pos_of_ne_zero hsz'0) (Nat.pos_of_ne_zero hsz0) with h_le | h_le <;>
                          omega
              have h_off_bv : (BitVec.setWidth 64 vs.watch_vec[2 * l]).toNat = off := by
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), ← hoff_eq]
              have h_off_bv_eq : BitVec.setWidth 64 vs.watch_vec[2 * l] =
                  BitVec.ofNat 64 off := by
                apply BitVec.eq_of_toNat_eq
                rw [h_off_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have h_sz_bv : (BitVec.setWidth 64 vs.watch_vec[2 * l + 1]).toNat = sz := by
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), ← hsz_eq]
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_state (ts := []) (α := Unit) (fun _ => ())
                    (fun _ m' => ∃ wstk' : List (BitVec 32),
                      SbwMem hp h vs.watch_vec wstk' R m' ∧
                      ∃ bn ≤ sz, SbwPrefixPerm wstk_l wstk' off bn h.wcap.toNat ∧
                        ∀ j < bn, (wstk_l[off + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32) ?_ ?_
                  · intro _ _ m' ⟨wstk', hm', hperm'⟩
                    rw [Blocks.get_here]
                    sym => fsteps_nogrp; ftactic => exact h_step wstk' m' hm' hperm'
                  · intro J_sz hJ_sz
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hsz_gt1 : 1 < sz := by bv_alg
                          refine wp_while_state_pure (ts := [i64]) (α := Nat)
                            (fun bn => (BitVec.ofNat 64 bn, ())) (fun bn => sz - bn)
                            (fun bn => bn ≤ sz ∧
                              ∀ j < bn,
                                (wstk_l[off + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32) ?_ ?_
                          · intro Jb hJb; sym => fsteps; ftactic =>
                              exact ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
                          · intro Jb bn ⟨hbn_le, hbin⟩ ihb
                            rw [Blocks.get_here]; dsimp only
                            refine wp_join_state_pure (ts := []) (α := Unit)
                              (fun _ => ()) (fun _ => True) ?_ ?_
                            · intro _ _ _
                              rw [Blocks.get_here]
                              refine wp_join_state (ts := []) (α := Unit) (fun _ => ())
                                (fun _ m' => ∃ wstk' : List (BitVec 32),
                                  SbwMem hp h vs.watch_vec wstk' R m' ∧
                                  SbwPrefixPerm wstk_l wstk' off bn h.wcap.toNat) ?_ ?_
                              · intro _ _ m' ⟨wstk', hm', hp'⟩
                                rw [Blocks.get_here]
                                sym => fsteps_nogrp; ftactic =>
                                  exact hJ_sz () m' ⟨wstk', hm', bn, hbn_le, hp', hbin⟩
                              · intro J_bn hJ_bn
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hbn_gt1 : 1 < bn := by
                                        have hbd64 : bn < 2 ^ 64 := by omega
                                        bv_alg
                                      refine wp_while_state (ts := [i64])
                                        (α := Nat × List (BitVec 32))
                                        (fun st => (BitVec.ofNat 64 st.1, ()))
                                        (fun st => st.1)
                                        (fun st m' => st.1 ≤ bn / 2 ∧
                                          SbwMem hp h vs.watch_vec st.2 R m' ∧
                                          SbwPrefixPerm wstk_l st.2 off bn h.wcap.toNat) ?_ ?_
                                      · intro Jst hJst; sym => fsteps; ftactic =>
                                          have hsh : ((BitVec.ofNat 64 bn) >>> (1 : Nat)).toNat =
                                              bn / 2 := by
                                            have hbd64 : bn < 2 ^ 64 := by omega
                                            bv_alg
                                          rw [show (BitVec.ofNat 64 bn) >>> (1 : Nat) =
                                              BitVec.ofNat 64 (bn / 2) from by
                                            apply BitVec.eq_of_toNat_eq
                                            rw [hsh, BitVec.toNat_ofNat,
                                              Nat.mod_eq_of_lt (by omega)]]
                                          exact hJst (bn / 2, wstk_l) ml
                                            ⟨Nat.le_refl _, hml,
                                              (by simpa only [hwll] using
                                                sbwPrefixPerm_refl wstk_l off bn)⟩
                                      · intro Jst ⟨st, wstk_s⟩ ms ⟨hst_le, hms, hps⟩ ihs
                                        rw [Blocks.get_here]; dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hst_pos : 0 < st := by
                                                have hbd64 : st < 2 ^ 64 := by omega
                                                bv_alg
                                              have hst1 : BitVec.ofNat 64 st - (1 : BitVec 64) =
                                                  BitVec.ofNat 64 (st - 1) := by
                                                apply BitVec.eq_of_toNat_eq
                                                have hbd64 : st < 2 ^ 64 := by omega
                                                bv_alg
                                              rw [hst1, h_off_bv_eq]
                                              refine wp_eq_expr ?_ (@sbw_sift_wp Γ [] Q X Jst
                                                hp h vs.watch_vec wstk_l R
                                                off bn hwc (by omega : off + bn ≤ h.wcap.toNat)
                                                bn (Nat.le_refl _) (st - 1) (by omega : st - 1 < bn)
                                                (Arg.var (BitVec.ofNat 64 (st - 1))) (Or.inr rfl)
                                                (BitVec.ofNat 64 (st - 1))
                                                wstk_s ms hms hps
                                                (fun wstk' m' hm' hp' =>
                                                  ihs (st - 1, wstk') m' (by dsimp only; omega)
                                                    ⟨by omega, hm', hp'⟩))
                                              rfl
                                          · ftactic =>
                                              refine wp_while_state (ts := [i64])
                                                (α := Nat × List (BitVec 32))
                                                (fun st => (BitVec.ofNat 64 st.1, ()))
                                                (fun st => st.1)
                                                (fun st m' => 1 ≤ st.1 ∧ st.1 ≤ bn ∧
                                                  SbwMem hp h vs.watch_vec st.2 R m' ∧
                                                  SbwPrefixPerm wstk_l st.2 off bn h.wcap.toNat)
                                                ?_ ?_
                                              · intro Je hJe; sym => fsteps; ftactic =>
                                                  exact hJe (bn, wstk_s) ms
                                                    ⟨by omega, Nat.le_refl _, hms, hps⟩
                                              · intro Je ⟨en, wstk_e⟩ me
                                                  ⟨hen_ge, hen_le, hme, hpe⟩ ihe
                                                rw [Blocks.get_here]; dsimp only
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      have hen_gt1 : 1 < en := by
                                                        have hbd64 : en < 2 ^ 64 := by omega
                                                        bv_alg
                                                      have hen1 : BitVec.ofNat 64 en -
                                                          (1 : BitVec 64) =
                                                          BitVec.ofNat 64 (en - 1) := by
                                                        apply BitVec.eq_of_toNat_eq
                                                        have hbd64 : en < 2 ^ 64 := by omega
                                                        bv_alg
                                                      have hw_off : off < wstk_e.length := by
                                                        rw [hpe.1]; omega
                                                      have hw_en1 : off + (en - 1) <
                                                          wstk_e.length := by
                                                        rw [hpe.1]; omega
                                                      rw [hen1, h_off_bv_eq]
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic =>
                                                          have h_sw : SbwPrefixPerm wstk_l
                                                              ((wstk_e.set off
                                                                  wstk_e[off + (en - 1)]).set
                                                                (off + (en - 1)) wstk_e[off])
                                                              off bn h.wcap.toNat := by
                                                            have h0 := @sbwPrefixPerm_swap wstk_l
                                                              wstk_e off bn h.wcap.toNat 0 (en - 1)
                                                              hpe (by omega) (by omega)
                                                              (by omega : off + bn ≤ h.wcap.toNat)
                                                            simpa only [Nat.add_zero] using h0
                                                          have hpk1 : _ :=
                                                            ‹_ = (en, wstk_e).snd.set off
                                                              wstk_e[off + (en - 1)]›
                                                          have hpk2 : _ := ‹_ = List.set _
                                                            (off + (en - 1)) wstk_e[off]›
                                                          have hm_e' :=
                                                            ‹(Eq (h.toBytes.At hp) ⋆ _) _›
                                                          rw [hpk2, hpk1] at hm_e'
                                                          refine wp_eq_expr ?_
                                                            (@sbw_sift_wp Γ [] Q X Je
                                                            hp h vs.watch_vec wstk_l
                                                            R off bn hwc
                                                            (by omega : off + bn ≤ h.wcap.toNat)
                                                            (en - 1) (by omega : en - 1 ≤ bn)
                                                            0 (by omega : 0 < en - 1)
                                                            (Arg.imm 0) (Or.inl ⟨rfl, rfl⟩)
                                                            (BitVec.ofNat 64 (en - 1))
                                                            ((wstk_e.set off
                                                                wstk_e[off + (en - 1)]).set
                                                              (off + (en - 1)) wstk_e[off])
                                                            _
                                                            (by simpa only [SbwMem, Nat.add_comm,
                                                              sep_assoc] using hm_e')
                                                            h_sw
                                                            (fun wstk' m' hm' hp' =>
                                                              ihe (en - 1, wstk') m'
                                                                (by dsimp only; omega)
                                                                ⟨by omega, by omega, hm', hp'⟩))
                                                          rfl
                                                  · ftactic =>
                                                      exact hJ_bn () me ⟨wstk_e, hme, hpe⟩
                                  · ftactic =>
                                      exact hJ_bn () ml ⟨wstk_l, hml,
                                        by simpa only [hwll] using sbwPrefixPerm_refl wstk_l off bn⟩
                            · intro Js hJs
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hbn_lt : bn < sz := by
                                      have hbd64 : bn < 2 ^ 64 := by omega
                                      bv_alg
                                    have h_ob : off + bn < wstk_l.length := by
                                      have hbd' : off + sz ≤ h.wlen.toNat := hbd
                                      omega
                                    have hbn1 : (BitVec.ofNat 64 bn).toNat +
                                        BitVec.toNat (1 : BitVec 64) = bn + 1 := by
                                      have hbd64 : bn < 2 ^ 64 := by omega
                                      bv_alg
                                    sym =>
                                      fsteps_nogrp
                                      ftactic => rw [hbn1]; omega
                                · ftactic =>
                                    have hbn_lt : bn < sz := by
                                      have hbd64 : bn < 2 ^ 64 := by omega
                                      bv_alg
                                    have h_ob : off + bn < wstk_l.length := by
                                      have hbd' : off + sz ≤ h.wlen.toNat := hbd
                                      omega
                                    have hbn1 : (BitVec.ofNat 64 bn).toNat +
                                        BitVec.toNat (1 : BitVec 64) = bn + 1 := by
                                      have hbd64 : bn < 2 ^ 64 := by omega
                                      bv_alg
                                    rw [hbn1]
                                    refine ⟨by omega, fun j hj => ?_⟩
                                    by_cases hj_eq : j = bn
                                    · subst hj_eq
                                      rw [List.getElem?_eq_getElem h_ob, Option.getD_some]
                                      have hc' : ¬wstk_l[j + vs.watch_vec[2 * l].toNat] &&&
                                          2147483648#32 = 0#32 := by assumption
                                      simpa only [← hoff_eq, Nat.add_comm] using hc'
                                    · exact hbin j (by omega)
                                · ftactic => exact hJs () trivial
                                · ftactic => exact hJs () trivial
                      · ftactic =>
                          exact hJ_sz () ml ⟨wstk_l, hml, 0, Nat.zero_le _,
                            by simpa only [hwll] using sbwPrefixPerm_refl wstk_l off 0,
                            fun _ h => absurd h (Nat.not_lt_zero _)⟩
          · ftactic =>
              have hl_eq : l = 2 * h.cur_vars.toNat := by bv_alg
              subst hl_eq
              have hperm_all : ∀ l' < 2 * h.cur_vars.toNat,
                  let off := watchOff vs.watch_vec l'
                  let sz := watchSize vs.watch_vec l'
                  ∃ bn ≤ sz,
                    (∀ j < bn,
                      (vs.watch_stk[off + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 ∧
                      ∃ k < bn, wstk_l[off + j]? = vs.watch_stk[off + k]?) ∧
                    (∀ j, bn ≤ j → j < sz → wstk_l[off + j]? = vs.watch_stk[off + j]?) := by
                intro l' hl'
                have hi := hinv_l l' hl'
                simpa only [hl', ite_true] using hi
              exact hQ wstk_l ml hwll (sbw_layout_of_perm hlay hperm_all) hperm_all
                (sbwMem_to_arrSet hml)

end LeanQbe.T.Examples.Kissat.Proofs.Watch
