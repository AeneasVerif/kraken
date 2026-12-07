/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_validate_node
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_read_u32
public import LeanQbe.T.Examples.Bitblast.Src.Validate
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Validate0
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.ProofPrelude

/-!
# WP Soundness Proof for `bv_validate_node` (`Proofs.Validate.bv_validate_node`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Validate

open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src.Validate
open LeanQbe.T.Examples.Bitblast.Ref.BVProg

c0_subexpr! vnMidSub from bv_validate_node_body at
  [letSkip 3, callSkip 1,
   letSkip 1, callSkip 1,
   letSkip 1, callSkip 1,
   letSkip 1, callSkip 1,
   letSkip 1, callSkip 1,
   letSkip 1, jnzF,
   letSkip 1, jnzF,
   letSkip 1, jnzF,
   letSkip 1, jnzF,
   letSkip 1, jnzF,
   letSkip 1, jnzF]

c0_subexpr! vnBoolSub from bv_validate_node_body at
  [letSkip 3, callSkip 1,
   letSkip 1, callSkip 1,
   letSkip 1, callSkip 1,
   letSkip 1, callSkip 1,
   letSkip 1, callSkip 1,
   letSkip 1, jnzF,
   letSkip 1, jnzF,
   letSkip 1, jnzF,
   letSkip 1, jnzF,
   letSkip 1, jnzF,
   letSkip 1, jnzF,
   letSkip 1, jnzF,
   letSkip 1, jnzF,
   letSkip 1, jnzF]

private theorem const_nw_toNat {w : Nat} (hw : w < 2 ^ 32) :
    (((BitVec.ofNat 32 w).setWidth 64 + (31 : BitVec 64)) >>> (5 : Nat)).toNat =
      (w + 31) / 32 := by
  wnf_omega

private theorem sub_nc_mod {a nc : Nat} (hle : a ≤ nc) (hnc : nc < 2 ^ 32) :
    (2 ^ 64 - a + nc) % 2 ^ 64 = nc - a := by
  have h64 : nc < 2 ^ 64 := Nat.lt_trans hnc (by decide)
  have h1 : 2 ^ 64 - a + nc = 2 ^ 64 + (nc - a) := by
    generalize 2 ^ 64 = M at h64 ⊢; omega
  have hlt : nc - a < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) h64
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]

local macro "vn_call_read" hRead:ident progBytes:ident R:ident hfit:ident hm:ident
    hok:ident : tactic =>
  `(tactic| (
    refine wp_call_of_spec _ _ ($hRead _ _ _ _ ?_)
    refine ⟨$progBytes, $R, $hfit, ($hok).2, $hm, ?_⟩
    dsimp only [Arg.val]; rw [($hok).1]))

private theorem bv_eq_toNat {w : Nat} (x y : BitVec w) : (x = y) ↔ (x.toNat = y.toNat) :=
  BitVec.toNat_eq

local macro "vn_hc" hc:ident : tactic =>
  `(tactic| (
    have htmp_ := $hc
    try simp only [bv_eq_toNat, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
      BitVec.toNat_add, BitVec.ult, BitVec.ule, beq_iff_eq, decide_eq_true_eq,
      BitVec.reduceToNat] at htmp_
    repeat rw [Nat.mod_eq_of_lt (by omega)] at htmp_
    omega))

local macro "vn_rd1_k" hRead:ident progBytes:ident R:ident hfit:ident hnw:ident hlen':ident
    hm:ident nVars:ident nCwords:ident hlt:ident child:ident ho:ident : tactic =>
  `(tactic| (
    have hc0_ := bv_child_word0_ok $hfit $hnw $hlen' $hlt
    have $ho : u32At $progBytes (nodesOff ($nVars).toNat ($nCwords).toNat + 5 * $child) <
        2 ^ 32 := u32At_lt ..
    vn_call_read $hRead $progBytes $R $hfit $hm hc0_
    clear hc0_))

open Lean.Parser.Tactic in
local macro "vn_fin" hQ:ident m:ident Q:ident "[" lts:simpLemma,* "]" : tactic =>
  `(tactic| (
    sym =>
      fsteps
      all_goals
        ftactic =>
          first
          | (change $Q (false, ()) $m
             have hQf_ := $hQ
             rw [decide_eq_false] at hQf_
             · exact hQf_
             · clear hQf_ $hQ
               try simp only [bv_eq_toNat, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
                 BitVec.toNat_add, BitVec.ult, BitVec.ule, beq_iff_eq, BitVec.reduceToNat,
                 $lts,*] at *
               repeat rw [Nat.mod_eq_of_lt (by omega)] at *
               omega)
          | (change $Q (true, ()) $m
             have hQt_ := $hQ
             rw [decide_eq_true] at hQt_
             · exact hQt_
             · clear hQt_ $hQ
               try simp only [bv_eq_toNat, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
                 BitVec.toNat_add, BitVec.ult, BitVec.ule, beq_iff_eq, BitVec.reduceToNat,
                 $lts,*] at *
               repeat rw [Nat.mod_eq_of_lt (by omega)] at *
               omega)
          | (refine bv_bool_q (bv_node_bool_iff ?_) $hQ
             simp only [bv_eq_toNat, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
               BitVec.toNat_add, BitVec.ult, BitVec.ule, beq_iff_eq, decide_eq_true_eq,
               BitVec.reduceToNat, $lts,*] at *
             constructor <;> (intro _; repeat rw [Nat.mod_eq_of_lt (by omega)] at *; omega))))

private theorem bv_validate_node_bool_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64}
    {progPtr nodesW : BitVec 64} {nVars nCwords idx : BitVec 32}
    {progBytes : List UInt8} {R : Mem 64 → Prop} {op w a b c : Nat}
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hfit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hnw : nodesW.toNat = nodesOff nVars.toNat nCwords.toNat)
    (hlen' : 4 * (nodesOff nVars.toNat nCwords.toNat + 5 * (idx.toNat + 1)) ≤ progBytes.length)
    (hm : (bytes progPtr progBytes ⋆ R) m)
    (hop_lt32 : op < 32) (hop_gt21 : 21 < op)
    (hw_lt : w < 2 ^ 32) (ha_lt : a < 2 ^ 32) (hb_lt : b < 2 ^ 32) (hc_lt : c < 2 ^ 32)
    (hop_eq : u32At progBytes (nodesOff nVars.toNat nCwords.toNat + 5 * idx.toNat) = op)
    (hw_eq : u32At progBytes (nodesOff nVars.toNat nCwords.toNat + 5 * idx.toNat + 1) = w)
    (ha_eq : u32At progBytes (nodesOff nVars.toNat nCwords.toNat + 5 * idx.toNat + 2) = a)
    (hb_eq : u32At progBytes (nodesOff nVars.toNat nCwords.toNat + 5 * idx.toNat + 3) = b)
    (hc_eq : u32At progBytes (nodesOff nVars.toNat nCwords.toNat + 5 * idx.toNat + 4) = c)
    (hQ : Q (validNodeAt progBytes nVars.toNat nCwords.toNat idx.toNat, ()) m) :
    wp Γ Q X (vnBoolSub progPtr nodesW nVars nCwords idx
      (BitVec.ofNat 32 op) (BitVec.ofNat 32 w) (BitVec.ofNat 32 a)
      (BitVec.ofNat 32 b) (BitVec.ofNat 32 c)) m := by
  have hop_lt : op < 2 ^ 32 := Nat.lt_trans hop_lt32 (by decide)
  dsimp only [vnBoolSub]
  sym =>
    fstep; fstep
    · fsteps
      ftactic =>
        rw [validNodeAt_w_ne1 (by unfold opAshr; exact hop_eq.symm ▸ hop_gt21)
          (hop_eq.symm ▸ hop_lt32) (by rw [hw_eq]; vn_hc hc)] at hQ
        exact hQ
    · ftactic =>
        have hw1 : w = 1 := by vn_hc hc
        clear hc
        sym =>
          fstep; fstep
          · ftactic =>
              have hop23 : op ≤ opUlt := by unfold opUlt; vn_hc hc
              clear hc
              rw [validNodeAt_cmp (by unfold opAshr; exact hop_eq.symm ▸ hop_gt21)
                (hop_eq.symm ▸ hop23) (hw_eq.trans hw1)] at hQ
              dsimp only at hQ; rw [ha_eq, hb_eq] at hQ
              sym =>
                fsteps
                · ftactic =>
                    rw [bv_ite_t (by
                      simp only [Bool.or_eq_true, decide_eq_true_eq]; left; vn_hc hc)] at hQ
                    exact hQ
                · ftactic =>
                    rw [bv_ite_t (by
                      simp only [Bool.or_eq_true, decide_eq_true_eq]; right; vn_hc hc)] at hQ
                    exact hQ
                · ftactic =>
                    rename_i hc_a
                    have ha_lti : a < idx.toNat := by vn_hc hc_a
                    have hb_lti : b < idx.toNat := by vn_hc hc
                    clear hc hc_a; rw [bv_ite_f (by simp; omega)] at hQ
                    vn_rd1_k hRead progBytes R hfit hnw hlen' hm nVars nCwords ha_lti a hoa
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hc1a := bv_child_word1_ok hfit hnw hlen' ha_lti
                        have hwa : u32At progBytes
                            (nodesOff nVars.toNat nCwords.toNat + 5 * a + 1) < 2 ^ 32 :=
                          u32At_lt ..
                        vn_call_read hRead progBytes R hfit hm hc1a; clear hc1a
                        vn_rd1_k hRead progBytes R hfit hnw hlen' hm nVars nCwords hb_lti b hob
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have hc1b := bv_child_word1_ok hfit hnw hlen' hb_lti
                            have hwb : u32At progBytes
                                (nodesOff nVars.toNat nCwords.toNat + 5 * b + 1) < 2 ^ 32 :=
                              u32At_lt ..
                            vn_call_read hRead progBytes R hfit hm hc1b; clear hc1b
                            unfold opEq at hQ
                            clear hfit hnw hlen' hm hop_eq hw_eq ha_eq hb_eq hc_eq
                            vn_fin hQ m Q [Nat.mod_eq_of_lt hoa, Nat.mod_eq_of_lt hwa,
                              Nat.mod_eq_of_lt hob, Nat.mod_eq_of_lt hwb]
          · ftactic =>
              have hop_gt23 : 23 < op := by vn_hc hc
              clear hc
              sym =>
                fstep; fstep
                · ftactic =>
                    have hop24 : op = opGetLsbD := by unfold opGetLsbD; vn_hc hc
                    clear hc; rw [validNodeAt_getlsbd (hop_eq.trans hop24) (hw_eq.trans hw1)] at hQ
                    dsimp only at hQ; rw [ha_eq] at hQ
                    sym =>
                      fsteps
                      · ftactic => rw [bv_ite_t (by vn_hc hc)] at hQ; exact hQ
                      · ftactic =>
                          have ha_lti : a < idx.toNat := by vn_hc hc
                          clear hc; rw [bv_ite_f (by omega)] at hQ
                          vn_rd1_k hRead progBytes R hfit hnw hlen' hm nVars nCwords ha_lti a hoa
                          unfold opEq at hQ
                          sym => fsteps; ftactic => exact bv_bool_q (bv32_ult_22 _ hoa) hQ
                · ftactic =>
                    have hop_ne24 : op ≠ 24 := by vn_hc hc
                    clear hc
                    sym =>
                      fstep; fstep
                      · fsteps
                        ftactic =>
                          have hop25 : op = opBConst := by unfold opBConst; vn_hc hc
                          clear hc
                          rw [validNodeAt_bconst (hop_eq.trans hop25) (hw_eq.trans hw1)] at hQ
                          dsimp only at hQ; rw [ha_eq] at hQ
                          exact bv_bool_q (bv_node_bool_iff (by
                            simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt,
                              bv32_lit_2, decide_eq_true_eq])) hQ
                      · ftactic =>
                          have hop_ne25 : op ≠ 25 := by vn_hc hc
                          clear hc
                          sym =>
                            fstep; fstep
                            · ftactic =>
                                have hop26 : op = opBNot := by unfold opBNot; vn_hc hc
                                clear hc
                                rw [validNodeAt_bnot (hop_eq.trans hop26) (hw_eq.trans hw1)] at hQ
                                dsimp only at hQ; rw [ha_eq] at hQ
                                sym =>
                                  fsteps
                                  · ftactic => rw [bv_ite_t (by vn_hc hc)] at hQ; exact hQ
                                  · ftactic =>
                                      have ha_lti : a < idx.toNat := by vn_hc hc
                                      clear hc; rw [bv_ite_f (by omega)] at hQ
                                      vn_rd1_k hRead progBytes R hfit hnw hlen' hm nVars nCwords
                                        ha_lti a hoa
                                      unfold opEq at hQ
                                      sym =>
                                        fsteps
                                        ftactic =>
                                          exact bv_bool_q (bv_node_bool_iff (by
                                            simp only [BitVec.ule, BitVec.toNat_ofNat,
                                              Nat.mod_eq_of_lt hoa, bv32_lit_22,
                                              decide_eq_true_eq])) hQ
                            · ftactic =>
                                have hop_gt26 : 26 < op := by vn_hc hc
                                clear hc
                                sym =>
                                  fstep; fstep
                                  · ftactic =>
                                      have hop30 : op ≤ opGateOr := by unfold opGateOr; vn_hc hc
                                      clear hc
                                      rw [validNodeAt_gate
                                        (by unfold opBNot; exact hop_eq.symm ▸ hop_gt26)
                                        (hop_eq.symm ▸ hop30) (hw_eq.trans hw1)] at hQ
                                      dsimp only at hQ; rw [ha_eq, hb_eq] at hQ
                                      sym =>
                                        fsteps
                                        · ftactic =>
                                            rw [bv_ite_t (by
                                              simp only [Bool.or_eq_true, decide_eq_true_eq]
                                              left; vn_hc hc)] at hQ
                                            exact hQ
                                        · ftactic =>
                                            rw [bv_ite_t (by
                                              simp only [Bool.or_eq_true, decide_eq_true_eq]
                                              right; vn_hc hc)] at hQ
                                            exact hQ
                                        · ftactic =>
                                            rename_i hc_a
                                            have ha_lti : a < idx.toNat := by vn_hc hc_a
                                            have hb_lti : b < idx.toNat := by vn_hc hc
                                            clear hc hc_a; rw [bv_ite_f (by simp; omega)] at hQ
                                            vn_rd1_k hRead progBytes R hfit hnw hlen' hm
                                              nVars nCwords ha_lti a hoa
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                vn_rd1_k hRead progBytes R hfit hnw hlen' hm
                                                  nVars nCwords hb_lti b hob
                                                unfold opEq at hQ
                                                clear hfit hnw hlen' hm hop_eq hw_eq
                                                  ha_eq hb_eq hc_eq
                                                vn_fin hQ m Q
                                                  [Nat.mod_eq_of_lt hoa, Nat.mod_eq_of_lt hob]
                                  · ftactic =>
                                      have hop_gt30 : opGateOr < op := by unfold opGateOr; vn_hc hc
                                      clear hc
                                      rw [validNodeAt_ite (hop_eq.symm ▸ hop_gt30)
                                        (hop_eq.symm ▸ hop_lt32) (hw_eq.trans hw1)] at hQ
                                      dsimp only at hQ; rw [ha_eq, hb_eq, hc_eq] at hQ
                                      sym =>
                                        fsteps
                                        · ftactic =>
                                            rw [bv_ite_t (by
                                              simp only [Bool.or_eq_true, decide_eq_true_eq]
                                              left; left; vn_hc hc)] at hQ
                                            exact hQ
                                        · ftactic =>
                                            rw [bv_ite_t (by
                                              simp only [Bool.or_eq_true, decide_eq_true_eq]
                                              left; right; vn_hc hc)] at hQ
                                            exact hQ
                                        · ftactic =>
                                            rw [bv_ite_t (by
                                              simp only [Bool.or_eq_true, decide_eq_true_eq]
                                              right; vn_hc hc)] at hQ
                                            exact hQ
                                        · ftactic =>
                                            rename_i hc_a hc_b
                                            have ha_lti : a < idx.toNat := by vn_hc hc_a
                                            have hb_lti : b < idx.toNat := by vn_hc hc_b
                                            have hc_lti : c < idx.toNat := by vn_hc hc
                                            clear hc hc_a hc_b
                                            rw [bv_ite_f (by simp; omega)] at hQ
                                            vn_rd1_k hRead progBytes R hfit hnw hlen' hm
                                              nVars nCwords ha_lti a hoa
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                vn_rd1_k hRead progBytes R hfit hnw hlen' hm
                                                  nVars nCwords hb_lti b hob
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    vn_rd1_k hRead progBytes R hfit hnw hlen' hm
                                                      nVars nCwords hc_lti c hoc
                                                    unfold opEq at hQ
                                                    clear hfit hnw hlen' hm hop_eq hw_eq
                                                      ha_eq hb_eq hc_eq
                                                    vn_fin hQ m Q [Nat.mod_eq_of_lt hoa,
                                                      Nat.mod_eq_of_lt hob, Nat.mod_eq_of_lt hoc]

/-- WP soundness proof for `bv_validate_node` (`op > 16` middle dispatch). -/
private theorem bv_validate_node_mid_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64}
    {progPtr nodesW : BitVec 64} {nVars nCwords idx : BitVec 32}
    {progBytes : List UInt8} {R : Mem 64 → Prop} {op w a b c : Nat}
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hfit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hnw : nodesW.toNat = nodesOff nVars.toNat nCwords.toNat)
    (hlen' : 4 * (nodesOff nVars.toNat nCwords.toNat + 5 * (idx.toNat + 1)) ≤ progBytes.length)
    (hm : (bytes progPtr progBytes ⋆ R) m)
    (hop_lt32 : op < 32) (hop_gt16 : 16 < op)
    (hw_lt : w < 2 ^ 32) (ha_lt : a < 2 ^ 32) (hb_lt : b < 2 ^ 32) (hc_lt : c < 2 ^ 32)
    (hop_eq : u32At progBytes (nodesOff nVars.toNat nCwords.toNat + 5 * idx.toNat) = op)
    (hw_eq : u32At progBytes (nodesOff nVars.toNat nCwords.toNat + 5 * idx.toNat + 1) = w)
    (ha_eq : u32At progBytes (nodesOff nVars.toNat nCwords.toNat + 5 * idx.toNat + 2) = a)
    (hb_eq : u32At progBytes (nodesOff nVars.toNat nCwords.toNat + 5 * idx.toNat + 3) = b)
    (hc_eq : u32At progBytes (nodesOff nVars.toNat nCwords.toNat + 5 * idx.toNat + 4) = c)
    (hQ : Q (validNodeAt progBytes nVars.toNat nCwords.toNat idx.toNat, ()) m) :
    wp Γ Q X (vnMidSub progPtr nodesW nVars nCwords idx
      (BitVec.ofNat 32 op) (BitVec.ofNat 32 w) (BitVec.ofNat 32 a)
      (BitVec.ofNat 32 b) (BitVec.ofNat 32 c)) m := by
  have hop_lt : op < 2 ^ 32 := Nat.lt_trans hop_lt32 (by decide)
  dsimp only [vnMidSub]
  sym =>
    fstep; fstep
    · ftactic =>
        have hop17 : op = opAppend := by unfold opAppend; vn_hc hc
        clear hc; rw [validNodeAt_append (hop_eq.trans hop17)] at hQ
        dsimp only at hQ; rw [hw_eq, ha_eq, hb_eq] at hQ
        sym =>
          fsteps
          · ftactic =>
              rw [bv_ite_t (by
                simp only [Bool.or_eq_true, decide_eq_true_eq]; left; vn_hc hc)] at hQ
              exact hQ
          · ftactic =>
              rw [bv_ite_t (by
                simp only [Bool.or_eq_true, decide_eq_true_eq]; right; vn_hc hc)] at hQ
              exact hQ
          · ftactic =>
              rename_i hc_a
              have ha_lti : a < idx.toNat := by vn_hc hc_a
              have hb_lti : b < idx.toNat := by vn_hc hc
              clear hc hc_a; rw [bv_ite_f (by simp; omega)] at hQ
              vn_rd1_k hRead progBytes R hfit hnw hlen' hm nVars nCwords ha_lti a hoa
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hc1a := bv_child_word1_ok hfit hnw hlen' ha_lti
                  have hwa : u32At progBytes
                      (nodesOff nVars.toNat nCwords.toNat + 5 * a + 1) < 2 ^ 32 := u32At_lt ..
                  vn_call_read hRead progBytes R hfit hm hc1a; clear hc1a
                  vn_rd1_k hRead progBytes R hfit hnw hlen' hm nVars nCwords hb_lti b hob
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have hc1b := bv_child_word1_ok hfit hnw hlen' hb_lti
                      have hwb : u32At progBytes
                          (nodesOff nVars.toNat nCwords.toNat + 5 * b + 1) < 2 ^ 32 := u32At_lt ..
                      vn_call_read hRead progBytes R hfit hm hc1b; clear hc1b
                      unfold opEq at hQ
                      vn_fin hQ m Q [Nat.mod_eq_of_lt hw_lt, Nat.mod_eq_of_lt hoa,
                        Nat.mod_eq_of_lt hwa, Nat.mod_eq_of_lt hob, Nat.mod_eq_of_lt hwb]
    · ftactic =>
        have hop_gt17 : 17 < op := by vn_hc hc
        clear hc
        sym =>
          fstep; fstep
          · ftactic =>
              have hop18 : op = opReplicate := by unfold opReplicate; vn_hc hc
              clear hc; rw [validNodeAt_rep (hop_eq.trans hop18)] at hQ
              dsimp only at hQ; rw [hw_eq, ha_eq, hb_eq] at hQ
              sym =>
                fsteps
                · ftactic => rw [bv_ite_t (by vn_hc hc)] at hQ; exact hQ
                · ftactic =>
                    have ha_lti : a < idx.toNat := by vn_hc hc
                    clear hc; rw [bv_ite_f (by omega)] at hQ
                    vn_rd1_k hRead progBytes R hfit hnw hlen' hm nVars nCwords ha_lti a hoa
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hc1a := bv_child_word1_ok hfit hnw hlen' ha_lti
                        have hwa : u32At progBytes
                            (nodesOff nVars.toNat nCwords.toNat + 5 * a + 1) < 2 ^ 32 := u32At_lt ..
                        vn_call_read hRead progBytes R hfit hm hc1a; clear hc1a
                        unfold opEq at hQ
                        have hmul_lt : u32At progBytes
                            (nodesOff nVars.toNat nCwords.toNat + 5 * a + 1) * b < 2 ^ 64 :=
                          Nat.lt_of_le_of_lt
                            (Nat.mul_le_mul (Nat.le_pred_of_lt hwa) (Nat.le_pred_of_lt hb_lt))
                            (by decide)
                        have hmul64 :
                            (BitVec.ofNat 32 (u32At progBytes
                              (nodesOff nVars.toNat nCwords.toNat + 5 * a + 1))).setWidth 64 *
                              (BitVec.ofNat 32 b).setWidth 64 =
                            BitVec.ofNat 64 (u32At progBytes
                              (nodesOff nVars.toNat nCwords.toNat + 5 * a + 1) * b) := by
                          apply BitVec.eq_of_toNat_eq
                          simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt hwa, Nat.mod_eq_of_lt hb_lt, Nat.mod_eq_of_lt hmul_lt]
                        vn_fin hQ m Q [hmul64, Nat.mod_eq_of_lt hoa, Nat.mod_eq_of_lt hw_lt,
                          Nat.mod_eq_of_lt hmul_lt]
          · ftactic =>
              have hop_gt18 : 18 < op := by vn_hc hc
              clear hc
              sym =>
                fstep; fstep
                · ftactic =>
                    have hop21 : op ≤ opAshr := by unfold opAshr; vn_hc hc
                    clear hc
                    rw [validNodeAt_shift (by unfold opReplicate; exact hop_eq.symm ▸ hop_gt18)
                      (hop_eq.symm ▸ hop21)] at hQ
                    dsimp only at hQ; rw [hw_eq, ha_eq, hb_eq] at hQ
                    sym =>
                      fsteps
                      · ftactic =>
                          rw [bv_ite_t (by
                            simp only [Bool.or_eq_true, decide_eq_true_eq]
                            left; vn_hc hc)] at hQ
                          exact hQ
                      · ftactic =>
                          rw [bv_ite_t (by
                            simp only [Bool.or_eq_true, decide_eq_true_eq]
                            right; vn_hc hc)] at hQ
                          exact hQ
                      · ftactic =>
                          rename_i hc_a
                          have ha_lti : a < idx.toNat := by vn_hc hc_a
                          have hb_lti : b < idx.toNat := by vn_hc hc
                          clear hc hc_a; rw [bv_ite_f (by simp; omega)] at hQ
                          vn_rd1_k hRead progBytes R hfit hnw hlen' hm nVars nCwords ha_lti a hoa
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              have hc1a := bv_child_word1_ok hfit hnw hlen' ha_lti
                              have hwa : u32At progBytes
                                  (nodesOff nVars.toNat nCwords.toNat + 5 * a + 1) < 2 ^ 32 :=
                                u32At_lt ..
                              vn_call_read hRead progBytes R hfit hm hc1a; clear hc1a
                              vn_rd1_k hRead progBytes R hfit hnw hlen' hm
                                nVars nCwords hb_lti b hob
                              unfold opEq at hQ
                              vn_fin hQ m Q [Nat.mod_eq_of_lt hw_lt, Nat.mod_eq_of_lt hoa,
                                Nat.mod_eq_of_lt hwa, Nat.mod_eq_of_lt hob]
                · ftactic =>
                    have hop_gt21 : 21 < op := by vn_hc hc
                    exact bv_validate_node_bool_wp hRead hfit hnw hlen' hm hop_lt32 hop_gt21
                      hw_lt ha_lt hb_lt hc_lt hop_eq hw_eq ha_eq hb_eq hc_eq hQ

/-- WP soundness proof for `bv_validate_node` against `bvValidateNodeSpec`. -/
public theorem bv_validate_node_wp (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec) :
    ∀ xs m Q X, bvValidateNodeSpec xs m Q X → Func.wp Γ bv_validate_node_body xs m Q X := by
  rintro ⟨progPtr, nodesW, nVars, nCwords, idx, ⟨⟩⟩ m Q X
    ⟨progBytes, R, hfit, hnw, hlen, hm, hQ⟩
  have hlen' : 4 * (nodesOff nVars.toNat nCwords.toNat + 5 * (idx.toNat + 1)) ≤
      progBytes.length := hnw ▸ hlen
  have hk0 := bv_node_word0_ok hfit hnw hlen'
  have hk1 := bv_node_word_ok 1 1 rfl (by decide) hfit hnw hlen'
  have hk2 := bv_node_word_ok 2 2 rfl (by decide) hfit hnw hlen'
  have hk3 := bv_node_word_ok 3 3 rfl (by decide) hfit hnw hlen'
  have hk4 := bv_node_word_ok 4 4 rfl (by decide) hfit hnw hlen'
  sym =>
    fsteps_nogrp
    ftactic =>
      vn_call_read hRead progBytes R hfit hm hk0
      sym =>
        fsteps_nogrp
        ftactic =>
          vn_call_read hRead progBytes R hfit hm hk1
          sym =>
            fsteps_nogrp
            ftactic =>
              vn_call_read hRead progBytes R hfit hm hk2
              sym =>
                fsteps_nogrp
                ftactic =>
                  vn_call_read hRead progBytes R hfit hm hk3
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      vn_call_read hRead progBytes R hfit hm hk4
                      clear hk0 hk1 hk2 hk3 hk4
                      generalize hop_eq :
                        u32At progBytes (nodesOff nVars.toNat nCwords.toNat + 5 * idx.toNat) = op
                      generalize hw_eq :
                        u32At progBytes
                          (nodesOff nVars.toNat nCwords.toNat + 5 * idx.toNat + 1) = w
                      generalize ha_eq :
                        u32At progBytes
                          (nodesOff nVars.toNat nCwords.toNat + 5 * idx.toNat + 2) = a
                      generalize hb_eq :
                        u32At progBytes
                          (nodesOff nVars.toNat nCwords.toNat + 5 * idx.toNat + 3) = b
                      generalize hc_eq :
                        u32At progBytes
                          (nodesOff nVars.toNat nCwords.toNat + 5 * idx.toNat + 4) = c
                      have hop_lt : op < 2 ^ 32 := hop_eq ▸ u32At_lt ..
                      have hw_lt : w < 2 ^ 32 := hw_eq ▸ u32At_lt ..
                      have ha_lt : a < 2 ^ 32 := ha_eq ▸ u32At_lt ..
                      have hb_lt : b < 2 ^ 32 := hb_eq ▸ u32At_lt ..
                      have hc_lt : c < 2 ^ 32 := hc_eq ▸ u32At_lt ..
                      sym =>
                        fstep; fstep
                        · fsteps
                          ftactic =>
                            rw [validNodeAt_ge32 (by rw [hop_eq]; vn_hc hc)] at hQ; exact hQ
                        · ftactic =>
                            have hop_lt32 : op < 32 := by vn_hc hc
                            clear hc
                            sym =>
                              fstep; fstep
                              · ftactic =>
                                  have hop0 : op = 0 := by vn_hc hc
                                  clear hc; rw [validNodeAt_var (hop_eq.trans hop0)] at hQ
                                  dsimp only at hQ; rw [ha_eq, hw_eq] at hQ
                                  sym =>
                                    fsteps
                                    · ftactic => rw [bv_ite_t (by vn_hc hc)] at hQ; exact hQ
                                    · ftactic =>
                                        have ha_nv : a < nVars.toNat := by vn_hc hc
                                        clear hc; rw [bv_ite_f (by omega)] at hQ
                                        have hvw := bv_var_width_idx_ok hlen' ha_nv
                                        have hvw_lt : u32At progBytes (8 + 2 * a + 1) < 2 ^ 32 :=
                                          u32At_lt ..
                                        vn_call_read hRead progBytes R hfit hm hvw; clear hvw
                                        sym =>
                                          fsteps
                                          ftactic =>
                                            exact bv_bool_q (bv_node_bool_iff (by
                                              simp only [bv_eq_toNat, BitVec.toNat_ofNat,
                                                Nat.mod_eq_of_lt hw_lt, Nat.mod_eq_of_lt hvw_lt,
                                                beq_iff_eq])) hQ
                              · ftactic =>
                                  have hop_gt0 : 0 < op := by vn_hc hc
                                  clear hc
                                  sym =>
                                    fstep; fstep
                                    · ftactic =>
                                        have hop1 : op = 1 := by vn_hc hc
                                        clear hc
                                        rw [validNodeAt_const (hop_eq.trans hop1)] at hQ
                                        dsimp only at hQ; rw [hw_eq, ha_eq] at hQ
                                        have hnw_c := const_nw_toNat hw_lt
                                        have hn_is : nCwords.toNat < 2 ^ 32 := nCwords.isLt
                                        have ha64 : a < 2 ^ 64 := Nat.lt_trans ha_lt (by decide)
                                        have hn64 : nCwords.toNat < 2 ^ 64 :=
                                          Nat.lt_trans hn_is (by decide)
                                        clear hfit hnw hlen hlen' hm hop_eq hw_eq ha_eq hb_eq hc_eq
                                        sym =>
                                          fsteps
                                          · ftactic =>
                                              rename_i hc_nw
                                              have hnw_pos : 0 < (w + 31) / 32 := by
                                                rw [hnw_c] at hc_nw
                                                simp only [BitVec.reduceToNat] at hc_nw; exact hc_nw
                                              rw [bv_ite_t hnw_pos] at hQ
                                              rw [Nat.mod_eq_of_lt ha_lt,
                                                Nat.mod_eq_of_lt ha64] at hc
                                              rw [decide_eq_false (by omega)] at hQ; exact hQ
                                          · ftactic =>
                                              rename_i hc_nw hc_le
                                              have hnw_pos : 0 < (w + 31) / 32 := by
                                                rw [hnw_c] at hc_nw
                                                simp only [BitVec.reduceToNat] at hc_nw; exact hc_nw
                                              rw [bv_ite_t hnw_pos] at hQ
                                              rw [Nat.mod_eq_of_lt ha_lt,
                                                Nat.mod_eq_of_lt ha64] at hc_le hc
                                              rw [Nat.mod_eq_of_lt hn64] at hc_le
                                              have ha_le : a ≤ nCwords.toNat :=
                                                Nat.le_of_not_lt hc_le
                                              rw [sub_nc_mod ha_le hn_is, hnw_c] at hc
                                              rw [decide_eq_false (by omega)] at hQ; exact hQ
                                          · ftactic =>
                                              rename_i hc_nw hc_le
                                              have hnw_pos : 0 < (w + 31) / 32 := by
                                                rw [hnw_c] at hc_nw
                                                simp only [BitVec.reduceToNat] at hc_nw; exact hc_nw
                                              rw [bv_ite_t hnw_pos] at hQ
                                              rw [Nat.mod_eq_of_lt ha_lt,
                                                Nat.mod_eq_of_lt ha64] at hc_le hc
                                              rw [Nat.mod_eq_of_lt hn64] at hc_le
                                              have ha_le : a ≤ nCwords.toNat :=
                                                Nat.le_of_not_lt hc_le
                                              rw [sub_nc_mod ha_le hn_is, hnw_c] at hc
                                              rw [decide_eq_true (by omega)] at hQ; exact hQ
                                          · ftactic =>
                                              have hnw_z : ¬ 0 < (w + 31) / 32 := by
                                                rw [hnw_c] at hc
                                                simp only [BitVec.reduceToNat] at hc; exact hc
                                              rw [bv_ite_f hnw_z] at hQ; exact hQ
                                    · ftactic =>
                                        have hop_gt1 : 1 < op := by vn_hc hc
                                        clear hc
                                        sym =>
                                          fstep; fstep
                                          · ftactic =>
                                              have hop2 : op = 2 := by vn_hc hc
                                              clear hc
                                              rw [validNodeAt_extract (hop_eq.trans hop2)] at hQ
                                              dsimp only at hQ; rw [hb_eq] at hQ
                                              sym =>
                                                fsteps
                                                · ftactic =>
                                                    rw [bv_ite_t (by vn_hc hc)] at hQ; exact hQ
                                                · ftactic =>
                                                    have hb_lti : b < idx.toNat := by vn_hc hc
                                                    clear hc; rw [bv_ite_f (by omega)] at hQ
                                                    vn_rd1_k hRead progBytes R hfit hnw hlen' hm
                                                      nVars nCwords hb_lti b hob_lt
                                                    unfold opEq at hQ
                                                    sym =>
                                                      fsteps
                                                      ftactic =>
                                                        exact bv_bool_q (bv32_ult_22 _ hob_lt) hQ
                                          · ftactic =>
                                              have hop_gt2 : 2 < op := by vn_hc hc
                                              clear hc
                                              sym =>
                                                fstep; fstep
                                                · ftactic =>
                                                    have hop9 : op ≤ opUmod := by
                                                      unfold opUmod; vn_hc hc
                                                    clear hc
                                                    rw [validNodeAt_binop (hop_eq.symm ▸ hop_gt2)
                                                      (hop_eq.symm ▸ hop9)] at hQ
                                                    dsimp only at hQ; rw [hw_eq, ha_eq, hb_eq] at hQ
                                                    sym =>
                                                      fsteps
                                                      · ftactic =>
                                                          rw [bv_ite_t (by
                                                            simp only [Bool.or_eq_true,
                                                              decide_eq_true_eq]
                                                            left; vn_hc hc)] at hQ
                                                          exact hQ
                                                      · ftactic =>
                                                          rw [bv_ite_t (by
                                                            simp only [Bool.or_eq_true,
                                                              decide_eq_true_eq]
                                                            right; vn_hc hc)] at hQ
                                                          exact hQ
                                                      · ftactic =>
                                                          rename_i hc_a
                                                          have ha_lti : a < idx.toNat := by
                                                            vn_hc hc_a
                                                          have hb_lti : b < idx.toNat := by
                                                            vn_hc hc
                                                          clear hc hc_a
                                                          rw [bv_ite_f (by simp; omega)] at hQ
                                                          vn_rd1_k hRead progBytes R hfit hnw hlen'
                                                            hm nVars nCwords ha_lti a hoa
                                                          sym =>
                                                            fsteps_nogrp
                                                            ftactic =>
                                                              have hc1a := bv_child_word1_ok hfit
                                                                hnw hlen' ha_lti
                                                              have hwa : u32At progBytes
                                                                  (nodesOff nVars.toNat
                                                                    nCwords.toNat + 5 * a + 1) <
                                                                  2 ^ 32 := u32At_lt ..
                                                              vn_call_read hRead progBytes R hfit
                                                                hm hc1a; clear hc1a
                                                              vn_rd1_k hRead progBytes R hfit hnw
                                                                hlen' hm nVars nCwords hb_lti b hob
                                                              sym =>
                                                                fsteps_nogrp
                                                                ftactic =>
                                                                  have hc1b := bv_child_word1_ok
                                                                    hfit hnw hlen' hb_lti
                                                                  have hwb : u32At progBytes
                                                                      (nodesOff nVars.toNat
                                                                        nCwords.toNat + 5 * b + 1) <
                                                                      2 ^ 32 := u32At_lt ..
                                                                  vn_call_read hRead progBytes R
                                                                    hfit hm hc1b; clear hc1b
                                                                  unfold opEq at hQ
                                                                  vn_fin hQ m Q
                                                                    [Nat.mod_eq_of_lt hw_lt,
                                                                     Nat.mod_eq_of_lt hoa,
                                                                     Nat.mod_eq_of_lt hwa,
                                                                     Nat.mod_eq_of_lt hob,
                                                                     Nat.mod_eq_of_lt hwb]
                                                · ftactic =>
                                                    have hop_gt9 : 9 < op := by vn_hc hc
                                                    clear hc
                                                    sym =>
                                                      fstep; fstep
                                                      · ftactic =>
                                                          have hop16 : op ≤ opCpop := by
                                                            unfold opCpop; vn_hc hc
                                                          clear hc
                                                          rw [validNodeAt_unop
                                                            (by unfold opUmod
                                                                exact hop_eq.symm ▸ hop_gt9)
                                                            (hop_eq.symm ▸ hop16)] at hQ
                                                          dsimp only at hQ; rw [hw_eq, ha_eq] at hQ
                                                          sym =>
                                                            fsteps
                                                            · ftactic =>
                                                                rw [bv_ite_t (by vn_hc hc)] at hQ
                                                                exact hQ
                                                            · ftactic =>
                                                                have ha_lti : a < idx.toNat := by
                                                                  vn_hc hc
                                                                clear hc
                                                                rw [bv_ite_f (by omega)] at hQ
                                                                vn_rd1_k hRead progBytes R hfit hnw
                                                                  hlen' hm nVars nCwords ha_lti a
                                                                  hoa
                                                                sym =>
                                                                  fsteps_nogrp
                                                                  ftactic =>
                                                                    have hc1a := bv_child_word1_ok
                                                                      hfit hnw hlen' ha_lti
                                                                    have hwa : u32At progBytes
                                                                        (nodesOff nVars.toNat
                                                                          nCwords.toNat +
                                                                          5 * a + 1) < 2 ^ 32 :=
                                                                      u32At_lt ..
                                                                    vn_call_read hRead progBytes R
                                                                      hfit hm hc1a; clear hc1a
                                                                    unfold opEq at hQ
                                                                    vn_fin hQ m Q
                                                                      [Nat.mod_eq_of_lt hw_lt,
                                                                       Nat.mod_eq_of_lt hoa,
                                                                       Nat.mod_eq_of_lt hwa]
                                                      · ftactic =>
                                                          have hop_gt16 : 16 < op := by vn_hc hc
                                                          exact bv_validate_node_mid_wp hRead hfit
                                                            hnw hlen' hm hop_lt32 hop_gt16 hw_lt
                                                            ha_lt hb_lt hc_lt hop_eq hw_eq ha_eq
                                                            hb_eq hc_eq hQ

end LeanQbe.T.Examples.Bitblast.Proofs.Validate
