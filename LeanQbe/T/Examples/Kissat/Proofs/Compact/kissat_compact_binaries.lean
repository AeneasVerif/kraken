/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_binaries
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Compact.BinsInv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.BinsPhases
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Proof for `kissat_compact_binaries` (`Proofs.Compact.kissat_compact_binaries`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext hiding bv64_add1_toNat
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact
open LeanQbe.T.Examples.Kissat.Proofs.Common

private c0_subexpr_slice! binsPrologueSub from kissat_compact_binaries_body at []
  cut [cont at [to_group]]
private c0_subexpr! binsLoop1Full from kissat_compact_binaries_body at [to_group]
private c0_subexpr_slice! binsLoop1Sub from binsLoop1Full at []
  cut [after at [body 0, to_jnz, jnzF]]
private c0_subexpr! binsAfterLoop1 from binsLoop1Full at [body 0, to_jnz, jnzF]
private c0_subexpr_slice! binsNbStoreSub from binsAfterLoop1 at []
  cut [cont at [to_group]]
private c0_subexpr! binsTailLoop2 from binsAfterLoop1 at [to_group]
private c0_subexpr_slice! binsLoop2Sub from binsTailLoop2 at []
  cut [after at [body 0, to_jnz, jnzF]]
private c0_subexpr! binsLoop3Sub from binsTailLoop2 at [body 0, to_jnz, jnzF]

private structure BPV2St (ocv : Nat) where
  v : BitVec 64
  hv : v.toNat ≤ ocv

private structure BPV3St (ncv ocv : Nat) where
  v3 : BitVec 64
  hge : ncv ≤ v3.toNat
  hle : v3.toNat ≤ ocv

private structure BPL1St (two_ocv : Nat) where
  kept : BitVec 64
  l : BitVec 64
  hl : l.toNat ≤ two_ocv

set_option framecalc.foldPk true in
private theorem bins_prologue_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp old_cv : BitVec 64} {h : FullHdr} {R_p : Mem 64 → Prop} {m : Mem 64}
    {cont : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont []}
    (hm : (Eq (h.At hp) ⋆ R_p) m)
    (hcont : wp Γ Q X
      (cont (old_cv <<< (1 : BitVec 64))
        h.values h.level h.work_stk1 h.watch_vec h.watch_stk) m) :
    wp Γ Q X (binsPrologueSub hp old_cv cont) m := by
  unfold binsPrologueSub
  sym =>
    fsteps_nogrp
    ftactic => exact hcont

set_option framecalc.foldPk true in
private theorem bins_nb_store_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp kept wuL : BitVec 64} {h : FullHdr} {R_nb : Mem 64 → Prop} {mL : Mem 64}
    {cont : Expr Val Cont []}
    (hmL : (Eq ((h.set_wusable wuL).At hp) ⋆ R_nb) mL)
    (hcont : ∀ m0,
      (Eq (((h.set_wusable wuL).set_num_binary (kept >>> (1 : Nat))).At hp) ⋆ R_nb) m0 →
      wp Γ Q X cont m0) :
    wp Γ Q X (binsNbStoreSub hp kept cont) mL := by
  unfold binsNbStoreSub
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m0 hm0
      rw [show (((h.set_wusable wuL).set_num_binary (kept >>> (1 : Nat))).toBytes.At hp) =
          (((h.set_wusable wuL).set_num_binary (kept >>> (1 : Nat))).At hp) from rfl] at hm0
      exact hcont m0 hm0

private theorem kissat_compact_binaries_loop3 {Γ : Env} {Q : Post []} {X : XPost}
    {mx : Nat} {old_cv ncv wvecP : BitVec 64} {wvec2 : List (BitVec 32)}
    {R_sub : Mem 64 → Prop} {m2 : Mem 64}
    (hov_le : old_cv.toNat ≤ mx) (hmx : mx < 2 * dimacsBound)
    (hncv_le : ncv.toNat ≤ old_cv.toNat) (hwv2 : wvec2.length = 4 * mx)
    (hm2 : (array (t := i32) wvecP wvec2 ⋆ R_sub) m2)
    (hQ : ∀ (wvec3 : List (BitVec 32)) (m3 : Mem 64),
      wvec3.length = 4 * mx →
      (∀ w, ncv.toNat ≤ w → w < old_cv.toNat → ∀ d < 4, wvec3[4 * w + d]? = some 0#32) →
      (∀ nv < ncv.toNat, ∀ d < 4, wvec3[4 * nv + d]? = wvec2[4 * nv + d]?) →
      (array (t := i32) wvecP wvec3 ⋆ R_sub) m3 → Q () m3) :
    wp Γ Q X (binsLoop3Sub old_cv ncv wvecP) m2 := by
  unfold dimacsBound at hmx
  unfold binsLoop3Sub
  refine wp_while_state (fun st3 : BPV3St ncv.toNat old_cv.toNat => (st3.v3, ()))
    (fun st3 => old_cv.toNat - st3.v3.toNat)
    (fun st3 m3 =>
      ∃ wvec3 : List (BitVec 32), wvec3.length = 4 * mx ∧
        (∀ w, ncv.toNat ≤ w → w < st3.v3.toNat → ∀ d < 4,
          wvec3[4 * w + d]? = some 0#32) ∧
        (∀ nv < ncv.toNat, ∀ d < 4, wvec3[4 * nv + d]? = wvec2[4 * nv + d]?) ∧
        (array (t := i32) wvecP wvec3 ⋆ R_sub) m3)
    ?_ ?_
  · intro J3 hJ3
    sym =>
      fstep
      ftactic =>
        refine hJ3 ⟨ncv, Nat.le_refl _, hncv_le⟩ m2
          ⟨wvec2, hwv2, fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1),
           fun _ _ _ _ => rfl, hm2⟩
  · rintro J3 st3 m3 ⟨wvec3, hwv3, hzero3, hpres3, hm3⟩ hstep3
    rw [Blocks.get_here]; dsimp only
    sym =>
      fstep; fstep
      · ftactic =>
          have hv3_ge := st3.hge
          have hv3_lt : st3.v3.toNat < old_cv.toNat := hc
          clear hc
          have hv3_1 : (st3.v3 + 1#64).toNat = st3.v3.toNat + 1 := by grind
          have h4v3_m4 : ((st3.v3 <<< (2 : Nat)) * 4#64).toNat / 4 = 4 * st3.v3.toNat := by grind
          have h4v3_1_m4 :
              (((st3.v3 <<< (2 : Nat)) + 1#64) * 4#64).toNat / 4 = 4 * st3.v3.toNat + 1 := by
            grind
          have h4v3_2_m4 :
              (((st3.v3 <<< (2 : Nat)) + 2#64) * 4#64).toNat / 4 = 4 * st3.v3.toNat + 2 := by
            grind
          have h4v3_3_m4 :
              (((st3.v3 <<< (2 : Nat)) + 3#64) * 4#64).toNat / 4 = 4 * st3.v3.toNat + 3 := by
            grind
          let wvec3' := (((wvec3.set (4 * st3.v3.toNat) 0#32).set
            (4 * st3.v3.toNat + 1) 0#32).set (4 * st3.v3.toNat + 2) 0#32).set
            (4 * st3.v3.toNat + 3) 0#32
          obtain ⟨hwv3', hzero3', hpres3'⟩ :=
            compactBins_loop3_step hwv3 st3.hge hv3_lt hov_le hzero3 hpres3
          sym =>
            fsteps <;> ftactic =>
              (rename_i m_a pk_a h_a l_a hm_a
                 m_b pk_b h_b l_b hm_b
                 m_c pk_c h_c l_c hm_c
                 m3' wvec3_raw heq_w hlen3 hm3'
               refine hstep3 ⟨st3.v3 + 1#64, by erw [hv3_1]; omega,
                 by erw [hv3_1]; omega⟩ m3' (by erw [hv3_1]; omega)
                 ⟨wvec3', hwv3',
                  fun w hw1 hw2 d hd => hzero3' w hw1 (by erw [hv3_1] at hw2; exact hw2) d hd,
                  hpres3', ?_⟩
               have heq_w' : wvec3_raw = wvec3' := by
                 rw [heq_w, h_c, h_b, h_a]
               rw [← heq_w']
               simpa only [Std.ExtHashMap.sep_assoc] using hm3')
      · ftactic =>
          have := st3.hle
          have hv3_eq : st3.v3.toNat = old_cv.toNat := by omega
          clear hc
          rw [hv3_eq] at hzero3
          sym =>
            fsteps; ftactic => exact hQ wvec3 m3 hwv3 hzero3 hpres3 hm3

set_option framecalc.canonAddr false in
private theorem kissat_compact_binaries_loop2_copy {Γ : Env} {Q : Post []} {X : XPost}
    {Jv : Cont []} {mx : Nat} {mapP wvecP : BitVec 64} {inv : List (BitVec 32)}
    {old_cv ncv : BitVec 64} {vals : List (BitVec 8)} {ws1 wvecL wvec2 : List (BitVec 32)}
    {R_sub : Mem 64 → Prop} {m2 : Mem 64} {st2_v s_nv : BitVec 64} {nv : Nat}
    (hv_lt : st2_v.toNat < old_cv.toNat) (hov_le : old_cv.toNat ≤ mx)
    (hncv_le : ncv.toNat ≤ old_cv.toNat)
    (hbij : CompactBijOk old_cv.toNat ncv.toNat vals ws1 inv)
    (hwv2 : wvec2.length = 4 * mx)
    (hnv_lt : nv < ncv.toNat) (hnv_lt_v : nv < st2_v.toNat)
    (hi_v : inv[nv]? = some (BitVec.ofNat 32 st2_v.toNat))
    (hhi2 : ∀ w, st2_v.toNat ≤ w → w < old_cv.toNat → ∀ d < 4,
      wvec2[4 * w + d]? = wvecL[4 * w + d]?)
    (hmap2 : ∀ nv' < ncv.toNat, ∀ ov, (inv[nv']?.getD 0#32).toNat = ov → ov < st2_v.toNat →
      ∀ d < 4, wvec2[4 * nv' + d]? = wvecL[4 * ov + d]?)
    (hm2 : (array (t := i32) mapP ws1 ⋆ array (t := i32) wvecP wvec2 ⋆ R_sub) m2)
    (h4v_m4 : ((st2_v <<< (2 : Nat)) * 4#64).toNat / 4 = 4 * st2_v.toNat)
    (h4v1_m4 : (((st2_v <<< (2 : Nat)) + 1#64) * 4#64).toNat / 4 = 4 * st2_v.toNat + 1)
    (h4v2_m4 : (((st2_v <<< (2 : Nat)) + 2#64) * 4#64).toNat / 4 = 4 * st2_v.toNat + 2)
    (h4v3_m4 : (((st2_v <<< (2 : Nat)) + 3#64) * 4#64).toNat / 4 = 4 * st2_v.toNat + 3)
    (h4nv_m4 : ((s_nv <<< (2 : Nat)) * 4#64).toNat / 4 = 4 * nv)
    (h4nv1_m4 : (((s_nv <<< (2 : Nat)) + 1#64) * 4#64).toNat / 4 = 4 * nv + 1)
    (h4nv2_m4 : (((s_nv <<< (2 : Nat)) + 2#64) * 4#64).toNat / 4 = 4 * nv + 2)
    (h4nv3_m4 : (((s_nv <<< (2 : Nat)) + 3#64) * 4#64).toNat / 4 = 4 * nv + 3)
    (h4v_bds : 4 * st2_v.toNat < wvec2.length ∧ 4 * st2_v.toNat + 1 < wvec2.length ∧
      4 * st2_v.toNat + 2 < wvec2.length ∧ 4 * st2_v.toNat + 3 < wvec2.length)
    (h4nv_bds : 4 * nv < wvec2.length ∧ 4 * nv + 1 < wvec2.length ∧
      4 * nv + 2 < wvec2.length ∧ 4 * nv + 3 < wvec2.length)
    (hJv : ∀ (xs : Tup Val []) (m : Mem 64),
      (∃ wvec2' : List (BitVec 32), wvec2'.length = 4 * mx ∧
        (∀ w, st2_v.toNat + 1 ≤ w → w < old_cv.toNat → ∀ d < 4,
          wvec2'[4 * w + d]? = wvecL[4 * w + d]?) ∧
        (∀ nv' < ncv.toNat, ∀ ov, (inv[nv']?.getD 0#32).toNat = ov → ov < st2_v.toNat + 1 →
          ∀ d < 4, wvec2'[4 * nv' + d]? = wvecL[4 * ov + d]?) ∧
        (array (t := i32) mapP ws1 ⋆ array (t := i32) wvecP wvec2' ⋆ R_sub) m) →
      Jv xs m) :
    wp Γ Q X
      (Expr.store (t := i32) (Arg.var (wvec2[(st2_v <<< (2 : Nat) * 4#64).toNat / 4]'(by
          rw [h4v_m4]; exact h4v_bds.1)))
        (Arg.var (wvecP + s_nv <<< (2 : Nat) * 4#64))
        (Expr.let_ ⟨OpCode.add i64, (Arg.var (s_nv <<< (2 : Nat)), Arg.imm 1, ())⟩ fun p_21 =>
        Expr.let_ ⟨OpCode.mul i64, (Arg.var p_21.fst, Arg.imm 4, ())⟩ fun p_22 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var wvecP, Arg.var p_22.fst, ())⟩ fun p_23 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var (st2_v <<< (2 : Nat)), Arg.imm 1, ())⟩ fun p_24 =>
        Expr.let_ ⟨OpCode.mul i64, (Arg.var p_24.fst, Arg.imm 4, ())⟩ fun p_25 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var wvecP, Arg.var p_25.fst, ())⟩ fun p_26 =>
        Expr.load i32 (Arg.var p_26.fst) fun ld =>
        Expr.store (Arg.var ld) (Arg.var p_23.fst)
        (Expr.let_ ⟨OpCode.add i64, (Arg.var (s_nv <<< (2 : Nat)), Arg.imm 2, ())⟩ fun p_27 =>
        Expr.let_ ⟨OpCode.mul i64, (Arg.var p_27.fst, Arg.imm 4, ())⟩ fun p_28 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var wvecP, Arg.var p_28.fst, ())⟩ fun p_29 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var (st2_v <<< (2 : Nat)), Arg.imm 2, ())⟩ fun p_30 =>
        Expr.let_ ⟨OpCode.mul i64, (Arg.var p_30.fst, Arg.imm 4, ())⟩ fun p_31 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var wvecP, Arg.var p_31.fst, ())⟩ fun p_32 =>
        Expr.load i32 (Arg.var p_32.fst) fun ld =>
        Expr.store (Arg.var ld) (Arg.var p_29.fst)
        (Expr.let_ ⟨OpCode.add i64, (Arg.var (s_nv <<< (2 : Nat)), Arg.imm 3, ())⟩ fun p_33 =>
        Expr.let_ ⟨OpCode.mul i64, (Arg.var p_33.fst, Arg.imm 4, ())⟩ fun p_34 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var wvecP, Arg.var p_34.fst, ())⟩ fun p_35 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var (st2_v <<< (2 : Nat)), Arg.imm 3, ())⟩ fun p =>
        Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 4, ())⟩ fun p =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var wvecP, Arg.var p.fst, ())⟩ fun p =>
        Expr.load i32 (Arg.var p.fst) fun ld =>
        Expr.store (Arg.var ld) (Arg.var p_35.fst)
        (Expr.jump Jv ()))))) m2 := by
  let w0 := wvec2[4 * st2_v.toNat]'h4v_bds.1
  let w1 := wvec2[4 * st2_v.toNat + 1]'h4v_bds.2.1
  let w2 := wvec2[4 * st2_v.toNat + 2]'h4v_bds.2.2.1
  let w3 := wvec2[4 * st2_v.toNat + 3]'h4v_bds.2.2.2
  let wvec2' := (((wvec2.set (4 * nv) w0).set (4 * nv + 1) w1).set
    (4 * nv + 2) w2).set (4 * nv + 3) w3
  obtain ⟨hwv2', hhi2', hmap2'⟩ :=
    compactBins_loop2_step hbij hwv2 hv_lt hov_le
      hncv_le hnv_lt hnv_lt_v hi_v hhi2 hmap2
      h4v_bds.1 h4v_bds.2.1 h4v_bds.2.2.1 h4v_bds.2.2.2
  sym =>
    fsteps <;> ftactic =>
      (rename_i m_a pk_a h_a l_a hm_a
         m_b pk_b h_b l_b hm_b
         m_c pk_c h_c l_c hm_c
         m2' wvec2_raw heq_wv hlen2 hm2'
       have h_wvec2_eq :
           ∀ {i j} (hi : i < wvec2.length) (hj : j < wvec2.length),
             i = j → wvec2[i]'hi = wvec2[j]'hj := by
         rintro _ _ _ _ rfl; rfl
       have hw0_eq :
           wvec2[(st2_v <<< (2 : Nat) * 4#64).toNat / 4]'(by
             rw [h4v_m4]; exact h4v_bds.1) = w0 :=
         h_wvec2_eq _ h4v_bds.1 h4v_m4
       have hw1_eq :
           pk_a[((st2_v <<< (2 : Nat) + 1#64) * 4#64).toNat / 4]'(by
             rw [l_a, h4v1_m4]; exact h4v_bds.2.1) = w1 := by
         rw [← Option.some_inj, ← List.getElem?_eq_getElem]; grind
       have hw2_eq :
           pk_b[((st2_v <<< (2 : Nat) + 2#64) * 4#64).toNat / 4]'(by
             rw [l_b, l_a, h4v2_m4]; exact h4v_bds.2.2.1) = w2 := by
         rw [← Option.some_inj, ← List.getElem?_eq_getElem]; grind
       have hw3_eq :
           pk_c[((st2_v <<< (2 : Nat) + 3#64) * 4#64).toNat / 4]'(by
             rw [l_c, l_b, l_a, h4v3_m4]; exact h4v_bds.2.2.2) = w3 := by
         rw [← Option.some_inj, ← List.getElem?_eq_getElem]; grind
       have heq_wv' : wvec2_raw = wvec2' := by
         rw [heq_wv]
         erw [hw3_eq]
         rw [h_c]
         erw [hw2_eq]
         rw [h_b]
         erw [hw1_eq]
         rw [h_a]
         erw [hw0_eq, h4nv_m4, h4nv1_m4, h4nv2_m4, h4nv3_m4]
       exact ⟨wvec2', hwv2', hhi2', hmap2', by
         rw [← heq_wv']
         simpa only [Std.ExtHashMap.sep_assoc] using hm2'⟩)

set_option framecalc.canonAddr false in
private theorem kissat_compact_binaries_loop2 {Γ : Env} {Q : Post []} {X : XPost}
    {mx : Nat} {mapP wvecP old_cv ncv : BitVec 64}
    {inv ws1 wvecL : List (BitVec 32)} {vals : List (BitVec 8)}
    {R_sub : Mem 64 → Prop} {m0 : Mem 64} {after2 : Expr Val Cont []}
    (hov_le : old_cv.toNat ≤ mx) (hmx : mx < 2 * dimacsBound)
    (hws1_len : ws1.length = 2 * mx) (hncv_le : ncv.toNat ≤ old_cv.toNat)
    (hbij : CompactBijOk old_cv.toNat ncv.toNat vals ws1 inv)
    (hwvL : wvecL.length = 4 * mx)
    (hm0 : (array (t := i32) mapP ws1 ⋆ array (t := i32) wvecP wvecL ⋆ R_sub) m0)
    (hAfter : ∀ (wvec2 : List (BitVec 32)) (m2 : Mem 64),
      wvec2.length = 4 * mx →
      (∀ nv < ncv.toNat, ∀ ov, (inv[nv]?.getD 0#32).toNat = ov → ov < old_cv.toNat →
        ∀ d < 4, wvec2[4 * nv + d]? = wvecL[4 * ov + d]?) →
      (array (t := i32) mapP ws1 ⋆ array (t := i32) wvecP wvec2 ⋆ R_sub) m2 →
      wp Γ Q X after2 m2) :
    wp Γ Q X (binsLoop2Sub old_cv mapP wvecP after2) m0 := by
  unfold dimacsBound at hmx
  unfold binsLoop2Sub
  refine wp_while_state (fun st2 : BPV2St old_cv.toNat => (st2.v, ()))
    (fun st2 => old_cv.toNat - st2.v.toNat)
    (fun st2 m2 =>
      ∃ wvec2 : List (BitVec 32), wvec2.length = 4 * mx ∧
        (∀ w, st2.v.toNat ≤ w → w < old_cv.toNat → ∀ d < 4,
          wvec2[4 * w + d]? = wvecL[4 * w + d]?) ∧
        (∀ nv < ncv.toNat, ∀ ov, (inv[nv]?.getD 0#32).toNat = ov → ov < st2.v.toNat →
          ∀ d < 4, wvec2[4 * nv + d]? = wvecL[4 * ov + d]?) ∧
        (array (t := i32) mapP ws1 ⋆ array (t := i32) wvecP wvec2 ⋆ R_sub) m2)
    ?_ ?_
  · intro J2 hJ2
    sym =>
      fstep
      ftactic =>
        exact hJ2 ⟨0#64, Nat.zero_le _⟩ m0
          ⟨wvecL, hwvL, fun _ _ _ _ _ => rfl, fun _ _ _ _ hlt => by simp at hlt, hm0⟩
  · rintro J2 st2 m2 ⟨wvec2, hwv2, hhi2, hmap2, hm2⟩ hstep2
    rw [Blocks.get_here]; dsimp only
    sym =>
      fstep; fstep
      · ftactic =>
          have hv_lt : st2.v.toNat < old_cv.toNat := hc
          clear hc
          have hv1_eq : (st2.v + 1#64).toNat = st2.v.toNat + 1 := by grind
          have hv_ws1 : st2.v.toNat < ws1.length := by omega
          have hv_mul : (st2.v * 4#64).toNat / 4 = st2.v.toNat := by grind
          have hv_mul_nat : st2.v.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = st2.v.toNat := by grind
          have h_ws1_eq :
              ∀ {i j} (hi : i < ws1.length) (hj : j < ws1.length),
                i = j → ws1[i]'hi = ws1[j]'hj := by
            rintro _ _ _ _ rfl; rfl
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [])
                (fun _ m2' =>
                  ∃ wvec2' : List (BitVec 32), wvec2'.length = 4 * mx ∧
                    (∀ w, st2.v.toNat + 1 ≤ w → w < old_cv.toNat → ∀ d < 4,
                      wvec2'[4 * w + d]? = wvecL[4 * w + d]?) ∧
                    (∀ nv < ncv.toNat, ∀ ov, (inv[nv]?.getD 0#32).toNat = ov →
                      ov < st2.v.toNat + 1 → ∀ d < 4,
                      wvec2'[4 * nv + d]? = wvecL[4 * ov + d]?) ∧
                    (array (t := i32) mapP ws1 ⋆ array (t := i32) wvecP wvec2' ⋆ R_sub) m2')
                (fun _ ⟨⟩ m2' ⟨wvec2', hwv2', hhi2', hmap2', hm2'⟩ => by
                  sym => fsteps; ftactic =>
                    refine hstep2 ⟨st2.v + 1#64, by erw [hv1_eq]; omega⟩ m2'
                      (by erw [hv1_eq]; omega)
                      ⟨wvec2', hwv2',
                       fun w hw1 hw2 d hd =>
                         hhi2' w (by erw [hv1_eq] at hw1; exact hw1) hw2 d hd,
                       fun nv' hnv' ov hov1 hov2 d hd =>
                         hmap2' nv' hnv' ov hov1
                           (by erw [hv1_eq] at hov2; exact hov2) d hd,
                       hm2'⟩)
                (fun Jv hJv => by
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i hne_hc
                        have hneq_ff : ws1[st2.v.toNat]'hv_ws1 ≠ 0xFFFFFFFF#32 := by grind
                        have hne_v : (ws1[st2.v.toNat]'hv_ws1).setWidth 64 ≠ st2.v := by grind
                        clear hc hne_hc
                        rcases hbij.map_ok st2.v.toNat hv_lt with
                            hff | ⟨nv, hnv_lt, hnv_le, hm_v, hi_v⟩
                        · rw [List.getElem?_eq_getElem hv_ws1] at hff
                          exact absurd (Option.some.inj hff) hneq_ff
                        · have hnv_to : (ws1[st2.v.toNat]'hv_ws1).toNat = nv := by
                            rw [List.getElem?_eq_getElem hv_ws1] at hm_v; grind
                          have hnv_lt_v : nv < st2.v.toNat := by
                            refine Nat.lt_of_le_of_ne hnv_le fun he => hne_v (by grind)
                          have h4v_m4 :
                              ((st2.v <<< (2 : Nat)) * 4#64).toNat / 4 = 4 * st2.v.toNat := by
                            grind
                          have h4v1_m4 :
                              (((st2.v <<< (2 : Nat)) + 1#64) * 4#64).toNat / 4 =
                              4 * st2.v.toNat + 1 := by grind
                          have h4v2_m4 :
                              (((st2.v <<< (2 : Nat)) + 2#64) * 4#64).toNat / 4 =
                              4 * st2.v.toNat + 2 := by grind
                          have h4v3_m4 :
                              (((st2.v <<< (2 : Nat)) + 3#64) * 4#64).toNat / 4 =
                              4 * st2.v.toNat + 3 := by grind
                          let s_nv := (ws1[(st2.v * 4#64).toNat / 4]'(by
                            rw [hv_mul]; exact hv_ws1)).setWidth 64
                          have hnv_64' : s_nv.toNat = nv := by grind
                          have h4nv_m4 : ((s_nv <<< (2 : Nat)) * 4#64).toNat / 4 = 4 * nv := by
                            grind
                          have h4nv1_m4 :
                              (((s_nv <<< (2 : Nat)) + 1#64) * 4#64).toNat / 4 = 4 * nv + 1 :=
                            by grind
                          have h4nv2_m4 :
                              (((s_nv <<< (2 : Nat)) + 2#64) * 4#64).toNat / 4 = 4 * nv + 2 :=
                            by grind
                          have h4nv3_m4 :
                              (((s_nv <<< (2 : Nat)) + 3#64) * 4#64).toNat / 4 = 4 * nv + 3 :=
                            by grind
                          have h4v_bds :
                              4 * st2.v.toNat < wvec2.length ∧
                              4 * st2.v.toNat + 1 < wvec2.length ∧
                              4 * st2.v.toNat + 2 < wvec2.length ∧
                              4 * st2.v.toNat + 3 < wvec2.length := by omega
                          have h4nv_bds :
                              4 * nv < wvec2.length ∧ 4 * nv + 1 < wvec2.length ∧
                              4 * nv + 2 < wvec2.length ∧ 4 * nv + 3 < wvec2.length := by omega
                          exact kissat_compact_binaries_loop2_copy (inv := inv) hv_lt
                            hov_le hncv_le hbij hwv2
                            hnv_lt hnv_lt_v hi_v hhi2 hmap2 hm2 h4v_m4 h4v1_m4
                            h4v2_m4 h4v3_m4 h4nv_m4 h4nv1_m4 h4nv2_m4 h4nv3_m4
                            h4v_bds h4nv_bds hJv
                    · ftactic =>
                        rename_i hne_hc
                        have hneq_ff : ws1[st2.v.toNat]'hv_ws1 ≠ 0xFFFFFFFF#32 := by grind
                        have heq_v : (ws1[st2.v.toNat]'hv_ws1).setWidth 64 = st2.v := by grind
                        clear hc hne_hc
                        rcases hbij.map_ok st2.v.toNat hv_lt with
                            hff | ⟨nv, hnv_lt, hnv_le, hm_v, hi_v⟩
                        · rw [List.getElem?_eq_getElem hv_ws1] at hff
                          exact absurd (Option.some.inj hff) hneq_ff
                        · have hnv_eq_v : nv = st2.v.toNat := by
                            rw [List.getElem?_eq_getElem hv_ws1] at hm_v; grind
                          refine ⟨wvec2, hwv2,
                            fun w hw1 hw2 d hd => hhi2 w (by omega) hw2 d hd,
                            fun nv' hnv' ov hov1 hov2 d hd => ?_, hm2⟩
                          by_cases heq : ov = st2.v.toNat
                          · subst heq
                            have hnv_eq : nv' = nv :=
                              compactBijOk_inv_inj hbij hnv' hnv_lt (by grind)
                            rw [hnv_eq, hnv_eq_v]
                            exact hhi2 st2.v.toNat (Nat.le_refl _) hv_lt d hd
                          · exact hmap2 nv' hnv' ov hov1 (by omega) d hd
                    · ftactic =>
                        have heq_ff : ws1[st2.v.toNat]'hv_ws1 = 0xFFFFFFFF#32 := by grind
                        refine ⟨wvec2, hwv2,
                          fun w hw1 hw2 d hd => hhi2 w (by omega) hw2 d hd,
                          fun nv' hnv' ov hov1 hov2 d hd => ?_, hm2⟩
                        by_cases heq : ov = st2.v.toNat
                        · subst heq
                          obtain ⟨ov', _, _, hi_v, hm_v⟩ := hbij.inv_ok nv' hnv'
                          have := hbij.old_cv_lt
                          have hov'_eq : ov' = st2.v.toNat := by
                            rw [hi_v, Option.getD_some] at hov1; grind
                          rw [hov'_eq, List.getElem?_eq_getElem hv_ws1, heq_ff] at hm_v
                          grind
                        · exact hmap2 nv' hnv' ov hov1 (by omega) d hd)
      · ftactic =>
          have := st2.hv
          have hv_eq : st2.v.toNat = old_cv.toNat := by omega
          clear hc hstep2 J2
          rw [hv_eq] at hmap2
          exact hAfter wvec2 m2 hwv2 hmap2 hm2

set_option framecalc.canonAddr false in
private theorem kissat_compact_binaries_loop1 {Γ : Env} {Q : Post []} {X : XPost}
    {h : FullHdr} {F_cur : List (List Nat)} {inv : List (BitVec 32)}
    {vals : List (BitVec 8)} {lvl ws1 wvec wstk : List (BitVec 32)}
    {alen : Nat} {ar : List (BitVec 32)} {R : Mem 64 → Prop}
    {hp old_cv ncv : BitVec 64} {m : Mem 64}
    {after : Val i64 → Expr Val Cont []}
    (hmx : h.max_vars.toNat < 2 * dimacsBound) (hwc : h.wcap.toNat < 2 * dimacsBound)
    (hcv_eq : h.cur_vars = old_cv) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hwl_le : h.wlen.toNat ≤ h.wcap.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat)
    (hlvl_len : lvl.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hwv_len : wvec.length = 4 * h.max_vars.toNat)
    (hws_len : wstk.length = h.wcap.toNat)
    (hbij : CompactBijOk old_cv.toNat ncv.toNat vals ws1 inv)
    (hwat : WatchesInv F_cur old_cv.toNat alen h.wlen.toNat ar wvec wstk)
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ R) m)
    (hAfter : ∀ (kept wuL : BitVec 64) (wvecL wstkL : List (BitVec 32)) (mL : Mem 64),
      wvecL.length = 4 * h.max_vars.toNat → wstkL.length = h.wcap.toNat →
      WatchStackLayout old_cv.toNat h.wlen.toNat wvecL wstkL →
      (∀ ol < 2 * old_cv.toNat, CompactPreBinSliceOk ncv.toNat inv F_cur wstkL ol
        (watchOff wvecL ol) (watchSize wvecL ol)) →
      (Eq ((h.set_wusable wuL).At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.level lvl ⋆ array (t := i32) h.work_stk1 ws1 ⋆
        array (t := i32) h.watch_vec wvecL ⋆ array (t := i32) h.watch_stk wstkL ⋆ R) mL →
      wp Γ Q X (after kept) mL) :
    wp Γ Q X (binsLoop1Sub hp (old_cv <<< (1 : BitVec 64))
      h.values h.level h.work_stk1 h.watch_vec h.watch_stk after) m := by
  unfold dimacsBound at hmx hwc
  have hov_le : old_cv.toNat ≤ h.max_vars.toNat := hcv_eq ▸ hcv_le
  have hnlits_eq : (old_cv <<< (1 : BitVec 64)).toNat = 2 * old_cv.toNat :=
    bv64_shl1_bv_toNat (by omega)
  have hkl_mul_lt : 2 * h.max_vars.toNat * h.wcap.toNat < 2 ^ 60 := by
    have h1 : 2 * h.max_vars.toNat ≤ 2 ^ 30 := by omega
    have h2 : h.wcap.toNat < 2 ^ 29 := by omega
    have : 2 * h.max_vars.toNat * h.wcap.toNat < 2 ^ 30 * 2 ^ 29 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h1) (Nat.mul_lt_mul_of_pos_left h2 (by decide))
    omega
  unfold binsLoop1Sub
  refine wp_while_state (fun st1 : BPL1St (2 * old_cv.toNat) => (st1.kept, st1.l, ()))
    (fun st1 => 2 * old_cv.toNat - st1.l.toNat)
    (fun st1 mL =>
      st1.kept.toNat ≤ st1.l.toNat * h.wcap.toNat ∧
      ∃ (wvecL wstkL : List (BitVec 32)) (wuL : BitVec 64),
        wvecL.length = 4 * h.max_vars.toNat ∧ wstkL.length = h.wcap.toNat ∧
        WatchStackLayout old_cv.toNat h.wlen.toNat wvecL wstkL ∧
        (∀ ol < st1.l.toNat, CompactPreBinSliceOk ncv.toNat inv F_cur wstkL ol
          (watchOff wvecL ol) (watchSize wvecL ol)) ∧
        (∀ ol, st1.l.toNat ≤ ol → ol < 2 * old_cv.toNat →
          WatchSliceOk F_cur old_cv.toNat alen ar wstkL ol
            (watchOff wvecL ol) (watchSize wvecL ol)) ∧
        (Eq ((h.set_wusable wuL).At hp) ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.level lvl ⋆ array (t := i32) h.work_stk1 ws1 ⋆
          array (t := i32) h.watch_vec wvecL ⋆ array (t := i32) h.watch_stk wstkL ⋆ R) mL)
    ?_ ?_
  · intro J1 hJ1
    sym =>
      fstep
      ftactic =>
        refine hJ1 ⟨0#64, 0#64, Nat.zero_le _⟩ m
          ⟨Nat.zero_le _, wvec, wstk, h.wusable, hwv_len, hws_len, hwat.layout,
           fun _ hlt => by simp at hlt, fun ol _ hol => hwat.slices ol hol,
           by simpa only [FullHdr.set_wusable] using hm⟩
  · rintro J1 st1 mL
      ⟨hkept_le, wvecL, wstkL, wuL, hwvL, hwsL, hlayL, hpreL, hwatL, hmL⟩ hstep1
    rw [Blocks.get_here]; dsimp only
    sym =>
      fstep; fstep
      · ftactic =>
          have hl_bd := st1.hl
          have h1 : st1.l.toNat < (old_cv <<< (1 : BitVec 64)).toNat := hc
          have hl_lt : st1.l.toNat < 2 * old_cv.toNat := by omega
          clear hc
          have hl1_eq : (st1.l + 1#64).toNat = st1.l.toNat + 1 := bv64_add1_toNat (by omega)
          have h2l_eq : (st1.l <<< (1 : BitVec 64)).toNat = 2 * st1.l.toNat :=
            bv64_shl1_bv_toNat (by omega)
          have h2l1_eq : (st1.l <<< (1 : BitVec 64) + 1#64).toNat = 2 * st1.l.toNat + 1 :=
            bv64_shl1_add1_toNat (by omega)
          have h2l_lt : (st1.l <<< (1 : BitVec 64)).toNat < wvecL.length := by
            rw [h2l_eq]; omega
          have h2l1_lt : (st1.l <<< (1 : BitVec 64) + 1#64).toNat < wvecL.length := by
            rw [h2l1_eq]; omega
          let off0 := watchOff wvecL st1.l.toNat
          let sz0 := watchSize wvecL st1.l.toNat
          have hoff_eq : (wvecL[2 * st1.l.toNat]'(by omega)).toNat = off0 := by
            unfold off0 watchOff
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hsz_eq : (wvecL[2 * st1.l.toNat + 1]'(by omega)).toNat = sz0 := by
            unfold sz0 watchSize
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hbd_l : off0 + sz0 ≤ h.wlen.toNat := hlayL.bounds st1.l.toNat hl_lt
          have hslice_l : WatchSliceOk F_cur old_cv.toNat alen ar wstkL st1.l.toNat off0 sz0 :=
            hwatL st1.l.toNat (Nat.le_refl _) hl_lt
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hsz0_zero : sz0 = 0 := by grind
                let wvec' := wvecL.set (2 * st1.l.toNat) 0#32
                obtain ⟨hoff'_l, hsz'_l, hne_eq, hlay'⟩ :=
                  compactBins_zero_slice_layout hwvL (hcv_eq ▸ hcv_le) hl_lt hsz0_zero hlayL
                have h2l_m4 :
                    ((st1.l <<< (1 : BitVec 64)) * 4#64).toNat / 4 = 2 * st1.l.toNat := by grind
                sym =>
                  fsteps <;> ftactic =>
                    (rename_i m' wvec_raw heq_w hlen_w hm'
                     refine hstep1 ⟨st1.kept, st1.l + 1#64, by rw [hl1_eq]; omega⟩ m'
                       (by rw [hl1_eq]; omega)
                       ⟨by change st1.kept.toNat ≤ (st1.l + 1#64).toNat * h.wcap.toNat
                           rw [hl1_eq, Nat.add_mul, Nat.one_mul]; omega,
                        wvec', wstkL, wuL, by simp [wvec', hwvL], hwsL, hlay',
                        fun ol hol => ?_, fun ol hlo hol => ?_, ?_⟩
                     · rw [hl1_eq] at hol
                       by_cases hol_eq : ol = st1.l.toNat
                       · subst hol_eq; rw [hsz'_l]; exact .empty
                       · obtain ⟨ho, hs⟩ := hne_eq ol hol_eq; rw [ho, hs]
                         exact compactPreBinSliceOk_relocate (fun _ _ => rfl)
                           (hpreL ol (by omega))
                     · rw [hl1_eq] at hlo
                       obtain ⟨ho, hs⟩ := hne_eq ol (by omega); rw [ho, hs]
                       exact compact_watchSliceOk_relocate (fun _ _ => rfl)
                         (hwatL ol (by omega) hol)
                     · have hweq : wvec_raw = wvec' := by
                         rw [heq_w]; dsimp only [wvec']; erw [h2l_m4]
                       rw [← hweq]
                       simpa only [Std.ExtHashMap.sep_assoc] using hm')
            · ftactic =>
                have hsz_pos : 0 < sz0 := by grind
                clear hc
                have hbd_cap : off0 + sz0 ≤ h.wcap.toNat := by omega
                have hl2_ws1 : (st1.l >>> (1 : BitVec 64)).toNat < ws1.length := by grind
                have hl2_lvl : (st1.l >>> (1 : BitVec 64)).toNat < lvl.length := by grind
                have hl_vals : st1.l.toNat < vals.length := by omega
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_group (ts := [Ty.bool]) (fun _ mK => mL = mK) ?_ ?_
                    · rintro _ ⟨keep_l, ⟨⟩⟩ mK hm_eq
                      subst mK
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          have h2l_m4 :
                              ((st1.l <<< (1 : BitVec 64)) * 4#64).toNat / 4 =
                              2 * st1.l.toNat := by grind
                          have h2l1_m4 :
                              (((st1.l <<< (1 : BitVec 64)) + 1#64) * 4#64).toNat / 4 =
                              2 * st1.l.toNat + 1 := by grind
                          have hoff64 :
                              ((wvecL[(st1.l <<< (1 : BitVec 64) * 4#64).toNat / 4]'
                                (by omega : (st1.l <<< (1 : BitVec 64) * 4#64).toNat / 4 <
                                  wvecL.length)).setWidth 64).toNat = off0 := by grind
                          have hsz64 :
                              ((wvecL[((st1.l <<< (1 : BitVec 64) + 1#64) * 4#64).toNat / 4]'
                                (by omega : ((st1.l <<< (1 : BitVec 64) + 1#64) * 4#64).toNat /
                                  4 < wvecL.length)).setWidth 64).toNat = sz0 := by grind
                          have hend64 :
                              ((wvecL[(st1.l <<< (1 : BitVec 64) * 4#64).toNat / 4]'
                                (by omega : (st1.l <<< (1 : BitVec 64) * 4#64).toNat / 4 <
                                  wvecL.length)).setWidth 64 +
                                (wvecL[((st1.l <<< (1 : BitVec 64) + 1#64) * 4#64).toNat / 4]'
                                  (by omega : ((st1.l <<< (1 : BitVec 64) + 1#64) *
                                    4#64).toNat / 4 < wvecL.length)).setWidth 64).toNat =
                              off0 + sz0 := by grind
                          refine kissat_compact_binaries_ploop rfl rfl hcv_eq hcv_le
                            (by unfold dimacsBound; exact hmx)
                            (by unfold dimacsBound; exact hwc)
                            hwl_le hvals_len hlvl_len hws1_len hwvL hwsL hkl_mul_lt
                            hbij hlayL hl_lt hkept_le hoff64 hend64 hnlits_eq hbd_l hsz_pos
                            hslice_l hpreL hwatL hmL ?_
                          · intro ys m' hdec hinv'
                            exact hstep1 ⟨ys.1, ys.2.1, hinv'.1⟩ m' hdec hinv'.2
                    · intro Jk hJk
                      sym =>
                        fsteps_nogrp
                        all_goals (ftactic => sym => fsteps; ftactic => rfl)
      · ftactic =>
          have h1 : ¬ st1.l.toNat < (old_cv <<< (1 : BitVec 64)).toNat := hc
          have hl_bd := st1.hl
          have hl_eq : st1.l.toNat = 2 * old_cv.toNat := by omega
          clear hc hstep1 J1
          rw [hl_eq] at hpreL
          exact hAfter st1.kept wuL wvecL wstkL mL hwvL hwsL hlayL hpreL hmL

/-- Canonical FrameCalc WP proof for `kissat_compact_binaries`. -/
public theorem kissat_compact_binaries_wp (Γ : Env) :
    ∀ a m Q X, compactBinsSpec a m Q X →
      Func.wp Γ kissat_compact_binaries_body a m Q X := by
  rintro ⟨hp, old_cv, ncv, ⟨⟩⟩ m Q X
    ⟨h, F_cur, inv, vals, lvl, ws1, wvec, wstk, R, hok, hbij, ⟨alen, ar, hwat⟩, hm, hQ⟩
  have hmx := hok.max_vars_lt; have hwc := hok.wcap_lt
  have hcv_eq := hok.cur_vars_eq; have hcv_le := hok.cur_vars_le
  have hncv_le := hok.ncv_le; have hwl_le := hok.wlen_le
  have hvals_len := hok.vals_len; have hlvl_len := hok.lvl_len
  have hws1_len := hok.ws1_len
  have hwv_len := hok.wvec_len; have hws_len := hok.wstk_len
  have hov_le : old_cv.toNat ≤ h.max_vars.toNat := hcv_eq ▸ hcv_le
  unfold Func.wp
  rw [binsPrologueSub_eq]
  refine bins_prologue_wp (by framecalc using hm) ?_
  refine wp_congr_expr
    (e₂ := binsLoop1Full hp old_cv ncv (old_cv <<< (1 : BitVec 64))
      h.values h.level h.work_stk1 h.watch_vec h.watch_stk)
    (by unfold binsLoop1Full; c0_ast_rfl) ?_
  rw [binsLoop1Sub_eq]
  refine kissat_compact_binaries_loop1 hmx hwc hcv_eq hcv_le hwl_le
    hvals_len hlvl_len hws1_len hwv_len hws_len hbij hwat hm
    fun kept wuL wvecL wstkL mL hwvL hwsL hlayL hpreL hmL => ?_
  clear hm
  refine wp_congr_expr
    (e₂ := binsAfterLoop1 hp old_cv ncv h.work_stk1 h.watch_vec kept)
    (by unfold binsAfterLoop1; c0_ast_rfl) ?_
  rw [binsNbStoreSub_eq]
  let R_tail : Mem 64 → Prop :=
    Eq (((h.set_wusable wuL).set_num_binary (kept >>> (1 : Nat))).At hp) ⋆
      array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.watch_stk wstkL ⋆ R
  refine bins_nb_store_wp (by framecalc using hmL) fun m0 hm0 => ?_
  clear hmL
  have hm0_l2 : (array (t := i32) h.work_stk1 ws1 ⋆
      array (t := i32) h.watch_vec wvecL ⋆ R_tail) m0 := by
    unfold R_tail; framecalc using hm0
  clear hm0
  refine wp_congr_expr
    (e₂ := binsTailLoop2 old_cv ncv h.work_stk1 h.watch_vec)
    (by unfold binsTailLoop2; c0_ast_rfl) ?_
  rw [binsLoop2Sub_eq]
  refine kissat_compact_binaries_loop2 hov_le hmx hws1_len hncv_le hbij hwvL hm0_l2
    fun wvec2 m2 hwv2 hmap2 hm2 => ?_
  clear hm0_l2
  have hm2_l3 : (array (t := i32) h.watch_vec wvec2 ⋆
      (array (t := i32) h.work_stk1 ws1 ⋆ R_tail)) m2 := by
    framecalc using hm2
  clear hm2
  refine wp_congr_expr
    (e₂ := binsLoop3Sub old_cv ncv h.watch_vec)
    (by unfold binsLoop3Sub; c0_ast_rfl) ?_
  refine kissat_compact_binaries_loop3 hov_le hmx hncv_le hwv2 hm2_l3
    fun wvec3 m3 hwv3 hzero3 hpres3 hm3 => ?_
  clear hm2_l3
  obtain ⟨hhi3, hmap3⟩ := compactBins_loop3_done hzero3 hpres3 hmap2
  have hbin3 := compactBins_finalize hbij hlayL hhi3 hmap3 hpreL
  refine hQ wuL (kept >>> (1 : Nat)) wvec3 wstkL m3
    (hwv3.trans hwv_len.symm) (hwsL.trans hws_len.symm) hbin3 ?_
  unfold R_tail at hm3
  framecalc using hm3

end LeanQbe.T.Examples.Kissat.Proofs.Compact
