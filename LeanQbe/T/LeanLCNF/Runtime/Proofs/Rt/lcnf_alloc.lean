/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Rt
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Lib.AllocCompat
import LeanQbe.T.LeanLCNF.Runtime.Spec.Core
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt.L1Helpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtAccessors
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proofs for `lcnf_alloc` (`Runtime.Proofs.Rt.lcnf_alloc`)

Proves `lcnf_alloc_rem_wp` against `lcnfAllocRemSpec` and `lcnf_alloc_wp` against `lcnfAllocSpec`
for `lcnf_alloc_body` (`Γ`-parametric, `framecalc.check true`, `0` legacy/hub imports).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
open scoped LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
open scoped LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.FcRec
open scoped LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt
open scoped LeanQbe.T.FC

/-! ## 1. Large Freelist Segment Split & Bump Helpers -/

private def largeSegSplit (hd prev lcur : BitVec 64)
    (pfx sfx : List (BitVec 64 × Nat)) (m : Mem 64) : Prop :=
  lcur = largeSegNext 0#64 sfx ∧ match pfx.reverse with
  | [] => prev = 0#64 ∧ hd = lcur ∧ largeSeg hd 0#64 sfx m
  | (prv, prvB) :: revMid =>
    prev = prv ∧ prv ≠ 0#64 ∧ prv.toNat % 8 = 0 ∧ 512 ≤ prvB ∧ prvB < rtMaxObjBytes ∧
    prvB % 8 = 0 ∧
    ((largeSeg hd prv revMid.reverse ⋆ largeFreeNode prvB prv lcur) ⋆ largeSeg lcur 0#64 sfx) m

private theorem largeSegSplit_init {hd : BitVec 64} {nodes : List (BitVec 64 × Nat)}
    {m : Mem 64} (h : largeFreeList hd nodes m) : largeSegSplit hd 0#64 hd [] nodes m :=
  ⟨largeSeg_hd_eq_next h, rfl, rfl, h⟩

private theorem largeSegSplit_nil {hd prev : BitVec 64}
    {pfx : List (BitVec 64 × Nat)} {m : Mem 64}
    (h : largeSegSplit hd prev 0#64 pfx [] m) : largeFreeList hd pfx m := by
  rcases h with ⟨_, hs⟩
  cases hr : pfx.reverse with
  | nil =>
    rw [hr] at hs
    have hp : pfx = [] := List.reverse_eq_nil_iff.mp hr
    subst hp
    exact hs.2.2
  | cons hdRev tlRev =>
    rw [hr] at hs
    rcases hdRev with ⟨prv, prvB⟩
    rcases hs with ⟨_, hnz, hal, hlo, hhi, hmod, hmem⟩
    have hp : pfx = tlRev.reverse ++ [(prv, prvB)] := by
      rw [← List.reverse_reverse pfx, hr]; simp
    rw [hp]
    change ((largeSeg hd prv tlRev.reverse ⋆ largeFreeNode prvB prv 0#64) ⋆
      (fun m => 0#64 = 0#64 ∧ emp m)) m at hmem
    rw [sep_comm, sep_pure_l, emp_sep] at hmem
    exact largeSeg_split_snoc hnz hal hlo hhi hmod tlRev.reverse hmem.2

private theorem largeSegSplit_step {hd prev lcur nxt : BitVec 64} {b : Nat}
    {pfx rest : List (BitVec 64 × Nat)} {m : Mem 64}
    (hcur : lcur ≠ 0#64) (hal : lcur.toNat % 8 = 0)
    (hlo : 512 ≤ b) (hhi : b < rtMaxObjBytes) (hmod : b % 8 = 0)
    (hnxt : nxt = largeSegNext 0#64 rest) (hpfx : match pfx.reverse with
      | [] => prev = 0#64 ∧ hd = lcur ∧ (largeFreeNode b lcur nxt ⋆ largeSeg nxt 0#64 rest) m
      | (prv, prvB) :: revMid =>
        prev = prv ∧ prv ≠ 0#64 ∧ prv.toNat % 8 = 0 ∧ 512 ≤ prvB ∧ prvB < rtMaxObjBytes ∧
        prvB % 8 = 0 ∧
        ((largeSeg hd prv revMid.reverse ⋆ largeFreeNode prvB prv lcur) ⋆
          (largeFreeNode b lcur nxt ⋆ largeSeg nxt 0#64 rest)) m) :
    largeSegSplit hd lcur nxt (pfx ++ [(lcur, b)]) rest m := by
  refine ⟨hnxt, ?_⟩
  have hrev : (pfx ++ [(lcur, b)]).reverse = (lcur, b) :: pfx.reverse := by simp
  rw [hrev]; dsimp only; rw [List.reverse_reverse]
  refine ⟨rfl, hcur, hal, hlo, hhi, hmod, ?_⟩
  cases hr : pfx.reverse with
  | nil =>
    rw [hr] at hpfx
    have hp : pfx = [] := List.reverse_eq_nil_iff.mp hr
    subst hp
    rcases hpfx with ⟨_, heq, hmem⟩
    subst heq
    change ((largeSeg hd hd [] ⋆ largeFreeNode b hd nxt) ⋆ largeSeg nxt 0#64 rest) m
    have h0 : (emp ⋆ (largeFreeNode b hd nxt ⋆ largeSeg nxt 0#64 rest)) m := by rwa [emp_sep]
    have h1 : (largeSeg hd hd [] ⋆ (largeFreeNode b hd nxt ⋆ largeSeg nxt 0#64 rest)) m := by
      sep_frame h0; exact fun _ he => ⟨rfl, he⟩
    fperm h1
  | cons hdRev tlRev =>
    rw [hr] at hpfx
    rcases hdRev with ⟨prv, prvB⟩
    rcases hpfx with ⟨_, hnz, halp, hlop, hhip, hmodp, hmem⟩
    have hp : pfx = tlRev.reverse ++ [(prv, prvB)] := by
      rw [← List.reverse_reverse pfx, hr]; simp
    have h0 : (largeSeg hd lcur pfx ⋆
        (largeFreeNode b lcur nxt ⋆ largeSeg nxt 0#64 rest)) m := by
      sep_frame hmem
      intro _ hy
      rw [hp]
      exact largeSeg_split_snoc hnz halp hlop hhip hmodp tlRev.reverse hy
    fperm h0

private theorem largeSegSplit_sfx_nil_of_zero {hd prev : BitVec 64}
    {pfx sfx : List (BitVec 64 × Nat)} {m : Mem 64}
    (h : largeSegSplit hd prev 0#64 pfx sfx m) : sfx = [] := by
  rcases h with ⟨hnext, hs⟩
  cases sfx with
  | nil => rfl
  | cons x rest =>
    dsimp only [largeSegNext] at hnext
    cases hr : pfx.reverse with
    | nil =>
      rw [hr] at hs
      exact absurd hnext.symm hs.2.2.2.1
    | cons hdRev revMid =>
      rw [hr] at hs
      rcases hdRev with ⟨prv, prvB⟩
      rcases hs with ⟨_, _, _, _, _, _, hmem⟩
      have h0 : (largeSeg 0#64 0#64 (x :: rest) ⋆
          (largeSeg hd prv revMid.reverse ⋆ largeFreeNode prvB prv 0#64)) m := by fperm hmem
      exact sep_extract_pure (fun _ hseg => absurd hnext.symm hseg.2.1) h0

private theorem largeSegSplit_unlink_mid {hd prv _lcur nxt : BitVec 64}
    {prvB : Nat} {revMid rest : List (BitVec 64 × Nat)} {m : Mem 64}
    (hnz : prv ≠ 0#64) (hal : prv.toNat % 8 = 0)
    (hlo : 512 ≤ prvB) (hhi : prvB < rtMaxObjBytes) (hmod : prvB % 8 = 0)
    (hm : ((largeSeg hd prv revMid.reverse ⋆ largeFreeNode prvB prv nxt) ⋆
      largeSeg nxt 0#64 rest) m) :
    largeFreeList hd (revMid.reverse ++ (prv, prvB) :: rest) m := by
  rw [show revMid.reverse ++ (prv, prvB) :: rest =
    (revMid.reverse ++ [(prv, prvB)]) ++ rest by simp]
  refine largeSeg_append (mid := nxt) _ rest ?_
  sep_frame hm
  exact fun _ => largeSeg_split_snoc hnz hal hlo hhi hmod revMid.reverse

private def RtC0State.withBump (st : RtC0State) (bytes : Nat) (hmax : bytes < rtMaxObjBytes)
    (hrem : bytes ≤ st.rem) (hmod : bytes % 8 = 0) : RtC0State :=
  { st with
    hdr := { st.hdr with s_cur := st.hdr.s_cur + BitVec.ofNat 64 bytes }
    curLeEnd := bump_curLeEnd st.curLeEnd hmax hrem
    arenaAlign := bump_cur_align st.arenaAlign st.curLeEnd hrem hmod
    curNz := bump_cur_nz st.curNz st.curLeEnd hrem }

private theorem alloc_bump_check_wp {Γ : Env} {rt : BitVec 64} {st : RtC0State}
    {bytes : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hmax : bytes < rtMaxObjBytes) (hmod : bytes % 8 = 0)
    (hrem : bytes ≤ st.rem) (hm : (rtCore rt st st.freeList st.hdr ⋆
      smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
      largeFreeList st.hdr.s_large_free st.largeNodes ⋆ region st.hdr.s_cur st.rem ⋆ R) m)
    {J : Cont [i64]} (hJ : ∀ (p : BitVec 64) (st' : RtC0State) (m' : Mem 64),
      p ≠ 0#64 → p.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
      st.rem - bytes ≤ st'.rem →
      (rtC0Inv rt st' ⋆ region p bytes ⋆ R) m' → J (p, ()) m') :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (.var rt, .imm 33552, ())) fun p_12 =>
        .load i64 (.var p_12.fst) fun ld =>
      .let_ (Op.mk (.add i64) (.var rt, .imm 33560, ())) fun p_13 =>
        .load i64 (.var p_13.fst) fun ld_1 =>
      .group (sig := [[]]) (fun _Js => .cons (fun _ => .exit "lcnf_panic" (as := [i64, i64])
          (Arg.var rt, Arg.imm (t := i64) 3#64, ())) .nil) fun Js_1 =>
      .let_ (Op.mk (.cmp .ult i64) (.var ld_1, .var ld, ())) fun p_14 =>
      .jnz (.var p_14.fst) (.jump Js_1.fst ())
        (.let_ (Op.mk (.sub i64) (.var ld_1, .var ld, ())) fun p_15 =>
        .let_ (Op.mk (.cmp .ugt i64) (.var (BitVec.ofNat 64 bytes), .var p_15.fst, ())) fun p_16 =>
        .jnz (.var p_16.fst) (.jump Js_1.fst ())
          (.let_ (Op.mk (.add i64) (.var ld, .var (BitVec.ofNat 64 bytes), ())) fun p_17 =>
          .let_ (Op.mk (.add i64) (.var rt, .imm 33552, ())) fun p_18 =>
          .store (.var p_17.fst) (.var p_18.fst) (.jump J (.var ld, ()))))) m := by
  have hmF : (LcnfC0Rt.At rt st.hdr ⋆ rtNonHdrRest rt st ⋆ R) m := by
    unfold rtCore at hm; unfold rtNonHdrRest; fperm hm
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (fun _ _ => False) (fun _ _ _ hf => False.elim hf) ?_
      intro _Js _hJs
      have hcurLe : st.hdr.s_cur.toNat ≤ st.hdr.s_end.toNat := st.curLeEnd
      have hsub : (2 ^ 64 - st.hdr.s_cur.toNat + st.hdr.s_end.toNat) % 2 ^ 64 =
          st.hdr.s_end.toNat - st.hdr.s_cur.toNat := by
        have := st.hdr.s_end.isLt
        rw [show 2 ^ 64 - st.hdr.s_cur.toNat + st.hdr.s_end.toNat =
          2 ^ 64 + (st.hdr.s_end.toNat - st.hdr.s_cur.toNat) by omega,
          Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      have hbytesLt : bytes < 2 ^ 64 := by unfold rtMaxObjBytes at hmax; omega
      have hrem' : bytes ≤ st.hdr.s_end.toNat - st.hdr.s_cur.toNat := hrem
      sym =>
        fsteps
        all_goals ftactic =>
          first
            | (exfalso; c0_grind)
            | (rename_i mEnd hmEnd
               let st1 := RtC0State.withBump st bytes hmax hrem hmod
               have hrem1 : st1.rem = st.rem - bytes := bump_rem_eq st.curLeEnd hmax hrem
               have hsum : bytes + (st.rem - bytes) ≤ 2 ^ 64 := by
                 have := st.hdr.s_end.isLt; unfold RtC0State.rem at hrem ⊢; omega
               have hregEq : region st.hdr.s_cur st.rem =
                   (region st.hdr.s_cur bytes ⋆
                     region (st.hdr.s_cur + BitVec.ofNat 64 bytes) (st.rem - bytes)) := by
                 conv => lhs; rw [show st.rem = bytes + (st.rem - bytes) by omega]
                 exact region_split (a := st.hdr.s_cur) hsum
               simp only [toRtHdrRec_set_s_cur] at hmEnd
               have hmEnd' : (LcnfC0Rt.At rt st1.hdr ⋆ (rtNonHdrRest rt st ⋆ R)) mEnd := by
                 rw [LcnfC0Rt_At_eq_RtHdrRec_At]; exact hmEnd
               have hm1 : (rtC0Inv rt st1 ⋆ region st.hdr.s_cur bytes ⋆ R) mEnd := by
                 unfold rtNonHdrRest at hmEnd'
                 rw [hregEq] at hmEnd'
                 unfold rtC0Inv; rw [hrem1]; dsimp only [st1, RtC0State.withBump]
                 fperm hmEnd'
               exact hJ st.hdr.s_cur st1 mEnd st.curNz st.arenaAlign
                 (by simp [st1, RtC0State.withBump, RtC0State.PreservesMeta])
                 (by omega) (by omega) hm1)

private def allocSmallPopFrame (rt p : BitVec 64) (st : RtC0State) (bytes : Nat)
    (rest : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  region p 8 ⋆ region (p + 16#64) (8 * (bytes / 8) - 16) ⋆
  smallFreeList (8 * (bytes / 8)) (listHeadPtr rest) rest ⋆
  smallPoolsExcl (bytes / 8) st.freeList st.smallPools rtNumClasses ⋆
  array64 rt st.extraArgs ⋆
  array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
  array64 st.hdr.s_work st.workBuf ⋆
  largeFreeList st.hdr.s_large_free st.largeNodes ⋆
  region st.hdr.s_cur st.rem ⋆ R

private theorem alloc_small_pop_finish {rt p : BitVec 64} {st : RtC0State} {bytes : Nat}
    {rest : List (BitVec 64)} {R : Mem 64 → Prop} {mEnd : Mem 64}
    (hflLen : st.freeList.length = 64) (hsmall : bytes / 8 < 64) (hcls2 : 2 ≤ bytes / 8)
    (hbyEq : 8 * (bytes / 8) = bytes) (hpNe : p ≠ 0#64) (hpAl : p.toNat % 8 = 0)
    (hmEnd' : (cell64 (p + 8#64) (listHeadPtr rest) ⋆
      (array64 (rt + 33024#64) (st.freeList.set (bytes / 8) (listHeadPtr rest)) ⋆
        (LcnfC0Rt.At rt { st.hdr with s_st_reused := st.hdr.s_st_reused + 1#64 } ⋆
          allocSmallPopFrame rt p st bytes rest R))) mEnd) :
    ∃ st' : RtC0State, p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ st'.PreservesMeta st ∧
      st'.rem ≤ st.rem ∧ st.rem - bytes ≤ st'.rem ∧
      (rtC0Inv rt st' ⋆ region p bytes ⋆ R) mEnd := by
  let fl' := st.freeList.set (bytes / 8) (listHeadPtr rest)
  let pools' : Nat → List (BitVec 64) :=
    fun i => if i = bytes / 8 then rest else st.smallPools i
  let hdr' : LcnfC0Rt := { st.hdr with s_st_reused := st.hdr.s_st_reused + 1#64 }
  let st' : RtC0State :=
    { st with
      freeList := fl'
      hdr := hdr'
      smallPools := pools'
      freeListLen := by dsimp [fl']; rw [List.length_set]; exact st.freeListLen }
  refine ⟨st', hpNe, hpAl, by simp [st', hdr', RtC0State.PreservesMeta],
    Nat.le_refl _, Nat.sub_le _ _, ?_⟩
  have hmPre : ((smallFreeList (8 * (bytes / 8)) (listHeadPtr rest) rest ⋆
      smallPoolsExcl (bytes / 8) st.freeList st.smallPools rtNumClasses) ⋆
      (region p bytes ⋆ rtCore rt st' fl' hdr' ⋆
        largeFreeList st.hdr.s_large_free st.largeNodes ⋆
        region st.hdr.s_cur st.rem ⋆ R)) mEnd := by
    have h0 : (smallFreeNode (8 * (bytes / 8)) p (listHeadPtr rest) ⋆
        ((smallFreeList (8 * (bytes / 8)) (listHeadPtr rest) rest ⋆
          smallPoolsExcl (bytes / 8) st.freeList st.smallPools rtNumClasses) ⋆
          (rtCore rt st' fl' hdr' ⋆
            largeFreeList st.hdr.s_large_free st.largeNodes ⋆
            region st.hdr.s_cur st.rem ⋆ R))) mEnd := by
      dsimp only [allocSmallPopFrame] at hmEnd'
      unfold smallFreeNode rtCore; dsimp only [st', fl', hdr']
      fperm hmEnd'
    have h1 : (region p (8 * (bytes / 8)) ⋆
        ((smallFreeList (8 * (bytes / 8)) (listHeadPtr rest) rest ⋆
          smallPoolsExcl (bytes / 8) st.freeList st.smallPools rtNumClasses) ⋆
          (rtCore rt st' fl' hdr' ⋆
            largeFreeList st.hdr.s_large_free st.largeNodes ⋆
            region st.hdr.s_cur st.rem ⋆ R))) mEnd := by
      sep_frame h0
      exact fun _ => smallFreeNode_to_region (by omega) (by omega)
    rw [congrArg (region p) hbyEq] at h1
    fperm h1
  have hre := smallPoolsAt_pop_head (pools' := pools')
    (by unfold rtNumClasses; omega) hcls2
    (list_getD_set_self st.freeList (listHeadPtr rest) 0#64 (by rw [hflLen]; exact hsmall))
    (by dsimp [pools']; split <;> first | rfl | contradiction) rfl
    (fun i hi => list_getD_set_ne hi.symm)
    (fun i hi => by dsimp [pools']; split <;> first | contradiction | rfl) hmPre
  unfold rtC0Inv; dsimp only [st', fl', hdr']
  fperm [rtCore] hre

private def allocLargeMidFrame (rt prv lcur nxt : BitVec 64) (st : RtC0State) (prvB b : Nat)
    (tlRev rest : List (BitVec 64 × Nat)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  largeSeg st.hdr.s_large_free prv tlRev.reverse ⋆
  region prv 8 ⋆ cell64 (prv + 16#64) (BitVec.ofNat 64 prvB) ⋆
  region (prv + 24#64) (prvB - 24) ⋆ region lcur 8 ⋆
  region (lcur + 24#64) (b - 24) ⋆ largeSeg nxt 0#64 rest ⋆
  array64 rt st.extraArgs ⋆
  array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
  array64 (rt + 33024#64) st.freeList ⋆
  array64 st.hdr.s_work st.workBuf ⋆
  smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
  region st.hdr.s_cur st.rem ⋆ R

private theorem alloc_large_mid_split {rt prev prv lcur : BitVec 64} {st : RtC0State}
    {prvB b : Nat} {pfx tlRev rest : List (BitVec 64 × Nat)} {R : Mem 64 → Prop} {ml : Mem 64}
    (hr : pfx.reverse = (prv, prvB) :: tlRev)
    (hmem : (largeSegSplit st.hdr.s_large_free prev lcur pfx ((lcur, b) :: rest) ⋆
      (rtCore rt st st.freeList st.hdr ⋆
        smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
        region st.hdr.s_cur st.rem ⋆ R)) ml) :
    prev = prv ∧ prv ≠ 0#64 ∧ prv.toNat % 8 = 0 ∧ 512 ≤ prvB ∧ prvB < rtMaxObjBytes ∧
      prvB % 8 = 0 ∧ lcur ≠ 0#64 ∧ lcur.toNat % 8 = 0 ∧ 512 ≤ b ∧ b < rtMaxObjBytes ∧
      b % 8 = 0 ∧
      (cell64 (lcur + 8#64) (largeSegNext 0#64 rest) ⋆
        cell64 (lcur + 16#64) (BitVec.ofNat 64 b) ⋆
        cell64 (prv + 8#64) lcur ⋆
        LcnfC0Rt.At rt st.hdr ⋆
        allocLargeMidFrame rt prv lcur (largeSegNext 0#64 rest) st prvB b tlRev rest R) ml ∧
      (largeSegSplit st.hdr.s_large_free lcur (largeSegNext 0#64 rest) (pfx ++ [(lcur, b)]) rest ⋆
        (rtCore rt st st.freeList st.hdr ⋆
          smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
          region st.hdr.s_cur st.rem ⋆ R)) ml := by
  let nxt := largeSegNext 0#64 rest
  let Rest_lg : Mem 64 → Prop := rtCore rt st st.freeList st.hdr ⋆
    smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆ region st.hdr.s_cur st.rem ⋆ R
  have hstep : ((fun m => (prev = prv ∧ prv ≠ 0#64 ∧ prv.toNat % 8 = 0 ∧ 512 ≤ prvB ∧
      prvB < rtMaxObjBytes ∧ prvB % 8 = 0 ∧ lcur ≠ 0#64 ∧ lcur.toNat % 8 = 0 ∧ 512 ≤ b ∧
      b < rtMaxObjBytes ∧ b % 8 = 0) ∧
      ((largeSeg st.hdr.s_large_free prv tlRev.reverse ⋆ largeFreeNode prvB prv lcur) ⋆
        (largeFreeNode b lcur nxt ⋆ largeSeg nxt 0#64 rest)) m) ⋆ Rest_lg) ml := by
    sep_frame hmem
    intro m0 hsp
    rcases hsp with ⟨_, hs⟩; rw [hr] at hs
    rcases hs with ⟨hprev, hprvNz, hprvAl, hprvLo, hprvMax, hprvMod, hseg2⟩
    have hseg2' : (largeSeg lcur 0#64 ((lcur, b) :: rest) ⋆
        (largeSeg st.hdr.s_large_free prv tlRev.reverse ⋆ largeFreeNode prvB prv lcur)) m0 := by
      fperm hseg2
    have hsub : ((fun m => (lcur ≠ 0#64 ∧ lcur.toNat % 8 = 0 ∧ 512 ≤ b ∧
        b < rtMaxObjBytes ∧ b % 8 = 0) ∧
        (largeFreeNode b lcur nxt ⋆ largeSeg nxt 0#64 rest) m) ⋆
        (largeSeg st.hdr.s_large_free prv tlRev.reverse ⋆
          largeFreeNode prvB prv lcur)) m0 := by
      sep_frame hseg2'
      intro _ hns
      rcases hns with ⟨_, hcurNz, hcurAl, hb512, hbMax, hbMod, hns'⟩
      exact ⟨⟨hcurNz, hcurAl, hb512, hbMax, hbMod⟩, hns'⟩
    obtain ⟨⟨hcurNz, hcurAl, hb512, hbMax, hbMod⟩, hseg3⟩ := sep_pure_l.mp hsub
    change ((largeFreeNode b lcur nxt ⋆ largeSeg nxt 0#64 rest) ⋆
      (largeSeg st.hdr.s_large_free prv tlRev.reverse ⋆ largeFreeNode prvB prv lcur)) m0 at hseg3
    exact ⟨⟨hprev, hprvNz, hprvAl, hprvLo, hprvMax, hprvMod,
      hcurNz, hcurAl, hb512, hbMax, hbMod⟩, by fperm hseg3⟩
  obtain ⟨⟨hprev, hprvNz, hprvAl, hprvLo, hprvMax, hprvMod,
      hcurNz, hcurAl, hb512, hbMax, hbMod⟩, hsplit0⟩ := sep_pure_l.mp hstep
  change (((largeSeg st.hdr.s_large_free prv tlRev.reverse ⋆ largeFreeNode prvB prv lcur) ⋆
    (largeFreeNode b lcur nxt ⋆ largeSeg nxt 0#64 rest)) ⋆ Rest_lg) ml at hsplit0
  have hnodeMem : (cell64 (lcur + 8#64) nxt ⋆ cell64 (lcur + 16#64) (BitVec.ofNat 64 b) ⋆
      cell64 (prv + 8#64) lcur ⋆ LcnfC0Rt.At rt st.hdr ⋆
      allocLargeMidFrame rt prv lcur nxt st prvB b tlRev rest R) ml := by
    have hs1 := hsplit0
    unfold largeFreeNode at hs1
    dsimp only [Rest_lg] at hs1; unfold rtCore at hs1
    dsimp only [allocLargeMidFrame]
    fperm hs1
  have hmBack0 : (largeSegSplit st.hdr.s_large_free lcur nxt
      (pfx ++ [(lcur, b)]) rest ⋆ Rest_lg) ml := by
    sep_frame hsplit0
    intro _ hx
    exact largeSegSplit_step (prev := prv) hcurNz hcurAl hb512 hbMax hbMod rfl
      (hr ▸ ⟨rfl, hprvNz, hprvAl, hprvLo, hprvMax, hprvMod, by fperm hx⟩)
  exact ⟨hprev, hprvNz, hprvAl, hprvLo, hprvMax, hprvMod,
    hcurNz, hcurAl, hb512, hbMax, hbMod, hnodeMem, hmBack0⟩

private theorem alloc_large_mid_finish {rt prv lcur nxt : BitVec 64} {st : RtC0State}
    {prvB bytes : Nat} {tlRev rest : List (BitVec 64 × Nat)} {R : Mem 64 → Prop} {mEnd : Mem 64}
    (hprvNz : prv ≠ 0#64) (hprvAl : prv.toNat % 8 = 0)
    (hprvLo : 512 ≤ prvB) (hprvMax : prvB < rtMaxObjBytes) (hprvMod : prvB % 8 = 0)
    (hcurAl : lcur.toNat % 8 = 0) (hge512 : 512 ≤ bytes) (hbyMax : bytes < rtMaxObjBytes)
    (hmEnd' : (cell64 (lcur + 8#64) nxt ⋆
      (cell64 (lcur + 16#64) (BitVec.ofNat 64 bytes) ⋆
        (cell64 (prv + 8#64) nxt ⋆
          (LcnfC0Rt.At rt { st.hdr with s_st_reused := st.hdr.s_st_reused + 1#64 } ⋆
            allocLargeMidFrame rt prv lcur nxt st prvB bytes tlRev rest R)))) mEnd) :
    ∃ st' : RtC0State, lcur.toNat % 8 = 0 ∧ st'.PreservesMeta st ∧ st'.rem ≤ st.rem ∧
      st.rem - bytes ≤ st'.rem ∧ (rtC0Inv rt st' ⋆ region lcur bytes ⋆ R) mEnd := by
  let st' : RtC0State :=
    { st with
      hdr := { st.hdr with s_st_reused := st.hdr.s_st_reused + 1#64 }
      largeNodes := tlRev.reverse ++ (prv, prvB) :: rest }
  refine ⟨st', hcurAl, by simp [st', RtC0State.PreservesMeta],
    Nat.le_refl _, Nat.sub_le _ _, ?_⟩
  have hbyLt64 : bytes < 2 ^ 64 := by unfold rtMaxObjBytes at hbyMax; omega
  have h0 : (largeFreeNode bytes lcur nxt ⋆
      ((largeSeg st'.hdr.s_large_free prv tlRev.reverse ⋆
        largeFreeNode prvB prv nxt) ⋆ largeSeg nxt 0#64 rest ⋆
        (rtCore rt st' st'.freeList st'.hdr ⋆
          smallPoolsAt st'.freeList st'.smallPools rtNumClasses ⋆
          region st'.hdr.s_cur st'.rem ⋆ R))) mEnd := by
    rw [show st'.rem = st.rem from rfl]
    dsimp only [allocLargeMidFrame] at hmEnd'
    unfold largeFreeNode rtCore; dsimp only [st']
    framecalc using hmEnd'
  have hmid : (((largeSeg st'.hdr.s_large_free prv tlRev.reverse ⋆ largeFreeNode prvB prv nxt) ⋆
      largeSeg nxt 0#64 rest) ⋆
      (region lcur bytes ⋆
        (rtCore rt st' st'.freeList st'.hdr ⋆
          smallPoolsAt st'.freeList st'.smallPools rtNumClasses ⋆
          region st'.hdr.s_cur st'.rem ⋆ R))) mEnd := by
    have h0' : (largeFreeNode bytes lcur nxt ⋆
        (((largeSeg st'.hdr.s_large_free prv tlRev.reverse ⋆ largeFreeNode prvB prv nxt) ⋆
          largeSeg nxt 0#64 rest) ⋆
          (rtCore rt st' st'.freeList st'.hdr ⋆
            smallPoolsAt st'.freeList st'.smallPools rtNumClasses ⋆
            region st'.hdr.s_cur st'.rem ⋆ R))) mEnd := by fperm h0
    have h1' : (region lcur bytes ⋆
        (((largeSeg st'.hdr.s_large_free prv tlRev.reverse ⋆ largeFreeNode prvB prv nxt) ⋆
          largeSeg nxt 0#64 rest) ⋆
          (rtCore rt st' st'.freeList st'.hdr ⋆
            smallPoolsAt st'.freeList st'.smallPools rtNumClasses ⋆
            region st'.hdr.s_cur st'.rem ⋆ R))) mEnd := by
      sep_frame h0'
      exact fun _ => largeFreeNode_to_region (by omega) (by omega)
    fperm h1'
  have hlg : (largeFreeList st'.hdr.s_large_free st'.largeNodes ⋆
      (region lcur bytes ⋆
        (rtCore rt st' st'.freeList st'.hdr ⋆
          smallPoolsAt st'.freeList st'.smallPools rtNumClasses ⋆
          region st'.hdr.s_cur st'.rem ⋆ R))) mEnd := by
    sep_frame hmid
    exact fun _ hx =>
      largeSegSplit_unlink_mid (_lcur := lcur) hprvNz hprvAl hprvLo hprvMax hprvMod (by fperm hx)
  unfold rtC0Inv; dsimp only [rtCore] at hlg
  fperm hlg

/-! ## 2. `lcnf_alloc_rem_wp` & `lcnf_alloc_wp` -/

/-- Canonical progress-aware `Γ`-parametric WP proof for `lcnf_alloc` (`lcnfAllocRemSpec`). -/
public theorem lcnf_alloc_rem_wp (Γ : Env) :
    ∀ xs m Q X, lcnfAllocRemSpec xs m Q X → Func.wp Γ lcnf_alloc_body xs m Q X := by
  rintro ⟨rt, sz, ⟨⟩⟩ m Q X ⟨st, R, hsz, hmin, hmax, havail, hm, hQ⟩
  let bytes := align8 sz.toNat
  let bytesBV : BitVec 64 := BitVec.ofNat 64 bytes
  have hcurLe : st.hdr.s_cur.toNat ≤ st.hdr.s_end.toNat := st.curLeEnd
  have hflLen : st.freeList.length = 64 := st.freeListLen
  have hbyBv : (sz + 7) &&& 18446744073709551608 = bytesBV := align8_bv_eq sz hsz
  have hclsEq : ((sz + 7) &&& 18446744073709551608) >>> 3 = BitVec.ofNat 64 (bytes / 8) :=
    align8_div8_eq sz hsz
  have hbyMod : bytes % 8 = 0 := by unfold bytes align8; omega
  have hbyLt64 : bytes < 2 ^ 64 := by dsimp [bytes]; unfold rtMaxObjBytes at hmax; omega
  have hby16 : ¬ bytesBV.toNat < 16 := by
    dsimp only [bytesBV, bytes]
    unfold rtMinObjBytes at hmin; unfold rtMaxObjBytes at hmax
    have : align8 sz.toNat < 2 ^ 64 := by unfold align8; omega
    wnf_omega
  have hbyMax : bytes < rtMaxObjBytes := hmax
  dsimp [Func.wp, lcnf_alloc_body]
  sym =>
    fsteps_nogrp
    all_goals ftactic =>
      first
        | (exfalso; unfold rtMinObjBytes align8 at hmin; c0_grind)
        | (have hbyBv' : sz + 7#64 &&& 18446744073709551608#64 = bytesBV := hbyBv
           have hclsBV : bytesBV >>> OfNat.ofNat 3 = BitVec.ofNat 64 (bytes / 8) := by
             rw [← hbyBv']; exact hclsEq
           dsimp only
           rw [hbyBv', hclsBV]
           refine wp_join_state1 (t := i64) (fun st' : RtC0State × BitVec 64 => st'.2)
             (fun (st', p) m' => p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ st'.PreservesMeta st ∧
               st'.rem ≤ st.rem ∧ st.rem - bytes ≤ st'.rem ∧
               (rtC0Inv rt st' ⋆ region p bytes ⋆ R) m') ?_ ?_
           · rintro Jret ⟨st', p⟩ m' ⟨hpNz, hpAl, hMeta, hRem, hRem2, hm'⟩
             rw [rtC0Inv_eq_hdr_rest] at hm'
             have hmF : (LcnfC0Rt.At rt st'.hdr ⋆ rtNonHdrRest rt st' ⋆
                 (region p bytes ⋆ R)) m' := by fperm hm'
             clear hm'
             sym =>
               fsteps
               ftactic =>
                 rename_i mEnd hmEnd
                 refine hQ p { st' with hdr := { st'.hdr with
                     s_st_allocs := st'.hdr.s_st_allocs + 1#64
                     s_st_bytes := bytesBV + st'.hdr.s_st_bytes
                     s_st_live := st'.hdr.s_st_live + 1#64
                     s_st_peak_live := st'.hdr.s_st_live + 1#64 } } mEnd
                   hpNz hpAl
                   (by simp only [RtC0State.PreservesMeta] at hMeta ⊢; exact hMeta) hRem hRem2 ?_
                 simp only [toRtHdrRec_set_s_st_allocs, toRtHdrRec_set_s_st_bytes,
                   toRtHdrRec_set_s_st_live, toRtHdrRec_set_s_st_peak_live,
                   BitVec.add_comm st'.hdr.s_st_bytes bytesBV] at hmEnd
                 have hmR : (rtC0Inv rt { st' with hdr := { st'.hdr with
                     s_st_allocs := st'.hdr.s_st_allocs + 1#64
                     s_st_bytes := bytesBV + st'.hdr.s_st_bytes
                     s_st_live := st'.hdr.s_st_live + 1#64
                     s_st_peak_live := st'.hdr.s_st_live + 1#64 } } ⋆
                     (region p bytes ⋆ R)) mEnd :=
                   rtC0Inv_withHdr_rec (st := st') (hm := by dsimp only; fperm hmEnd)
                 fperm hmR
               ftactic =>
                 rename_i mEnd hmEnd
                 refine hQ p { st' with hdr := { st'.hdr with
                     s_st_allocs := st'.hdr.s_st_allocs + 1#64
                     s_st_bytes := bytesBV + st'.hdr.s_st_bytes
                     s_st_live := st'.hdr.s_st_live + 1#64 } } mEnd
                   hpNz hpAl
                   (by simp only [RtC0State.PreservesMeta] at hMeta ⊢; exact hMeta) hRem hRem2 ?_
                 simp only [toRtHdrRec_set_s_st_allocs, toRtHdrRec_set_s_st_bytes,
                   toRtHdrRec_set_s_st_live,
                   BitVec.add_comm st'.hdr.s_st_bytes bytesBV] at hmEnd
                 have hmR : (rtC0Inv rt { st' with hdr := { st'.hdr with
                     s_st_allocs := st'.hdr.s_st_allocs + 1#64
                     s_st_bytes := bytesBV + st'.hdr.s_st_bytes
                     s_st_live := st'.hdr.s_st_live + 1#64 } } ⋆
                     (region p bytes ⋆ R)) mEnd :=
                   rtC0Inv_withHdr_rec (st := st') (hm := by dsimp only; fperm hmEnd)
                 fperm hmR
           · intro Jret hJret
             by_cases hsmall : bytes / 8 < 64
             · have hcls2 : 2 ≤ bytes / 8 := by dsimp [bytes]; unfold rtMinObjBytes at hmin; omega
               have hbyEq : 8 * (bytes / 8) = bytes := align8_div8_mul8 hbyMod
               have hflLt : (BitVec.ofNat 64 (bytes / 8)).toNat < st.freeList.length := by
                 rw [hflLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hsmall
               let R_fl : Mem 64 → Prop :=
                 array64 rt st.extraArgs ⋆
                 array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
                 LcnfC0Rt.At rt st.hdr ⋆ array64 st.hdr.s_work st.workBuf ⋆
                 smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
                 largeFreeList st.hdr.s_large_free st.largeNodes ⋆
                 region st.hdr.s_cur st.rem ⋆ R
               have hmFl : (array64 (rt + 33024#64) st.freeList ⋆ R_fl) m := by
                 unfold rtC0Inv at hm; dsimp only [R_fl]; fperm hm
               clear hm
               sym =>
                 fsteps_nogrp
                 all_goals ftactic =>
                   first
                     | (exfalso; c0_grind)
                     | (rename_i hmAfterFl
                        refine wp_join_group (fun (q : Tup Val [i64]) m' =>
                            ∃ st' : RtC0State, q.fst ≠ 0#64 ∧ q.fst.toNat % 8 = 0 ∧
                              st'.PreservesMeta st ∧ st'.rem ≤ st.rem ∧
                              st.rem - bytes ≤ st'.rem ∧
                              (rtC0Inv rt st' ⋆ region q.fst bytes ⋆ R) m')
                          (fun _ q m' ⟨st', h1, h2, h3, h4, h4', h5⟩ =>
                            hJret (st', q.fst) m' ⟨h1, h2, h3, h4, h4', h5⟩) ?_
                        intro Jp hJp
                        have hidxEq : (BitVec.ofNat 64 (align8 sz.toNat / 8) * 8#64).toNat / 8 =
                            bytes / 8 := by dsimp only [bytes] at hsmall ⊢; wnf_omega
                        simp only [hidxEq]
                        by_cases hpz : st.freeList[bytes / 8]'(by rw [hflLen]; exact hsmall) = 0#64
                        · rw [hpz]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              have hmPull : (smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
                                  (rtCore rt st st.freeList st.hdr ⋆
                                    largeFreeList st.hdr.s_large_free st.largeNodes ⋆
                                    region st.hdr.s_cur st.rem ⋆ R)) m := by
                                dsimp only [R_fl] at hmFl; rw [← largeFreeList_eq] at hmFl
                                unfold rtCore; fperm hmFl
                              have hpoolEmpty := smallPoolsAt_zero_empty hflLen hcls2
                                (by unfold rtNumClasses; omega) hpz hmPull
                              have hrem : bytes ≤ st.rem := by
                                rcases havail with (⟨_, hne⟩ | ⟨hge, _⟩) | hrem
                                · exact absurd hpoolEmpty hne
                                · omega
                                · exact hrem
                              have hmBump : (rtCore rt st st.freeList st.hdr ⋆
                                  smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
                                  largeFreeList st.hdr.s_large_free st.largeNodes ⋆
                                  region st.hdr.s_cur st.rem ⋆ R) m := by
                                fperm hmPull
                              exact alloc_bump_check_wp hbyMax hbyMod hrem hmBump
                                (fun p st' m' hp1 hp2 hM hR hR' hm' =>
                                  hJp (p, ()) m' ⟨st', hp1, hp2, hM, hR, hR', hm'⟩)
                        · obtain ⟨p, hpEq⟩ :
                              ∃ p, p = st.freeList[bytes / 8]'(by rw [hflLen]; exact hsmall) :=
                            ⟨_, rfl⟩
                          have hpNe : p ≠ 0#64 := hpEq ▸ hpz
                          have hmPull : (smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
                              (rtCore rt st st.freeList st.hdr ⋆
                                largeFreeList st.hdr.s_large_free st.largeNodes ⋆
                                region st.hdr.s_cur st.rem ⋆ R)) m := by
                            dsimp only [R_fl] at hmFl; rw [← largeFreeList_eq] at hmFl
                            unfold rtCore; fperm hmFl
                          obtain ⟨rest, hpcls, hpAl, hmPop⟩ :=
                            smallPoolsAt_pop hflLen hcls2 (by unfold rtNumClasses; omega)
                              (hpEq ▸ hpNe) hmPull
                          rw [← hpEq] at hmPop ⊢
                          let R_pop := allocSmallPopFrame rt p st bytes rest R
                          have hmPopF : (cell64 (p + 8#64) (listHeadPtr rest) ⋆
                              array64 (rt + 33024#64) st.freeList ⋆
                              LcnfC0Rt.At rt st.hdr ⋆ R_pop) m := by
                            dsimp only [R_pop, allocSmallPopFrame]; unfold rtCore at hmPop
                            fperm hmPop
                          clear hmFl hmAfterFl hmPull hmPop
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rename_i pk hpk _ _ mEnd hmEnd
                              subst hpk
                              simp only [toRtHdrRec_set_s_st_reused, hidxEq] at hmEnd
                              rw [← LcnfC0Rt_At_eq_RtHdrRec_At] at hmEnd
                              exact alloc_small_pop_finish hflLen hsmall hcls2 hbyEq
                                hpNe (hpEq ▸ hpAl) hmEnd)
             · have hge512 : 512 ≤ bytes := by omega
               have hmF := rtC0Inv_focus_hdr hm
               clear hm
               sym =>
                 fsteps_nogrp
                 all_goals ftactic =>
                   first
                     | (exfalso; c0_grind)
                     | (rename_i hmAfterHdr
                        refine wp_join_group (fun (xs : Tup Val [i64, i64, i64]) m' =>
                            ∃ st' : RtC0State,
                              (if xs.fst = 0#64 then
                                st' = st ∧ (∀ x ∈ st.largeNodes, x.2 ≠ bytes) ∧
                                (rtCore rt st st.freeList st.hdr ⋆
                                  smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
                                  largeFreeList st.hdr.s_large_free st.largeNodes ⋆
                                  region st.hdr.s_cur st.rem ⋆ R) m'
                              else
                                xs.fst.toNat % 8 = 0 ∧ st'.PreservesMeta st ∧ st'.rem ≤ st.rem ∧
                                st.rem - bytes ≤ st'.rem ∧
                                (rtC0Inv rt st' ⋆ region xs.fst bytes ⋆ R) m'))
                          (fun _ xs m' ⟨st', hCase⟩ => by
                            refine wp_join_group
                              (fun (xp : Tup Val [i64]) mp => ∃ st1 : RtC0State,
                                xp.fst ≠ 0#64 ∧ xp.fst.toNat % 8 = 0 ∧ st1.PreservesMeta st ∧
                                st1.rem ≤ st.rem ∧ st.rem - bytes ≤ st1.rem ∧
                                (rtC0Inv rt st1 ⋆ region xp.fst bytes ⋆ R) mp)
                              (fun _ xp mp ⟨st1, h⟩ => hJret (st1, xp.fst) mp h) ?_
                            intro Jbump hJbump
                            by_cases hx0 : xs.fst = 0#64
                            · simp only [hx0, ↓reduceIte] at hCase
                              rcases hCase with ⟨_, hNone, hm'⟩
                              have hrem : bytes ≤ st.rem := by
                                rcases havail with (⟨hlt, _⟩ | ⟨_, x, hx, heq⟩) | hrem
                                · omega
                                · exact absurd heq (hNone x hx)
                                · exact hrem
                              rw [hx0]
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact alloc_bump_check_wp hbyMax hbyMod hrem hm'
                                    (fun p st1 m1 hp1 hp2 hM hR hR' hm1 =>
                                      hJbump (p, ()) m1 ⟨st1, hp1, hp2, hM, hR, hR', hm1⟩)
                            · simp only [hx0, ↓reduceIte] at hCase
                              rcases hCase with ⟨hpAl, hM, hR, hR', hm'⟩
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact ⟨st', hx0, hpAl, hM, hR, hR', hm'⟩) ?_
                        intro Jout hJout
                        let Rest_lg : Mem 64 → Prop := rtCore rt st st.freeList st.hdr ⋆
                          smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
                          region st.hdr.s_cur st.rem ⋆ R
                        let LInv : Nat → Tup Val [i64, i64] → Mem 64 → Prop :=
                          fun n (prev, lcur, ()) ml =>
                          ∃ pfx sfx, sfx.length = n ∧ st.largeNodes = pfx ++ sfx ∧
                            (∀ x ∈ pfx, x.2 ≠ bytes) ∧
                            (largeSegSplit st.hdr.s_large_free prev lcur pfx sfx ⋆ Rest_lg) ml
                        have hmLoop : (largeFreeList st.hdr.s_large_free st.largeNodes ⋆
                            Rest_lg) m := by
                          unfold rtNonHdrRest at hmF
                          dsimp only [Rest_lg]; unfold rtCore
                          fperm hmF
                        clear hmF hmAfterHdr
                        refine wp_loop_group LInv ?_ (fun L hL =>
                          hL st.largeNodes.length (0#64, st.hdr.s_large_free, ()) m
                            ⟨[], st.largeNodes, rfl, rfl, (fun _ h => nomatch h),
                              by sep_frame hmLoop; exact fun _ => largeSegSplit_init⟩)
                        intro L n ⟨prev, lcur, ⟨⟩⟩ ml hL ⟨pfx, sfx, hlen, hnodes, hnePfx, hmem⟩
                        by_cases hlc0 : lcur = 0#64
                        · subst hlc0
                          have hsfx : sfx = [] :=
                            sep_extract_pure (fun _ => largeSegSplit_sfx_nil_of_zero) hmem
                          subst hsfx; rw [List.append_nil] at hnodes
                          have hallNe : ∀ x ∈ st.largeNodes, x.2 ≠ bytes := by
                            rw [hnodes]; exact hnePfx
                          have hraw : (largeFreeList st.hdr.s_large_free pfx ⋆ Rest_lg) ml := by
                            sep_frame hmem; exact fun _ => largeSegSplit_nil
                          rw [← hnodes] at hraw
                          have hm' : (rtCore rt st st.freeList st.hdr ⋆
                              smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
                              largeFreeList st.hdr.s_large_free st.largeNodes ⋆
                              region st.hdr.s_cur st.rem ⋆ R) ml := by
                            dsimp only [Rest_lg] at hraw; fperm hraw
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact ⟨st, by simp only [↓reduceIte]; exact ⟨trivial, hallNe, hm'⟩⟩
                        · have hnext : lcur = largeSegNext 0#64 sfx :=
                            sep_extract_pure (fun _ hsp => hsp.1) hmem
                          cases sfx with
                          | nil =>
                            simp [largeSegNext] at hnext; exact absurd hnext hlc0
                          | cons x rest =>
                            rcases x with ⟨curp, b⟩
                            dsimp only [largeSegNext] at hnext; subst hnext
                            let nxt := largeSegNext 0#64 rest
                            cases hr : pfx.reverse with
                            | nil =>
                              have hstep : ((fun m => (prev = 0#64 ∧ st.hdr.s_large_free = lcur ∧
                                  lcur ≠ 0#64 ∧ lcur.toNat % 8 = 0 ∧ 512 ≤ b ∧
                                  b < rtMaxObjBytes ∧ b % 8 = 0) ∧
                                  (largeFreeNode b lcur nxt ⋆ largeSeg nxt 0#64 rest) m) ⋆
                                  Rest_lg) ml := by
                                sep_frame hmem
                                intro _ hsp
                                rcases hsp with ⟨_, hs⟩; rw [hr] at hs
                                rcases hs with ⟨hprev0, hhdEq, _, hcurNz, hcurAl, hb512, hbMax,
                                  hbMod, hns⟩
                                exact ⟨⟨hprev0, hhdEq, hcurNz, hcurAl, hb512, hbMax, hbMod⟩, hns⟩
                              obtain ⟨⟨hprev0, hhdEq, hcurNz, hcurAl, hb512, hbMax, hbMod⟩, htmp⟩ :=
                                sep_pure_l.mp hstep
                              change ((largeFreeNode b lcur nxt ⋆ largeSeg nxt 0#64 rest) ⋆
                                Rest_lg) ml at htmp
                              subst hprev0
                              let R_hd : Mem 64 → Prop :=
                                region lcur 8 ⋆ region (lcur + 24#64) (b - 24) ⋆
                                largeSeg nxt 0#64 rest ⋆
                                array64 rt st.extraArgs ⋆
                                array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
                                array64 (rt + 33024#64) st.freeList ⋆
                                array64 st.hdr.s_work st.workBuf ⋆
                                smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
                                region st.hdr.s_cur st.rem ⋆ R
                              have hnodeMem : (cell64 (lcur + 8#64) nxt ⋆
                                  cell64 (lcur + 16#64) (BitVec.ofNat 64 b) ⋆
                                  LcnfC0Rt.At rt st.hdr ⋆ R_hd) ml := by
                                unfold largeFreeNode at htmp
                                dsimp only [Rest_lg, R_hd] at htmp ⊢; unfold rtCore at htmp
                                fperm htmp
                              clear hmem hstep htmp
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  have hbEq : b = bytes := bv64_eq_lt_max hbMax hbyMax hc
                                  subst hbEq
                                  sym =>
                                    fsteps
                                    ftactic =>
                                      rename_i mEnd hmEnd
                                      let st' : RtC0State :=
                                        { st with
                                          hdr := { st.hdr with
                                            s_large_free := nxt
                                            s_st_reused := st.hdr.s_st_reused + 1#64 }
                                          largeNodes := rest }
                                      refine ⟨st', ?_⟩
                                      simp only [hcurNz, ↓reduceIte]
                                      refine ⟨hcurAl,
                                        by simp [st', RtC0State.PreservesMeta],
                                        Nat.le_refl _, Nat.sub_le _ _, ?_⟩
                                      simp only [toRtHdrRec_set_s_large_free,
                                        toRtHdrRec_set_s_st_reused] at hmEnd
                                      have hmEnd' : (cell64 (lcur + 8#64) nxt ⋆
                                          (cell64 (lcur + 16#64) (BitVec.ofNat 64 bytes) ⋆
                                            (LcnfC0Rt.At rt st'.hdr ⋆ R_hd))) mEnd := by
                                        rw [LcnfC0Rt_At_eq_RtHdrRec_At]; exact hmEnd
                                      have h0 : (largeFreeNode bytes lcur nxt ⋆
                                          (rtCore rt st' st'.freeList st'.hdr ⋆
                                            smallPoolsAt st'.freeList st'.smallPools rtNumClasses ⋆
                                            largeFreeList st'.hdr.s_large_free st'.largeNodes ⋆
                                            region st'.hdr.s_cur st.rem ⋆ R)) mEnd := by
                                        dsimp only [R_hd] at hmEnd'
                                        unfold largeFreeNode rtCore; dsimp only [st']
                                        rw [largeFreeList_eq]
                                        fperm hmEnd'
                                      have h1 : (region lcur bytes ⋆
                                          (rtCore rt st' st'.freeList st'.hdr ⋆
                                            smallPoolsAt st'.freeList st'.smallPools rtNumClasses ⋆
                                            largeFreeList st'.hdr.s_large_free st'.largeNodes ⋆
                                            region st'.hdr.s_cur st.rem ⋆ R)) mEnd := by
                                        sep_frame h0
                                        exact fun _ =>
                                          largeFreeNode_to_region (by omega) (by omega)
                                      unfold rtC0Inv
                                      rw [show st'.rem = st.rem from rfl]
                                      fperm [rtCore] h1
                                ftactic =>
                                  have hbNe : b ≠ bytes := fun hEq => hc (hEq ▸ rfl)
                                  have hmBack : (largeSegSplit lcur lcur nxt ([] ++ [(lcur, b)])
                                      rest ⋆ Rest_lg) ml := by
                                    have hnode0 : ((largeFreeNode b lcur nxt ⋆
                                        largeSeg nxt 0#64 rest) ⋆ Rest_lg) ml := by
                                      dsimp only [R_hd] at hnodeMem
                                      unfold largeFreeNode; dsimp only [Rest_lg]; unfold rtCore
                                      fperm hnodeMem
                                    sep_frame hnode0
                                    exact fun _ hx =>
                                      largeSegSplit_step hcurNz hcurAl hb512 hbMax hbMod rfl
                                        ⟨rfl, rfl, hx⟩
                                  conv at hmBack => arg 1; arg 1; rw [← hhdEq]
                                  refine hL rest.length (lcur, nxt, ()) ml
                                    (by simp only [List.length_cons] at hlen; omega)
                                    ⟨[(lcur, b)], rest, rfl,
                                      by rw [hnodes]; simp [List.reverse_eq_nil_iff.mp hr],
                                      fun y hy => (List.mem_singleton.mp hy) ▸ hbNe,
                                      by simpa using hmBack⟩
                            | cons hdRev tlRev =>
                              rcases hdRev with ⟨prv, prvB⟩
                              obtain ⟨hprev, hprvNz, hprvAl, hprvLo, hprvMax, hprvMod,
                                  hcurNz, hcurAl, _, hbMax, _, hnodeMem, hmBack0⟩ :=
                                alloc_large_mid_split hr hmem
                              subst hprev
                              clear hmem
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  have hbEq : b = bytes := bv64_eq_lt_max hbMax hbyMax hc
                                  subst hbEq
                                  sym =>
                                    fsteps
                                    ftactic =>
                                      rename_i mEnd hmEnd
                                      simp only [toRtHdrRec_set_s_st_reused] at hmEnd
                                      rw [← LcnfC0Rt_At_eq_RtHdrRec_At] at hmEnd
                                      obtain ⟨st', hFin⟩ := alloc_large_mid_finish
                                        hprvNz hprvAl hprvLo hprvMax hprvMod hcurAl
                                        hge512 hbyMax hmEnd
                                      exact ⟨st', by simp only [hcurNz, ↓reduceIte]; exact hFin⟩
                                ftactic =>
                                  have hbNe : b ≠ bytes := fun hEq => hc (hEq ▸ rfl)
                                  refine hL rest.length (lcur, nxt, ()) ml
                                    (by simp only [List.length_cons] at hlen; omega)
                                    ⟨pfx ++ [(lcur, b)], rest, rfl,
                                      by rw [hnodes]; simp [List.append_assoc],
                                      fun y hy => (List.mem_append.mp hy).elim (hnePfx y)
                                        (fun h => (List.mem_singleton.mp h) ▸ hbNe), hmBack0⟩))

/-- Basic non-progress `Γ`-parametric WP soundness proof for `lcnf_alloc` (`lcnfAllocSpec`). -/
public theorem lcnf_alloc_wp (Γ : Env) :
    ∀ xs m Q X, lcnfAllocSpec xs m Q X → Func.wp Γ lcnf_alloc_body xs m Q X := by
  rintro ⟨rt, sz, ⟨⟩⟩ m Q X ⟨st, R, h1, h2, h3, h4, hm, hk⟩
  exact lcnf_alloc_rem_wp Γ (rt, sz, ()) m Q X
    ⟨st, R, h1, h2, h3, h4, hm, fun p st' m' hp0 hp8 hpr hle _ hm' =>
      hk p st' m' hp0 hp8 hpr hle hm'⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt
