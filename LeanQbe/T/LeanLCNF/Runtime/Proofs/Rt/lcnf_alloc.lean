/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Rt
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_alloc
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Lib.AllocCompat
import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt.L1Helpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.C0MemTactics
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtAccessors
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr
import LeanQbe.T.Logic.ProofKit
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
open LeanQbe.T.C0Step
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
open scoped LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
open scoped LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt
open scoped LeanQbe.T.FC

@[local framecalc norm] private theorem largeFreeList_norm (hd : BitVec 64)
    (ns : List (BitVec 64 × Nat)) : largeFreeList hd ns = largeSeg hd 0#64 ns := rfl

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
    refine sep_mono (fun _ hx => ?_) hmem
    change ((fun m => hd = hd ∧ emp m) ⋆ largeFreeNode b hd nxt) _
    rw [sep_pure_l, emp_sep]
    exact ⟨rfl, hx⟩
  | cons hdRev tlRev =>
    rw [hr] at hpfx
    rcases hdRev with ⟨prv, prvB⟩
    rcases hpfx with ⟨_, hnz, halp, hlop, hhip, hmodp, hmem⟩
    have hp : pfx = tlRev.reverse ++ [(prv, prvB)] := by
      rw [← List.reverse_reverse pfx, hr]; simp
    rw [← sep_assoc] at hmem
    refine sep_mono (fun _ hx => sep_mono (fun _ hy => ?_) hx) hmem
    rw [hp]
    exact largeSeg_split_snoc hnz halp hlop hhip hmodp tlRev.reverse hy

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
      rcases hs with ⟨_, _, hseg⟩
      rcases hseg with ⟨_, hnz, _⟩
      exact absurd hnext.symm hnz
    | cons _ _ =>
      rw [hr] at hs
      rcases hs with ⟨_, _, _, _, _, _, hmem⟩
      rw [sep_comm] at hmem
      exact False.elim (sep_pure_l.mp (sep_mono (P' := fun _ => False ∧ True)
        (fun _ hseg => ⟨absurd hnext.symm hseg.2.1, trivial⟩) hmem)).1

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
  exact sep_mono (fun _ hx => largeSeg_split_snoc hnz hal hlo hhi hmod revMid.reverse hx) hm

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
  dsimp only [rtCore] at hm
  iterate 4 lc_hstep
  refine wp_join_group (fun _ _ => False) (fun _ _ _ hf => False.elim hf) ?_
  intro _Js _hJs
  lc_hsteps_nogrp
  · exfalso; have := st.curLeEnd; omega
  · exfalso
    have hcur : st.hdr.s_cur.toNat ≤ st.hdr.s_end.toNat := st.curLeEnd
    unfold RtC0State.rem at hrem
    have hsub : (2 ^ 64 - st.hdr.s_cur.toNat + st.hdr.s_end.toNat) % 2 ^ 64 =
        st.hdr.s_end.toNat - st.hdr.s_cur.toNat := by
      have := st.hdr.s_end.isLt
      rw [show 2 ^ 64 - st.hdr.s_cur.toNat + st.hdr.s_end.toNat =
        2 ^ 64 + (st.hdr.s_end.toNat - st.hdr.s_cur.toNat) by omega,
        Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at hc
    omega
  · have hsum : bytes + (st.rem - bytes) ≤ 2 ^ 64 := by
      have := st.hdr.s_end.isLt
      have hcur : st.hdr.s_cur.toNat ≤ st.hdr.s_end.toNat := st.curLeEnd
      unfold RtC0State.rem at hrem ⊢
      omega
    let st1 := RtC0State.withBump st bytes hmax hrem hmod
    have hrem1 : st1.rem = st.rem - bytes := bump_rem_eq st.curLeEnd hmax hrem
    have hm1 : (rtC0Inv rt st1 ⋆ region st.hdr.s_cur bytes ⋆ R) ‹_› := by
      unfold rtC0Inv; rw [hrem1]; dsimp [st1, RtC0State.withBump, rtCore]
      unfold largeFreeList at *
      framecalc using hm
    exact hJ st.hdr.s_cur st1 _ st.curNz st.arenaAlign (by state_frame) (by omega) (by omega) hm1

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
  have hby16 : ¬ bytesBV.toNat < 16 := by
    unfold bytesBV bytes rtMinObjBytes rtMaxObjBytes at *
    have : align8 sz.toNat < 2 ^ 64 := by unfold align8; omega
    c0_bv_omega
  have hbyMax : bytes < rtMaxObjBytes := hmax
  dsimp [Func.wp, lcnf_alloc_body]
  lc_hsteps_nogrp
  · exfalso; unfold rtMinObjBytes align8 at hmin; omega
  have hbyBv' : sz + 7#64 &&& 18446744073709551608#64 = bytesBV := hbyBv
  have hclsBV : bytesBV >>> OfNat.ofNat 3 = BitVec.ofNat 64 (bytes / 8) := by
    rw [← hbyBv']; exact hclsEq
  dsimp only
  rw [hbyBv', hclsBV]
  refine wp_join_state1 (t := i64) (fun st' : RtC0State × BitVec 64 => st'.2)
    (fun (st', p) m' => p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ st'.PreservesMeta st ∧ st'.rem ≤ st.rem ∧
      st.rem - bytes ≤ st'.rem ∧ (rtC0Inv rt st' ⋆ region p bytes ⋆ R) m') ?_ ?_
  · rintro Jret ⟨st', p⟩ m' ⟨hpNz, hpAl, hMeta, hRem, hRem2, hm'⟩
    unfold rtC0Inv at hm'
    (try dsimp only [rtCore] at *)
    lc_hsteps
    · refine hQ p { st' with hdr := { st'.hdr with
          s_st_allocs := st'.hdr.s_st_allocs + 1#64
          s_st_bytes := bytesBV + st'.hdr.s_st_bytes
          s_st_live := st'.hdr.s_st_live + 1#64
          s_st_peak_live := st'.hdr.s_st_live + 1#64 } } _
        hpNz hpAl (by state_frame; all_goals exact ‹_›) hRem hRem2 ?_
      unfold rtC0Inv; exact sep_cast ‹_› (by (try unfold rtCore); ac_rfl)
    · refine hQ p { st' with hdr := { st'.hdr with
          s_st_allocs := st'.hdr.s_st_allocs + 1#64
          s_st_bytes := bytesBV + st'.hdr.s_st_bytes
          s_st_live := st'.hdr.s_st_live + 1#64 } } _
        hpNz hpAl (by state_frame; all_goals exact ‹_›) hRem hRem2 ?_
      unfold rtC0Inv; exact sep_cast ‹_› (by (try unfold rtCore); ac_rfl)
  · intro Jret hJret
    unfold rtC0Inv at hm
    have hbyLt64 : bytes < 2 ^ 64 := by dsimp [bytes]; unfold rtMaxObjBytes at hmax; omega
    by_cases hsmall : bytes / 8 < 64
    · have hcls2 : 2 ≤ bytes / 8 := by dsimp [bytes]; unfold rtMinObjBytes at hmin; omega
      have hbyEq : 8 * (bytes / 8) = bytes := align8_div8_mul8 hbyMod
      have hflLt : (BitVec.ofNat 64 (bytes / 8)).toNat < st.freeList.length := by
        rw [hflLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hsmall
      lc_hsteps_nogrp
      refine wp_join_group (fun (q : Tup Val [i64]) m' =>
          ∃ st' : RtC0State, q.fst ≠ 0#64 ∧ q.fst.toNat % 8 = 0 ∧ st'.PreservesMeta st ∧
            st'.rem ≤ st.rem ∧ st.rem - bytes ≤ st'.rem ∧
            (rtC0Inv rt st' ⋆ region q.fst bytes ⋆ R) m')
        (fun _ q m' ⟨st', h1, h2, h3, h4, h4', h5⟩ =>
          hJret (st', q.fst) m' ⟨h1, h2, h3, h4, h4', h5⟩) ?_
      intro Jp hJp
      by_cases hpz : st.freeList[bytes / 8]'(by rw [hflLen]; exact hsmall) = 0#64
      · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bytes / 8 < 2 ^ 64)]
        rw [hpz]; lc_hstep; lc_hstep
        have hmPull : (smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
            (rtCore rt st st.freeList st.hdr ⋆
              largeFreeList st.hdr.s_large_free st.largeNodes ⋆
              region st.hdr.s_cur st.rem ⋆ R)) m :=
          sep_cast hm (by (try unfold rtCore); ac_rfl)
        have hpoolEmpty :=
          smallPoolsAt_zero_empty hflLen hcls2 (by unfold rtNumClasses; omega) hpz hmPull
        have hrem : bytes ≤ st.rem := by
          rcases havail with (⟨_, hne⟩ | ⟨hge, _⟩) | hrem
          · exact absurd hpoolEmpty hne
          · omega
          · exact hrem
        exact alloc_bump_check_wp hbyMax hbyMod hrem hm
          (fun p st' m' hp1 hp2 hM hR hR' hm' =>
            hJp (p, ()) m' ⟨st', hp1, hp2, hM, hR, hR', hm'⟩)
      · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bytes / 8 < 2 ^ 64)]
        obtain ⟨p, hpEq⟩ : ∃ p, p = st.freeList[bytes / 8]'(by rw [hflLen]; exact hsmall) :=
          ⟨_, rfl⟩
        have hpNe : p ≠ 0#64 := hpEq ▸ hpz
        have hmPull : (smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
            (rtCore rt st st.freeList st.hdr ⋆ largeFreeList st.hdr.s_large_free st.largeNodes ⋆
              region st.hdr.s_cur st.rem ⋆ R)) m := sep_cast hm (by (try unfold rtCore); ac_rfl)
        obtain ⟨rest, hpcls, hpAl, hmPop⟩ :=
          smallPoolsAt_pop hflLen hcls2 (by unfold rtNumClasses; omega) (hpEq ▸ hpNe) hmPull
        rw [← hpEq] at hmPop ⊢
        dsimp only [rtCore] at hmPop
        lc_hsteps_nogrp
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
        refine hJp (p, ()) m
          ⟨st', hpNe, hpEq ▸ hpAl, by state_frame, Nat.le_refl _, Nat.sub_le _ _, ?_⟩
        have hmPre : ((smallFreeList (8 * (bytes / 8)) (listHeadPtr rest) rest ⋆
            smallPoolsExcl (bytes / 8) st.freeList st.smallPools rtNumClasses) ⋆
            (region p bytes ⋆ rtCore rt st' fl' hdr' ⋆
              largeFreeList st.hdr.s_large_free st.largeNodes ⋆
              region st.hdr.s_cur st.rem ⋆ R)) m := by
          have hbx : (BitVec.ofNat 64 (bytes / 8)).toNat = bytes / 8 :=
            Nat.mod_eq_of_lt (by omega)
          rw [hbx] at hm
          have h0 : (smallFreeNode (8 * (bytes / 8)) p (listHeadPtr rest) ⋆
              ((smallFreeList (8 * (bytes / 8)) (listHeadPtr rest) rest ⋆
                smallPoolsExcl (bytes / 8) st.freeList st.smallPools rtNumClasses) ⋆
                (rtCore rt st' fl' hdr' ⋆
                  largeFreeList st.hdr.s_large_free st.largeNodes ⋆
                  region st.hdr.s_cur st.rem ⋆ R))) m := by
            unfold smallFreeNode rtCore; dsimp only [st', fl', hdr']
            exact sep_cast hm (by ac_rfl)
          have h1 := sep_mono (P' := region p (8 * (bytes / 8)))
            (fun _ hx => smallFreeNode_to_region (by omega) (by omega) hx) h0
          rw [congrArg (region p) hbyEq] at h1
          exact sep_cast h1 (by ac_rfl)
        have hre := smallPoolsAt_pop_head (pools' := pools') (by unfold rtNumClasses; omega)
          hcls2 (list_getD_set_self st.freeList (listHeadPtr rest) 0#64
            (by rw [hflLen]; exact hsmall))
          (by dsimp [pools']; split <;> first | rfl | contradiction) rfl
          (fun i hi => list_getD_set_ne hi.symm)
          (fun i hi => by dsimp [pools']; split <;> first | contradiction | rfl) hmPre
        unfold rtC0Inv; dsimp only [st', fl', hdr']; exact sep_cast hre (by unfold rtCore; ac_rfl)
    · have hge512 : 512 ≤ bytes := by omega
      lc_hsteps_nogrp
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
              st.rem - bytes ≤ st'.rem ∧ (rtC0Inv rt st' ⋆ region xs.fst bytes ⋆ R) m'))
        (fun _ xs m' ⟨st', hCase⟩ => by
          refine wp_join_group
            (fun (xp : Tup Val [i64]) mp => ∃ st1 : RtC0State,
              xp.fst ≠ 0#64 ∧ xp.fst.toNat % 8 = 0 ∧ st1.PreservesMeta st ∧ st1.rem ≤ st.rem ∧
              st.rem - bytes ≤ st1.rem ∧ (rtC0Inv rt st1 ⋆ region xp.fst bytes ⋆ R) mp)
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
            lc_hstep; lc_hstep
            exact alloc_bump_check_wp hbyMax hbyMod hrem hm'
              (fun p st1 m1 hp1 hp2 hM hR hR' hm1 =>
                hJbump (p, ()) m1 ⟨st1, hp1, hp2, hM, hR, hR', hm1⟩)
          · simp only [hx0, ↓reduceIte] at hCase
            rcases hCase with ⟨hpAl, hM, hR, hR', hm'⟩
            lc_hsteps_nogrp
            exact hJbump (xs.fst, ()) m' ⟨st', hx0, hpAl, hM, hR, hR', hm'⟩) ?_
      · intro Jout hJout
        let Rest_lg : Mem 64 → Prop := rtCore rt st st.freeList st.hdr ⋆
          smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
          region st.hdr.s_cur st.rem ⋆ R
        let LInv : Nat → Tup Val [i64, i64] → Mem 64 → Prop := fun n (prev, lcur, ()) ml =>
          ∃ pfx sfx, sfx.length = n ∧ st.largeNodes = pfx ++ sfx ∧ (∀ x ∈ pfx, x.2 ≠ bytes) ∧
            (largeSegSplit st.hdr.s_large_free prev lcur pfx sfx ⋆ Rest_lg) ml
        have hmLoop : (largeFreeList st.hdr.s_large_free st.largeNodes ⋆ Rest_lg) m :=
          sep_cast hm (by dsimp only [Rest_lg]; (try unfold rtCore); ac_rfl)
        refine wp_loop_group LInv ?_ (fun L hL =>
          hL st.largeNodes.length (0#64, st.hdr.s_large_free, ()) m
            ⟨[], st.largeNodes, rfl, rfl, (fun _ h => nomatch h),
              sep_mono (fun _ hx => largeSegSplit_init hx) hmLoop⟩)
        intro L n ⟨prev, lcur, ⟨⟩⟩ ml hL ⟨pfx, sfx, hlen, hnodes, hnePfx, hmem⟩
        by_cases hlc0 : lcur = 0#64
        · subst hlc0
          have hsfx : sfx = [] := (sep_pure_l.mp (sep_mono (P' := fun _ => sfx = [] ∧ True)
            (fun _ hsp => ⟨largeSegSplit_sfx_nil_of_zero hsp, trivial⟩) hmem)).1
          subst hsfx; rw [List.append_nil] at hnodes
          have hallNe : ∀ x ∈ st.largeNodes, x.2 ≠ bytes := by rw [hnodes]; exact hnePfx
          have hraw : (largeFreeList st.hdr.s_large_free pfx ⋆ Rest_lg) ml :=
            sep_mono (fun _ hsp => largeSegSplit_nil hsp) hmem
          rw [← hnodes] at hraw
          have hm' : (rtCore rt st st.freeList st.hdr ⋆
              smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
              largeFreeList st.hdr.s_large_free st.largeNodes ⋆
              region st.hdr.s_cur st.rem ⋆ R) ml :=
            sep_cast hraw (by dsimp only [Rest_lg]; (try unfold rtCore); ac_rfl)
          lc_hsteps_nogrp
          exact hJout (0#64, prev, 0#64, ()) _
            ⟨st, by simp only [↓reduceIte]; exact ⟨trivial, hallNe, by simpa using hm'⟩⟩
        · have hnext : lcur = largeSegNext 0#64 sfx :=
            (sep_pure_l.mp (sep_mono (P' := fun _ => lcur = largeSegNext 0#64 sfx ∧ True)
              (fun _ hsp => ⟨hsp.1, trivial⟩) hmem)).1
          cases sfx with
          | nil =>
            simp [largeSegNext] at hnext; exact absurd hnext hlc0
          | cons x rest =>
            rcases x with ⟨curp, b⟩
            dsimp only [largeSegNext] at hnext; subst hnext
            let nxt := largeSegNext 0#64 rest
            cases hr : pfx.reverse with
            | nil =>
              have hstep : ((fun m => (prev = 0#64 ∧ st.hdr.s_large_free = lcur ∧ lcur ≠ 0#64 ∧
                  lcur.toNat % 8 = 0 ∧ 512 ≤ b ∧ b < rtMaxObjBytes ∧ b % 8 = 0) ∧
                  (largeFreeNode b lcur nxt ⋆ largeSeg nxt 0#64 rest) m) ⋆ Rest_lg) ml :=
                sep_mono (fun _ hsp => by
                  rcases hsp with ⟨_, hs⟩; rw [hr] at hs
                  rcases hs with ⟨hprev0, hhdEq, _, hcurNz, hcurAl, hb512, hbMax, hbMod, hns⟩
                  exact ⟨⟨hprev0, hhdEq, hcurNz, hcurAl, hb512, hbMax, hbMod⟩, hns⟩) hmem
              obtain ⟨⟨hprev0, hhdEq, hcurNz, hcurAl, hb512, hbMax, hbMod⟩, htmp⟩ :=
                sep_pure_l.mp hstep
              change ((largeFreeNode b lcur nxt ⋆ largeSeg nxt 0#64 rest) ⋆ Rest_lg) ml at htmp
              rw [hprev0] at *
              have hnodeMem : (cell64 (lcur + 8#64) nxt ⋆
                  cell64 (lcur + 16#64) (BitVec.ofNat 64 b) ⋆ region lcur 8 ⋆
                  region (lcur + 24#64) (b - 24) ⋆ largeSeg nxt 0#64 rest ⋆ Rest_lg) ml := by
                unfold largeFreeNode at htmp; exact sep_cast htmp (by ac_rfl)
              lc_hsteps_nogrp
              · have hbEq : b = bytes := bv64_eq_lt_max hbMax hbyMax ‹_›
                subst hbEq; dsimp only [Rest_lg] at *; (try dsimp only [rtCore] at *); lc_hsteps
                let st' : RtC0State :=
                  { st with
                    hdr := { st.hdr with
                      s_large_free := nxt
                      s_st_reused := st.hdr.s_st_reused + 1#64 }
                    largeNodes := rest }
                refine hJout (lcur, 0#64, lcur, ()) _ ⟨st', ?_⟩
                simp only [hcurNz, ↓reduceIte]
                refine ⟨hcurAl, by state_frame, Nat.le_refl _, Nat.sub_le _ _, ?_⟩
                unfold rtC0Inv largeFreeList
                rw [show st'.rem = st.rem from rfl]
                have h0 : (largeFreeNode bytes lcur nxt ⋆
                    (rtCore rt st' st'.freeList st'.hdr ⋆
                      smallPoolsAt st'.freeList st'.smallPools rtNumClasses ⋆
                      largeSeg st'.hdr.s_large_free 0#64 st'.largeNodes ⋆
                      region st'.hdr.s_cur st.rem ⋆ R)) ‹_› := by
                  unfold largeFreeNode rtCore; dsimp only [st', Rest_lg] at *
                  exact sep_cast hm (by ac_rfl)
                have h1 := sep_mono (P' := region lcur bytes)
                  (fun _ hx => largeFreeNode_to_region (by omega) (by omega) hx) h0
                exact sep_cast h1 (by unfold rtCore; ac_rfl)
              · have hbNe : b ≠ bytes := fun hEq => ‹BitVec.ofNat 64 b ≠ bytesBV› (hEq ▸ rfl)
                have hmBack : (largeSegSplit lcur lcur nxt ([] ++ [(lcur, b)]) rest ⋆ Rest_lg)
                    ml := by
                  have hnode0 : ((largeFreeNode b lcur nxt ⋆ largeSeg nxt 0#64 rest) ⋆
                      Rest_lg) ml := by
                    unfold largeFreeNode; exact sep_cast hnodeMem (by ac_rfl)
                  exact sep_mono (P' := largeSegSplit lcur lcur nxt ([] ++ [(lcur, b)]) rest)
                    (fun _ hx => largeSegSplit_step hcurNz hcurAl hb512 hbMax hbMod rfl
                      ⟨rfl, rfl, hx⟩) hnode0
                conv at hmBack => arg 1; arg 1; rw [← hhdEq]
                refine hL rest.length (lcur, nxt, ()) _
                  (by simp only [List.length_cons] at hlen; omega)
                  ⟨[(lcur, b)], rest, rfl, by rw [hnodes]; simp [List.reverse_eq_nil_iff.mp hr],
                    fun y hy => (List.mem_singleton.mp hy) ▸ hbNe, by simpa using hmBack⟩
            | cons hdRev tlRev =>
              rcases hdRev with ⟨prv, prvB⟩
              have hstep : ((fun m => (prev = prv ∧ prv ≠ 0#64 ∧ prv.toNat % 8 = 0 ∧
                  512 ≤ prvB ∧ prvB < rtMaxObjBytes ∧ prvB % 8 = 0 ∧ lcur ≠ 0#64 ∧
                  lcur.toNat % 8 = 0 ∧ 512 ≤ b ∧ b < rtMaxObjBytes ∧ b % 8 = 0) ∧
                  ((largeSeg st.hdr.s_large_free prv tlRev.reverse ⋆
                    largeFreeNode prvB prv lcur) ⋆
                    (largeFreeNode b lcur nxt ⋆ largeSeg nxt 0#64 rest)) m) ⋆ Rest_lg) ml :=
                sep_mono (fun m0 hsp => by
                  rcases hsp with ⟨_, hs⟩; rw [hr] at hs
                  rcases hs with ⟨hprev, hprvNz, hprvAl, hprvLo, hprvMax, hprvMod, hseg2⟩
                  have hsub : ((fun m => (lcur ≠ 0#64 ∧ lcur.toNat % 8 = 0 ∧ 512 ≤ b ∧
                      b < rtMaxObjBytes ∧ b % 8 = 0) ∧
                      (largeFreeNode b lcur nxt ⋆ largeSeg nxt 0#64 rest) m) ⋆
                      (largeSeg st.hdr.s_large_free prv tlRev.reverse ⋆
                        largeFreeNode prvB prv lcur)) m0 := by
                    rw [sep_comm] at hseg2
                    exact sep_mono (fun _ hns => by
                      rcases hns with ⟨_, hcurNz, hcurAl, hb512, hbMax, hbMod, hns'⟩
                      exact ⟨⟨hcurNz, hcurAl, hb512, hbMax, hbMod⟩, hns'⟩) hseg2
                  obtain ⟨⟨hcurNz, hcurAl, hb512, hbMax, hbMod⟩, hseg3⟩ := sep_pure_l.mp hsub
                  change ((largeFreeNode b lcur nxt ⋆ largeSeg nxt 0#64 rest) ⋆
                    (largeSeg st.hdr.s_large_free prv tlRev.reverse ⋆
                      largeFreeNode prvB prv lcur)) m0 at hseg3
                  exact ⟨⟨hprev, hprvNz, hprvAl, hprvLo, hprvMax, hprvMod,
                    hcurNz, hcurAl, hb512, hbMax, hbMod⟩, sep_cast hseg3 (by ac_rfl)⟩) hmem
              obtain ⟨⟨hprev, hprvNz, hprvAl, hprvLo, hprvMax, hprvMod,
                  hcurNz, hcurAl, hb512, hbMax, hbMod⟩, hsplit0⟩ := sep_pure_l.mp hstep
              change (((largeSeg st.hdr.s_large_free prv tlRev.reverse ⋆
                largeFreeNode prvB prv lcur) ⋆
                (largeFreeNode b lcur nxt ⋆ largeSeg nxt 0#64 rest)) ⋆ Rest_lg) ml at hsplit0
              rw [hprev] at *
              have hnodeMem : (cell64 (lcur + 8#64) nxt ⋆
                  cell64 (lcur + 16#64) (BitVec.ofNat 64 b) ⋆
                  cell64 (prv + 8#64) lcur ⋆ largeSeg st.hdr.s_large_free prv tlRev.reverse ⋆
                  region prv 8 ⋆ cell64 (prv + 16#64) (BitVec.ofNat 64 prvB) ⋆
                  region (prv + 24#64) (prvB - 24) ⋆ region lcur 8 ⋆
                  region (lcur + 24#64) (b - 24) ⋆ largeSeg nxt 0#64 rest ⋆ Rest_lg) ml := by
                unfold largeFreeNode at hsplit0; framecalc using hsplit0
              lc_hsteps_nogrp
              · have hbEq : b = bytes := bv64_eq_lt_max hbMax hbyMax ‹_›
                subst hbEq; dsimp only [Rest_lg] at *; (try dsimp only [rtCore] at *); lc_hsteps
                let st' : RtC0State :=
                  { st with
                    hdr := { st.hdr with s_st_reused := st.hdr.s_st_reused + 1#64 }
                    largeNodes := tlRev.reverse ++ (prv, prvB) :: rest }
                refine hJout (lcur, prv, lcur, ()) _ ⟨st', ?_⟩
                simp only [hcurNz, ↓reduceIte]
                refine ⟨hcurAl, by state_frame, Nat.le_refl _, Nat.sub_le _ _, ?_⟩
                have h0 : (largeFreeNode bytes lcur nxt ⋆
                    ((largeSeg st'.hdr.s_large_free prv tlRev.reverse ⋆
                      largeFreeNode prvB prv nxt) ⋆ largeSeg nxt 0#64 rest ⋆
                      (rtCore rt st' st'.freeList st'.hdr ⋆
                        smallPoolsAt st'.freeList st'.smallPools rtNumClasses ⋆
                        region st'.hdr.s_cur st'.rem ⋆ R))) ‹_› := by
                  rw [show st'.rem = st.rem from rfl]
                  unfold largeFreeNode rtCore; dsimp only [st', Rest_lg] at *
                  framecalc using hm
                have hmid : ((largeSeg st'.hdr.s_large_free prv tlRev.reverse ⋆
                    largeFreeNode prvB prv nxt) ⋆ largeSeg nxt 0#64 rest ⋆ region lcur bytes ⋆
                    (rtCore rt st' st'.freeList st'.hdr ⋆
                      smallPoolsAt st'.freeList st'.smallPools rtNumClasses ⋆
                      region st'.hdr.s_cur st'.rem ⋆ R)) ‹_› :=
                  sep_cast (sep_mono (P' := region lcur bytes)
                    (fun _ hx => largeFreeNode_to_region (by omega) (by omega) hx) h0) (by ac_rfl)
                unfold rtC0Inv largeFreeList
                have hlg : ((largeSeg st'.hdr.s_large_free 0#64 st'.largeNodes ⋆
                    region lcur bytes) ⋆
                    (rtCore rt st' st'.freeList st'.hdr ⋆
                      smallPoolsAt st'.freeList st'.smallPools rtNumClasses ⋆
                      region st'.hdr.s_cur st'.rem ⋆ R)) ‹_› :=
                  sep_mono (fun _ hx => sep_mono
                    (fun _ hy => largeSegSplit_unlink_mid (_lcur := lcur) hprvNz hprvAl hprvLo
                      hprvMax hprvMod hy) hx) hmid
                dsimp only [rtCore] at hlg
                framecalc using hlg
              · have hbNe : b ≠ bytes := fun hEq => ‹BitVec.ofNat 64 b ≠ bytesBV› (hEq ▸ rfl)
                have hmBack : (largeSegSplit st.hdr.s_large_free lcur nxt (pfx ++ [(lcur, b)])
                    rest ⋆ Rest_lg) ml := by
                  refine sep_mono (fun _ hx => ?_) hsplit0
                  exact largeSegSplit_step (prev := prv) hcurNz hcurAl hb512 hbMax hbMod rfl
                    (hr ▸ ⟨rfl, hprvNz, hprvAl, hprvLo, hprvMax, hprvMod, hx⟩)
                refine hL rest.length (lcur, nxt, ()) _
                  (by simp only [List.length_cons] at hlen; omega)
                  ⟨pfx ++ [(lcur, b)], rest, rfl, by rw [hnodes]; simp [List.append_assoc],
                    fun y hy => (List.mem_append.mp hy).elim (hnePfx y)
                      (fun h => (List.mem_singleton.mp h) ▸ hbNe), hmBack⟩

/-- Basic non-progress `Γ`-parametric WP soundness proof for `lcnf_alloc` (`lcnfAllocSpec`). -/
public theorem lcnf_alloc_wp (Γ : Env) :
    ∀ xs m Q X, lcnfAllocSpec xs m Q X → Func.wp Γ lcnf_alloc_body xs m Q X :=
  fun xs m Q X h => lcnf_alloc_rem_wp Γ xs m Q X (lcnfAllocSpec_to_rem h)

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt
