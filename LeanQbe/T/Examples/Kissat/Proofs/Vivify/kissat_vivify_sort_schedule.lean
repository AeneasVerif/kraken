/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SortHelpers
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_schedule
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_vivify_sort_schedule`
(`Proofs.Vivify.kissat_vivify_sort_schedule`)

`set_option framecalc.check true`, `set_option framecalc.canonAddr true`,
zero `public section`, zero `Proof.*` imports, zero `FullMem`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify

/-- Opaque wrapper around the `red_refs` membership quantifier so `grind` does
not E-match over `∀ k < bn` during `fsteps_nogrp`. -/
private def SchedRrInv (ar : List (BitVec 32)) (al bn : Nat) (rr : List (BitVec 32)) : Prop :=
  ∀ k < bn, (rr[k]?.getD 0#32).toNat ∈ arenaClauseRefs ar al

private theorem sched_rr_get {ar : List (BitVec 32)} {al bn k : Nat} {rr : List (BitVec 32)}
    (hk : k < bn) (hkl : k < rr.length) (h : SchedRrInv ar al bn rr) :
    (rr[k]'hkl).toNat ∈ arenaClauseRefs ar al :=
  viv_rr_get_mem hk hkl h

private theorem sched_rr_set {ar : List (BitVec 32)} {al bn idx : Nat} {rr : List (BitVec 32)}
    {v : BitVec 32} (h : SchedRrInv ar al bn rr) (hidx : idx < rr.length)
    (hv : v.toNat ∈ arenaClauseRefs ar al) :
    SchedRrInv ar al bn (rr.set idx v) :=
  viv_rr_set_mem h hidx hv

private theorem sched_rr_swap {ar : List (BitVec 32)} {al bn i j : Nat} {rr : List (BitVec 32)}
    (hi : i < bn) (hj : j < bn) (hil : i < rr.length) (hjl : j < rr.length)
    (h : SchedRrInv ar al bn rr) :
    SchedRrInv ar al bn ((rr.set i (rr[j]'hjl)).set j (rr[i]'hil)) :=
  viv_rr_swap_mem hi hj hil hjl h

private theorem sched_rr_take {ar : List (BitVec 32)} {al bn : Nat} {rr : List (BitVec 32)}
    (h : SchedRrInv ar al bn rr) : SchedRrInv ar al bn (rr.take bn) :=
  viv_rr_take_mem h

private theorem sched_rr_append {ar : List (BitVec 32)} {al bn : Nat}
    {rrLo rrHi : List (BitVec 32)} (hlo : rrLo.length = bn) (h : SchedRrInv ar al bn rrLo) :
    SchedRrInv ar al bn (rrLo ++ rrHi) :=
  viv_rr_append_mem hlo h

private abbrev SchedMem (h : FullHdr) (hp kPtr : BitVec 64)
    (ar cnt rrLo ks : List (BitVec 32)) (Rrest : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.tarjan_reach cnt ⋆
    array (t := i32) h.red_refs rrLo ⋆ array (t := i32) kPtr ks ⋆ Rrest) m

private abbrev SchedPartMem (h : FullHdr) (hp : BitVec 64)
    (ar rr cnt scr : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.red_refs rr ⋆
    array (t := i32) h.tarjan_reach cnt ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m

private abbrev SchedPartInv (h : FullHdr) (hp bn : BitVec 64)
    (ar cnt scr : List (BitVec 32)) (R : Mem 64 → Prop) :
    BitVec 64 × BitVec 64 × List (BitVec 32) → Mem 64 → Prop :=
  fun (lo, hi, rr) mp =>
    lo.toNat ≤ bn.toNat ∧ hi.toNat < bn.toNat ∧ rr.length = h.red_cap.toNat ∧
    SchedRrInv ar h.arena_len.toNat bn.toNat rr ∧
    SchedPartMem h hp ar rr cnt scr R mp

private abbrev SchedSt := BitVec 64 × List (BitVec 32) × List (BitVec 32)

private abbrev SchedLoopInv (h : FullHdr) (hp kPtr bn : BitVec 64)
    (ar cnt : List (BitVec 32)) (rrLoLen keysLen : Nat) (Rrest : Mem 64 → Prop) :
    SchedSt → Mem 64 → Prop :=
  fun (idx, rr, ks) mp =>
    idx.toNat ≤ bn.toNat ∧ rr.length = rrLoLen ∧ ks.length = keysLen ∧
    SchedRrInv ar h.arena_len.toNat bn.toNat rr ∧
    SchedMem h hp kPtr ar cnt rr ks Rrest mp

private abbrev SchedSjInv (h : FullHdr) (hp kPtr bn si : BitVec 64)
    (ar cnt : List (BitVec 32)) (rrLoLen keysLen : Nat) (Rrest : Mem 64 → Prop) :
    SchedSt → Mem 64 → Prop :=
  fun (sj, rrJ, ksJ) mj =>
    sj.toNat ≤ si.toNat ∧ rrJ.length = rrLoLen ∧ ksJ.length = keysLen ∧
    SchedRrInv ar h.arena_len.toNat bn.toNat rrJ ∧ SchedMem h hp kPtr ar cnt rrJ ksJ Rrest mj

private abbrev SchedBrkInv (h : FullHdr) (hp kPtr bn : BitVec 64)
    (ar cnt : List (BitVec 32)) (rrLoLen keysLen : Nat) (Rrest : Mem 64 → Prop) :
    SchedSt → Mem 64 → Prop :=
  fun (sjF, rrF, ksF) mf =>
    sjF.toNat < bn.toNat ∧ rrF.length = rrLoLen ∧ ksF.length = keysLen ∧
    SchedRrInv ar h.arena_len.toNat bn.toNat rrF ∧ SchedMem h hp kPtr ar cnt rrF ksF Rrest mf

private abbrev SchedKeyInv (h : FullHdr) (bn : BitVec 64) (m : Mem 64) :
    BitVec 64 × Bool → Mem 64 → Prop :=
  fun (kPtr, useRr) mk =>
    mk = m ∧
    (useRr = true → bn.toNat ≤ h.red_cap.toNat / 2 ∧ kPtr = h.red_refs + bn * 4#64) ∧
    (useRr = false → bn.toNat ≤ h.scratch_cap.toNat ∧ kPtr = h.scratch_buf)

private abbrev SchedFillInv (h : FullHdr) (hp kPtr bn : BitVec 64) (ar cnt rrLo0 : List (BitVec 32))
    (keysLen : Nat) (Rrest : Mem 64 → Prop) : BitVec 64 × List (BitVec 32) → Mem 64 → Prop :=
  fun (bi, keys) mbi =>
    bi.toNat ≤ bn.toNat ∧ keys.length = keysLen ∧
    SchedMem h hp kPtr ar cnt rrLo0 keys Rrest mbi

private abbrev SchedSiInv (h : FullHdr) (hp kPtr bn gp : BitVec 64) (ar cnt : List (BitVec 32))
    (rrLoLen keysLen : Nat) (Rrest : Mem 64 → Prop) : SchedSt → Mem 64 → Prop :=
  fun (si, rrS, ksS) ms =>
    gp.toNat ≤ si.toNat ∧ SchedLoopInv h hp kPtr bn ar cnt rrLoLen keysLen Rrest (si, rrS, ksS) ms

private abbrev SchedPartStepInv (h : FullHdr) (hp bn lo hi : BitVec 64)
    (ar cnt scr : List (BitVec 32)) (R : Mem 64 → Prop) :
    BitVec 64 × BitVec 64 × List (BitVec 32) → Mem 64 → Prop :=
  fun (lo', hi', rr') m2 =>
    hi'.toNat - lo'.toNat < hi.toNat - lo.toNat ∧
    SchedPartInv h hp bn ar cnt scr R (lo', hi', rr') m2

private theorem sched_tarjan_wp {Γ : Env} {Q : Post []} {X : XPost}
    {cntPtr nlits : BitVec 64} {cnt : List (BitVec 32)}
    {R : Mem 64 → Prop} {mi : Mem 64} (x : BitVec 32)
    (hcnt : nlits.toNat ≤ cnt.length)
    (J : Cont [i32]) (hJ : ∀ v : BitVec 32, J (v, ()) mi)
    (hm : (array (t := i32) cntPtr cnt ⋆ R) mi) :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (.var x, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool (by decide),
            args := (.var p.1, .var nlits, ()) } fun p =>
        Expr.jnz (.var p.1)
          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (.var x, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (.var p.1, .imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (.var cntPtr, .var p.1, ()) } fun p =>
            Expr.load i32 (.var p.1) fun ld => Expr.jump J (.var ld, ()))
          (Expr.jump J (.imm 0, ()))) mi := by
  have hx_lt : x.toNat < 2 ^ 32 := x.isLt
  sym => fsteps_nogrp

private theorem sched_setup_keys {h : FullHdr} {hp kPtr bn : BitVec 64}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    {useRr : Bool}
    (hrr_len : vs.red_refs.length = h.red_cap.toNat)
    (hsc_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hbn_le : bn.toNat ≤ h.red_cap.toNat)
    (hmem : SchedRrInv vs.arena h.arena_len.toNat bn.toNat vs.red_refs)
    (huT : useRr = true → bn.toNat ≤ h.red_cap.toNat / 2 ∧ kPtr = h.red_refs + bn * 4#64)
    (huF : useRr = false → bn.toNat ≤ h.scratch_cap.toNat ∧ kPtr = h.scratch_buf)
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.red_refs vs.red_refs ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf) ⋆ R) m)
    (hQ : ∀ (rr' scr' : List (BitVec 32)) (m' : Mem 64),
      rr'.length = h.red_cap.toNat → scr'.length = h.scratch_cap.toNat →
      (∀ k < bn.toNat, (rr'[k]?.getD 0#32).toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.red_refs rr' ⋆
        array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
        array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q () m') :
    ∃ (rrLo0 keys0 : List (BitVec 32)) (keysLen rrLoLen : Nat) (Rrest : Mem 64 → Prop),
      rrLo0.length = rrLoLen ∧ keys0.length = keysLen ∧
      bn.toNat ≤ keysLen ∧ bn.toNat ≤ rrLoLen ∧
      SchedRrInv vs.arena h.arena_len.toNat bn.toNat rrLo0 ∧
      SchedMem h hp kPtr vs.arena vs.tarjan_reach rrLo0 keys0 Rrest m ∧
      (∀ rrG ksG mg', rrG.length = rrLoLen → ksG.length = keysLen →
        SchedRrInv vs.arena h.arena_len.toNat bn.toNat rrG →
        SchedMem h hp kPtr vs.arena vs.tarjan_reach rrG ksG Rrest mg' → Q () mg') := by
  cases useRr
  · refine ⟨vs.red_refs, vs.scratch_buf, h.scratch_cap.toNat, h.red_cap.toNat, R,
      hrr_len, hsc_len, (huF rfl).1, hbn_le, hmem, ?_, ?_⟩
    · dsimp only [SchedMem]; rw [(huF rfl).2]; framecalc
    · intro rrG ksG mg' hrrG hksG hmemG hmG
      refine hQ rrG ksG mg' hrrG hksG hmemG ?_
      dsimp only [SchedMem] at hmG; rw [(huF rfl).2] at hmG; framecalc
  · have hmul : BitVec.ofNat 64 (4 * bn.toNat) = bn * 4#64 := by grind (instances := 0)
    have hsp := viv_array_i32_split_at h.red_refs vs.red_refs bn.toNat (by omega)
    refine ⟨vs.red_refs.take bn.toNat, vs.red_refs.drop bn.toNat,
      h.red_cap.toNat - bn.toNat, bn.toNat,
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R,
      by simp [hrr_len]; omega, by simp [hrr_len],
      by have := (huT rfl).1; omega, Nat.le_refl _, sched_rr_take hmem, ?_, ?_⟩
    · dsimp only [SchedMem]; rw [(huT rfl).2, ← hmul]; rw [hsp] at hm; framecalc
    · intro rrG ksG mg' hrrG hksG hmemG hmG
      have hjoin := viv_array_i32_join h.red_refs rrG ksG
      have hmul' : BitVec.ofNat 64 (4 * rrG.length) = bn * 4#64 := by rw [hrrG]; exact hmul
      refine hQ (rrG ++ ksG) vs.scratch_buf mg' (by simp [hrrG, hksG]; omega) hsc_len
        (sched_rr_append hrrG hmemG) ?_
      dsimp only [SchedMem] at hmG; rw [(huT rfl).2, ← hmul'] at hmG; rw [← hjoin]; framecalc

private abbrev qL {ts rs : List Ty} (op : OpCode ts rs) (args : Tup (Arg Val) ts)
    (k : Tup Val rs → Expr Val Cont []) : Expr Val Cont [] :=
  Expr.let_ { sig := ts, code := op, args := args } k

private abbrev qA64 (a b : Arg Val i64) := qL (OpCode.add i64) (a, b, ())
private abbrev qS64 (a b : Arg Val i64) := qL (OpCode.sub i64) (a, b, ())
private abbrev qM64 (a b : Arg Val i64) := qL (OpCode.mul i64) (a, b, ())
private abbrev qA32 (a b : Arg Val i32) := qL (OpCode.add i32) (a, b, ())
private abbrev qZ32 (a : Arg Val i32) := qL (OpCode.zext 32 64) (a, ())
private abbrev qAnd32 (a b : Arg Val i32) := qL (OpCode.and i32) (a, b, ())
private abbrev qC64 (c : CmpOp) (a b : Arg Val i64) :=
  qL (OpCode.cmp c i64 Ty.bool rfl) (a, b, ())
private abbrev qC32 (c : CmpOp) (a b : Arg Val i32) :=
  qL (OpCode.cmp c i32 Ty.bool rfl) (a, b, ())

private abbrev schedPartAst (h : FullHdr) (bn : BitVec 64) : Expr Val Cont [] :=
  Expr.group (sig := [[i64, i64]])
    (fun Js => Blocks.cons (fun p =>
      qC64 .ult (.var p.1) (.var p.2.1) fun p1 => Expr.jnz (.var p1.1)
        (qM64 (.var p.1) (.imm 4) fun p2 =>
        qA64 (.var h.red_refs) (.var p2.1) fun p3 => Expr.load i32 (.var p3.1) fun ld =>
        Expr.group (sig := [[i64, i64]])
          (fun _ => Blocks.cons (fun p => Expr.jump Js.1 (.var p.1, .var p.2.1, ())) Blocks.nil)
          fun Js =>
          qZ32 (.var ld) fun p4 => qM64 (.var p4.1) (.imm 4) fun p5 =>
          qA64 (.var h.arena) (.var p5.1) fun p6 => Expr.load i32 (.var p6.1) fun ld1 =>
          qAnd32 (.var ld1) (.imm 1048576) fun p7 =>
          qC32 .eq (.var p7.1) (.imm 0) fun p8 => Expr.jnz (.var p8.1)
            (qA64 (.var p.1) (.imm 1) fun p9 => Expr.jump Js.1 (.var p9.1, .var p.2.1, ()))
            (qM64 (.var p.2.1) (.imm 4) fun p9 =>
            qA64 (.var h.red_refs) (.var p9.1) fun p10 => Expr.load i32 (.var p10.1) fun ld2 =>
            Expr.group (sig := [[i64, i64]])
              (fun _ => Blocks.cons (fun p => Expr.jump Js.1 (.var p.1, .var p.2.1, ()))
                Blocks.nil)
              fun Js =>
              qZ32 (.var ld2) fun p11 => qM64 (.var p11.1) (.imm 4) fun p12 =>
              qA64 (.var h.arena) (.var p12.1) fun p13 => Expr.load i32 (.var p13.1) fun ld3 =>
              qAnd32 (.var ld3) (.imm 1048576) fun p14 =>
              qC32 .ne (.var p14.1) (.imm 0) fun p15 => Expr.jnz (.var p15.1)
                (qS64 (.var p.2.1) (.imm 1) fun p16 => Expr.jump Js.1 (.var p.1, .var p16.1, ()))
                (qM64 (.var p.1) (.imm 4) fun p16 =>
                qA64 (.var h.red_refs) (.var p16.1) fun p17 => Expr.store (.var ld2) (.var p17.1)
                  (qM64 (.var p.2.1) (.imm 4) fun p18 =>
                  qA64 (.var h.red_refs) (.var p18.1) fun p19 => Expr.store (.var ld) (.var p19.1)
                    (qA64 (.var p.1) (.imm 1) fun p20 =>
                    qS64 (.var p.2.1) (.imm 1) fun p21 =>
                    Expr.jump Js.1 (.var p20.1, .var p21.1, ()))))))
        (Expr.ret ()))
      Blocks.nil)
    fun Js => Expr.jump Js.1 ((.imm 0 : Arg Val i64), (.var (bn - 1#64) : Arg Val i64), ())

private theorem sched_part_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {hp bn : BitVec 64}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hac_bd : h.arena_cap.toNat < 2 * 2 ^ 28)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hbn_le : bn.toNat ≤ h.red_cap.toNat) (hbn_gt1 : 1 < bn.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hrr_len : vs.red_refs.length = h.red_cap.toNat)
    (hsc_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hmem : SchedRrInv vs.arena h.arena_len.toNat bn.toNat vs.red_refs)
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.red_refs vs.red_refs ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf) ⋆ R) m)
    (hQ : ∀ (rr' scr' : List (BitVec 32)) (m' : Mem 64),
      rr'.length = h.red_cap.toNat → scr'.length = h.scratch_cap.toNat →
      (∀ k < bn.toNat, (rr'[k]?.getD 0#32).toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) →
      (Eq (h.At hp) ⋆ (array (t := i32) h.arena vs.arena ⋆
        array (t := i32) h.red_refs rr' ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
        array (t := i32) h.scratch_buf scr') ⋆ R) m' → Q () m') :
    wp Γ Q X (schedPartAst h bn) m := by
  refine wp_while_state (α := BitVec 64 × BitVec 64 × List (BitVec 32))
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.1.toNat - s.1.toNat)
    (SchedPartInv h hp bn vs.arena vs.tarjan_reach vs.scratch_buf R) ?_ ?_
  · intro _ hLp
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hLp (0#64, bn - 1#64, vs.red_refs) m
          ⟨Nat.zero_le _, by grind (instances := 0), hrr_len, hmem, by framecalc⟩
  · rintro _ ⟨lo, hi, rr⟩ mp ⟨hlo_le, hhi_lt, hrr_l, hmem_p, hm_p⟩ hLp
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hlo_hi : lo.toNat < hi.toNat := by grind (instances := 0)
          have hlcr_mem := sched_rr_get (k := lo.toNat) (by omega) (by omega) hmem_p
          have hlcr_bd := viv_sort_cref_bounds ha (by omega) (by unfold dimacsBound; omega) hlcr_mem
          have hlcr_lt : (rr[lo.toNat]'(by omega)).toNat < vs.arena.length := hlcr_bd.2.2.1
          let PInv := SchedPartStepInv h hp bn lo hi vs.arena vs.tarjan_reach vs.scratch_buf R
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state (ts := [i64, i64])
                (α := BitVec 64 × BitVec 64 × List (BitVec 32))
                (fun s => (s.1, s.2.1, ())) PInv ?_ ?_
              · rintro _ ⟨lo', hi', rr'⟩ m2 ⟨hdec, hS2⟩
                rw [Blocks.get_here]; dsimp only
                exact hLp (lo', hi', rr') m2 hdec hS2
              · intro _ hJ2
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hlo1 : (lo + 1#64).toNat = lo.toNat + 1 := by grind (instances := 0)
                      exact hJ2 (lo + 1#64, hi, rr) mp
                        ⟨by omega, by omega, hhi_lt, hrr_l, hmem_p, hm_p⟩
                  · ftactic =>
                      have hhcr_mem := sched_rr_get hhi_lt (by omega) hmem_p
                      have hhcr_bd := viv_sort_cref_bounds ha (by omega)
                        (by unfold dimacsBound; omega) hhcr_mem
                      have hhcr_lt : (rr[hi.toNat]'(by omega)).toNat < vs.arena.length :=
                        hhcr_bd.2.2.1
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_state (ts := [i64, i64])
                            (α := BitVec 64 × BitVec 64 × List (BitVec 32))
                            (fun s => (s.1, s.2.1, ())) PInv ?_ ?_
                          · rintro _ ⟨lo', hi', rr'⟩ m3 hS3
                            rw [Blocks.get_here]; dsimp only
                            exact hJ2 (lo', hi', rr') m3 hS3
                          · intro _ hJ3
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hhi1 : (hi - 1#64).toNat = hi.toNat - 1 := by
                                    grind (instances := 0)
                                  exact hJ3 (lo, hi - 1#64, rr) mp
                                    ⟨by omega, hlo_le, by omega, hrr_l, hmem_p, hm_p⟩
                              · ftactic =>
                                  have hlo1 : (lo + 1#64).toNat = lo.toNat + 1 := by
                                    grind (instances := 0)
                                  have hhi1 : (hi - 1#64).toNat = hi.toNat - 1 := by
                                    grind (instances := 0)
                                  have hmem' := sched_rr_swap (i := lo.toNat) (j := hi.toNat)
                                    (by omega) hhi_lt (by omega) (by omega) hmem_p
                                  exact hJ3 (lo + 1#64, hi - 1#64,
                                    (rr.set lo.toNat (rr[hi.toNat]'(by omega))).set
                                      hi.toNat (rr[lo.toNat]'(by omega))) _
                                    ⟨by omega, by omega, by omega,
                                      by simp [hrr_l], hmem', by framecalc⟩
      · ftactic => exact hQ rr vs.scratch_buf mp hrr_l hsc_len hmem_p (by framecalc)

private abbrev schedFillAst (h : FullHdr) (kPtr bn nlits : BitVec 64)
    (after : Expr Val Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[i64]])
    (fun Js => Blocks.cons (fun p =>
      qC64 .ult (.var p.1) (.var bn) fun p1 => Expr.jnz (.var p1.1)
        (qM64 (.var p.1) (.imm 4) fun p2 =>
        qA64 (.var h.red_refs) (.var p2.1) fun p3 => Expr.load i32 (.var p3.1) fun ld =>
        qZ32 (.var ld) fun p4 => qA64 (.var p4.1) (.imm 2) fun p5 =>
        qM64 (.var p5.1) (.imm 4) fun p6 =>
        qA64 (.var h.arena) (.var p6.1) fun p7 => Expr.load i32 (.var p7.1) fun ld1 =>
        Expr.group (sig := [[i32, i32, i32]])
          (fun Js1 => Blocks.cons (fun p8 =>
            qC32 .ult (.var p8.2.2.1) (.var ld1) fun p9 => Expr.jnz (.var p9.1)
              (qZ32 (.var ld) fun pa => qA64 (.var pa.1) (.imm 3) fun pb =>
              qZ32 (.var p8.2.2.1) fun p10 => qA64 (.var pb.1) (.var p10.1) fun pc =>
              qM64 (.var pc.1) (.imm 4) fun pd => qA64 (.var h.arena) (.var pd.1) fun pe =>
              Expr.load i32 (.var pe.1) fun l =>
              Expr.group (sig := [[i32]])
                (fun _Js2 => Blocks.cons (fun pdl =>
                  Expr.group (sig := [[i32, i32]])
                    (fun _Js3 => Blocks.cons (fun pk =>
                      qA32 (.var p8.2.2.1) (.imm 1) fun pn =>
                      Expr.jump Js1.1 (.var pk.1, .var pk.2.1, .var pn.1, ())) Blocks.nil)
                    fun Js3 =>
                    qC32 .eq (.var p8.1) (.imm 4294967295) fun p9 => Expr.jnz (.var p9.1)
                      (Expr.jump Js3.1 (.var l, .var pdl.1, ()))
                      (qC32 .ugt (.var pdl.1) (.var p8.2.1) fun p10 => Expr.jnz (.var p10.1)
                        (Expr.jump Js3.1 (.var l, .var pdl.1, ()))
                        (qC32 .eq (.var pdl.1) (.var p8.2.1) fun p11 => Expr.jnz (.var p11.1)
                          (qC32 .ugt (.var l) (.var p8.1) fun p12 => Expr.jnz (.var p12.1)
                            (Expr.jump Js3.1 (.var l, .var pdl.1, ()))
                            (Expr.jump Js3.1 (.var p8.1, .var p8.2.1, ())))
                          (Expr.jump Js3.1 (.var p8.1, .var p8.2.1, ()))))) Blocks.nil)
                fun Jdl =>
                qZ32 (.var l) fun pf => qC64 .ult (.var pf.1) (.var nlits) fun pg =>
                Expr.jnz (.var pg.1)
                  (qZ32 (.var l) fun ph => qM64 (.var ph.1) (.imm 4) fun pi =>
                  qA64 (.var h.tarjan_reach) (.var pi.1) fun pj =>
                  Expr.load i32 (.var pj.1) fun dl => Expr.jump Jdl.1 (.var dl, ()))
                  (Expr.jump Jdl.1 (.imm 0, ())))
              (qM64 (.var p.1) (.imm 4) fun p10 =>
              qA64 (.var kPtr) (.var p10.1) fun p11 => Expr.store (.var p8.1) (.var p11.1)
                (qA64 (.var p.1) (.imm 1) fun pn => Expr.jump Js.1 (.var pn.1, ())))) Blocks.nil)
          fun Js1 => Expr.jump Js1.1 (.imm 4294967295, .imm 0, .imm 0, ()))
        after) Blocks.nil)
    fun Js => Expr.jump Js.1 (.imm 0, ())

private theorem sched_fill_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {hp kPtr bn : BitVec 64}
    {vs : ArrVals} {rrLo0 keys0 : List (BitVec 32)} {keysLen : Nat}
    {Rrest : Mem 64 → Prop} {m : Mem 64} {after : Expr Val Cont []}
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hac_bd : h.arena_cap.toNat < 2 * 2 ^ 28)
    (hbn_db : bn.toNat < 2 * 2 ^ 28)
    (hnlits : (h.cur_vars <<< (1#64 : BitVec 64)).toNat ≤ vs.tarjan_reach.length)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hkeys0_len : keys0.length = keysLen)
    (hbn_keys : bn.toNat ≤ keysLen)
    (hbn_rrLo : bn.toNat ≤ rrLo0.length)
    (hmem_lo0 : SchedRrInv vs.arena h.arena_len.toNat bn.toNat rrLo0)
    (hm_k : SchedMem h hp kPtr vs.arena vs.tarjan_reach rrLo0 keys0 Rrest m)
    (hafter : ∀ (keys : List (BitVec 32)) (mbi : Mem 64),
      keys.length = keysLen →
      SchedMem h hp kPtr vs.arena vs.tarjan_reach rrLo0 keys Rrest mbi →
      wp Γ Q X after mbi) :
    wp Γ Q X (schedFillAst h kPtr bn (h.cur_vars <<< 1#64) after) m := by
  let FillInv := SchedFillInv h hp kPtr bn vs.arena vs.tarjan_reach rrLo0 keysLen Rrest
  refine wp_while_state1 (α := BitVec 64 × List (BitVec 32)) (fun s => s.1)
    (fun s => bn.toNat - s.1.toNat) FillInv ?_ ?_
  · intro _ hLbi
    sym =>
      fsteps_nogrp
      ftactic => exact hLbi (0#64, keys0) m ⟨Nat.zero_le _, hkeys0_len, hm_k⟩
  · rintro _ ⟨bi, keys⟩ mbi ⟨hbi_le, hkeys_l, hm_bi⟩ hLbi
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hbi_lt : bi.toNat < bn.toNat := by grind (instances := 0)
          have hcr_mem := sched_rr_get hbi_lt (by omega) hmem_lo0
          have hcr_bd := viv_sort_cref_bounds ha (by omega) (by unfold dimacsBound; omega) hcr_mem
          let sz := vs.arena[(rrLo0[bi.toNat]'(by omega)).toNat + 2]'(by omega)
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_while_state (α := BitVec 32 × BitVec 32 × BitVec 32)
                (fun s => (s.1, s.2.1, s.2.2, ())) (fun s => sz.toNat - s.2.2.toNat)
                (fun s mj => s.2.2.toNat ≤ sz.toNat ∧ mj = mbi) ?_ ?_
              · intro _ hLj
                sym =>
                  fsteps_nogrp
                  ftactic => exact hLj (0xFFFFFFFF#32, 0#32, 0#32) mbi ⟨Nat.zero_le _, rfl⟩
              · rintro _ ⟨k0, d0, j⟩ mj ⟨hj_le, hmj_eq⟩ hLj
                subst mj
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hj_lt : j.toNat < sz.toNat := by grind (instances := 0)
                      have hj_ar : (rrLo0[bi.toNat]'(by omega)).toNat + 3 + j.toNat <
                          vs.arena.length := by
                        dsimp only [sz] at hj_lt; omega
                      have hj1 : (j + 1#32).toNat = j.toNat + 1 := by grind (instances := 0)
                      refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
                        (fun x => (x, ())) (fun _ => True) ?_ ?_
                      · intro _ dl _
                        rw [Blocks.get_here]; dsimp only
                        refine wp_join_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
                          (fun s => (s.1, s.2, ())) (fun _ mk2 => mk2 = mbi) ?_ ?_
                        · rintro _ ⟨k0', d0'⟩ mk2 hmk2
                          subst mk2
                          rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact hLj (k0', d0', j + 1#32) mbi (by dsimp only; rw [hj1]; omega)
                                ⟨by rw [hj1]; omega, rfl⟩
                        · intro _ hJk
                          sym =>
                            fsteps_nogrp <;> ftactic =>
                              first | exact hJk (_, dl) mbi rfl | exact hJk (k0, d0) mbi rfl
                      · intro Jdl hJdl
                        exact sched_tarjan_wp _ hnlits Jdl (fun v => hJdl v trivial) (by framecalc)
                  · ftactic =>
                      have hbi1 : (bi + 1#64).toNat = bi.toNat + 1 := by grind (instances := 0)
                      exact hLbi (bi + 1#64, keys.set bi.toNat k0) _ (by dsimp only; omega)
                        ⟨by omega, by simp [hkeys_l], by framecalc⟩
      · ftactic => exact hafter keys mbi hkeys_l hm_bi

private theorem sched_j0_blk {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {entry : Tup Cont [[]] → Expr Val Cont []} {J0 : Cont []}
    (hb : J0 () m)
    (he : ∀ J : Cont [], (∀ u m', m' = m → J u m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => Expr.jump J0 ()) Blocks.nil) entry) m :=
  wp_join_state0 (α := Unit) (fun _ m' => m' = m)
    (fun _ _ m' hm => by subst hm; rw [Blocks.get_here, wp_jump]; exact hb) he

/-- Canonical small-footprint WP soundness proof for `kissat_vivify_sort_schedule`. -/
public theorem kissat_vivify_sort_schedule_wp (Γ : Env) :
    ∀ a m Q X, vivSortScheduleSpec a m Q X →
      Func.wp Γ kissat_vivify_sort_schedule_body a m Q X := by
  rintro ⟨hp, bn, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, R, hmv_bd, hac_bd, hrc_bd, hsc_bd, hcv_le, hal_le, hlen, ha, hbn_le,
      hmem0, hm, hQ⟩
  unfold dimacsBound at hmv_bd hac_bd hrc_bd hsc_bd
  have hmem : SchedRrInv vs.arena h.arena_len.toNat bn.toNat vs.red_refs := hmem0
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hrr_len : vs.red_refs.length = h.red_cap.toNat := hlen .red_refs (by decide)
  have htr_len : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hlen .tarjan_reach (by decide)
  have hsc_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have harr_eq : ArrSet h vivSortScheduleArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.red_refs vs.red_refs ⋆
        array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf) := by
    simp only [vivSortScheduleArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
  rw [harr_eq] at hm
  unfold Func.wp kissat_vivify_sort_schedule_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ vs.red_refs vs.scratch_buf m hrr_len hsc_len hmem0 (by rw [harr_eq]; exact hm)
    · ftactic =>
        have hbn_gt1 : 1 < bn.toNat := by grind (instances := 0)
        have hhalf : (h.red_cap >>> (1 : Nat)).toNat = h.red_cap.toNat / 2 :=
          viv_bv64_ushr1_toNat h.red_cap
        refine wp_join_state0 (α := Unit) (fun _ mf =>
          (bn.toNat ≤ h.red_cap.toNat / 2 ∨ bn.toNat ≤ h.scratch_cap.toNat) ∧ mf = m) ?_ ?_
        · rintro _ _ mf ⟨hbound, hmf_eq⟩
          subst mf
          rw [Blocks.get_here]; dsimp only
          have hnlits : (h.cur_vars <<< (1#64 : BitVec 64)).toNat ≤ vs.tarjan_reach.length := by
            have hcb : h.cur_vars.toNat < 2 * 2 ^ 28 := by omega
            have hshl : (h.cur_vars <<< (1#64 : BitVec 64)).toNat = 2 * h.cur_vars.toNat := by
              grind (instances := 0)
            omega
          let KeyInv := SchedKeyInv h bn m
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state (ts := [i64]) (α := BitVec 64 × Bool)
                (fun s => (s.1, ())) KeyInv ?_ ?_
              · rintro _ ⟨kPtr, useRr⟩ mk ⟨hmk_eq, huT, huF⟩
                subst mk
                rw [Blocks.get_here]; dsimp only
                obtain ⟨rrLo0, keys0, keysLen, rrLoLen, Rrest, hrrLo0_len, hkeys0_len,
                    hbn_keys, hbn_rrLo, hmem_lo0, hm_k, hFin⟩ :=
                  sched_setup_keys hrr_len hsc_len hbn_le hmem huT huF hm
                    fun rr' scr' m' h1 h2 h3 h4 =>
                    hQ rr' scr' m' h1 h2 h3 (by
                      simp only [vivSortScheduleArrs, ArrSet.cons, ArrSet.nil, arrset_simp,
                        sep_emp, sep_assoc]
                      framecalc)
                refine sched_fill_wp hal_le hac_bd (by omega) hnlits har_len ha hkeys0_len hbn_keys
                  (by omega) hmem_lo0 hm_k fun keys mbi hkeys_l hm_bi => ?_
                have hbn3_lt : (bn / 3#64).toNat < dimacsBound := by
                  have hdiv : (bn / 3#64).toNat = bn.toNat / 3 := by grind (instances := 0)
                  unfold dimacsBound; omega
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_while_state1 (α := BitVec 64) (fun (g : BitVec 64) => (g : Val i64))
                      (fun g => (bn / 3#64).toNat - g.toNat)
                      (fun g mg => 1 ≤ g.toNat ∧ g.toNat ≤ bn.toNat ∧ mg = mbi) ?_ ?_
                    · intro _ hLg
                      sym =>
                        fsteps_nogrp
                        ftactic => exact ⟨by simp; omega, rfl⟩
                    · rintro _ gap mg ⟨hgap_pos, hgap_le, hmg_eq⟩ hLg
                      subst mg
                      rw [Blocks.get_here]; dsimp only
                      have hgap_mul : (gap * 3 + 1).toNat = gap.toNat * 3 + 1 := by
                        have hbn_db : bn.toNat < 2 * 2 ^ 28 := by omega
                        grind (instances := 0)
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hgap_lt : gap.toNat < (bn / 3#64).toNat := by
                              grind (instances := 0)
                            rw [hgap_mul]; omega
                        · ftactic =>
                            have hgap_lt : gap.toNat < (bn / 3#64).toNat := by
                              grind (instances := 0)
                            have hgap_le' := viv_knuth_gap_le_bn (by unfold dimacsBound; omega)
                              hgap_lt
                            exact ⟨by rw [hgap_mul]; omega, hgap_le', rfl⟩
                        · ftactic =>
                            let GapInv := SchedLoopInv h hp kPtr bn vs.arena vs.tarjan_reach
                              rrLoLen keysLen Rrest
                            refine wp_while_state1 (α := BitVec 64 × List (BitVec 32) ×
                                List (BitVec 32)) (fun s => s.1) (fun s => s.1.toNat)
                              GapInv ?_ ?_
                            · intro _ hLgap
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact hLgap (gap, rrLo0, keys) mbi
                                    ⟨hgap_le, hrrLo0_len, hkeys_l, hmem_lo0, hm_bi⟩
                            · rintro _ ⟨gp, rrG, ksG⟩ mg'
                                ⟨hgp_le, hrrG_l, hksG_l, hmemG, hmG⟩ hLgap
                              rw [Blocks.get_here]; dsimp only
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hgp_pos : 0 < gp.toNat := by grind (instances := 0)
                                    let SiInv := SchedSiInv h hp kPtr bn gp vs.arena
                                      vs.tarjan_reach rrLoLen keysLen Rrest
                                    refine wp_while_state1 (α := SchedSt) (fun s => s.1)
                                      (fun s => bn.toNat - s.1.toNat) SiInv ?_ ?_
                                    · intro _ hLsi
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          exact hLsi (gp, rrG, ksG) mg'
                                            ⟨Nat.le_refl _, hgp_le, hrrG_l, hksG_l, hmemG, hmG⟩
                                    · rintro _ ⟨si, rrS, ksS⟩ ms
                                        ⟨hgp_si, hsi_le, hrrS_l, hksS_l, hmemS, hmS⟩ hLsi
                                      rw [Blocks.get_here]; dsimp only
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hsi_lt : si.toNat < bn.toNat := by
                                              grind (instances := 0)
                                            have hcr_mem := sched_rr_get hsi_lt (by omega) hmemS
                                            have hcr_bd := viv_sort_cref_bounds ha (by omega)
                                              (by unfold dimacsBound; omega) hcr_mem
                                            let cr := rrS[si.toNat]'(by omega)
                                            let k0 := ksS[si.toNat]'(by omega)
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                refine wp_join_state_pure (ts := [i32])
                                                  (α := BitVec 32) (fun x => (x, ()))
                                                  (fun _ => True) ?_ ?_
                                                · intro _ dk0 _
                                                  rw [Blocks.get_here]; dsimp only
                                                  let SjInv := SchedSjInv h hp kPtr bn si
                                                    vs.arena vs.tarjan_reach rrLoLen keysLen
                                                    Rrest
                                                  let BrkInv := SchedBrkInv h hp kPtr bn
                                                    vs.arena vs.tarjan_reach rrLoLen keysLen
                                                    Rrest
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      refine wp_while_break_state
                                                        (brkTs := [i64]) (lpTs := [i64])
                                                        (β := SchedSt) (α := SchedSt)
                                                        (fun b => (b.1, ())) BrkInv
                                                        (fun (s : SchedSt) => (s.1, ()))
                                                        (fun s => s.1.toNat) SjInv ?_ ?_ ?_
                                                      · rintro _ ⟨sjF, rrF, ksF⟩ mf
                                                          ⟨hsjF_lt, hrrF_l, hksF_l, hmemF, hmF⟩
                                                        rw [Blocks.get_here]; dsimp only
                                                        have hsi1 : (si + 1#64).toNat =
                                                            si.toNat + 1 := by
                                                          grind (instances := 0)
                                                        have hmemF' := sched_rr_set
                                                          (idx := sjF.toNat) hmemF (by omega)
                                                          hcr_mem
                                                        sym =>
                                                          fsteps_nogrp
                                                          ftactic =>
                                                            exact hLsi (si + 1#64,
                                                              rrF.set sjF.toNat cr,
                                                              ksF.set sjF.toNat k0) _
                                                              (by dsimp only; rw [hsi1]; omega)
                                                              ⟨by omega, by omega,
                                                               by simp [hrrF_l],
                                                               by simp [hksF_l], hmemF',
                                                               by framecalc⟩
                                                      · rintro _ _ ⟨sj, rrJ, ksJ⟩ mj' hBk hLsj
                                                          ⟨hsj_le, hrrJ_l, hksJ_l, hmemJ, hmJ⟩
                                                        rw [Blocks.get_here]; dsimp only
                                                        sym =>
                                                          fsteps_nogrp
                                                          · ftactic =>
                                                              have hgp_sj : gp.toNat ≤ sj.toNat :=
                                                                by grind (instances := 0)
                                                              have hpj_sub : (sj - gp).toNat =
                                                                  sj.toNat - gp.toNat := by
                                                                grind (instances := 0)
                                                              let pj := sj - gp
                                                              have hpj_lt : pj.toNat < bn.toNat :=
                                                                by dsimp only [pj]; omega
                                                              have hpj_rr : pj.toNat < rrJ.length :=
                                                                by omega
                                                              have hpcr_mem := sched_rr_get hpj_lt
                                                                hpj_rr hmemJ
                                                              have hpcr_bd :=
                                                                viv_sort_cref_bounds ha
                                                                  (by omega)
                                                                  (by unfold dimacsBound; omega)
                                                                  hpcr_mem
                                                              let pcr := rrJ[pj.toNat]'hpj_rr
                                                              let pk0 := ksJ[pj.toNat]'(by omega)
                                                              have hkBk := hBk (sj, rrJ, ksJ) mj'
                                                                ⟨by omega, hrrJ_l, hksJ_l,
                                                                 hmemJ, hmJ⟩
                                                              sym =>
                                                                fsteps_nogrp
                                                                ftactic =>
                                                                  refine wp_join_state_pure
                                                                    (ts := [i32]) (α := BitVec 32)
                                                                    (fun x => (x, ()))
                                                                    (fun _ => True) ?_ ?_
                                                                  · intro _ dpk0 _
                                                                    rw [Blocks.get_here]
                                                                    dsimp only
                                                                    sym =>
                                                                      fsteps_nogrp
                                                                      all_goals ftactic => first
                                                                        | exact hkBk
                                                                        | (refine wp_join_state0
                                                                            (α := Unit)
                                                                            (fun _ mf => mf = mj')
                                                                            ?_ ?_
                                                                           · rintro _ _ mf hmf
                                                                             subst mf
                                                                             rw [Blocks.get_here]
                                                                             refine wp_join_state0
                                                                               (α := Unit)
                                                                               (fun _ mf =>
                                                                                 mf = mj') ?_ ?_
                                                                             · rintro _ _ mf hmf
                                                                               subst mf
                                                                               rw [Blocks.get_here]
                                                                               have hmemJ' :=
                                                                                 sched_rr_set
                                                                                   (idx := sj.toNat)
                                                                                   hmemJ (by omega)
                                                                                   hpcr_mem
                                                                               sym =>
                                                                                 fsteps_nogrp
                                                                                 ftactic =>
                                                                                   refine hLsj (pj,
                                                                                     rrJ.set
                                                                                       sj.toNat pcr,
                                                                                     ksJ.set
                                                                                       sj.toNat pk0)
                                                                                     _
                                                                                     (by
                                                                                       dsimp only
                                                                                         [pj]
                                                                                       rw [hpj_sub]
                                                                                       omega)
                                                                                     ⟨by
                                                                                       dsimp only
                                                                                         [pj]
                                                                                       omega,
                                                                                      by simp
                                                                                          [hrrJ_l],
                                                                                      by simp
                                                                                          [hksJ_l],
                                                                                      hmemJ', ?_⟩
                                                                                   framecalc
                                                                             · intro _ hJ2
                                                                               sym =>
                                                                                 fsteps_nogrp
                                                                                 all_goals
                                                                                   ftactic => first
                                                                                   | exact hkBk
                                                                                   | exact hJ2 ()
                                                                                       mj' rfl
                                                                                   | (refine
                                                                                       sched_j0_blk
                                                                                         (hJ2 () mj'
                                                                                           rfl)
                                                                                         fun _
                                                                                           hJ3 => ?_
                                                                                      sym =>
                                                                                        fsteps_nogrp
                                                                                        all_goals
                                                                                          ftactic =>
                                                                                          first
                                                                                          | exact
                                                                                              hkBk
                                                                                          | exact
                                                                                              rfl
                                                                                          | exact
                                                                                              hJ3 ()
                                                                                                mj'
                                                                                                rfl)
                                                                           · intro _ hJ1
                                                                             sym =>
                                                                               fsteps_nogrp
                                                                               all_goals ftactic =>
                                                                                 first
                                                                                 | exact hkBk
                                                                                 | exact hJ1 () mj'
                                                                                     rfl)
                                                                  · intro Jdpk0 hJdpk0
                                                                    exact sched_tarjan_wp
                                                                      (R := Eq (h.At hp) ⋆
                                                                        array (t := i32)
                                                                          h.arena vs.arena ⋆
                                                                        array (t := i32)
                                                                          h.red_refs rrJ ⋆
                                                                        array (t := i32)
                                                                          kPtr ksJ ⋆ Rrest)
                                                                      _ hnlits Jdpk0
                                                                      (fun v => hJdpk0 v
                                                                        trivial)
                                                                      (by framecalc)
                                                          · ftactic =>
                                                              exact hBk (sj, rrJ, ksJ) mj'
                                                                ⟨by omega, hrrJ_l, hksJ_l,
                                                                 hmemJ, hmJ⟩
                                                      · intro _ _ _ hLsj
                                                        sym =>
                                                          fsteps_nogrp
                                                          ftactic =>
                                                            exact hLsj (si, rrS, ksS) ms
                                                              ⟨Nat.le_refl _, hrrS_l, hksS_l,
                                                               hmemS, hmS⟩
                                                · intro Idk0 hIdk0
                                                  exact sched_tarjan_wp k0 hnlits Idk0
                                                    (fun v => hIdk0 v trivial) (by framecalc)
                                        · ftactic =>
                                            have hdiv := viv_knuth_gap_div3 hgp_pos
                                            exact hLgap (gp / 3#64, rrS, ksS) ms
                                              (by dsimp only; omega)
                                              ⟨by omega, hrrS_l, hksS_l, hmemS, hmS⟩
                                · ftactic => exact hFin rrG ksG mg' hrrG_l hksG_l hmemG hmG
              · intro _ hJk
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact hJk (h.red_refs + bn * 4#64, true) m
                        ⟨rfl, fun _ => ⟨by grind (instances := 0), rfl⟩,
                         fun hf => Bool.noConfusion hf⟩
                  · ftactic =>
                      have hsc_bn : bn.toNat ≤ h.scratch_cap.toNat := by
                        rcases hbound with h1 | h2
                        · exfalso; have : ¬ (bn.toNat ≤ (h.red_cap >>> (1 : Nat)).toNat) := by
                            grind (instances := 0)
                          omega
                        · exact h2
                      exact hJk (h.scratch_buf, false) m
                        ⟨rfl, fun ht => Bool.noConfusion ht, fun _ => ⟨hsc_bn, rfl⟩⟩
        · intro _ hJs
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact sched_part_wp hal_le hac_bd ha hbn_le hbn_gt1 har_len hrr_len hsc_len hmem hm
                  fun rr' scr' m' h1 h2 h3 h4 =>
                    hQ rr' scr' m' h1 h2 h3 (by
                      simp only [vivSortScheduleArrs, ArrSet.cons, ArrSet.nil, arrset_simp,
                        sep_emp, sep_assoc]
                      framecalc)
            · ftactic =>
                refine hJs () m ⟨Or.inr ?_, rfl⟩
                have : ¬ (h.scratch_cap.toNat < bn.toNat) := by grind (instances := 0)
                omega
            · ftactic =>
                refine hJs () m ⟨Or.inl ?_, rfl⟩
                have : ¬ ((h.red_cap >>> (1 : Nat)).toNat < bn.toNat) := by grind (instances := 0)
                omega

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
