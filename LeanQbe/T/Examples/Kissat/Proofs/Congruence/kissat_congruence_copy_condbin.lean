/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_u64_sort
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_copy_condbin
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.U64Helpers
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_congruence_copy_condbin`
(`Proofs.Congruence.kissat_congruence_copy_condbin`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true
set_option framecalc.rankHyps true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Watch

private abbrev qC32 {rs : List Ty} (o : CmpOp) (a b : Arg Val i32)
    (k : Arg Val .bool → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp o i32 .bool rfl, args := (a, b, ()) } fun p =>
    k (.var p.1)

private abbrev qC64 {rs : List Ty} (o : CmpOp) (a b : Arg Val i64)
    (k : Arg Val .bool → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp o i64 .bool rfl, args := (a, b, ()) } fun p =>
    k (.var p.1)

private abbrev qBin32 {rs : List Ty} (c : OpCode [i32, i32] [i32]) (a b : Arg Val i32)
    (k : Arg Val i32 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32, i32], code := c, args := (a, b, ()) } fun p => k (.var p.1)

private abbrev qBin64 {rs : List Ty} (c : OpCode [i64, i64] [i64]) (a b : Arg Val i64)
    (k : Arg Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i64, i64], code := c, args := (a, b, ()) } fun p => k (.var p.1)

private abbrev qZ32 {rs : List Ty} (a : Arg Val i32)
    (k : Arg Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (a, ()) } fun p => k (.var p.1)

private abbrev qTr32 {rs : List Ty} (a : Arg Val i32)
    (k : Arg Val i8 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (a, ()) } fun p => k (.var p.1)

private abbrev qSx8 {rs : List Ty} (a : Arg Val i8)
    (k : Arg Val i32 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (a, ()) } fun p => k (.var p.1)

private theorem arena_lit_mem_clauseLits (ar : List (BitVec 32)) (cr i : Nat)
    (hi : i < arenaClauseSize ar cr) (hbd : cr + 3 + arenaClauseSize ar cr ≤ ar.length) :
    (ar[cr + 3 + i]'(by omega)).toNat ∈ arenaClauseLits ar cr := by
  unfold arenaClauseLits
  rw [List.mem_map]
  refine ⟨ar[cr + 3 + i]'(by omega), ?_, rfl⟩
  have htake : (List.take (arenaClauseSize ar cr) (List.drop (cr + 3) ar))[i]? =
      some (ar[cr + 3 + i]'(by omega)) := by
    rw [List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
  exact List.mem_of_getElem? htake

private theorem arenaClauseLits_elem_exists {ar : List (BitVec 32)} {cr l : Nat}
    (hbd : cr + 3 + arenaClauseSize ar cr ≤ ar.length) (hl : l ∈ arenaClauseLits ar cr) :
    ∃ j : Nat, ∃ (_ : j < arenaClauseSize ar cr), (ar[cr + 3 + j]'(by omega)).toNat = l := by
  unfold arenaClauseLits at hl
  rw [List.mem_map] at hl
  obtain ⟨bv, hbv_mem, hbv_eq⟩ := hl
  obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hbv_mem
  have hj_sz : j < arenaClauseSize ar cr := by
    have hlen_t : (List.take (arenaClauseSize ar cr) (List.drop (cr + 3) ar)).length =
        arenaClauseSize ar cr := by
      rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
    omega
  refine ⟨j, hj_sz, ?_⟩
  have htake : (List.take (arenaClauseSize ar cr) (List.drop (cr + 3) ar))[j]? =
      some (ar[cr + 3 + j]'(by omega)) := by
    rw [List.getElem?_take_of_lt hj_sz, List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
  have hget : some (List.take (arenaClauseSize ar cr) (List.drop (cr + 3) ar))[j] =
      some (ar[cr + 3 + j]'(by omega)) := by
    rw [← List.getElem?_eq_getElem hj_lt, htake]
  have hbv' : (List.take (arenaClauseSize ar cr) (List.drop (cr + 3) ar))[j] = bv := hj_eq
  rw [hbv'] at hget
  rw [(Option.some.inj hget).symm, hbv_eq]

private theorem copy_condbin_pack_mem {h : FullHdr} {hp out : BitVec 64}
    {vs : ArrVals} {outx : List (BitVec 64)} {R : Mem 64 → Prop} {mx : Mem 64}
    (hmx : (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i8) h.values vs.values ⋆ array64 out outx ⋆ R) mx) :
    (Eq (h.At hp) ⋆ ArrSet h congCopyCondbinArrs vs ⋆ array64 out outx ⋆ R) mx := by
  simp only [congCopyCondbinArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
  framecalc

private abbrev condbinDedupAst (out cnt : BitVec 64) : Expr Val Cont [i64] :=
  qC64 .ule (.var cnt) (.imm 1) fun p0 =>
  Expr.jnz p0 (Expr.ret (.var cnt, ()))
    (@Expr.call Val Cont [i64] "kissat_congruence_u64_sort" [i64, i64] []
      (.var out, .var cnt, ()) (fun _ =>
      Expr.group (sig := [[i64, i64]])
        (fun Js => Blocks.cons (fun p =>
          qC64 .ult (.var p.2.1) (.var cnt) fun p1 =>
          Expr.jnz p1
            (Expr.group (sig := [[i64]])
              (fun _Js1 => Blocks.cons (fun p2 =>
                qBin64 (OpCode.add i64) (.var p.2.1) (.imm 1) fun pn =>
                Expr.jump Js.1 (.var p2.1, pn, ())) Blocks.nil)
              fun Js1 =>
              qBin64 (OpCode.mul i64) (.var p.2.1) (.imm 8) fun p2 =>
              qBin64 (OpCode.add i64) (.var out) p2 fun p3 =>
              Expr.load i64 p3 fun ld =>
              qBin64 (OpCode.sub i64) (.var p.1) (.imm 1) fun p4 =>
              qBin64 (OpCode.mul i64) p4 (.imm 8) fun p5 =>
              qBin64 (OpCode.add i64) (.var out) p5 fun p6 =>
              Expr.load i64 p6 fun ld1 =>
              qC64 .ne (.var ld) (.var ld1) fun p7 =>
              Expr.jnz p7
                (qBin64 (OpCode.mul i64) (.var p.1) (.imm 8) fun p8 =>
                qBin64 (OpCode.add i64) (.var out) p8 fun p9 =>
                qBin64 (OpCode.mul i64) (.var p.2.1) (.imm 8) fun p10 =>
                qBin64 (OpCode.add i64) (.var out) p10 fun p11 =>
                Expr.load i64 p11 fun ld2 =>
                Expr.store (.var ld2) p9
                  (qBin64 (OpCode.add i64) (.var p.1) (.imm 1) fun pq =>
                  Expr.jump Js1.1 (pq, ())))
                (Expr.jump Js1.1 (.var p.1, ())))
            (Expr.ret (.var p.1, ()))) Blocks.nil)
        fun Js => Expr.jump Js.1 (.imm 1, .imm 1, ())) .auto)

private theorem condbin_dedup_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSort : Γ.Has "kissat_congruence_u64_sort" congU64SortSpec)
    {F_cur : List (List Nat)} {h : FullHdr} {hp out cap cnt : BitVec 64} {lit : BitVec 32}
    {vs : ArrVals} {out1 : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hcap_bd : cap.toNat < 2 ^ 61)
    (hlen1 : out1.length = cap.toNat) (hcnt1 : cnt.toNat ≤ cap.toNat)
    (helms1 : ∀ k < cnt.toNat, CondBinElemOk F_cur h.cur_vars.toNat lit.toNat (out1[k]?.getD 0#64))
    (hm1 : (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i8) h.values vs.values ⋆ array64 out out1 ⋆ R) m1)
    (hQ : ∀ (cnt' : BitVec 64) (out' : List (BitVec 64)) (m' : Mem 64),
      out'.length = cap.toNat → cnt'.toNat ≤ cap.toNat → SortedRange64 out' 0 cnt'.toNat →
      (∀ k < cnt'.toNat, CondBinElemOk F_cur h.cur_vars.toNat lit.toNat (out'[k]?.getD 0#64)) →
      (Eq (h.At hp) ⋆ ArrSet h congCopyCondbinArrs vs ⋆ array64 out out' ⋆ R) m' →
      Q (cnt', ()) m') :
    wp Γ Q X (condbinDedupAst out cnt) m1 := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hle1 : cnt.toNat ≤ (1#64).toNat := by assumption
        rw [show (1#64).toNat = 1 from rfl] at hle1
        exact hQ cnt out1 m1 hlen1 hcnt1
          (fun i j hi hij hj => by
            have : i = j := by omega
            subst this; exact BitVec.le_refl _)
          helms1 (copy_condbin_pack_mem hm1)
    · ftactic =>
        have hgt1 : ¬ cnt.toNat ≤ (1#64).toNat := by assumption
        rw [show (1#64).toNat = 1 from rfl] at hgt1
        refine wp_call_of_spec _ _
          (hSort (out, cnt, ()) m1 _ X
            ⟨out1, Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
                array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
                array (t := i8) h.values vs.values ⋆ R,
              by omega, by omega, (by framecalc),
              fun out2 m2 hlen2 _ hperm2 hsort2 hm2 => by
                have helms2 : ∀ k < cnt.toNat, CondBinElemOk F_cur h.cur_vars.toNat lit.toNat
                    (out2[k]?.getD 0#64) := fun k hk => by
                  obtain ⟨j, hj, hkj⟩ := hperm2 k hk
                  rw [hkj]
                  exact helms1 j hj
                refine wp_while_state (ts := [i64, i64])
                  (α := BitVec 64 × BitVec 64 × List (BitVec 64))
                  (fun (q, i, _) => (q, i, ()))
                  (fun (_, i, _) => cnt.toNat - i.toNat)
                  (fun (q, i, outd) md =>
                    1 ≤ q.toNat ∧ q.toNat ≤ i.toNat ∧ i.toNat ≤ cnt.toNat ∧
                    outd.length = cap.toNat ∧
                    SortedRange64 outd 0 q.toNat ∧
                    (∀ k, i.toNat ≤ k → k < outd.length → outd[k]? = out2[k]?) ∧
                    (∀ k < q.toNat, CondBinElemOk F_cur h.cur_vars.toNat lit.toNat
                      (outd[k]?.getD 0#64)) ∧
                    (0 < q.toNat → i.toNat < cnt.toNat →
                      outd[q.toNat - 1]?.getD 0#64 ≤ out2[i.toNat]?.getD 0#64) ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
                      array (t := i32) h.watch_stk vs.watch_stk ⋆
                      array (t := i32) h.arena vs.arena ⋆
                      array (t := i8) h.values vs.values ⋆ array64 out outd ⋆ R) md)
                  ?_ ?_
                · intro Jd hJd
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine hJd (1#64, 1#64, out2) m2
                        ⟨by rw [show (1#64).toNat = 1 from rfl]; omega,
                          by rw [show (1#64).toNat = 1 from rfl]; omega,
                          by rw [show (1#64).toNat = 1 from rfl]; omega,
                          by omega, fun i j hi hij hj => by
                            rw [show (1#64).toNat = 1 from rfl] at hj
                            have : i = j := by omega
                            subst this; exact BitVec.le_refl _,
                          fun _ _ _ => rfl,
                          fun k hk =>
                            helms2 k (by rw [show (1#64).toNat = 1 from rfl] at hk; omega),
                          fun _ hi => by
                            rw [show (1#64).toNat = 1 from rfl]
                            exact hsort2 0 1 (Nat.zero_le _) (by omega) hi,
                          by framecalc⟩
                · rintro Jd ⟨q, i, outd⟩ md
                    ⟨hq1, hqi, hic, hld, hsd, htaild, helmd, hprevd, hmd⟩ ihd
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hi_lt : i.toNat < cnt.toNat := by assumption
                        have hq_sub : (q - 1#64).toNat = q.toNat - 1 := by bv_omega
                        have hi_add : (i + 1#64).toNat = i.toNat + 1 := by bv_omega
                        refine wp_join_state (ts := [i64])
                          (α := BitVec 64 × List (BitVec 64))
                          (fun (q', _) => (q', ()))
                          (fun (q', outd') md' =>
                            1 ≤ q'.toNat ∧ q'.toNat ≤ i.toNat + 1 ∧
                            outd'.length = cap.toNat ∧
                            SortedRange64 outd' 0 q'.toNat ∧
                            (∀ k, i.toNat + 1 ≤ k → k < outd'.length →
                              outd'[k]? = out2[k]?) ∧
                            (∀ k < q'.toNat, CondBinElemOk F_cur h.cur_vars.toNat lit.toNat
                              (outd'[k]?.getD 0#64)) ∧
                            (0 < q'.toNat → i.toNat + 1 < cnt.toNat →
                              outd'[q'.toNat - 1]?.getD 0#64 ≤ out2[i.toNat + 1]?.getD 0#64) ∧
                            (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
                              array (t := i32) h.watch_stk vs.watch_stk ⋆
                              array (t := i32) h.arena vs.arena ⋆
                              array (t := i8) h.values vs.values ⋆ array64 out outd' ⋆ R) md')
                          ?_ ?_
                        · rintro _ ⟨q', outd'⟩ md'
                            ⟨hq'1, hq'i, hld', hsd', htaild', helmd', hprevd', hmd'⟩
                          rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine ihd (q', i + 1#64, outd') md'
                                (by dsimp only; rw [hi_add]; omega)
                                ⟨hq'1, by rw [hi_add]; exact hq'i, by rw [hi_add]; omega,
                                  hld', hsd',
                                  fun k hk1 hk2 => htaild' k (by rw [hi_add] at hk1; exact hk1) hk2,
                                  helmd', fun hqp hi2 => by
                                    rw [hi_add] at hi2 ⊢; exact hprevd' hqp hi2,
                                  hmd'⟩
                        · intro Jq hJq
                          have htail_val :
                              outd[i.toNat]'(by omega) = out2[i.toNat]'(by omega) := by
                            apply Option.some.inj
                            rw [← List.getElem?_eq_getElem (by omega),
                              ← List.getElem?_eq_getElem (by omega)]
                            exact htaild i.toNat (Nat.le_refl _) (by omega)
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hne :
                                    outd[i.toNat]'(by omega) ≠ outd[q.toNat - 1]'(by omega) := by
                                  assumption
                                have hq_add : (q + 1#64).toNat = q.toNat + 1 := by bv_omega
                                let outd' := outd.set q.toNat (outd[i.toNat]'(by omega))
                                refine hJq (q + 1#64, outd') _
                                  ⟨by rw [hq_add]; omega, by rw [hq_add]; omega,
                                    by simp [outd', hld], ?_, ?_, ?_, ?_, ?_⟩
                                · rw [hq_add]
                                  refine sortedRange64_dedup_step hqi (by omega) hsd ?_
                                  intro hqp
                                  have hprev_raw := hprevd hqp hi_lt
                                  rw [List.getElem?_eq_getElem
                                      (by omega : q.toNat - 1 < outd.length),
                                    Option.getD_some,
                                    List.getElem?_eq_getElem (by omega : i.toNat < out2.length),
                                    Option.getD_some, ← htail_val] at hprev_raw
                                  rw [List.getElem?_eq_getElem
                                      (by omega : q.toNat - 1 < outd.length),
                                    Option.getD_some,
                                    List.getElem?_eq_getElem (by omega : i.toNat < outd.length),
                                    Option.getD_some]
                                  exact hprev_raw
                                · exact fun k hk1 hk2 =>
                                    (List.getElem?_set_ne (by omega : q.toNat ≠ k)).trans
                                      (htaild k (by omega) (by simp [outd'] at hk2; exact hk2))
                                · intro k hk
                                  rw [hq_add] at hk
                                  by_cases hkq : k = q.toNat
                                  · subst hkq
                                    have heq : outd'[q.toNat]? = out2[i.toNat]? := by
                                      dsimp only [outd']
                                      rw [List.getElem?_set_self (by omega), htail_val,
                                        ← List.getElem?_eq_getElem (by omega)]
                                    rw [heq]; exact helms2 i.toNat hi_lt
                                  · have hne_q : q.toNat ≠ k := by omega
                                    dsimp only [outd']
                                    rw [List.getElem?_set_ne hne_q]
                                    exact helmd k (by omega)
                                · intro _ hi2
                                  rw [hq_add, Nat.add_sub_cancel]
                                  have heq : outd'[q.toNat]? = out2[i.toNat]? := by
                                    dsimp only [outd']
                                    rw [List.getElem?_set_self (by omega), htail_val,
                                      ← List.getElem?_eq_getElem (by omega)]
                                  rw [heq]
                                  exact hsort2 i.toNat (i.toNat + 1) (Nat.zero_le _)
                                    (Nat.le_succ _) hi2
                                · dsimp only [outd']; framecalc
                            · ftactic =>
                                have heq_iq :
                                    outd[i.toNat]'(by omega) = outd[q.toNat - 1]'(by omega) := by
                                  assumption
                                have heq2 :
                                    outd[q.toNat - 1]?.getD 0#64 = out2[i.toNat]?.getD 0#64 := by
                                  rw [List.getElem?_eq_getElem
                                      (by omega : q.toNat - 1 < outd.length),
                                    ← heq_iq, htail_val,
                                    ← List.getElem?_eq_getElem (by omega : i.toNat < out2.length)]
                                refine hJq (q, outd) md
                                  ⟨hq1, by omega, hld, hsd,
                                    fun k hk1 hk2 => htaild k (by omega) hk2,
                                    helmd, fun _ hi2 => by
                                      rw [heq2]
                                      exact hsort2 i.toNat (i.toNat + 1) (Nat.zero_le _)
                                        (Nat.le_succ _) hi2,
                                    hmd⟩
                    · ftactic =>
                        have hi_ge : ¬ i.toNat < cnt.toNat := by assumption
                        exact hQ q outd md hld (by omega) hsd helmd (copy_condbin_pack_mem hmd)⟩)

private abbrev condbinEmitAst (Jcr2 : Cont [i64]) (out cnt cap : BitVec 64)
    (lit a b k : BitVec 32) (found ok : Bool) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun _Js => Blocks.cons (fun p => Expr.jump Jcr2 (.var p.1, ())) Blocks.nil)
    fun Js =>
    Expr.jnz (.var ok)
      (Expr.jnz (.var found)
        (qC32 .eq (.var k) (.imm 2) fun pk =>
        Expr.jnz pk
          (qBin32 (OpCode.lshr i32) (.var a) (.imm 1) fun pa =>
          qBin32 (OpCode.lshr i32) (.var b) (.imm 1) fun pb =>
          qC32 .ne pa pb fun pab =>
          Expr.jnz pab
            (qBin32 (OpCode.lshr i32) (.var a) (.imm 1) fun pa2 =>
            qBin32 (OpCode.lshr i32) (.var lit) (.imm 1) fun pl =>
            qC32 .ne pa2 pl fun pal =>
            Expr.jnz pal
              (qBin32 (OpCode.lshr i32) (.var b) (.imm 1) fun pb2 =>
              qBin32 (OpCode.lshr i32) (.var lit) (.imm 1) fun pl2 =>
              qC32 .ne pb2 pl2 fun pbl =>
              Expr.jnz pbl
                (qC64 .uge (.var cnt) (.var cap) fun pcap =>
                Expr.jnz pcap (Expr.ret (.imm 0, ()))
                  (Expr.group (sig := [[i32]])
                    (fun _Js1 => Blocks.cons (fun phi =>
                      Expr.group (sig := [[i32]])
                        (fun _Js2 => Blocks.cons (fun plo =>
                          qBin64 (OpCode.mul i64) (.var cnt) (.imm 8) fun po1 =>
                          qBin64 (OpCode.add i64) (.var out) po1 fun po2 =>
                          qZ32 (.var phi.1) fun pz1 =>
                          qBin64 (OpCode.shl i64) pz1 (.imm 32) fun psh =>
                          qZ32 (.var plo.1) fun pz2 =>
                          qBin64 (OpCode.or i64) psh pz2 fun pw =>
                          Expr.store pw po2
                            (qBin64 (OpCode.add i64) (.var cnt) (.imm 1) fun pc =>
                            Expr.jump Js.1 (pc, ()))) Blocks.nil)
                        fun Jlo =>
                        qC32 .ult (.var b) (.var a) fun c =>
                        Expr.jnz c (Expr.jump Jlo.1 (.var a, ()))
                          (Expr.jump Jlo.1 (.var b, ()))) Blocks.nil)
                    fun Jhi =>
                    qC32 .ult (.var b) (.var a) fun c =>
                    Expr.jnz c (Expr.jump Jhi.1 (.var b, ())) (Expr.jump Jhi.1 (.var a, ()))))
                (Expr.jump Js.1 (.var cnt, ())))
              (Expr.jump Js.1 (.var cnt, ())))
            (Expr.jump Js.1 (.var cnt, ())))
          (Expr.jump Js.1 (.var cnt, ())))
        (Expr.jump Js.1 (.var cnt, ())))
      (Expr.jump Js.1 (.var cnt, ()))

private theorem condbin_emit_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {Jcr2 : Cont [i64]}
    {F_cur : List (List Nat)} {h : FullHdr} {hp out cnt cap : BitVec 64}
    {lit a b k cr csz32 : BitVec 32} {found ok : Bool} {vs : ArrVals} {out1 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m2 : Mem 64}
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hvs : CongValsSound F_cur h.cur_vars.toNat vs.values)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cr.toNat = false)
    (hcsz_eq : arenaClauseSize vs.arena cr.toNat = csz32.toNat)
    (hcbnd : cr.toNat + 3 + csz32.toNat ≤ vs.arena.length)
    (hlen1 : out1.length = cap.toNat) (hcnt1 : cnt.toNat ≤ cap.toNat)
    (helms1 : ∀ k < cnt.toNat, CondBinElemOk F_cur h.cur_vars.toNat lit.toNat (out1[k]?.getD 0#64))
    (hm1 : (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i8) h.values vs.values ⋆ array64 out out1 ⋆ R) m2)
    (hok : ok = true →
      (k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2) ∧
      (1 ≤ k.toNat → a.toNat < 2 * h.cur_vars.toNat ∧ vs.values[a.toNat]?.getD 0#8 = 0#8) ∧
      (k.toNat = 2 → b.toNat < 2 * h.cur_vars.toNat ∧ vs.values[b.toNat]?.getD 0#8 = 0#8) ∧
      ∀ j < csz32.toNat,
        let lj := (vs.arena[cr.toNat + 3 + j]?.getD 0#32).toNat
        vs.values[lj]?.getD 0#8 = 255#8 ∨ (found = true ∧ lj = lit.toNat) ∨
          (1 ≤ k.toNat ∧ lj = a.toNat) ∨ (k.toNat = 2 ∧ lj = b.toNat))
    (hQ : ∀ (cnt' : BitVec 64) (out' : List (BitVec 64)) (m' : Mem 64),
      out'.length = cap.toNat → cnt'.toNat ≤ cap.toNat → SortedRange64 out' 0 cnt'.toNat →
      (∀ k < cnt'.toNat, CondBinElemOk F_cur h.cur_vars.toNat lit.toNat (out'[k]?.getD 0#64)) →
      (Eq (h.At hp) ⋆ ArrSet h congCopyCondbinArrs vs ⋆ array64 out out' ⋆ R) m' →
      Q (cnt', ()) m')
    (hJcr2 : ∀ (st : BitVec 64 × List (BitVec 64)) (m' : Mem 64),
      st.2.length = cap.toNat ∧ st.1.toNat ≤ cap.toNat ∧
      (∀ k < st.1.toNat, CondBinElemOk F_cur h.cur_vars.toNat lit.toNat (st.2[k]?.getD 0#64)) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆ array64 out st.2 ⋆ R) m' →
      Jcr2 (st.1, ()) m') :
    wp Γ Q X (condbinEmitAst Jcr2 out cnt cap lit a b k found ok) m2 := by
  have lshr1 : ∀ x : BitVec 32, (x >>> (1 : Nat)).toNat = x.toNat / 2 := fun x => by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  refine wp_join_state (ts := [i64])
    (α := BitVec 64 × List (BitVec 64))
    (fun (cnt', _) => (cnt', ()))
    (fun (cnt', out2) m' =>
      out2.length = cap.toNat ∧ cnt'.toNat ≤ cap.toNat ∧
      (∀ k < cnt'.toNat, CondBinElemOk F_cur h.cur_vars.toNat lit.toNat (out2[k]?.getD 0#64)) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i8) h.values vs.values ⋆ array64 out out2 ⋆ R) m')
    (fun _ ⟨cnt', out2⟩ m' h => by rw [Blocks.get_here]; exact hJcr2 (cnt', out2) m' h)
    ?_
  · intro Jcr3 hJcr3
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hQ 0#64 out1 m2 hlen1 (Nat.zero_le _)
            (fun i j _ _ hj => by rw [show (0#64).toNat = 0 from rfl] at hj; omega)
            (fun m hm => by rw [show (0#64).toNat = 0 from rfl] at hm; omega)
            (copy_condbin_pack_mem hm1)
      · ftactic =>
          have hok_t : ok = true := by assumption
          have hf_t : found = true := by assumption
          have hk2 : k = 2#32 := by assumption
          have hcnt_lt : cnt.toNat < cap.toNat := by
            have : ¬ cap.toNat ≤ cnt.toNat := by assumption
            omega
          obtain ⟨_, ha_inv, hb_inv, hcov_j⟩ := hok hok_t
          have hk_n : k.toNat = 2 := by rw [hk2]; rfl
          have ha_lt := (ha_inv (by omega)).1
          have hb_lt := (hb_inv hk_n).1
          have hne_ab : a.toNat / 2 ≠ b.toNat / 2 := by
            have h1 : (a >>> (1 : Nat)).toNat ≠ (b >>> (1 : Nat)).toNat := by
              intro heq
              exact (by assumption : a >>> (1 : Nat) ≠ b >>> (1 : Nat))
                (BitVec.eq_of_toNat_eq heq)
            simpa only [lshr1] using h1
          have hne_al : a.toNat / 2 ≠ lit.toNat / 2 := by
            have h1 : (a >>> (1 : Nat)).toNat ≠ (lit >>> (1 : Nat)).toNat := by
              intro heq
              exact (by assumption : a >>> (1 : Nat) ≠ lit >>> (1 : Nat))
                (BitVec.eq_of_toNat_eq heq)
            simpa only [lshr1] using h1
          have hne_bl : b.toNat / 2 ≠ lit.toNat / 2 := by
            have h1 : (b >>> (1 : Nat)).toNat ≠ (lit >>> (1 : Nat)).toNat := by
              intro heq
              exact (by assumption : b >>> (1 : Nat) ≠ lit >>> (1 : Nat))
                (BitVec.eq_of_toNat_eq heq)
            simpa only [lshr1] using h1
          have hent :
              (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat, a.toNat, b.toNat]) := by
            refine cg_unassigned_clause_entails har hvs hcr_mem hng
              (unass := [lit.toNat, a.toNat, b.toNat]) ?_
            intro l hl
            obtain ⟨j, hj, hlj⟩ := arenaClauseLits_elem_exists (by rw [hcsz_eq]; omega) hl
            have hc := hcov_j j (by rw [← hcsz_eq]; exact hj)
            dsimp only at hc
            have hj_csz : j < csz32.toNat := hcsz_eq ▸ hj
            rw [List.getElem?_eq_getElem (i := cr.toNat + 3 + j) (by omega),
              Option.getD_some, hlj] at hc
            rcases hc with h255 | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact Or.inl h255
            · exact Or.inr (by simp)
            · exact Or.inr (by simp)
            · exact Or.inr (by simp)
          refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
            (fun hi32 => (hi32, ()))
            (fun hi32 => (b.toNat < a.toNat ∧ hi32 = b) ∨ (¬ b.toNat < a.toNat ∧ hi32 = a))
            ?_ ?_
          · rintro _ hi32 hhi
            rw [Blocks.get_here]; dsimp only
            refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
              (fun lo32 => (lo32, ()))
              (fun lo32 => (b.toNat < a.toNat ∧ lo32 = a) ∨ (¬ b.toNat < a.toNat ∧ lo32 = b))
              ?_ ?_
            · rintro _ lo32 hlo
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                ftactic =>
                  have helem : CondBinElemOk F_cur h.cur_vars.toNat lit.toNat
                      ((BitVec.setWidth 64 hi32 <<< 32) ||| BitVec.setWidth 64 lo32) := by
                    rcases hhi with ⟨hba, rfl⟩ | ⟨hnba, rfl⟩
                    · rcases hlo with ⟨_, rfl⟩ | ⟨hn, _⟩
                      · exact condBinElemOk_mk_swap ha_lt hb_lt hne_ab hne_al hne_bl hent
                      · exact absurd hba hn
                    · rcases hlo with ⟨hba, _⟩ | ⟨_, rfl⟩
                      · exact absurd hba hnba
                      · exact condBinElemOk_mk ha_lt hb_lt hne_ab hne_al hne_bl hent
                  have hcnt1' : (cnt + 1#64).toNat = cnt.toNat + 1 := by bv_omega
                  let out2 := out1.set cnt.toNat
                    ((BitVec.setWidth 64 hi32 <<< 32) ||| BitVec.setWidth 64 lo32)
                  refine hJcr3 (cnt + 1#64, out2) _
                    ⟨by simp [out2, hlen1], by rw [hcnt1']; omega, ?_, ?_⟩
                  · intro m hm
                    rw [hcnt1'] at hm
                    by_cases hmc : m = cnt.toNat
                    · subst hmc; dsimp only [out2]
                      rw [List.getElem?_set_self (by omega), Option.getD_some]; exact helem
                    · dsimp only [out2]
                      rw [List.getElem?_set_ne (by omega : cnt.toNat ≠ m)]
                      exact helms1 m (by omega)
                  · dsimp only [out2]; framecalc
            · intro _ _
              sym =>
                fsteps_nogrp
                · ftactic => exact Or.inl ⟨by assumption, rfl⟩
                · ftactic => exact Or.inr ⟨by assumption, rfl⟩
          · intro _ _
            sym =>
              fsteps_nogrp
              · ftactic => exact Or.inl ⟨by assumption, rfl⟩
              · ftactic => exact Or.inr ⟨by assumption, rfl⟩
      · ftactic => exact hJcr3 (cnt, out1) m2 ⟨hlen1, hcnt1, helms1, hm1⟩
      · ftactic => exact hJcr3 (cnt, out1) m2 ⟨hlen1, hcnt1, helms1, hm1⟩
      · ftactic => exact hJcr3 (cnt, out1) m2 ⟨hlen1, hcnt1, helms1, hm1⟩
      · ftactic => exact hJcr3 (cnt, out1) m2 ⟨hlen1, hcnt1, helms1, hm1⟩
      · ftactic => exact hJcr3 (cnt, out1) m2 ⟨hlen1, hcnt1, helms1, hm1⟩
      · ftactic => exact hJcr3 (cnt, out1) m2 ⟨hlen1, hcnt1, helms1, hm1⟩

private abbrev condbinLitsAst (Jl : Cont [i32, i32, i32, .bool, .bool, i32])
    (arenaPtr valuesPtr : BitVec 64) (crLit lit cszLit : BitVec 32) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32, i32, i32, .bool, i32]])
    (fun Js3 => Blocks.cons (fun p47 =>
      qC32 .ult (.var p47.2.2.2.2.1) (.var cszLit) fun p48 =>
      Expr.jnz p48
        (qZ32 (.var crLit) fun p49 =>
        qBin64 (OpCode.add i64) p49 (.imm 3) fun p50 =>
        qZ32 (.var p47.2.2.2.2.1) fun p51 =>
        qBin64 (OpCode.add i64) p50 p51 fun p52 =>
        qBin64 (OpCode.mul i64) p52 (.imm 4) fun p53 =>
        qBin64 (OpCode.add i64) (.var arenaPtr) p53 fun p54 =>
        Expr.load i32 p54 fun ld =>
        qZ32 (.var ld) fun p55 =>
        qBin64 (OpCode.add i64) (.var valuesPtr) p55 fun p56 =>
        Expr.load i8 p56 fun ld8 =>
        qTr32 (.imm 0) fun p57 =>
        qSx8 (.var ld8) fun p58 =>
        qSx8 p57 fun p59 =>
        qC32 .sgt p58 p59 fun p60 =>
        Expr.jnz p60
          (Expr.jump Jl (.var p47.1, .var p47.2.1, .var p47.2.2.1, .var p47.2.2.2.1,
            .imm false, .var p47.2.2.2.2.1, ()))
          (Expr.group (sig := [[i32, i32, i32, .bool, .bool]])
            (fun _Js => Blocks.cons (fun p =>
              qBin32 (OpCode.add i32) (.var p47.2.2.2.2.1) (.imm 1) fun p61 =>
              Expr.jump Js3.1 (.var p.1, .var p.2.1, .var p.2.2.1, .var p.2.2.2.1, p61, ()))
              Blocks.nil)
            fun Js4 =>
            qTr32 (.imm 0) fun p61 =>
            qSx8 (.var ld8) fun p62 =>
            qSx8 p61 fun p63 =>
            qC32 .eq p62 p63 fun p64 =>
            Expr.jnz p64
              (Expr.group (sig := [[i32, i32, i32, .bool, .bool]])
                (fun _Js => Blocks.cons (fun p =>
                  Expr.jump Js4.1 (.var p.1, .var p.2.1, .var p.2.2.1, .var p.2.2.2.1,
                    .var p.2.2.2.2.1, ())) Blocks.nil)
                fun Js5 =>
                qC32 .eq (.var ld) (.var lit) fun plit =>
                Expr.jnz plit
                  (Expr.jump Js5.1 (.var p47.1, .var p47.2.1, .var p47.2.2.1,
                    .imm true, .imm true, ()))
                  (Expr.group (sig := [[i32, i32, i32, .bool]])
                    (fun _Js => Blocks.cons (fun p =>
                      Expr.jump Js5.1 (.var p.1, .var p.2.1, .var p.2.2.1,
                        .var p47.2.2.2.1, .var p.2.2.2.1, ())) Blocks.nil)
                    fun Js6 =>
                    qC32 .eq (.var p47.2.2.1) (.imm 0) fun pk0 =>
                    Expr.jnz pk0
                      (Expr.jump Js6.1 (.var ld, .var p47.2.1, .imm 1, .imm true, ()))
                      (qC32 .eq (.var p47.2.2.1) (.imm 1) fun pk1 =>
                      Expr.jnz pk1
                        (Expr.jump Js6.1 (.var p47.1, .var ld, .imm 2, .imm true, ()))
                        (Expr.jump Jl (.var p47.1, .var p47.2.1, .var p47.2.2.1,
                          .var p47.2.2.2.1, .imm false, .var p47.2.2.2.2.1, ())))))
              (Expr.jump Js4.1 (.var p47.1, .var p47.2.1, .var p47.2.2.1,
                .var p47.2.2.2.1, .imm true, ()))))
        (Expr.jump Jl (.var p47.1, .var p47.2.1, .var p47.2.2.1, .var p47.2.2.2.1,
          .imm true, .var p47.2.2.2.2.1, ()))) Blocks.nil)
    fun Js3 => Expr.jump Js3.1 (.imm 0, .imm 0, .imm 0, .imm false, .imm 0, ())

private theorem condbin_lits_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Jl : Cont [i32, i32, i32, .bool, .bool, i32]}
    {F_cur : List (List Nat)} {h : FullHdr} {hp out : BitVec 64}
    {crLit lit cszLit cr csz32 : BitVec 32} {vs : ArrVals} {out1 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hac : h.arena_cap.toNat < 2 * dimacsBound) (hal : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hval_len : vs.values.length = 2 * h.max_vars.toNat)
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hvs : CongValsSound F_cur h.cur_vars.toNat vs.values)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cr.toNat = false)
    (hcsz_eq : arenaClauseSize vs.arena cr.toNat = csz32.toNat)
    (hcbnd : cr.toNat + 3 + csz32.toNat ≤ h.arena_len.toNat)
    (hm1 : (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i8) h.values vs.values ⋆ array64 out out1 ⋆ R) m1)
    (hcr_lit : crLit = cr) (hcsz_lit : cszLit = csz32)
    (hJl : ∀ (st : BitVec 32 × BitVec 32 × BitVec 32 × Bool × Bool × BitVec 32) (m' : Mem 64),
      (match st with
      | (a, b, k, found, ok, _) =>
        m' = m1 ∧
        (ok = true →
          (k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2) ∧
          (1 ≤ k.toNat → a.toNat < 2 * h.cur_vars.toNat ∧ vs.values[a.toNat]?.getD 0#8 = 0#8) ∧
          (k.toNat = 2 → b.toNat < 2 * h.cur_vars.toNat ∧ vs.values[b.toNat]?.getD 0#8 = 0#8) ∧
          ∀ j < csz32.toNat,
            let lj := (vs.arena[cr.toNat + 3 + j]?.getD 0#32).toNat
            vs.values[lj]?.getD 0#8 = 255#8 ∨ (found = true ∧ lj = lit.toNat) ∨
              (1 ≤ k.toNat ∧ lj = a.toNat) ∨ (k.toNat = 2 ∧ lj = b.toNat))) →
      Jl (match st with | (a, b, k, found, ok, i) => (a, b, k, found, ok, i, ())) m') :
    wp Γ Q X (condbinLitsAst Jl h.arena h.values crLit lit cszLit) m1 := by
  subst crLit
  subst cszLit
  unfold dimacsBound at hac
  refine wp_while_state (ts := [i32, i32, i32, .bool, i32])
    (α := BitVec 32 × BitVec 32 × BitVec 32 × Bool × BitVec 32)
    (fun (a, b, k, found, i) => (a, b, k, found, i, ()))
    (fun (_, _, _, _, i) => csz32.toNat - i.toNat)
    (fun (a, b, k, found, i) m2 =>
      m2 = m1 ∧ i.toNat ≤ csz32.toNat ∧
      (k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2) ∧
      (1 ≤ k.toNat → a.toNat < 2 * h.cur_vars.toNat ∧ vs.values[a.toNat]?.getD 0#8 = 0#8) ∧
      (k.toNat = 2 → b.toNat < 2 * h.cur_vars.toNat ∧ vs.values[b.toNat]?.getD 0#8 = 0#8) ∧
      ∀ j < i.toNat,
        let lj := (vs.arena[cr.toNat + 3 + j]?.getD 0#32).toNat
        vs.values[lj]?.getD 0#8 = 255#8 ∨ (found = true ∧ lj = lit.toNat) ∨
          (1 ≤ k.toNat ∧ lj = a.toNat) ∨ (k.toNat = 2 ∧ lj = b.toNat))
    ?_ ?_
  · intro Jli hJli
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJli (0#32, 0#32, 0#32, false, 0#32) m1
          ⟨rfl, Nat.zero_le _, Or.inl rfl,
            fun h => by rw [show (0#32).toNat = 0 from rfl] at h; omega,
            fun h => by rw [show (0#32).toNat = 0 from rfl] at h; omega,
            fun j hj => by rw [show (0#32).toNat = 0 from rfl] at hj; omega⟩
  · rintro Jli ⟨a, b, k, found, i⟩ m2 ⟨hm_eq, hi_le, hk_dom, ha_inv, hb_inv, hcov⟩ ihl
    subst hm_eq
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i.toNat < csz32.toNat := by assumption
          have hli_mem : (vs.arena[cr.toNat + 3 + i.toNat]'(by omega)).toNat ∈
              arenaClauseLits vs.arena cr.toNat :=
            arena_lit_mem_clauseLits vs.arena cr.toNat i.toNat
              (by rw [hcsz_eq]; exact hi_lt) (by rw [hcsz_eq]; omega)
          have hli_lt : (vs.arena[cr.toNat + 3 + i.toNat]'(by omega)).toNat <
              2 * h.cur_vars.toNat := har.lits_lt cr.toNat hcr_mem hng _ hli_mem
          have hcr3_w : cr.toNat + i.toNat + 3 = cr.toNat + 3 + i.toNat := by omega
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hJl (a, b, k, found, false, i) m2 ⟨rfl, fun h => Bool.noConfusion h⟩
            · ftactic =>
                let l32 := vs.arena[cr.toNat + 3 + i.toNat]'(by omega)
                have hl32_lt : l32.toNat < 2 * h.cur_vars.toNat := hli_lt
                have hl32_val : l32.toNat < vs.values.length := by omega
                have hcr3_bd : cr.toNat + i.toNat + 3 < vs.arena.length := by omega
                have hl32_w : vs.arena[cr.toNat + i.toNat + 3]'hcr3_bd = l32 := by
                  simp only [hcr3_w]; rfl
                have hval_bd' : (vs.arena[cr.toNat + i.toNat + 3]'hcr3_bd).toNat <
                    vs.values.length := by
                  rw [hl32_w]; exact hl32_val
                let v8 := vs.values[l32.toNat]'hl32_val
                have hv8_dom : v8 = 0#8 ∨ v8 = 1#8 ∨ v8 = 255#8 := by
                  have hd := hvs.domain l32.toNat hl32_lt
                  rwa [List.getElem?_eq_getElem (i := l32.toNat) hl32_val, Option.getD_some] at hd
                have hstep_i : (i + 1#32).toNat = i.toNat + 1 := by
                  have : csz32.toNat < 2 ^ 32 := csz32.isLt
                  bv_omega
                refine wp_join_state_pure
                  (ts := [i32, i32, i32, .bool, .bool])
                  (α := BitVec 32 × BitVec 32 × BitVec 32 × Bool)
                  (fun (a', b', k', f') => (a', b', k', f', true, ()))
                  (fun (a', b', k', f') =>
                    (k'.toNat = 0 ∨ k'.toNat = 1 ∨ k'.toNat = 2) ∧
                    (1 ≤ k'.toNat → a'.toNat < 2 * h.cur_vars.toNat ∧
                      vs.values[a'.toNat]?.getD 0#8 = 0#8) ∧
                    (k'.toNat = 2 → b'.toNat < 2 * h.cur_vars.toNat ∧
                      vs.values[b'.toNat]?.getD 0#8 = 0#8) ∧
                    ∀ j < i.toNat + 1,
                      let lj := (vs.arena[cr.toNat + 3 + j]?.getD 0#32).toNat
                      vs.values[lj]?.getD 0#8 = 255#8 ∨ (f' = true ∧ lj = lit.toNat) ∨
                        (1 ≤ k'.toNat ∧ lj = a'.toNat) ∨ (k'.toNat = 2 ∧ lj = b'.toNat))
                  ?_ ?_
                · rintro _ ⟨a', b', k', f'⟩ ⟨hk', ha', hb', hc'⟩
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine ihl (a', b', k', f', i + 1#32) m2 (by dsimp only; rw [hstep_i]; omega)
                        ⟨rfl, by rw [hstep_i]; omega, hk', ha', hb', ?_⟩
                      rw [hstep_i]; exact hc'
                · intro Js_step hJs_step
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hv_sext : (BitVec.signExtend 32 v8) = 0#32 := by
                          simpa only [hl32_w] using (by assumption :
                            BitVec.signExtend 32 (vs.values[
                              (vs.arena[cr.toNat + i.toNat + 3]'hcr3_bd).toNat]'hval_bd') = 0#32)
                        have hv0 : v8 = 0#8 := by
                          rcases hv8_dom with h0 | h1 | h255
                          · exact h0
                          · exfalso; rw [h1] at hv_sext; exact absurd hv_sext (by decide)
                          · exfalso; rw [h255] at hv_sext; exact absurd hv_sext (by decide)
                        have hv_at : vs.values[l32.toNat]?.getD 0#8 = 0#8 := by
                          rw [List.getElem?_eq_getElem (i := l32.toNat) hl32_val, Option.getD_some]
                          exact hv0
                        refine wp_join_state_pure
                          (ts := [i32, i32, i32, .bool, .bool])
                          (α := BitVec 32 × BitVec 32 × BitVec 32 × Bool)
                          (fun (a', b', k', f') => (a', b', k', f', true, ()))
                          (fun (a', b', k', f') =>
                            (k'.toNat = 0 ∨ k'.toNat = 1 ∨ k'.toNat = 2) ∧
                            (1 ≤ k'.toNat → a'.toNat < 2 * h.cur_vars.toNat ∧
                              vs.values[a'.toNat]?.getD 0#8 = 0#8) ∧
                            (k'.toNat = 2 → b'.toNat < 2 * h.cur_vars.toNat ∧
                              vs.values[b'.toNat]?.getD 0#8 = 0#8) ∧
                            ∀ j < i.toNat + 1,
                              let lj := (vs.arena[cr.toNat + 3 + j]?.getD 0#32).toNat
                              vs.values[lj]?.getD 0#8 = 255#8 ∨ (f' = true ∧ lj = lit.toNat) ∨
                                (1 ≤ k'.toNat ∧ lj = a'.toNat) ∨ (k'.toNat = 2 ∧ lj = b'.toNat))
                          (fun _ st hst => by
                            rw [Blocks.get_here]; dsimp only
                            exact hJs_step st hst)
                          ?_
                        · intro Jv0 hJv0
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hlit_eq : l32 = lit := by
                                  simpa only [hl32_w] using (by assumption :
                                    vs.arena[cr.toNat + i.toNat + 3]'hcr3_bd = lit)
                                refine hJv0 (a, b, k, true) ⟨hk_dom, ha_inv, hb_inv, fun j hj => ?_⟩
                                by_cases hji : j = i.toNat
                                · subst hji; dsimp only
                                  rw [List.getElem?_eq_getElem (i := cr.toNat + 3 + i.toNat)
                                      (by omega),
                                    Option.getD_some]
                                  exact Or.inr (Or.inl ⟨rfl, congrArg BitVec.toNat hlit_eq⟩)
                                · rcases hcov j (by omega) with h | ⟨_, h⟩ | h | h
                                  · exact Or.inl h
                                  · exact Or.inr (Or.inl ⟨rfl, h⟩)
                                  · exact Or.inr (Or.inr (Or.inl h))
                                  · exact Or.inr (Or.inr (Or.inr h))
                            · ftactic =>
                                refine wp_join_state_pure
                                  (ts := [i32, i32, i32, .bool])
                                  (α := BitVec 32 × BitVec 32 × BitVec 32)
                                  (fun (a', b', k') => (a', b', k', true, ()))
                                  (fun (a', b', k') =>
                                    (k'.toNat = 0 ∨ k'.toNat = 1 ∨ k'.toNat = 2) ∧
                                    (1 ≤ k'.toNat → a'.toNat < 2 * h.cur_vars.toNat ∧
                                      vs.values[a'.toNat]?.getD 0#8 = 0#8) ∧
                                    (k'.toNat = 2 → b'.toNat < 2 * h.cur_vars.toNat ∧
                                      vs.values[b'.toNat]?.getD 0#8 = 0#8) ∧
                                    ∀ j < i.toNat + 1,
                                      let lj := (vs.arena[cr.toNat + 3 + j]?.getD 0#32).toNat
                                      vs.values[lj]?.getD 0#8 = 255#8 ∨
                                        (found = true ∧ lj = lit.toNat) ∨
                                        (1 ≤ k'.toNat ∧ lj = a'.toNat) ∨
                                        (k'.toNat = 2 ∧ lj = b'.toNat))
                                  (fun _ st hst => by
                                    rw [Blocks.get_here]; dsimp only
                                    exact hJv0 (st.1, st.2.1, st.2.2, found) hst)
                                  ?_
                                · intro Jk hJk
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hk0 : k = 0#32 := by assumption
                                        have hk0_n : k.toNat = 0 := by rw [hk0]; rfl
                                        rw [hl32_w]
                                        refine hJk (l32, b, 1#32) ⟨Or.inr (Or.inl rfl),
                                          fun _ => ⟨hl32_lt, hv_at⟩,
                                          fun h => by
                                            rw [show (1#32).toNat = 1 from rfl] at h; omega,
                                          fun j hj => ?_⟩
                                        by_cases hji : j = i.toNat
                                        · subst hji; dsimp only
                                          rw [List.getElem?_eq_getElem
                                              (i := cr.toNat + 3 + i.toNat) (by omega),
                                            Option.getD_some]
                                          exact Or.inr (Or.inr (Or.inl ⟨by
                                            rw [show (1#32).toNat = 1 from rfl]
                                            exact Nat.le_refl _, rfl⟩))
                                        · rcases hcov j (by omega) with
                                              h | h | ⟨hk1, _⟩ | ⟨hk2, _⟩
                                          · exact Or.inl h
                                          · exact Or.inr (Or.inl h)
                                          · omega
                                          · omega
                                    · ftactic =>
                                        have hk1 : k = 1#32 := by assumption
                                        have hk1_n : k.toNat = 1 := by rw [hk1]; rfl
                                        rw [hl32_w]
                                        refine hJk (a, l32, 2#32) ⟨Or.inr (Or.inr rfl),
                                          fun _ => ha_inv (by omega),
                                          fun _ => ⟨hl32_lt, hv_at⟩,
                                          fun j hj => ?_⟩
                                        by_cases hji : j = i.toNat
                                        · subst hji; dsimp only
                                          rw [List.getElem?_eq_getElem
                                              (i := cr.toNat + 3 + i.toNat) (by omega),
                                            Option.getD_some]
                                          exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
                                        · rcases hcov j (by omega) with
                                              h | h | ⟨_, ha⟩ | ⟨hk2, _⟩
                                          · exact Or.inl h
                                          · exact Or.inr (Or.inl h)
                                          · exact Or.inr (Or.inr (Or.inl ⟨by
                                              rw [show (2#32).toNat = 2 from rfl]; omega, ha⟩))
                                          · omega
                                    · ftactic =>
                                        exact hJl (a, b, k, found, false, i) m2
                                          ⟨rfl, fun h => Bool.noConfusion h⟩
                    · ftactic =>
                        have hv_nsgt : (0#32).slt (BitVec.signExtend 32 v8) = false := by
                          simpa only [hl32_w] using (by assumption :
                            (0#32).slt (BitVec.signExtend 32 (vs.values[
                              (vs.arena[cr.toNat + i.toNat + 3]'hcr3_bd).toNat]'hval_bd')) =
                              false)
                        have hv_ne0 : (BitVec.signExtend 32 v8) ≠ 0#32 := by
                          simpa only [hl32_w] using (by assumption :
                            BitVec.signExtend 32 (vs.values[
                              (vs.arena[cr.toNat + i.toNat + 3]'hcr3_bd).toNat]'hval_bd') ≠ 0#32)
                        have hv255 : v8 = 255#8 := by
                          rcases hv8_dom with h0 | h1 | h255
                          · exfalso; rw [h0] at hv_ne0; exact hv_ne0 rfl
                          · exfalso; rw [h1] at hv_nsgt
                            exact Bool.false_ne_true (hv_nsgt.symm.trans (by decide))
                          · exact h255
                        refine hJs_step (a, b, k, found) ⟨hk_dom, ha_inv, hb_inv, fun j hj => ?_⟩
                        by_cases hji : j = i.toNat
                        · subst hji; dsimp only
                          rw [List.getElem?_eq_getElem (i := cr.toNat + 3 + i.toNat) (by omega),
                            Option.getD_some]
                          exact Or.inl (by
                            rw [List.getElem?_eq_getElem (i := l32.toNat) hl32_val,
                              Option.getD_some]
                            exact hv255)
                        · exact hcov j (by omega)
      · ftactic =>
          have hi_ge : ¬ i.toNat < csz32.toNat := by assumption
          have hi_eq : i.toNat = csz32.toNat := by omega
          exact hJl (a, b, k, found, true, i) m2
            ⟨rfl, fun _ => ⟨hk_dom, ha_inv, hb_inv, hi_eq ▸ hcov⟩⟩

/-- Canonical WP soundness proof for `kissat_congruence_copy_condbin`. -/
public theorem kissat_congruence_copy_condbin_wp (Γ : Env)
    (hSort : Γ.Has "kissat_congruence_u64_sort" congU64SortSpec) :
    ∀ a m Q X, congCopyCondbinSpec a m Q X →
      Func.wp Γ kissat_congruence_copy_condbin_body a m Q X := by
  rintro ⟨hp, lit, out, cap, ⟨⟩⟩ m0 Q X
    ⟨F_cur, h, vs, out0, R, hbd, hlen, har, hmws, hvs, hcl0, hdm, hlit, hcap_len, hcap_bd,
      hm0, hQ⟩
  unfold Func.wp kissat_congruence_copy_condbin_body
  have hmv := hbd.max_vars_lt
  unfold dimacsBound at hmv
  have hcv := hbd.cur_vars_le
  have hac := hbd.arena_cap_lt
  unfold dimacsBound at hac
  have hal := hbd.arena_len_le
  have hwc := hbd.wcap_lt
  unfold dimacsBound at hwc
  have hwl := hbd.wlen_le
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hwstk_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hval_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  simp only [congCopyCondbinArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm0
  sym =>
    fsteps_nogrp
    ftactic =>
      have hdm_ne : h.dense_mode ≠ 0#64 := hdm
      rw [ModeWatchesInv, ite_eq_right (fun h0 => absurd h0 hdm_ne)] at hmws
      have hwlay := hmws.layout
      have hwsl := hmws.slices lit.toNat hlit
      have hwb := hwlay.bounds lit.toNat hlit
      have hwoff_eq : (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat]'(by omega))).toNat =
          watchOff vs.watch_vec lit.toNat := by
        rw [Common.bv32_setWidth64_toNat]
        simp only [watchOff,
          List.getElem?_eq_getElem (by omega : 2 * lit.toNat < vs.watch_vec.length),
          Option.getD_some]
      have hwsz_eq : (BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'(by omega))).toNat =
          watchSize vs.watch_vec lit.toNat := by
        rw [Common.bv32_setWidth64_toNat]
        simp only [watchSize,
          List.getElem?_eq_getElem (by omega : 2 * lit.toNat + 1 < vs.watch_vec.length),
          Option.getD_some]
      let ofs0 : BitVec 64 := BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat]'(by omega))
      let end0 : BitVec 64 := ofs0 + BitVec.setWidth 64 (vs.watch_vec[2 * lit.toNat + 1]'(by omega))
      have h1_w : (vs.watch_vec[2 * lit.toNat]'(by omega)).toNat =
          watchOff vs.watch_vec lit.toNat := by
        simp only [watchOff,
          List.getElem?_eq_getElem (by omega : 2 * lit.toNat < vs.watch_vec.length),
          Option.getD_some]
      have h2_w : (vs.watch_vec[2 * lit.toNat + 1]'(by omega)).toNat =
          watchSize vs.watch_vec lit.toNat := by
        simp only [watchSize,
          List.getElem?_eq_getElem (by omega : 2 * lit.toNat + 1 < vs.watch_vec.length),
          Option.getD_some]
      have hend0_sum : end0.toNat =
          (vs.watch_vec[2 * lit.toNat]'(by omega)).toNat +
          (vs.watch_vec[2 * lit.toNat + 1]'(by omega)).toNat := by
        dsimp only [end0, ofs0]
        rw [BitVec.toNat_add, Common.bv32_setWidth64_toNat, Common.bv32_setWidth64_toNat,
          Nat.mod_eq_of_lt (by omega)]
      have hend0_eq : end0.toNat =
          watchOff vs.watch_vec lit.toNat + watchSize vs.watch_vec lit.toNat := by
        rw [hend0_sum, h1_w, h2_w]
      have hend0_le : end0.toNat ≤ vs.watch_stk.length := by omega
      refine wp_join_state (ts := [i64, i64])
        (α := BitVec 64 × BitVec 64 × List (BitVec 64))
        (fun (p_unused, cnt, _) => (p_unused, cnt, ()))
        (fun (_, cnt, out1) m1 =>
          out1.length = cap.toNat ∧ cnt.toNat ≤ cap.toNat ∧
          (∀ k < cnt.toNat, CondBinElemOk F_cur h.cur_vars.toNat lit.toNat
            (out1[k]?.getD 0#64)) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
            array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
            array (t := i8) h.values vs.values ⋆ array64 out out1 ⋆ R) m1)
        ?_ ?_
      · rintro _ ⟨_, cnt, out1⟩ m1 ⟨hlen1, hcnt1, helms1, hm1⟩
        rw [Blocks.get_here]; dsimp only
        exact condbin_dedup_wp hSort hcap_bd hlen1 hcnt1 helms1 hm1 hQ
      · intro Js hJs
        refine wp_while_state (ts := [i64, i64])
          (α := BitVec 64 × BitVec 64 × List (BitVec 64))
          (fun (p, cnt, _) => (p, cnt, ()))
          (fun (p, _, _) => end0.toNat - p.toNat)
          (fun (p, cnt, out1) m1 =>
            ofs0.toNat ≤ p.toNat ∧ p.toNat ≤ end0.toNat ∧
            DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
              lit.toNat p.toNat (end0.toNat - p.toNat) ∧
            out1.length = cap.toNat ∧ cnt.toNat ≤ cap.toNat ∧
            (∀ k < cnt.toNat, CondBinElemOk F_cur h.cur_vars.toNat lit.toNat
              (out1[k]?.getD 0#64)) ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
              array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
              array (t := i8) h.values vs.values ⋆ array64 out out1 ⋆ R) m1)
          ?_ ?_
        · intro Jw hJw
          sym =>
            fsteps_nogrp
            ftactic =>
              refine hJw (ofs0, 0#64, out0) m0
                ⟨Nat.le_refl _, by rw [hend0_eq, hwoff_eq]; exact Nat.le_add_right _ _,
                  (by rw [hend0_eq, hwoff_eq, Nat.add_sub_cancel_left]; exact hwsl),
                  hcap_len, Nat.zero_le _,
                  fun k hk => by rw [show (0#64).toNat = 0 from rfl] at hk; omega,
                  by framecalc⟩
        · rintro Jw ⟨p, cnt, out1⟩ m1
            ⟨hpo, hpe, hslice, hlen1, hcnt1, helms1, hm1⟩ ihw
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hp_lt : p.toNat < end0.toNat := by rw [hend0_sum]; assumption
                obtain ⟨w0, hw0, hw_case⟩ := @cg_slice_pop_step F_cur h.cur_vars.toNat
                  h.arena_len.toNat vs.arena vs.watch_stk h.dense_mode lit.toNat p.toNat
                  (end0.toNat - p.toNat)
                  (by rw [ite_eq_right (fun h0 => absurd h0 hdm_ne)]; exact hslice)
                  (by omega)
                rw [ite_eq_right (fun h0 => absurd h0 hdm_ne)] at hw_case
                have hw0_at : vs.watch_stk[p.toNat]'(by omega) = w0 := by
                  rw [← Option.some_inj, ← List.getElem?_eq_getElem (by omega)]; exact hw0
                refine wp_join_state (ts := [i64, i64])
                  (α := BitVec 64 × BitVec 64 × List (BitVec 64))
                  (fun (p', cnt', _) => (p', cnt', ()))
                  (fun (p', cnt', out2) m2 =>
                    p.toNat < p'.toNat ∧ p'.toNat ≤ end0.toNat ∧
                    DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat
                      vs.arena vs.watch_stk lit.toNat p'.toNat (end0.toNat - p'.toNat) ∧
                    out2.length = cap.toNat ∧ cnt'.toNat ≤ cap.toNat ∧
                    (∀ k < cnt'.toNat, CondBinElemOk F_cur h.cur_vars.toNat lit.toNat
                      (out2[k]?.getD 0#64)) ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
                      array (t := i32) h.watch_stk vs.watch_stk ⋆
                      array (t := i32) h.arena vs.arena ⋆
                      array (t := i8) h.values vs.values ⋆ array64 out out2 ⋆ R) m2)
                  ?_ ?_
                · rintro _ ⟨p', cnt', out2⟩ m2 ⟨hpp', hp'e, hsl', hl2, hc2, he2, hm2⟩
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ihw (p', cnt', out2) m2 (by dsimp only; omega)
                        ⟨by omega, hp'e, hsl', hl2, hc2, he2, hm2⟩
                · intro Jstep hJstep
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hbin :
                            (vs.watch_stk[p.toNat]'(by omega) &&& 2147483648#32) ≠ 0#32 := by
                          assumption
                        rw [hw0_at] at hbin
                        rcases hw_case with ⟨_, _, hsl1⟩ | ⟨h0, _⟩
                        · have hp1 : (p + 1#64).toNat = p.toNat + 1 := by bv_omega
                          refine hJstep (p + 1#64, cnt, out1) m1
                            ⟨by rw [hp1]; omega, by rw [hp1]; omega,
                              ?_, hlen1, hcnt1, helms1, hm1⟩
                          rw [hp1]
                          simpa only [Nat.sub_add_eq] using hsl1
                        · exact absurd h0 hbin
                    · ftactic =>
                        have hnl :
                            (vs.watch_stk[p.toNat]'(by omega) &&& 2147483648#32) = 0#32 := by
                          assumption
                        rw [hw0_at] at hnl
                        rcases hw_case with ⟨hbin, _⟩ | ⟨_, h2rem, cr, hcr_at, hcr_mem, hsl2⟩
                        · exact absurd hnl hbin
                        · have hcr_val : vs.watch_stk[p.toNat + 1]'(by omega) = cr := by
                            rw [← Option.some_inj, ← List.getElem?_eq_getElem (by omega)]
                            exact hcr_at
                          have hp2 : (p + 2#64).toNat = p.toNat + 2 := by bv_omega
                          refine wp_join_state (ts := [i64])
                            (α := BitVec 64 × List (BitVec 64))
                            (fun (cnt', _) => (cnt', ()))
                            (fun (cnt', out2) m2 =>
                              out2.length = cap.toNat ∧ cnt'.toNat ≤ cap.toNat ∧
                              (∀ k < cnt'.toNat, CondBinElemOk F_cur h.cur_vars.toNat lit.toNat
                                (out2[k]?.getD 0#64)) ∧
                              (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
                                array (t := i32) h.watch_stk vs.watch_stk ⋆
                                array (t := i32) h.arena vs.arena ⋆
                                array (t := i8) h.values vs.values ⋆ array64 out out2 ⋆ R) m2)
                            ?_ ?_
                          · rintro _ ⟨cnt', out2⟩ m2 ⟨hl2, hc2, he2, hm2⟩
                            rw [Blocks.get_here]; dsimp only
                            refine hJstep (p + 2#64, cnt', out2) m2
                              ⟨by rw [hp2]; omega, by rw [hp2]; omega, ?_, hl2, hc2, he2, hm2⟩
                            rw [hp2]
                            rw [ite_eq_right (fun h0 => absurd h0 hdm_ne)] at hsl2
                            simpa only [Nat.sub_add_eq] using hsl2
                          · intro Jcr hJcr
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hcr2_w : (vs.watch_stk[p.toNat + 1]'(by omega)).toNat + 2 <
                                      h.arena_len.toNat := by assumption
                                  have hcr2 : cr.toNat + 2 < h.arena_len.toNat := by rwa [← hcr_val]
                                  refine wp_join_state (ts := [i64])
                                    (α := BitVec 64 × List (BitVec 64))
                                    (fun (cnt', _) => (cnt', ()))
                                    (fun (cnt', out2) m2 =>
                                      out2.length = cap.toNat ∧ cnt'.toNat ≤ cap.toNat ∧
                                      (∀ k < cnt'.toNat, CondBinElemOk F_cur h.cur_vars.toNat
                                        lit.toNat (out2[k]?.getD 0#64)) ∧
                                      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
                                        array (t := i32) h.watch_stk vs.watch_stk ⋆
                                        array (t := i32) h.arena vs.arena ⋆
                                        array (t := i8) h.values vs.values ⋆
                                        array64 out out2 ⋆ R) m2)
                                    (fun _ ⟨cnt', out2⟩ m2 ⟨h1, h2, h3, h4⟩ => by
                                      rw [Blocks.get_here]
                                      exact hJcr (cnt', out2) m2 ⟨h1, h2, h3, h4⟩)
                                    ?_
                                  · intro Jcr2 hJcr2
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hflg0_w : (vs.arena[
                                              (vs.watch_stk[p.toNat + 1]'(by omega)).toNat]'(by
                                              omega) &&& 4718592#32) = 0#32 := by assumption
                                          have hflg0 : (vs.arena[cr.toNat]'(by omega) &&&
                                              4718592#32) = 0#32 := by
                                            simpa only [hcr_val] using hflg0_w
                                          let hdr32 := vs.arena[cr.toNat]'(by omega)
                                          have hflg0' : (hdr32 &&& 4718592#32) = 0#32 := hflg0
                                          have hng : arenaClauseGarb vs.arena cr.toNat = false := by
                                            unfold arenaClauseGarb arenaHdr
                                            rw [List.getElem?_eq_getElem (by omega),
                                              Option.getD_some]
                                            change (hdr32 &&& 524288#32 != 0#32) = false
                                            have h52 : (hdr32 &&& 524288#32) = 0#32 := by
                                              have hdisj :
                                                  (4718592#32 &&& 524288#32) = 524288#32 := by
                                                decide
                                              rw [← hdisj, ← BitVec.and_assoc, hflg0',
                                                BitVec.zero_and]
                                            simp [h52]
                                          let csz32 := vs.arena[cr.toNat + 2]'(by omega)
                                          have hcsz_eq :
                                              arenaClauseSize vs.arena cr.toNat = csz32.toNat := by
                                            unfold arenaClauseSize
                                            rw [List.getElem?_eq_getElem (by omega),
                                              Option.getD_some]
                                          have hrefs := har.refs_wf cr.toNat hcr_mem
                                          have hcbnd :
                                              cr.toNat + 3 + csz32.toNat ≤ h.arena_len.toNat := by
                                            rw [← hcsz_eq]; omega
                                          refine wp_join_state
                                            (ts := [i32, i32, i32, .bool, .bool, i32])
                                            (α := BitVec 32 × BitVec 32 × BitVec 32 ×
                                              Bool × Bool × BitVec 32)
                                            (fun (a, b, k, found, ok, i) =>
                                              (a, b, k, found, ok, i, ()))
                                            (fun (a, b, k, found, ok, _) m2 =>
                                              m2 = m1 ∧
                                              (ok = true →
                                                (k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2) ∧
                                                (1 ≤ k.toNat → a.toNat < 2 * h.cur_vars.toNat ∧
                                                  vs.values[a.toNat]?.getD 0#8 = 0#8) ∧
                                                (k.toNat = 2 → b.toNat < 2 * h.cur_vars.toNat ∧
                                                  vs.values[b.toNat]?.getD 0#8 = 0#8) ∧
                                                ∀ j < csz32.toNat,
                                                  let lj := (vs.arena[cr.toNat + 3 + j]?.getD
                                                    0#32).toNat
                                                  vs.values[lj]?.getD 0#8 = 255#8 ∨
                                                    (found = true ∧ lj = lit.toNat) ∨
                                                    (1 ≤ k.toNat ∧ lj = a.toNat) ∨
                                                    (k.toNat = 2 ∧ lj = b.toNat)))
                                            ?_ ?_
                                          · rintro _ ⟨a, b, k, found, ok, i⟩ m2 ⟨hm_eq, hok⟩
                                            subst hm_eq
                                            rw [Blocks.get_here]; dsimp only
                                            exact condbin_emit_wp har hvs hcr_mem hng hcsz_eq
                                              (by omega) hlen1 hcnt1 helms1 hm1 hok hQ hJcr2
                                          · intro Jl hJl
                                            exact condbin_lits_wp
                                              (by unfold dimacsBound; omega) hal hcv
                                              har_len hval_len har hvs hcr_mem hng hcsz_eq hcbnd
                                              hm1 hcr_val
                                              (by simp only [hcr_val]; rfl) hJl
                                      · ftactic =>
                                          exact hJcr2 (cnt, out1) m1 ⟨hlen1, hcnt1, helms1, hm1⟩
                                      · ftactic =>
                                          exact hJcr2 (cnt, out1) m1 ⟨hlen1, hcnt1, helms1, hm1⟩
                                      · ftactic =>
                                          exact hJcr2 (cnt, out1) m1 ⟨hlen1, hcnt1, helms1, hm1⟩
                              · ftactic =>
                                  exact hJcr (cnt, out1) m1 ⟨hlen1, hcnt1, helms1, hm1⟩
            · ftactic =>
                exact hJs (p, cnt, out1) m1 ⟨hlen1, hcnt1, helms1, hm1⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
