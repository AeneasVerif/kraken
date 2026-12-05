/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Transitive.kissat_transitive_less
public import LeanQbe.T.Examples.Kissat.Spec.Transitive.kissat_transitive_sort_candidates
public import LeanQbe.T.Examples.Kissat.Src.Transitive
import LeanQbe.T.Examples.Kissat.Proofs.Transitive.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Transitive.SortHelpers
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.C0HeadStep

/-!
# FrameCalc WP Soundness Proof for `kissat_transitive_sort_candidates`
(`Proofs.Transitive.kissat_transitive_sort_candidates`)

Verifies `Src.Transitive.kissat_transitive_sort_candidates_body` against
`Spec.Transitive.transitiveSortCandidatesSpec` (median-of-3 quicksort with explicit `work_stk2`
stack + guarded insertion sort keyed by `kissat_transitive_less`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Transitive

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Transitive
open LeanQbe.T.Examples.Kissat.Src.Transitive

private abbrev SortMem5 (hp : BitVec 64) (h : FullHdr) (ws1 ws2 fl : List (BitVec 32))
    (sc : List (BitVec 64)) (qs : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.work_stk2 ws2 ⋆
    array (t := i32) h.flags fl ⋆ array64 h.score sc ⋆ array (t := i32) h.q_stamp qs ⋆ R

private theorem sort_idx4 {k : BitVec 64} {len : Nat} (hlen : len < 2 ^ 62) (hk : k.toNat < len) :
    (k * 4#64).toNat / 4 = k.toNat := by
  bv_omega

private theorem transLe_min_step {h : FullHdr} {fl : List (BitVec 32)} {sc : List (BitVec 64)}
    {qs : List (BitVec 32)} {ws : List (BitVec 32)} {n ii : Nat}
    (hii_pos : 0 < ii) (hii_lt : ii < n) (hlen : n ≤ ws.length)
    (hinv : ∀ j, ii ≤ j → j < n →
      transLessBool h fl sc qs (ws[j]?.getD 0#32) (ws[ii]?.getD 0#32) = false)
    (hlt : transLessBool h fl sc qs (ws[ii]?.getD 0#32) (ws[ii - 1]?.getD 0#32) = true) :
    let ws' := (ws.set (ii - 1) (ws[ii]?.getD 0#32)).set ii (ws[ii - 1]?.getD 0#32)
    ∀ j, ii - 1 ≤ j → j < n →
      transLessBool h fl sc qs (ws'[j]?.getD 0#32) (ws'[ii - 1]?.getD 0#32) = false := by
  intro ws' j hj1 hj2
  have h1 : ii - 1 < ws.length := by omega
  have h2 : ii < (ws.set (ii - 1) (ws[ii]?.getD 0#32)).length := by simp; omega
  have heq_min : ws'[ii - 1]?.getD 0#32 = ws[ii]?.getD 0#32 := by
    dsimp only [ws']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self h1, Option.getD_some]
  rw [heq_min]
  by_cases hj_lo : j = ii - 1
  · subst j; rw [heq_min]; exact transLessBool_irrefl h fl sc qs _
  · by_cases hj_ii : j = ii
    · subst j
      have heq_ii : ws'[ii]?.getD 0#32 = ws[ii - 1]?.getD 0#32 := by
        dsimp only [ws']; rw [List.getElem?_set_self h2, Option.getD_some]
      rw [heq_ii]
      exact transLessBool_le_of_lt hlt
    · have heq_j : ws'[j]?.getD 0#32 = ws[j]?.getD 0#32 := by
        dsimp only [ws']
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      rw [heq_j]
      exact hinv j (by omega) hj2

private theorem transLe_min_keep {h : FullHdr} {fl : List (BitVec 32)} {sc : List (BitVec 64)}
    {qs : List (BitVec 32)} {ws : List (BitVec 32)} {n ii : Nat}
    (_hii_pos : 0 < ii) (_hii_lt : ii < n) (_hlen : n ≤ ws.length)
    (hinv : ∀ j, ii ≤ j → j < n →
      transLessBool h fl sc qs (ws[j]?.getD 0#32) (ws[ii]?.getD 0#32) = false)
    (hnlt : transLessBool h fl sc qs (ws[ii]?.getD 0#32) (ws[ii - 1]?.getD 0#32) = false) :
    ∀ j, ii - 1 ≤ j → j < n →
      transLessBool h fl sc qs (ws[j]?.getD 0#32) (ws[ii - 1]?.getD 0#32) = false := by
  intro j hj1 hj2
  by_cases hj_lo : j = ii - 1
  · subst j; exact transLessBool_irrefl h fl sc qs _
  · exact transLessBool_trans_le hnlt (hinv j (by omega) hj2)

private abbrev qsIPartAst {rs : List Ty} (hp work_stk1 ip_init : BitVec 64)
    (pivot : BitVec 32) (J : Cont [i64]) : Expr Val Cont rs :=
  Expr.group (sig := [[i64]])
    (fun Js_2 =>
      Blocks.cons
        (fun p =>
          Expr.jnz (Arg.imm true)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p.fst, Arg.imm 1, PUnit.unit) }
              fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) }
                fun p_6 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var work_stk1, Arg.var p_6.fst, PUnit.unit) }
                  fun p_7 =>
                  Expr.load i32 (Arg.var p_7.fst) fun ld_1 =>
                    Expr.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_transitive_less"
                      (Arg.var hp, Arg.var ld_1, Arg.var pivot, PUnit.unit)
                      fun p_8 =>
                      Expr.jnz (Arg.var p_8.fst)
                        (Expr.jump Js_2.fst (Arg.var p.fst, PUnit.unit))
                        (Expr.jump J (Arg.var p.fst, PUnit.unit)))
            (Expr.jump J (Arg.var p.fst, PUnit.unit)))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.var ip_init, PUnit.unit)

private theorem qs_i_part_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hLess : Γ.Has "kissat_transitive_less" transitiveLessSpec)
    {hp : BitVec 64} {h : FullHdr} {ws1 ws2 wsP ws2L fl : List (BitVec 32)}
    {sc : List (BitVec 64)} {qs : List (BitVec 32)} {R : Mem 64 → Prop} {n : BitVec 64}
    {l r ip : BitVec 64} {pivot : BitVec 32} {mP : Mem 64} {J : Cont [i64]}
    (hok : TransSortOk ws1 ws2 fl sc qs n)
    (hlenP : wsP.length = ws1.length) (hsubP : TransCandsSubset ws1 wsP n.toNat)
    (hpiv_fl : pivot.toNat < fl.length) (hpiv_sc : pivot.toNat < sc.length)
    (hpiv_qs : pivot.toNat < qs.length)
    (hrn : r.toNat < n.toNat) (hl_ip : l.toNat ≤ ip.toNat)
    (hk0 : ∃ k, ip.toNat < k ∧ k ≤ r.toNat - 1 ∧
      transLessBool h fl sc qs (wsP[k]?.getD 0#32) pivot = false)
    (hmP : SortMem5 hp h wsP ws2L fl sc qs R mP)
    (hBrk : ∀ ip', ip.toNat < ip'.toNat → l.toNat + 1 ≤ ip'.toNat → ip'.toNat ≤ r.toNat - 1 →
      transLessBool h fl sc qs (wsP[ip'.toNat]?.getD 0#32) pivot = false →
      J (ip', PUnit.unit) mP) :
    wp Γ Q X (qsIPartAst hp h.work_stk1 ip pivot J) mP := by
  have hn_le := hok.n_le
  have hws1_lt := hok.ws1_lt
  let InvI : BitVec 64 → Mem 64 → Prop := fun ipi m' =>
    m' = mP ∧ ip.toNat ≤ ipi.toNat ∧ l.toNat ≤ ipi.toNat ∧
    (∃ k, ipi.toNat < k ∧ k ≤ r.toNat - 1 ∧
      transLessBool h fl sc qs (wsP[k]?.getD 0#32) pivot = false)
  unfold qsIPartAst
  refine wp_while_state1 (t := i64) (α := BitVec 64) (fun x => x)
    (fun ipi => r.toNat - 1 - ipi.toNat) InvI ?_ ?_
  · intro _ hIn
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨rfl, Nat.le_refl _, hl_ip, hk0⟩
  · rintro _ ipi m' ⟨hm'_eq, hip_le, hl_ipi, k, hipi_k, hk_r1, hkpiv⟩ hIn
    subst hm'_eq
    rw [Blocks.get_here]; dsimp only
    have hip1_eq : (ipi + 1).toNat = ipi.toNat + 1 := by
      have h1 : ipi.toNat < 2 ^ 62 := by omega
      bv_omega
    have hidx_ip1 : ((ipi + 1#64) * 4#64).toNat / 4 = ipi.toNat + 1 := by
      have h1 : (ipi + 1#64).toNat = ipi.toNat + 1 := hip1_eq
      rw [← h1]; exact sort_idx4 hws1_lt (by rw [h1]; omega)
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_call_of_spec _ _ (hLess _ m' _ X ?_)
        dsimp only [transitiveLessSpec, vals, Arg.val]
        refine ⟨h, fl, sc, qs,
          array (t := i32) h.work_stk1 wsP ⋆ array (t := i32) h.work_stk2 ws2L ⋆ R,
          by
            simp only [hidx_ip1]
            exact {
              a_lt_fl := cand_lt_len hsubP hok.cands_lt_fl
                (i := ipi.toNat + 1) (by omega) (by omega)
              b_lt_fl := hpiv_fl
              a_lt_sc := cand_lt_len hsubP hok.cands_lt_sc
                (i := ipi.toNat + 1) (by omega) (by omega)
              b_lt_sc := hpiv_sc
              a_lt_qs := cand_lt_len hsubP hok.cands_lt_qs
                (i := ipi.toNat + 1) (by omega) (by omega)
              b_lt_qs := hpiv_qs
              fl_lt := hok.fl_lt
              sc_lt := hok.sc_lt
              qs_lt := hok.qs_lt },
          by framecalc, ?_⟩
        intro resi hresi
        sym =>
          fsteps_nogrp
          · ftactic => rw [hip1_eq]; omega
          · ftactic =>
              have hlt_ipi : transLessBool h fl sc qs (wsP[ipi.toNat + 1]?.getD 0#32)
                  pivot = true := by
                simp only [List.getElem?_eq_getElem (by omega : ipi.toNat + 1 < wsP.length),
                  Option.getD_some]
                simp only [hidx_ip1] at hresi
                rw [← hresi]; assumption
              have hip1_lt_k : (ipi + 1).toNat < k := by
                by_cases heq : ipi.toNat + 1 = k
                · rw [← heq] at hkpiv; rw [hlt_ipi] at hkpiv; cases hkpiv
                · rw [hip1_eq]; omega
              exact ⟨rfl, by rw [hip1_eq]; omega, by rw [hip1_eq]; omega,
                k, hip1_lt_k, hk_r1, hkpiv⟩
          · ftactic => rw [hip1_eq]; omega
          · ftactic => rw [hip1_eq]; omega
          · ftactic => rw [hip1_eq]; omega
          · ftactic =>
              rw [hip1_eq]
              simp only [List.getElem?_eq_getElem (by omega : ipi.toNat + 1 < wsP.length),
                Option.getD_some]
              simp only [hidx_ip1] at hresi
              rw [← hresi]; assumption

private abbrev qsJPartAst {rs : List Ty} (hp work_stk1 l_part jp_init : BitVec 64)
    (pivot : BitVec 32) (J : Cont [i64]) : Expr Val Cont rs :=
  Expr.group (sig := [[i64]])
    (fun Js_3 =>
      Blocks.cons
        (fun p_7 =>
          Expr.jnz (Arg.imm true)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.sub i64,
                args := (Arg.var p_7.fst, Arg.imm 1, PUnit.unit) }
              fun p_8 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_8.fst, Arg.imm 4, PUnit.unit) }
                fun p_9 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var work_stk1, Arg.var p_9.fst, PUnit.unit) }
                  fun p_10 =>
                  Expr.load i32 (Arg.var p_10.fst) fun ld_1 =>
                    Expr.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_transitive_less"
                      (Arg.var hp, Arg.var pivot, Arg.var ld_1, PUnit.unit)
                      fun p_11 =>
                      Expr.jnz (Arg.var p_11.fst)
                        (Expr.let_
                          { sig := [i64, i64], code := OpCode.cmp .eq i64 Ty.bool rfl,
                            args := (Arg.var p_8.fst, Arg.var l_part, PUnit.unit) }
                          fun p =>
                          Expr.jnz (Arg.var p.fst)
                            (Expr.jump J (Arg.var p_8.fst, PUnit.unit))
                            (Expr.jump Js_3.fst (Arg.var p_8.fst, PUnit.unit)))
                        (Expr.jump J (Arg.var p_8.fst, PUnit.unit)))
            (Expr.jump J (Arg.var p_7.fst, PUnit.unit)))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.var jp_init, PUnit.unit)

private theorem qs_j_part_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hLess : Γ.Has "kissat_transitive_less" transitiveLessSpec)
    {hp : BitVec 64} {h : FullHdr} {ws1 ws2 wsP ws2L fl : List (BitVec 32)}
    {sc : List (BitVec 64)} {qs : List (BitVec 32)} {R : Mem 64 → Prop} {n : BitVec 64}
    {l r jp : BitVec 64} {pivot : BitVec 32} {mP : Mem 64} {J : Cont [i64]}
    (hok : TransSortOk ws1 ws2 fl sc qs n)
    (hlenP : wsP.length = ws1.length) (hsubP : TransCandsSubset ws1 wsP n.toNat)
    (hpiv_fl : pivot.toNat < fl.length) (hpiv_sc : pivot.toNat < sc.length)
    (hpiv_qs : pivot.toNat < qs.length)
    (hrn : r.toNat < n.toNat) (hl1_jp : l.toNat + 1 < jp.toNat) (hjp_r1 : jp.toNat ≤ r.toNat - 1)
    (hmP : SortMem5 hp h wsP ws2L fl sc qs R mP)
    (hBrk : ∀ jp', l.toNat + 1 ≤ jp'.toNat → jp'.toNat < jp.toNat → J (jp', PUnit.unit) mP) :
    wp Γ Q X (qsJPartAst hp h.work_stk1 (l + 1#64) jp pivot J) mP := by
  have hn_le := hok.n_le
  have hws1_lt := hok.ws1_lt
  have hl1_eq : (l + 1#64).toNat = l.toNat + 1 := by
    have h1 : l.toNat < 2 ^ 62 := by omega
    bv_omega
  let InvJ : BitVec 64 → Mem 64 → Prop := fun jpj m' =>
    m' = mP ∧ l.toNat + 1 < jpj.toNat ∧ jpj.toNat ≤ jp.toNat
  unfold qsJPartAst
  refine wp_while_state1 (t := i64) (α := BitVec 64) (fun x => x)
    (fun jpj => jpj.toNat - (l.toNat + 1)) InvJ ?_ ?_
  · intro _ hIn
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨rfl, hl1_jp, Nat.le_refl _⟩
  · rintro _ jpj m' ⟨hm'_eq, hl1_jpj, hjpj_le⟩ hIn
    subst hm'_eq
    rw [Blocks.get_here]; dsimp only
    have hjp1_eq : (jpj - 1).toNat = jpj.toNat - 1 := by bv_omega
    have hidx_jp1 : ((jpj - 1#64) * 4#64).toNat / 4 = jpj.toNat - 1 := by
      have h1 : (jpj - 1#64).toNat = jpj.toNat - 1 := hjp1_eq
      rw [← h1]; exact sort_idx4 hws1_lt (by rw [h1]; omega)
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_call_of_spec _ _ (hLess _ m' _ X ?_)
        dsimp only [transitiveLessSpec, vals, Arg.val]
        refine ⟨h, fl, sc, qs,
          array (t := i32) h.work_stk1 wsP ⋆ array (t := i32) h.work_stk2 ws2L ⋆ R,
          by
            simp only [hidx_jp1]
            exact {
              a_lt_fl := hpiv_fl
              b_lt_fl := cand_lt_len hsubP hok.cands_lt_fl
                (i := jpj.toNat - 1) (by omega) (by omega)
              a_lt_sc := hpiv_sc
              b_lt_sc := cand_lt_len hsubP hok.cands_lt_sc
                (i := jpj.toNat - 1) (by omega) (by omega)
              a_lt_qs := hpiv_qs
              b_lt_qs := cand_lt_len hsubP hok.cands_lt_qs
                (i := jpj.toNat - 1) (by omega) (by omega)
              fl_lt := hok.fl_lt
              sc_lt := hok.sc_lt
              qs_lt := hok.qs_lt },
          by framecalc, ?_⟩
        intro _ _
        sym =>
          fsteps_nogrp
          · ftactic => rw [hjp1_eq]; omega
          · ftactic => rw [hjp1_eq]; omega
          · ftactic =>
              change (jpj - 1).toNat - (l.toNat + 1) < jpj.toNat - (l.toNat + 1)
              rw [hjp1_eq]; omega
          · ftactic =>
              have hne_l1 : (jpj - 1).toNat ≠ (l + 1#64).toNat := by
                intro heq; exact absurd (BitVec.eq_of_toNat_eq heq) (by assumption)
              exact ⟨rfl, by rw [hjp1_eq]; rw [hl1_eq] at hne_l1; omega,
                by rw [hjp1_eq]; omega⟩
          · ftactic => rw [hjp1_eq]; omega
          · ftactic => rw [hjp1_eq]; omega

private abbrev qsPartAst {rs : List Ty} (hp work_stk1 l_part ip_init jp_init : BitVec 64)
    (t_init pivot : BitVec 32) (B : Cont [i32, i64, i64]) : Expr Val Cont rs :=
  Expr.group (sig := [[i32, i64, i64]])
    (fun Js_1 =>
      Blocks.cons
        (fun p_5 =>
          Expr.jnz (Arg.imm true)
            (Expr.group (sig := [[i64]])
              (fun _Js_2 =>
                Blocks.cons
                  (fun p_6 =>
                    Expr.group (sig := [[i64]])
                      (fun _Js_3 =>
                        Blocks.cons
                          (fun p =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool rfl,
                                args := (Arg.var p_6.fst, Arg.var p.fst, PUnit.unit) }
                              fun p_7 =>
                              Expr.jnz (Arg.var p_7.fst)
                                (Expr.jump B
                                  (Arg.var p_5.fst, Arg.var p_6.fst, Arg.var p.fst, PUnit.unit))
                                (Expr.let_
                                  { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.var p_6.fst, Arg.imm 4, PUnit.unit) }
                                  fun p_8 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var work_stk1, Arg.var p_8.fst, PUnit.unit) }
                                    fun p_9 =>
                                    Expr.load i32 (Arg.var p_9.fst) fun ld =>
                                      Expr.let_
                                        { sig := [i64, i64], code := OpCode.mul i64,
                                          args := (Arg.var p_6.fst, Arg.imm 4, PUnit.unit) }
                                        fun p_10 =>
                                        Expr.let_
                                          { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var work_stk1, Arg.var p_10.fst,
                                              PUnit.unit) }
                                          fun p_11 =>
                                          Expr.let_
                                            { sig := [i64, i64], code := OpCode.mul i64,
                                              args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) }
                                            fun p_12 =>
                                            Expr.let_
                                              { sig := [i64, i64], code := OpCode.add i64,
                                                args := (Arg.var work_stk1, Arg.var p_12.fst,
                                                  PUnit.unit) }
                                              fun p_13 =>
                                              Expr.load i32 (Arg.var p_13.fst) fun ld_1 =>
                                                Expr.store (Arg.var ld_1) (Arg.var p_11.fst)
                                                  (Expr.let_
                                                    { sig := [i64, i64], code := OpCode.mul i64,
                                                      args := (Arg.var p.fst, Arg.imm 4,
                                                        PUnit.unit) }
                                                    fun p_14 =>
                                                    Expr.let_
                                                      { sig := [i64, i64], code := OpCode.add i64,
                                                        args := (Arg.var work_stk1,
                                                          Arg.var p_14.fst, PUnit.unit) }
                                                      fun p_15 =>
                                                      Expr.store (Arg.var ld) (Arg.var p_15.fst)
                                                        (Expr.jump Js_1.fst
                                                          (Arg.var ld, Arg.var p_6.fst,
                                                            Arg.var p.fst, PUnit.unit)))))
                          Blocks.nil)
                      fun Js => qsJPartAst hp work_stk1 l_part p_5.snd.snd.fst pivot Js.fst)
                  Blocks.nil)
              fun Js => qsIPartAst hp work_stk1 p_5.snd.fst pivot Js.fst)
            (Expr.jump B (Arg.var p_5.fst, Arg.var p_5.snd.fst, Arg.var p_5.snd.snd.fst,
              PUnit.unit)))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.var t_init, Arg.var ip_init, Arg.var jp_init, PUnit.unit)

private theorem qs_part_loop_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hLess : Γ.Has "kissat_transitive_less" transitiveLessSpec)
    {hp : BitVec 64} {h : FullHdr} {ws1 ws2 ws3' ws2L fl : List (BitVec 32)}
    {sc : List (BitVec 64)} {qs : List (BitVec 32)} {R : Mem 64 → Prop} {n : BitVec 64}
    {l r ip0 jp0 : BitVec 64} {t0 pivot : BitVec 32} {m3 : Mem 64}
    {B : Cont [i32, i64, i64]}
    (hok : TransSortOk ws1 ws2 fl sc qs n)
    (hlen3' : ws3'.length = ws1.length) (hsub3' : TransCandsSubset ws1 ws3' n.toNat)
    (hpiv_fl : pivot.toNat < fl.length) (hpiv_sc : pivot.toNat < sc.length)
    (hpiv_qs : pivot.toNat < qs.length)
    (hlr : l.toNat + 10 < r.toNat) (hrn : r.toNat < n.toNat)
    (hl_ip0 : l.toNat ≤ ip0.toNat) (hip0_jp0 : ip0.toNat < jp0.toNat)
    (hl1_jp0 : l.toNat + 1 < jp0.toNat) (hjp0_r1 : jp0.toNat ≤ r.toNat - 1)
    (hk0 : ∃ k, ip0.toNat < k ∧ k ≤ r.toNat - 1 ∧
      transLessBool h fl sc qs (ws3'[k]?.getD 0#32) pivot = false)
    (hm3 : SortMem5 hp h ws3' ws2L fl sc qs R m3)
    (hBrk : ∀ wsB tB ipB jpB mB, l.toNat + 1 ≤ ipB.toNat → ipB.toNat ≤ r.toNat - 1 →
      wsB.length = ws1.length → TransCandsSubset ws1 wsB n.toNat →
      SortMem5 hp h wsB ws2L fl sc qs R mB → B (tB, ipB, jpB, PUnit.unit) mB) :
    wp Γ Q X (qsPartAst hp h.work_stk1 (l + 1#64) ip0 jp0 t0 pivot B) m3 := by
  have hn_le := hok.n_le
  have hws1_lt := hok.ws1_lt
  let Inv : (List (BitVec 32) × BitVec 32 × BitVec 64 × BitVec 64) → Mem 64 → Prop :=
    fun (wsP, _, ip, jp) mP =>
      l.toNat ≤ ip.toNat ∧ ip.toNat < jp.toNat ∧ l.toNat + 1 < jp.toNat ∧ jp.toNat ≤ r.toNat - 1 ∧
      (∃ k, ip.toNat < k ∧ k ≤ r.toNat - 1 ∧
        transLessBool h fl sc qs (wsP[k]?.getD 0#32) pivot = false) ∧
      wsP.length = ws1.length ∧ TransCandsSubset ws1 wsP n.toNat ∧
      SortMem5 hp h wsP ws2L fl sc qs R mP
  unfold qsPartAst
  refine wp_while_state (ts := [i32, i64, i64])
    (α := List (BitVec 32) × BitVec 32 × BitVec 64 × BitVec 64)
    (fun (_, t, ip, jp) => (t, ip, jp, PUnit.unit))
    (fun (_, _, ip, jp) => jp.toNat - ip.toNat) Inv ?_ ?_
  · intro _ hIn
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hIn (ws3', t0, ip0, jp0) m3
          ⟨hl_ip0, hip0_jp0, hl1_jp0, hjp0_r1, hk0, hlen3', hsub3', hm3⟩
  · rintro _ ⟨wsP, tP, ip, jp⟩ mP ⟨hl_ip, hip_jp, hl1_jp, hjp_r1, hk_piv, hlenP, hsubP, hmP⟩ hIn
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group (ts := [i64]) (fun (ip', _) m' =>
          m' = mP ∧ ip.toNat < ip'.toNat ∧ l.toNat + 1 ≤ ip'.toNat ∧ ip'.toNat ≤ r.toNat - 1 ∧
          transLessBool h fl sc qs (wsP[ip'.toNat]?.getD 0#32) pivot = false) ?_ ?_
        · rintro _ ⟨ip', ⟨⟩⟩ m' ⟨hm'_eq, hip_lt, hl1_ip', hip'_r1, hnpiv⟩
          rw [hm'_eq, Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [i64]) (fun (jp', _) m'' =>
                m'' = mP ∧ l.toNat + 1 ≤ jp'.toNat ∧ jp'.toNat < jp.toNat) ?_ ?_
              · rintro _ ⟨jp', ⟨⟩⟩ m'' ⟨hm''_eq, hl1_jp', hjp'_lt⟩
                rw [hm''_eq, Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact hBrk wsP tP ip' jp' mP hl1_ip' hip'_r1 hlenP hsubP hmP
                  · ftactic =>
                      have hip'_jp' : ip'.toNat < jp'.toNat := by bv_omega
                      have hidx_ip' : (ip' * 4#64).toNat / 4 = ip'.toNat :=
                        sort_idx4 hws1_lt (by omega)
                      have hidx_jp' : (jp' * 4#64).toNat / 4 = jp'.toNat :=
                        sort_idx4 hws1_lt (by omega)
                      let wsP' := (wsP.set ip'.toNat (wsP[jp'.toNat]'(by omega))).set
                        jp'.toNat (wsP[ip'.toNat]'(by omega))
                      simp only [hidx_ip']
                      refine hIn (wsP', wsP[ip'.toNat]'(by omega), ip', jp') _
                        (by change jp'.toNat - ip'.toNat < jp.toNat - ip.toNat; omega)
                        ⟨by omega, hip'_jp', by omega, by omega,
                         ⟨jp'.toNat, hip'_jp', by omega, by
                           dsimp only [wsP']
                           rw [List.getElem?_set_self (by simp; omega), Option.getD_some,
                             ← Option.getD_some (a := wsP[ip'.toNat]'(by omega)) (b := 0#32),
                             ← List.getElem?_eq_getElem (by omega)]
                           exact hnpiv⟩,
                         by simp [wsP', hlenP],
                         transCandsSubset_swap hsubP (by omega) (by omega) (by omega) (by omega),
                         ?_⟩
                      dsimp only [wsP']; simp only [hidx_ip', hidx_jp'] at *; framecalc
              · intro _ hBj
                exact qs_j_part_wp hLess hok hlenP hsubP hpiv_fl hpiv_sc hpiv_qs hrn hl1_jp hjp_r1
                  hmP fun jp' h1 h2 => hBj (jp', PUnit.unit) mP ⟨rfl, h1, h2⟩
        · intro _ hBi
          exact qs_i_part_wp hLess hok hlenP hsubP hpiv_fl hpiv_sc hpiv_qs hrn hl_ip hk_piv hmP
            fun ip' h1 h2 h3 h4 => hBi (ip', PUnit.unit) mP ⟨rfl, h1, h2, h3, h4⟩

private def qsInsPhaseAst (hp n work_stk1 : Val i64) : Expr Val Cont [] :=
  Expr.let_
    { sig := [i64, i64], code := OpCode.sub i64,
      args := (Arg.var n, Arg.imm 1, ()) }
    fun p =>
    Expr.group (sig := [[i64]])
      (fun Js =>
        Blocks.cons
          (fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                args := (Arg.var p.fst, Arg.imm 0, ()) }
              fun p_1 =>
              Expr.jnz (Arg.var p_1.fst)
                (Expr.group (sig := [[]])
                  (fun _Js_1 =>
                    Blocks.cons
                      (fun _ =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.sub i64,
                            args := (Arg.var p.fst, Arg.imm 1, ()) }
                          fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
                      Blocks.nil)
                  fun Js =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p.fst, Arg.imm 4, ()) }
                    fun p_2 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var work_stk1, Arg.var p_2.fst, ()) }
                      fun p_3 =>
                      Expr.load i32 (Arg.var p_3.fst) fun ld =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.sub i64,
                            args := (Arg.var p.fst, Arg.imm 1, ()) }
                          fun p_4 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p_4.fst, Arg.imm 4, ()) }
                            fun p_5 =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var work_stk1, Arg.var p_5.fst, ()) }
                              fun p_6 =>
                              Expr.load i32 (Arg.var p_6.fst) fun ld_1 =>
                                Expr.call (as := [i64, i32, i32]) (bs := [.bool])
                                  "kissat_transitive_less"
                                  (Arg.var hp, Arg.var ld, Arg.var ld_1, ()) fun p_7 =>
                                  Expr.jnz (Arg.var p_7.fst)
                                    (Expr.let_
                                      { sig := [i64, i64], code := OpCode.sub i64,
                                        args := (Arg.var p.fst, Arg.imm 1, ()) }
                                      fun p_8 =>
                                      Expr.let_
                                        { sig := [i64, i64], code := OpCode.mul i64,
                                          args := (Arg.var p_8.fst, Arg.imm 4, ()) }
                                        fun p_9 =>
                                        Expr.let_
                                          { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var work_stk1, Arg.var p_9.fst, ()) }
                                          fun p_10 =>
                                          Expr.load i32 (Arg.var p_10.fst) fun ld =>
                                            Expr.let_
                                              { sig := [i64, i64], code := OpCode.sub i64,
                                                args := (Arg.var p.fst, Arg.imm 1, ()) }
                                              fun p_11 =>
                                              Expr.let_
                                                { sig := [i64, i64], code := OpCode.mul i64,
                                                  args := (Arg.var p_11.fst, Arg.imm 4, ()) }
                                                fun p_12 =>
                                                Expr.let_
                                                  { sig := [i64, i64], code := OpCode.add i64,
                                                    args :=
                                                      (Arg.var work_stk1, Arg.var p_12.fst, ()) }
                                                  fun p_13 =>
                                                  Expr.let_
                                                    { sig := [i64, i64], code := OpCode.mul i64,
                                                      args := (Arg.var p.fst, Arg.imm 4, ()) }
                                                    fun p_14 =>
                                                    Expr.let_
                                                      { sig := [i64, i64], code := OpCode.add i64,
                                                        args :=
                                                          (Arg.var work_stk1, Arg.var p_14.fst,
                                                            ()) }
                                                      fun p_15 =>
                                                      Expr.load i32 (Arg.var p_15.fst) fun ld_2 =>
                                                        Expr.store (Arg.var ld_2) (Arg.var p_13.fst)
                                                          (Expr.let_
                                                            { sig := [i64, i64],
                                                              code := OpCode.mul i64,
                                                              args :=
                                                                (Arg.var p.fst, Arg.imm 4, ()) }
                                                            fun p_16 =>
                                                            Expr.let_
                                                              { sig := [i64, i64],
                                                                code := OpCode.add i64,
                                                                args :=
                                                                  (Arg.var work_stk1,
                                                                    Arg.var p_16.fst, ()) }
                                                              fun p_17 =>
                                                              Expr.store (Arg.var ld)
                                                                (Arg.var p_17.fst)
                                                                (Expr.jump Js.fst ())))
                                    (Expr.jump Js.fst ()))
                (Expr.group (sig := [[i64]])
                  (fun Js =>
                    Blocks.cons
                      (fun p =>
                        Expr.let_
                          { sig := [i64, i64],
                            code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                            args := (Arg.var p.fst, Arg.var n, ()) }
                          fun p_2 =>
                          Expr.jnz (Arg.var p_2.fst)
                            (Expr.let_
                              { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var p.fst, Arg.imm 4, ()) }
                              fun p_3 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var work_stk1, Arg.var p_3.fst, ()) }
                                fun p_4 =>
                                Expr.load i32 (Arg.var p_4.fst) fun ld =>
                                  Expr.group (sig := [[i64]])
                                    (fun Js_1 =>
                                      Blocks.cons
                                        (fun p_5 =>
                                          Expr.let_
                                            { sig := [i64, i64], code := OpCode.sub i64,
                                              args := (Arg.var p_5.fst, Arg.imm 1, ()) }
                                            fun p_6 =>
                                            Expr.let_
                                              { sig := [i64, i64], code := OpCode.mul i64,
                                                args := (Arg.var p_6.fst, Arg.imm 4, ()) }
                                              fun p_7 =>
                                              Expr.let_
                                                { sig := [i64, i64], code := OpCode.add i64,
                                                  args :=
                                                    (Arg.var work_stk1, Arg.var p_7.fst, ()) }
                                                fun p_8 =>
                                                Expr.load i32 (Arg.var p_8.fst) fun ld_1 =>
                                                  Expr.call (as := [i64, i32, i32]) (bs := [.bool])
                                                    "kissat_transitive_less"
                                                    (Arg.var hp, Arg.var ld, Arg.var ld_1, ())
                                                    fun p_9 =>
                                                    Expr.jnz (Arg.var p_9.fst)
                                                      (Expr.let_
                                                        { sig := [i64, i64],
                                                          code := OpCode.mul i64,
                                                          args := (Arg.var p_5.fst, Arg.imm 4, ()) }
                                                        fun p =>
                                                        Expr.let_
                                                          { sig := [i64, i64],
                                                            code := OpCode.add i64,
                                                            args :=
                                                              (Arg.var work_stk1, Arg.var p.fst,
                                                                ()) }
                                                          fun p =>
                                                          Expr.let_
                                                            { sig := [i64, i64],
                                                              code := OpCode.sub i64,
                                                              args :=
                                                                (Arg.var p_5.fst, Arg.imm 1, ()) }
                                                            fun p_10 =>
                                                            Expr.let_
                                                              { sig := [i64, i64],
                                                                code := OpCode.mul i64,
                                                                args :=
                                                                  (Arg.var p_10.fst, Arg.imm 4,
                                                                    ()) }
                                                              fun p_11 =>
                                                              Expr.let_
                                                                { sig := [i64, i64],
                                                                  code := OpCode.add i64,
                                                                  args :=
                                                                    (Arg.var work_stk1,
                                                                      Arg.var p_11.fst, ()) }
                                                                fun p_12 =>
                                                                Expr.load i32 (Arg.var p_12.fst)
                                                                  fun ld =>
                                                                  Expr.store (Arg.var ld)
                                                                    (Arg.var p.fst)
                                                                    (Expr.let_
                                                                      { sig := [i64, i64],
                                                                        code := OpCode.sub i64,
                                                                        args :=
                                                                          (Arg.var p_5.fst,
                                                                            Arg.imm 1, ()) }
                                                                      fun p_13 =>
                                                                      Expr.jump Js_1.fst
                                                                        (Arg.var p_13.fst, ())))
                                                      (Expr.let_
                                                        { sig := [i64, i64],
                                                          code := OpCode.mul i64,
                                                          args := (Arg.var p_5.fst, Arg.imm 4, ()) }
                                                        fun p_10 =>
                                                        Expr.let_
                                                          { sig := [i64, i64],
                                                            code := OpCode.add i64,
                                                            args :=
                                                              (Arg.var work_stk1,
                                                                Arg.var p_10.fst, ()) }
                                                          fun p_11 =>
                                                          Expr.store (Arg.var ld) (Arg.var p_11.fst)
                                                            (Expr.let_
                                                              { sig := [i64, i64],
                                                                code := OpCode.add i64,
                                                                args :=
                                                                  (Arg.var p.fst, Arg.imm 1, ()) }
                                                              fun p =>
                                                              Expr.jump Js.fst
                                                                (Arg.var p.fst, ()))))
                                        Blocks.nil)
                                    fun Js => Expr.jump Js.fst (Arg.var p.fst, ()))
                            (Expr.ret ()))
                      Blocks.nil)
                  fun Js => Expr.jump Js.fst (Arg.imm 2, ())))
          Blocks.nil)
      fun Js => Expr.jump Js.fst (Arg.var p.fst, ())

private theorem qs_ins_phase_wp {Γ : Env}
    (hLess : Γ.Has "kissat_transitive_less" transitiveLessSpec)
    {hp n : Val i64} {h : FullHdr} {ws1 ws2 wsA ws2A fl : List (BitVec 32)}
    {sc : List (BitVec 64)} {qs : List (BitVec 32)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post []} {X : XPost}
    (hok : TransSortOk ws1 ws2 fl sc qs n)
    (hQ : ∀ (ws1' ws2' : List (BitVec 32)) (m' : Mem 64),
      ws1'.length = ws1.length → ws2'.length = ws2.length →
      TransCandsSubset ws1 ws1' n.toNat → SortMem5 hp h ws1' ws2' fl sc qs R m' → Q () m')
    (hn_gt1 : 1 < n.toNat) (hlenA : wsA.length = ws1.length) (hlen2A : ws2A.length = ws2.length)
    (hsubA : TransCandsSubset ws1 wsA n.toNat)
    (hmA : SortMem5 hp h wsA ws2A fl sc qs R m1) :
    wp Γ Q X (qsInsPhaseAst hp n h.work_stk1) m1 := by
  have hn_le := hok.n_le
  have hws1_lt := hok.ws1_lt
  have hfl_lt := hok.fl_lt
  have hsc_lt := hok.sc_lt
  have hqs_lt := hok.qs_lt
  unfold qsInsPhaseAst
  let MinInv : BitVec 64 × List (BitVec 32) → Mem 64 → Prop := fun (ii, wsB) mB =>
    ii.toNat < n.toNat ∧ wsB.length = ws1.length ∧
    TransCandsSubset ws1 wsB n.toNat ∧
    (∀ j, ii.toNat ≤ j → j < n.toNat →
      transLessBool h fl sc qs (wsB[j]?.getD 0#32) (wsB[ii.toNat]?.getD 0#32) = false) ∧
    SortMem5 hp h wsB ws2A fl sc qs R mB
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32)) (·.1)
        (fun st => st.1.toNat) MinInv ?_ ?_
      · intro J2 hJ2
        sym =>
          fsteps_nogrp
          ftactic =>
            refine hJ2 (n - 1#64, wsA) m1 ⟨by bv_omega, hlenA, hsubA, fun j hj1 hj2 => ?_, hmA⟩
            have hj_eq : j = (n - 1#64).toNat := by bv_omega
            subst hj_eq; exact transLessBool_irrefl h fl sc qs _
      · rintro J2 ⟨ii, wsB⟩ mB ⟨hii_lt, hlenB, hsubB, hminB, hmB⟩ ih2
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hii_pos : 0 < ii.toNat := by bv_omega
              have hii1_eq : (ii - 1#64).toNat = ii.toNat - 1 := by bv_omega
              have hidx_ii : (ii * 4#64).toNat / 4 = ii.toNat := sort_idx4 hws1_lt (by omega)
              have hidx_ii1 : ((ii - 1#64) * 4#64).toNat / 4 = ii.toNat - 1 := by
                rw [← hii1_eq]; exact sort_idx4 hws1_lt (by omega)
              refine wp_join_group (ts := []) (fun _ mB1 =>
                ∃ wsB1, wsB1.length = ws1.length ∧ TransCandsSubset ws1 wsB1 n.toNat ∧
                  (∀ j, ii.toNat - 1 ≤ j → j < n.toNat →
                    transLessBool h fl sc qs (wsB1[j]?.getD 0#32)
                      (wsB1[ii.toNat - 1]?.getD 0#32) = false) ∧
                  SortMem5 hp h wsB1 ws2A fl sc qs R mB1) ?_ ?_
              · rintro _ ⟨⟩ mB1 ⟨wsB1, hlenB1, hsubB1, hminB1, hmB1⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine ih2 (ii - 1#64, wsB1) mB1
                      (by change (ii - 1#64).toNat < ii.toNat; rw [hii1_eq]; omega)
                      ⟨by rw [hii1_eq]; omega, hlenB1, hsubB1,
                        fun j hj1 hj2 => by
                          rw [hii1_eq]
                          exact hminB1 j (by rw [← hii1_eq]; exact hj1) hj2,
                        hmB1⟩
              · intro _ hJoin2
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_of_spec _ _ (hLess _ mB _ X ?_)
                    dsimp only [transitiveLessSpec, vals, Arg.val]
                    refine ⟨h, fl, sc, qs,
                      array (t := i32) h.work_stk1 wsB ⋆ array (t := i32) h.work_stk2 ws2A ⋆ R,
                      by
                        simp only [hidx_ii, hidx_ii1]
                        exact transSortOk_transLessOk hok hsubB hii_lt (by omega)
                          (by omega) (by omega),
                      by framecalc, ?_⟩
                    intro res hres
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hlt_b : transLessBool h fl sc qs (wsB[ii.toNat]?.getD 0#32)
                              (wsB[ii.toNat - 1]?.getD 0#32) = true := by
                            simp only [List.getElem?_eq_getElem (by omega : ii.toNat < wsB.length),
                              List.getElem?_eq_getElem (by omega : ii.toNat - 1 < wsB.length),
                              Option.getD_some]
                            simp only [hidx_ii, hidx_ii1] at hres
                            rw [← hres]; assumption
                          let wsB1 := (wsB.set (ii.toNat - 1) (wsB[ii.toNat]'(by omega))).set
                            ii.toNat (wsB[ii.toNat - 1]'(by omega))
                          have hwsB1_eq :
                              wsB1 = (wsB.set (ii.toNat - 1) (wsB[ii.toNat]?.getD 0#32)).set
                                ii.toNat (wsB[ii.toNat - 1]?.getD 0#32) := by
                            simp only [wsB1,
                              List.getElem?_eq_getElem (by omega : ii.toNat < wsB.length),
                              List.getElem?_eq_getElem (by omega : ii.toNat - 1 < wsB.length),
                              Option.getD_some]
                          refine ⟨wsB1, by simp [wsB1, hlenB],
                            transCandsSubset_swap hsubB (by omega) hii_lt (by omega) (by omega),
                            by rw [hwsB1_eq]
                               exact transLe_min_step hii_pos hii_lt (by omega) hminB hlt_b,
                            ?_⟩
                          dsimp only [wsB1]
                          simp only [hidx_ii, hidx_ii1] at *
                          framecalc
                      · ftactic =>
                          have hnlt_b : transLessBool h fl sc qs (wsB[ii.toNat]?.getD 0#32)
                              (wsB[ii.toNat - 1]?.getD 0#32) = false := by
                            simp only [List.getElem?_eq_getElem (by omega : ii.toNat < wsB.length),
                              List.getElem?_eq_getElem (by omega : ii.toNat - 1 < wsB.length),
                              Option.getD_some]
                            simp only [hidx_ii, hidx_ii1] at hres
                            rw [← hres]; assumption
                          exact ⟨wsB, hlenB, hsubB,
                            transLe_min_keep hii_pos hii_lt (by omega) hminB hnlt_b, hmB⟩
          · ftactic =>
              have hii0 : ii.toNat = 0 := by bv_omega
              rw [hii0] at hminB
              let InsInv : BitVec 64 × List (BitVec 32) → Mem 64 → Prop := fun (k, wsC) mC =>
                2 ≤ k.toNat ∧ k.toNat ≤ max 2 n.toNat ∧ wsC.length = ws1.length ∧
                TransCandsSubset ws1 wsC n.toNat ∧
                (∀ j, j < n.toNat →
                  transLessBool h fl sc qs (wsC[j]?.getD 0#32) (wsC[0]?.getD 0#32) = false) ∧
                SortMem5 hp h wsC ws2A fl sc qs R mC
              refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32)) (·.1)
                (fun st => n.toNat - st.1.toNat) InsInv ?_ ?_
              · intro J3 hJ3
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hJ3 (2#64, wsB) mB ⟨by decide, by bv_omega, hlenB, hsubB,
                      fun j hj => hminB j (Nat.zero_le _) hj, hmB⟩
              · rintro J3 ⟨k, wsC⟩ mC ⟨hk_ge, hk_le, hlenC, hsubC, hminC, hmC⟩ ih3
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hk_lt : k.toNat < n.toNat := by bv_omega
                      have hidx_k : (k * 4#64).toNat / 4 = k.toNat :=
                        sort_idx4 hws1_lt (by omega)
                      let pv := wsC[k.toNat]'(by omega)
                      have hpv_orig := transCandsSubset_elem hsubC hk_lt (by omega)
                      have hpv_min : transLessBool h fl sc qs pv
                          (wsC[0]?.getD 0#32) = false := by
                        have h0 := hminC k.toNat hk_lt
                        simp only [List.getElem?_eq_getElem (by omega : k.toNat < wsC.length),
                          Option.getD_some] at h0
                        exact h0
                      let InnerInv : BitVec 64 × List (BitVec 32) → Mem 64 → Prop :=
                        fun (jj, wsJ) mJ =>
                          1 ≤ jj.toNat ∧ jj.toNat ≤ k.toNat ∧ wsJ.length = ws1.length ∧
                          TransCandsSubset ws1 wsJ n.toNat ∧
                          (∀ j, j < n.toNat →
                            transLessBool h fl sc qs (wsJ[j]?.getD 0#32)
                              (wsJ[0]?.getD 0#32) = false) ∧
                          transLessBool h fl sc qs pv (wsJ[0]?.getD 0#32) = false ∧
                          SortMem5 hp h wsJ ws2A fl sc qs R mJ
                      refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
                        (·.1) (fun st => st.1.toNat) InnerInv ?_ ?_
                      · intro Jj hJj
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact hJj (k, wsC) mC ⟨by omega, Nat.le_refl _, hlenC, hsubC,
                              hminC, hpv_min, hmC⟩
                      · rintro Jj ⟨jj, wsJ⟩ mJ
                          ⟨hjj_ge1, hjj_lek, hlenJ, hsubJ, hminJ, hpv_minJ, hmJ⟩ ihj
                        rw [Blocks.get_here]
                        have hjj1_eq : (jj - 1#64).toNat = jj.toNat - 1 := by bv_omega
                        have hidx_jj1 : ((jj - 1#64) * 4#64).toNat / 4 = jj.toNat - 1 := by
                          rw [← hjj1_eq]; exact sort_idx4 hws1_lt (by omega)
                        have hidx_jj : (jj * 4#64).toNat / 4 = jj.toNat :=
                          sort_idx4 hws1_lt (by omega)
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_call_of_spec _ _ (hLess _ mJ _ X ?_)
                            dsimp only [transitiveLessSpec, vals, Arg.val]
                            have hless_ok : TransLessOk fl sc qs pv
                                (wsJ[jj.toNat - 1]'(by omega)) :=
                              { a_lt_fl := cand_lt_len hsubC hok.cands_lt_fl hk_lt (by omega)
                                b_lt_fl := cand_lt_len hsubJ hok.cands_lt_fl (by omega) (by omega)
                                a_lt_sc := cand_lt_len hsubC hok.cands_lt_sc hk_lt (by omega)
                                b_lt_sc := cand_lt_len hsubJ hok.cands_lt_sc (by omega) (by omega)
                                a_lt_qs := cand_lt_len hsubC hok.cands_lt_qs hk_lt (by omega)
                                b_lt_qs := cand_lt_len hsubJ hok.cands_lt_qs (by omega) (by omega)
                                fl_lt := hfl_lt
                                sc_lt := hsc_lt
                                qs_lt := hqs_lt }
                            refine ⟨h, fl, sc, qs,
                              array (t := i32) h.work_stk1 wsJ ⋆
                                array (t := i32) h.work_stk2 ws2A ⋆ R,
                              by simp only [hidx_k, hidx_jj1] at *; exact hless_ok,
                              by framecalc, ?_⟩
                            intro res hres
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hlt_pv : transLessBool h fl sc qs pv
                                      (wsJ[jj.toNat - 1]?.getD 0#32) = true := by
                                    simp only [List.getElem?_eq_getElem
                                      (by omega : jj.toNat - 1 < wsJ.length), Option.getD_some]
                                    simp only [hidx_k, hidx_jj1] at hres
                                    rw [← hres]; assumption
                                  have hjj_ge2 : 2 ≤ jj.toNat := by
                                    by_cases hlt2 : 2 ≤ jj.toNat
                                    · exact hlt2
                                    · have h1 : jj.toNat - 1 = 0 := by omega
                                      simp only [h1] at hlt_pv
                                      rw [hpv_minJ] at hlt_pv
                                      cases hlt_pv
                                  have hjj1_ge1 : 1 ≤ (jj - 1#64).toNat := by
                                    rw [hjj1_eq]; omega
                                  have hjj1_lek : (jj - 1#64).toNat ≤ k.toNat := by
                                    rw [hjj1_eq]; omega
                                  let wsJ' := wsJ.set jj.toNat
                                    (wsJ[jj.toNat - 1]'(by omega))
                                  have h0_eq : wsJ'[0]?.getD 0#32 = wsJ[0]?.getD 0#32 := by
                                    dsimp only [wsJ']
                                    rw [List.getElem?_set_ne (by omega)]
                                  refine ihj (jj - 1#64, wsJ') _
                                    (by change (jj - 1#64).toNat < jj.toNat; rw [hjj1_eq]; omega)
                                    ⟨hjj1_ge1, hjj1_lek, by simp [wsJ', hlenJ],
                                     transCandsSubset_set hsubJ (by omega)
                                       (transCandsSubset_elem hsubJ (by omega) (by omega)),
                                     fun j hj => by
                                       rw [h0_eq]
                                       by_cases hjj_eq : j = jj.toNat
                                       · subst hjj_eq
                                         dsimp only [wsJ']
                                         rw [List.getElem?_set_self (by omega), Option.getD_some,
                                           ← Option.getD_some
                                             (a := wsJ[jj.toNat - 1]'(by omega)) (b := 0#32),
                                           ← List.getElem?_eq_getElem (by omega)]
                                         exact hminJ (jj.toNat - 1) (by omega)
                                       · dsimp only [wsJ']
                                         rw [List.getElem?_set_ne (Ne.symm hjj_eq)]
                                         exact hminJ j hj,
                                     by rw [h0_eq]; exact hpv_minJ, ?_⟩
                                  dsimp only [wsJ']; simp only [hidx_jj, hidx_jj1] at *
                                  framecalc
                              · ftactic =>
                                  have hk1_eq : (k + 1#64).toNat = k.toNat + 1 := by bv_omega
                                  have hk1_ge : 2 ≤ (k + 1#64).toNat := by rw [hk1_eq]; omega
                                  have hk1_le : (k + 1#64).toNat ≤ max 2 n.toNat := by
                                    rw [hk1_eq]; omega
                                  let wsJ' := wsJ.set jj.toNat pv
                                  have h0_eq : wsJ'[0]?.getD 0#32 = wsJ[0]?.getD 0#32 := by
                                    dsimp only [wsJ']
                                    rw [List.getElem?_set_ne (by omega)]
                                  refine ih3 (k + 1#64, wsJ') _
                                    (by change n.toNat - (k + 1#64).toNat < n.toNat - k.toNat
                                        rw [hk1_eq]; omega)
                                    ⟨hk1_ge, hk1_le, by simp [wsJ', hlenJ],
                                     transCandsSubset_set hsubJ (by omega) hpv_orig,
                                     fun j hj => by
                                       rw [h0_eq]
                                       by_cases hjj_eq : j = jj.toNat
                                       · subst hjj_eq
                                         dsimp only [wsJ']
                                         rw [List.getElem?_set_self (by omega), Option.getD_some]
                                         exact hpv_minJ
                                       · dsimp only [wsJ']
                                         rw [List.getElem?_set_ne (Ne.symm hjj_eq)]
                                         exact hminJ j hj,
                                     ?_⟩
                                  dsimp only [wsJ']; simp only [hidx_jj] at *
                                  framecalc
                  · ftactic => exact hQ wsC ws2A mC hlenC hlen2A hsubC hmC

private def qsStackDispatchAst (work_stk2 sp l' r' ll rr : Val i64)
    (B L : Cont [i64, i64, i64]) : Expr Val Cont [] :=
  Expr.group (sig := [[i64, i64, i64]])
    (fun _ =>
      Blocks.cons
        (fun p =>
          Expr.jump L (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst, ()))
        Blocks.nil)
    fun Js =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.sub i64,
        args := (Arg.var r', Arg.var l', ()) }
      fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
          args := (Arg.var p.fst, Arg.imm 10, ()) }
        fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var sp, Arg.imm 4, ()) }
            fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var work_stk2, Arg.var p.fst, ()) }
              fun p =>
              Expr.let_
                { sig := [i64], code := OpCode.trunc 64 32,
                  args := (Arg.var ll, ()) }
                fun p_1 =>
                Expr.store (Arg.var p_1.fst) (Arg.var p.fst)
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var sp, Arg.imm 1, ()) }
                    fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p.fst, Arg.imm 4, ()) }
                      fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var work_stk2, Arg.var p.fst, ()) }
                        fun p =>
                        Expr.let_
                          { sig := [i64], code := OpCode.trunc 64 32,
                            args := (Arg.var rr, ()) }
                          fun p_2 =>
                          Expr.store (Arg.var p_2.fst) (Arg.var p.fst)
                            (Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var sp, Arg.imm 2, ()) }
                              fun p =>
                              Expr.jump Js.fst
                                (Arg.var p.fst, Arg.var l', Arg.var r', ()))))
          (Expr.group (sig := [[i64, i64, i64]])
            (fun _ =>
              Blocks.cons
                (fun p =>
                  Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst, ()))
                Blocks.nil)
            fun Js =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.sub i64,
                args := (Arg.var rr, Arg.var ll, ()) }
              fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                  args := (Arg.var p.fst, Arg.imm 10, ()) }
                fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.jump Js.fst (Arg.var sp, Arg.var ll, Arg.var rr, ()))
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                      args := (Arg.var sp, Arg.imm 0, ()) }
                    fun p =>
                    Expr.jnz (Arg.var p.fst)
                      (Expr.let_
                        { sig := [i64, i64], code := OpCode.sub i64,
                          args := (Arg.var sp, Arg.imm 2, ()) }
                        fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p.fst, Arg.imm 4, ()) }
                          fun p_1 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var work_stk2, Arg.var p_1.fst, ()) }
                            fun p_2 =>
                            Expr.load i32 (Arg.var p_2.fst) fun ld =>
                              Expr.let_
                                { sig := [i32], code := OpCode.zext 32 64,
                                  args := (Arg.var ld, ()) }
                                fun p_3 =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var p.fst, Arg.imm 1, ()) }
                                  fun p_4 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.mul i64,
                                      args := (Arg.var p_4.fst, Arg.imm 4, ()) }
                                    fun p_5 =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var work_stk2, Arg.var p_5.fst, ()) }
                                      fun p_6 =>
                                      Expr.load i32 (Arg.var p_6.fst) fun ld =>
                                        Expr.let_
                                          { sig := [i32], code := OpCode.zext 32 64,
                                            args := (Arg.var ld, ()) }
                                          fun p_7 =>
                                          Expr.jump Js.fst
                                            (Arg.var p.fst, Arg.var p_3.fst, Arg.var p_7.fst, ()))
                      (Expr.jump B (Arg.var sp, Arg.var l', Arg.var r', ()))))

private theorem qs_stack_dispatch_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp n sp l r l' r' ll rr : BitVec 64} {h : FullHdr}
    {ws1 ws2 wsS ws2L fl : List (BitVec 32)} {sc : List (BitVec 64)} {qs : List (BitVec 32)}
    {R : Mem 64 → Prop} {mS : Mem 64} {B L : Cont [i64, i64, i64]}
    (hok : TransSortOk ws1 ws2 fl sc qs n)
    (hlenS : wsS.length = ws1.length) (hlen2L : ws2L.length = ws2.length)
    (hsubS : TransCandsSubset ws1 wsS n.toNat)
    (hstkL : QsStackInv n.toNat sp.toNat l.toNat r.toNat ws2L)
    (hmS : SortMem5 hp h wsS ws2L fl sc qs R mS)
    (hl'r' : l'.toNat ≤ r'.toNat) (hr'n : r'.toNat < n.toNat)
    (hllrr : ll.toNat ≤ rr.toNat) (hrrn : rr.toNat < n.toNat)
    (hsplit : (rr.toNat - ll.toNat + 1) + (r'.toNat - l'.toNat + 1) ≤ r.toNat - l.toNat)
    (hgt_s : 10 < r'.toNat - l'.toNat → ll.toNat + 10 < rr.toNat)
    (hgt_b : 10 < rr.toNat - ll.toNat →
      ll.toNat + 10 < rr.toNat ∧ rr.toNat - ll.toNat + 1 < r.toNat - l.toNat + 1)
    (hB : ∀ wsA ws2A mA, wsA.length = ws1.length → ws2A.length = ws2.length →
      TransCandsSubset ws1 wsA n.toNat → SortMem5 hp h wsA ws2A fl sc qs R mA →
      B (sp, l', r', ()) mA)
    (hL : ∀ spN lN rN ws2N mN,
      ws2N.length = ws2.length →
      QsStackInv n.toNat spN.toNat lN.toNat rN.toNat ws2N →
      qsStackSpan ws2N (spN.toNat / 2) + (rN.toNat - lN.toNat + 1) <
        qsStackSpan ws2L (sp.toNat / 2) + (r.toNat - l.toNat + 1) →
      SortMem5 hp h wsS ws2N fl sc qs R mN →
      L (spN, lN, rN, ()) mN) :
    wp Γ Q X (qsStackDispatchAst h.work_stk2 sp l' r' ll rr B L) mS := by
  have hn_le2 := hok.n_le_ws2
  have hws2_lt := hok.ws2_lt
  have hsp_le := qsStackInv_sp_le hstkL
  have hn_u32 := hok.n_lt_u32
  have h262 : 2 ^ 62 < 2 ^ 64 := by decide
  let JoinPost : Tup Val [i64, i64, i64] → Mem 64 → Prop := fun (spN, lN, rN, _) mN =>
    ∃ ws2N, ws2N.length = ws2.length ∧ QsStackInv n.toNat spN.toNat lN.toNat rN.toNat ws2N ∧
      qsStackSpan ws2N (spN.toNat / 2) + (rN.toNat - lN.toNat + 1) <
        qsStackSpan ws2L (sp.toNat / 2) + (r.toNat - l.toNat + 1) ∧
      SortMem5 hp h wsS ws2N fl sc qs R mN
  have hidx_sp : (sp * 4#64).toNat / 4 = sp.toNat := sort_idx4 hws2_lt (by omega)
  have h1 : (sp + 1#64).toNat = sp.toNat + 1 := by bv_omega
  have hidx_sp1 : ((sp + 1#64) * 4#64).toNat / 4 = sp.toNat + 1 := by
    rw [← h1]; exact sort_idx4 hws2_lt (by rw [h1]; omega)
  unfold qsStackDispatchAst
  refine wp_join_group (ts := [i64, i64, i64]) JoinPost ?_ ?_
  · rintro _ ⟨spN, lN, rN, ⟨⟩⟩ mN ⟨ws2N, hlen2N, hstkN, hdecN, hmN⟩
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      ftactic => exact hL spN lN rN ws2N mN hlen2N hstkN hdecN hmN
  · intro _ hJout
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hle : l'.toNat ≤ r'.toNat := hl'r'
          have hrl' : 10 < r'.toNat - l'.toNat := by bv_omega
          have hsp2_eq : (sp + 2).toNat = sp.toNat + 2 := by bv_omega
          let ws2' := (ws2L.set sp.toNat (ll.setWidth 32)).set (sp.toNat + 1) (rr.setWidth 32)
          have hw1 : ll.setWidth 32 = BitVec.ofNat 32 ll.toNat := by
            apply BitVec.eq_of_toNat_eq
            simp [Nat.mod_eq_of_lt (by omega : ll.toNat < 2 ^ 32)]
          have hw2 : rr.setWidth 32 = BitVec.ofNat 32 rr.toNat := by
            apply BitVec.eq_of_toNat_eq
            simp [Nat.mod_eq_of_lt (by omega : rr.toNat < 2 ^ 32)]
          have hws2'_eq : ws2' = (ws2L.set sp.toNat (BitVec.ofNat 32 ll.toNat)).set
              (sp.toNat + 1) (BitVec.ofNat 32 rr.toNat) := by simp only [ws2', hw1, hw2]
          obtain ⟨hstk', hdec⟩ := qsStackInv_push hstkL (hgt_s hrl') hrrn (by omega) hr'n hsplit
            (by omega) (by omega) (by omega) (by omega)
          sym =>
            fsteps_nogrp
            ftactic =>
              refine ⟨ws2', by simp [ws2', hlen2L], by rw [hsp2_eq, hws2'_eq]; exact hstk',
                by rw [hsp2_eq, hws2'_eq]; exact hdec, ?_⟩
              dsimp only [ws2']; simp only [hidx_sp, hidx_sp1] at *; framecalc
      · ftactic =>
          refine wp_join_group (ts := [i64, i64, i64]) JoinPost ?_ ?_
          · rintro _ ⟨spN, lN, rN, ⟨⟩⟩ mN hN
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
          · intro _ hJin
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hle : ll.toNat ≤ rr.toNat := hllrr
                  have hrrl : 10 < rr.toNat - ll.toNat := by bv_omega
                  have hgb := hgt_b hrrl
                  exact ⟨ws2L, hlen2L,
                    ⟨hstkL.1, hgb.1, hrrn, hstkL.2.2.2.1, by have := hstkL.2.2.2.2; omega⟩,
                    by omega, hmS⟩
              · ftactic =>
                  have hsp_pos : 0 < sp.toNat := by bv_omega
                  have hsp_even := hstkL.1
                  have hsp_ge2 : 2 ≤ sp.toNat := by omega
                  have hsp2_eq : (sp - 2).toNat = sp.toNat - 2 := by bv_omega
                  have hidx_sp2 : ((sp - 2#64) * 4#64).toNat / 4 = sp.toNat - 2 := by
                    have h2 : (sp - 2#64).toNat = sp.toNat - 2 := hsp2_eq
                    rw [← h2]; exact sort_idx4 hws2_lt (by omega)
                  have h1' : (sp - 2#64 + 1#64).toNat = sp.toNat - 1 := by bv_omega
                  have hidx_sp1' : ((sp - 2#64 + 1#64) * 4#64).toNat / 4 = sp.toNat - 1 := by
                    rw [← h1']; exact sort_idx4 hws2_lt (by omega)
                  obtain ⟨hstk', hdec⟩ := qsStackInv_pop hstkL hsp_pos
                  have hl_eq : ((ws2L[sp.toNat - 2]'(by omega)).setWidth 64).toNat =
                      (ws2L[sp.toNat - 2]?.getD 0#32).toNat := by
                    rw [List.getElem?_eq_getElem (by omega), Option.getD_some,
                      BitVec.toNat_setWidth,
                      Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
                  have hr_eq : ((ws2L[sp.toNat - 1]'(by omega)).setWidth 64).toNat =
                      (ws2L[sp.toNat - 2 + 1]?.getD 0#32).toNat := by
                    rw [show sp.toNat - 2 + 1 = sp.toNat - 1 by omega,
                      List.getElem?_eq_getElem (by omega), Option.getD_some, BitVec.toNat_setWidth,
                      Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine ⟨ws2L, hlen2L, ?_, ?_, hmS⟩
                      · simp only [hidx_sp2, hidx_sp1', hsp2_eq, hl_eq, hr_eq]; exact hstk'
                      · simp only [hidx_sp2, hidx_sp1', hsp2_eq, hl_eq, hr_eq]; exact hdec
              · ftactic => exact hB wsS ws2L mS hlenS hlen2L hsubS hmS

private def qsMed1Ast (hp work_stk1 l r : Val i64) (tInit : Val i32)
    (J : Cont [i32]) : Expr Val Cont [] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var r, Arg.imm 1, ()) }
    fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
    fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var work_stk1, Arg.var p.fst, ()) }
    fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var l, Arg.imm 4, ()) }
    fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var work_stk1, Arg.var p.fst, ()) }
    fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld_1 =>
  Expr.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_transitive_less"
    (Arg.var hp, Arg.var ld, Arg.var ld_1, ()) fun p =>
  Expr.jnz (Arg.var p.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var l, Arg.imm 4, ()) }
      fun p =>
     Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var work_stk1, Arg.var p.fst, ()) } fun p =>
     Expr.load i32 (Arg.var p.fst) fun ld =>
     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var l, Arg.imm 4, ()) }
      fun p =>
     Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var work_stk1, Arg.var p.fst, ()) } fun p =>
     Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var r, Arg.imm 1, ()) }
      fun p_1 =>
     Expr.let_
       { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_1.fst, Arg.imm 4, ()) }
      fun p_2 =>
     Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var work_stk1, Arg.var p_2.fst, ()) } fun p_3 =>
     Expr.load i32 (Arg.var p_3.fst) fun ld_2 =>
     Expr.store (Arg.var ld_2) (Arg.var p.fst)
       (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var r, Arg.imm 1, ()) }
          fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
          fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var work_stk1, Arg.var p.fst, ()) } fun p =>
        Expr.store (Arg.var ld) (Arg.var p.fst) (Expr.jump J (Arg.var ld, ()))))
    (Expr.jump J (Arg.var tInit, ()))

private def qsMed2Ast (hp work_stk1 l r : Val i64) (tKeep : Val i32)
    (J : Cont [i32]) : Expr Val Cont [] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var r, Arg.imm 4, ()) }
    fun p_1 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var work_stk1, Arg.var p_1.fst, ()) }
    fun p_2 =>
  Expr.load i32 (Arg.var p_2.fst) fun ld =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var l, Arg.imm 4, ()) }
    fun p_3 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var work_stk1, Arg.var p_3.fst, ()) }
    fun p_4 =>
  Expr.load i32 (Arg.var p_4.fst) fun ld_1 =>
  Expr.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_transitive_less"
    (Arg.var hp, Arg.var ld, Arg.var ld_1, ()) fun p_5 =>
  Expr.jnz (Arg.var p_5.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var l, Arg.imm 4, ()) }
      fun p =>
     Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var work_stk1, Arg.var p.fst, ()) } fun p =>
     Expr.load i32 (Arg.var p.fst) fun ld =>
     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var l, Arg.imm 4, ()) }
      fun p =>
     Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var work_stk1, Arg.var p.fst, ()) } fun p =>
     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var r, Arg.imm 4, ()) }
      fun p_6 =>
     Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var work_stk1, Arg.var p_6.fst, ()) } fun p_7 =>
     Expr.load i32 (Arg.var p_7.fst) fun ld_2 =>
     Expr.store (Arg.var ld_2) (Arg.var p.fst)
       (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var r, Arg.imm 4, ()) }
          fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var work_stk1, Arg.var p.fst, ()) } fun p =>
        Expr.store (Arg.var ld) (Arg.var p.fst) (Expr.jump J (Arg.var ld, ()))))
    (Expr.jump J (Arg.var tKeep, ()))

private def qsMed3Ast (hp work_stk1 r : Val i64) (tKeep : Val i32)
    (J : Cont [i32]) : Expr Val Cont [] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var r, Arg.imm 4, ()) }
    fun p_1 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var work_stk1, Arg.var p_1.fst, ()) }
    fun p_2 =>
  Expr.load i32 (Arg.var p_2.fst) fun ld =>
  Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var r, Arg.imm 1, ()) }
    fun p_3 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_3.fst, Arg.imm 4, ()) }
    fun p_4 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var work_stk1, Arg.var p_4.fst, ()) }
    fun p_5 =>
  Expr.load i32 (Arg.var p_5.fst) fun ld_1 =>
  Expr.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_transitive_less"
    (Arg.var hp, Arg.var ld, Arg.var ld_1, ()) fun p_6 =>
  Expr.jnz (Arg.var p_6.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var r, Arg.imm 1, ()) }
      fun p =>
     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
      fun p =>
     Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var work_stk1, Arg.var p.fst, ()) } fun p =>
     Expr.load i32 (Arg.var p.fst) fun ld =>
     Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var r, Arg.imm 1, ()) }
      fun p =>
     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
      fun p =>
     Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var work_stk1, Arg.var p.fst, ()) } fun p =>
     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var r, Arg.imm 4, ()) }
      fun p_7 =>
     Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var work_stk1, Arg.var p_7.fst, ()) } fun p_8 =>
     Expr.load i32 (Arg.var p_8.fst) fun ld_2 =>
     Expr.store (Arg.var ld_2) (Arg.var p.fst)
       (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var r, Arg.imm 4, ()) }
          fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var work_stk1, Arg.var p.fst, ()) } fun p =>
        Expr.store (Arg.var ld) (Arg.var p.fst) (Expr.jump J (Arg.var ld, ()))))
    (Expr.jump J (Arg.var tKeep, ()))

private theorem qs_med1_wp {Γ : Env}
    (hLess : Γ.Has "kissat_transitive_less" transitiveLessSpec)
    {Q : Post []} {X : XPost} {hp n l r : BitVec 64} {h : FullHdr}
    {ws1 ws2 ws ws2L fl : List (BitVec 32)} {sc : List (BitVec 64)} {qs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {tInit : Val i32} {J : Cont [i32]}
    (hok : TransSortOk ws1 ws2 fl sc qs n)
    (hlen : ws.length = ws1.length) (hsub : TransCandsSubset ws1 ws n.toNat)
    (hlr : l.toNat + 10 < r.toNat) (hrn : r.toNat < n.toNat)
    (hm : SortMem5 hp h ws ws2L fl sc qs R m)
    (hJ : ∀ t' ws' m', ws'.length = ws1.length → TransCandsSubset ws1 ws' n.toNat →
      SortMem5 hp h ws' ws2L fl sc qs R m' → J (t', ()) m') :
    wp Γ Q X (qsMed1Ast hp h.work_stk1 l r tInit J) m := by
  have hn_le := hok.n_le
  have hws1_lt := hok.ws1_lt
  have hidx_l : (l * 4#64).toNat / 4 = l.toNat := sort_idx4 hws1_lt (by omega)
  have hr1_eq : (r - 1#64).toNat = r.toNat - 1 := by bv_omega
  have hidx_r1 : ((r - 1#64) * 4#64).toNat / 4 = r.toNat - 1 := by
    rw [← hr1_eq]; exact sort_idx4 hws1_lt (by omega)
  unfold qsMed1Ast
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hLess _ m _ X ?_)
      dsimp only [transitiveLessSpec, vals, Arg.val]
      refine ⟨h, fl, sc, qs,
        array (t := i32) h.work_stk1 ws ⋆ array (t := i32) h.work_stk2 ws2L ⋆ R,
        by
          simp only [hidx_r1, hidx_l]
          exact transSortOk_transLessOk hok hsub (by omega) (by omega) (by omega) (by omega),
        by framecalc, ?_⟩
      intro _ _
      sym =>
        fsteps_nogrp
        · ftactic =>
            let ws' := (ws.set l.toNat (ws[r.toNat - 1]'(by omega))).set
              (r.toNat - 1) (ws[l.toNat]'(by omega))
            refine hJ _ ws' _ (by simp [ws', hlen])
              (transCandsSubset_swap hsub (by omega) (by omega) (by omega) (by omega)) ?_
            dsimp only [ws']; simp only [hidx_r1, hidx_l] at *; framecalc
        · ftactic => exact hJ tInit ws m hlen hsub hm

private theorem qs_med2_wp {Γ : Env}
    (hLess : Γ.Has "kissat_transitive_less" transitiveLessSpec)
    {Q : Post []} {X : XPost} {hp n l r : BitVec 64} {h : FullHdr}
    {ws1 ws2 ws ws2L fl : List (BitVec 32)} {sc : List (BitVec 64)} {qs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {tKeep : Val i32} {J : Cont [i32]}
    (hok : TransSortOk ws1 ws2 fl sc qs n)
    (hlen : ws.length = ws1.length) (hsub : TransCandsSubset ws1 ws n.toNat)
    (hlr : l.toNat + 10 < r.toNat) (hrn : r.toNat < n.toNat)
    (hm : SortMem5 hp h ws ws2L fl sc qs R m)
    (hJ : ∀ t' ws' m', ws'.length = ws1.length → TransCandsSubset ws1 ws' n.toNat →
      SortMem5 hp h ws' ws2L fl sc qs R m' → J (t', ()) m') :
    wp Γ Q X (qsMed2Ast hp h.work_stk1 l r tKeep J) m := by
  have hn_le := hok.n_le
  have hws1_lt := hok.ws1_lt
  have hidx_l : (l * 4#64).toNat / 4 = l.toNat := sort_idx4 hws1_lt (by omega)
  have hidx_r : (r * 4#64).toNat / 4 = r.toNat := sort_idx4 hws1_lt (by omega)
  unfold qsMed2Ast
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hLess _ m _ X ?_)
      dsimp only [transitiveLessSpec, vals, Arg.val]
      refine ⟨h, fl, sc, qs,
        array (t := i32) h.work_stk1 ws ⋆ array (t := i32) h.work_stk2 ws2L ⋆ R,
        by
          simp only [hidx_r, hidx_l]
          exact transSortOk_transLessOk hok hsub hrn (by omega) (by omega) (by omega),
        by framecalc, ?_⟩
      intro _ _
      sym =>
        fsteps_nogrp
        · ftactic =>
            let ws' := (ws.set l.toNat (ws[r.toNat]'(by omega))).set
              r.toNat (ws[l.toNat]'(by omega))
            refine hJ _ ws' _ (by simp [ws', hlen])
              (transCandsSubset_swap hsub (by omega) hrn (by omega) (by omega)) ?_
            dsimp only [ws']; simp only [hidx_r, hidx_l] at *; framecalc
        · ftactic => exact hJ tKeep ws m hlen hsub hm

private theorem qs_med3_wp {Γ : Env}
    (hLess : Γ.Has "kissat_transitive_less" transitiveLessSpec)
    {Q : Post []} {X : XPost} {hp n l r : BitVec 64} {h : FullHdr}
    {ws1 ws2 ws ws2L fl : List (BitVec 32)} {sc : List (BitVec 64)} {qs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {tKeep : Val i32} {J : Cont [i32]}
    (hok : TransSortOk ws1 ws2 fl sc qs n)
    (hlen : ws.length = ws1.length) (hsub : TransCandsSubset ws1 ws n.toNat)
    (hlr : l.toNat + 10 < r.toNat) (hrn : r.toNat < n.toNat)
    (hm : SortMem5 hp h ws ws2L fl sc qs R m)
    (hJ : ∀ t' ws' m', ws'.length = ws1.length → TransCandsSubset ws1 ws' n.toNat →
      SortMem5 hp h ws' ws2L fl sc qs R m' → J (t', ()) m') :
    wp Γ Q X (qsMed3Ast hp h.work_stk1 r tKeep J) m := by
  have hn_le := hok.n_le
  have hws1_lt := hok.ws1_lt
  have hidx_r : (r * 4#64).toNat / 4 = r.toNat := sort_idx4 hws1_lt (by omega)
  have hr1_eq : (r - 1#64).toNat = r.toNat - 1 := by bv_omega
  have hidx_r1 : ((r - 1#64) * 4#64).toNat / 4 = r.toNat - 1 := by
    rw [← hr1_eq]; exact sort_idx4 hws1_lt (by omega)
  unfold qsMed3Ast
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hLess _ m _ X ?_)
      dsimp only [transitiveLessSpec, vals, Arg.val]
      refine ⟨h, fl, sc, qs,
        array (t := i32) h.work_stk1 ws ⋆ array (t := i32) h.work_stk2 ws2L ⋆ R,
        by
          simp only [hidx_r, hidx_r1]
          exact transSortOk_transLessOk hok hsub hrn (by omega) (by omega) (by omega),
        by framecalc, ?_⟩
      intro _ _
      sym =>
        fsteps_nogrp
        · ftactic =>
            let ws' := (ws.set (r.toNat - 1) (ws[r.toNat]'(by omega))).set
              r.toNat (ws[r.toNat - 1]'(by omega))
            refine hJ _ ws' _ (by simp [ws', hlen])
              (transCandsSubset_swap hsub (by omega) hrn (by omega) (by omega)) ?_
            dsimp only [ws']; simp only [hidx_r, hidx_r1] at *; framecalc
        · ftactic => exact hJ tKeep ws m hlen hsub hm

private def qsPartPostAst (work_stk1 work_stk2 sp l r ipB : Val i64)
    (B L : Cont [i64, i64, i64]) : Expr Val Cont [] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var ipB, Arg.imm 4, ()) }
    fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var work_stk1, Arg.var p.fst, ()) }
    fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var ipB, Arg.imm 4, ()) }
    fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var work_stk1, Arg.var p.fst, ()) }
    fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var r, Arg.imm 1, ()) }
    fun p_1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_1.fst, Arg.imm 4, ()) }
    fun p_2 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var work_stk1, Arg.var p_2.fst, ()) }
    fun p_3 =>
  Expr.load i32 (Arg.var p_3.fst) fun ld_1 =>
  Expr.store (Arg.var ld_1) (Arg.var p.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var r, Arg.imm 1, ()) }
      fun p =>
     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
      fun p =>
     Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var work_stk1, Arg.var p.fst, ()) }
      fun p =>
     Expr.store (Arg.var ld) (Arg.var p.fst)
       (Expr.group (sig := [[i64, i64, i64, i64]])
          (fun _ =>
            Blocks.cons
              (fun p =>
                qsStackDispatchAst work_stk2 sp p.fst p.snd.fst p.snd.snd.fst
                  p.snd.snd.snd.fst B L)
              Blocks.nil)
          fun Js =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var ipB, Arg.var l, ()) }
            fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var r, Arg.var ipB, ()) }
            fun p_4 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
              args := (Arg.var p.fst, Arg.var p_4.fst, ()) }
            fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ipB, Arg.imm 1, ()) }
              fun p =>
             Expr.let_
              { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var ipB, Arg.imm 1, ()) }
              fun p_5 =>
             Expr.jump Js.fst (Arg.var l, Arg.var p_5.fst, Arg.var p.fst, Arg.var r, ()))
            (Expr.let_
              { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var ipB, Arg.imm 1, ()) }
              fun p =>
             Expr.let_
              { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ipB, Arg.imm 1, ()) }
              fun p_5 =>
             Expr.jump Js.fst (Arg.var p_5.fst, Arg.var r, Arg.var l, Arg.var p.fst, ()))))

private theorem qs_part_post_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp n sp l r ipB : BitVec 64} {h : FullHdr}
    {ws1 ws2 wsB ws2L fl : List (BitVec 32)} {sc : List (BitVec 64)} {qs : List (BitVec 32)}
    {R : Mem 64 → Prop} {mB : Mem 64} {B L : Cont [i64, i64, i64]}
    (hok : TransSortOk ws1 ws2 fl sc qs n)
    (hlr : l.toNat + 10 < r.toNat) (hrn : r.toNat < n.toNat)
    (hl1_ipB : l.toNat + 1 ≤ ipB.toNat) (hipB_r1 : ipB.toNat ≤ r.toNat - 1)
    (hlenB : wsB.length = ws1.length) (hlen2L : ws2L.length = ws2.length)
    (hsubB : TransCandsSubset ws1 wsB n.toNat)
    (hstkL : QsStackInv n.toNat sp.toNat l.toNat r.toNat ws2L)
    (hmB : SortMem5 hp h wsB ws2L fl sc qs R mB)
    (hB : ∀ wsA ws2A spA lA rA mA, wsA.length = ws1.length → ws2A.length = ws2.length →
      TransCandsSubset ws1 wsA n.toNat → SortMem5 hp h wsA ws2A fl sc qs R mA →
      B (spA, lA, rA, ()) mA)
    (hL : ∀ spN lN rN wsS ws2N mN,
      wsS.length = ws1.length → ws2N.length = ws2.length →
      TransCandsSubset ws1 wsS n.toNat →
      QsStackInv n.toNat spN.toNat lN.toNat rN.toNat ws2N →
      qsStackSpan ws2N (spN.toNat / 2) + (rN.toNat - lN.toNat + 1) <
        qsStackSpan ws2L (sp.toNat / 2) + (r.toNat - l.toNat + 1) →
      SortMem5 hp h wsS ws2N fl sc qs R mN →
      L (spN, lN, rN, ()) mN) :
    wp Γ Q X (qsPartPostAst h.work_stk1 h.work_stk2 sp l r ipB B L) mB := by
  have hn_le := hok.n_le
  have hws1_lt := hok.ws1_lt
  have h262 : 2 ^ 62 < 2 ^ 64 := by decide
  have hipB_lt : ipB.toNat < n.toNat := by omega
  have hidx_ipB : (ipB * 4#64).toNat / 4 = ipB.toNat := sort_idx4 hws1_lt (by omega)
  have hr1_eq : (r - 1#64).toNat = r.toNat - 1 := by bv_omega
  have hidx_r1 : ((r - 1#64) * 4#64).toNat / 4 = r.toNat - 1 := by
    rw [← hr1_eq]; exact sort_idx4 hws1_lt (by omega)
  let wsS := (wsB.set ipB.toNat (wsB[r.toNat - 1]'(by omega))).set
    (r.toNat - 1) (wsB[ipB.toNat]'(by omega))
  have hsubS : TransCandsSubset ws1 wsS n.toNat := by
    dsimp only [wsS]
    exact transCandsSubset_swap hsubB (by omega) (by omega) (by omega) (by omega)
  have hlenS : wsS.length = ws1.length := by simp [wsS, hlenB]
  unfold qsPartPostAst
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64, i64, i64, i64])
        (fun (l', r', ll, rr, _) mS =>
          SortMem5 hp h wsS ws2L fl sc qs R mS ∧
          l'.toNat ≤ r'.toNat ∧ r'.toNat < n.toNat ∧
          ll.toNat ≤ rr.toNat ∧ rr.toNat < n.toNat ∧
          (rr.toNat - ll.toNat + 1) + (r'.toNat - l'.toNat + 1) ≤ r.toNat - l.toNat ∧
          (10 < r'.toNat - l'.toNat → ll.toNat + 10 < rr.toNat) ∧
          (10 < rr.toNat - ll.toNat →
            ll.toNat + 10 < rr.toNat ∧ rr.toNat - ll.toNat + 1 < r.toNat - l.toNat + 1)) ?_ ?_
      · rintro _ ⟨l', r', ll, rr, ⟨⟩⟩ mS
          ⟨hmS, hl'r', hr'n, hllrr, hrrn, hsplit, hgt_s, hgt_b⟩
        rw [Blocks.get_here]
        exact qs_stack_dispatch_wp hok hlenS hlen2L hsubS hstkL hmS hl'r' hr'n hllrr hrrn hsplit
          hgt_s hgt_b
          (fun wsA ws2A mA hA1 hA2 hA3 hA4 => hB wsA ws2A sp l' r' mA hA1 hA2 hA3 hA4)
          (fun spN lN rN ws2N mN hN2 hNstk hNdec hNm =>
            hL spN lN rN wsS ws2N mN hlenS hN2 hsubS hNstk hNdec hNm)
      · intro _ hJoinS
        have hip1_eq : (ipB + 1).toNat = ipB.toNat + 1 := by bv_omega
        have hipm1_eq : (ipB - 1).toNat = ipB.toNat - 1 := by bv_omega
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hlt_b : ipB.toNat - l.toNat < r.toNat - ipB.toNat := by bv_omega
              refine ⟨?_,
                by simp only [hipm1_eq]; omega, by simp only [hipm1_eq]; omega,
                by simp only [hip1_eq]; omega, hrn,
                by simp only [hipm1_eq, hip1_eq]; omega,
                fun _ => by simp only [hip1_eq]; omega,
                fun _ => ⟨by simp only [hip1_eq]; omega, by simp only [hip1_eq]; omega⟩⟩
              dsimp only [wsS]; simp only [hidx_ipB, hidx_r1] at *; framecalc
          · ftactic =>
              have hge_b : r.toNat - ipB.toNat ≤ ipB.toNat - l.toNat := by bv_omega
              refine ⟨?_,
                by simp only [hip1_eq]; omega, hrn,
                by simp only [hipm1_eq]; omega, by simp only [hipm1_eq]; omega,
                by simp only [hipm1_eq, hip1_eq]; omega,
                fun _ => by simp only [hipm1_eq]; omega,
                fun _ => ⟨by simp only [hipm1_eq]; omega, by simp only [hipm1_eq]; omega⟩⟩
              dsimp only [wsS]; simp only [hidx_ipB, hidx_r1] at *; framecalc

/-- FrameCalc WP soundness proof for `kissat_transitive_sort_candidates` against
`Spec.Transitive.transitiveSortCandidatesSpec`. -/
public theorem kissat_transitive_sort_candidates_wp (Γ : Env)
    (hLess : Γ.Has "kissat_transitive_less" transitiveLessSpec) :
    ∀ xs m Q X, transitiveSortCandidatesSpec xs m Q X →
      Func.wp Γ kissat_transitive_sort_candidates_body xs m Q X := by
  rintro ⟨hp, n, ⟨⟩⟩ m0 Q X ⟨h, ws1, ws2, fl, sc, qs, R, hok, hm0, hQ⟩
  have hn_le := hok.n_le
  have hn_le2 := hok.n_le_ws2
  have hws1_lt := hok.ws1_lt
  have hws2_lt := hok.ws2_lt
  have hfl_lt := hok.fl_lt
  have hsc_lt := hok.sc_lt
  have hqs_lt := hok.qs_lt
  unfold Func.wp kissat_transitive_sort_candidates_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ ws1 ws2 m0 rfl rfl (TransCandsSubset.refl ws1 n.toNat) hm0
    · ftactic =>
        have hn_gt1 : 1 < n.toNat := by bv_omega
        refine wp_join_group (ts := [i64, i64, i64]) (fun _ m1 =>
          ∃ wsA ws2A, wsA.length = ws1.length ∧ ws2A.length = ws2.length ∧
            TransCandsSubset ws1 wsA n.toNat ∧ SortMem5 hp h wsA ws2A fl sc qs R m1) ?_ ?_
        · rintro _ ⟨_, _, _, ⟨⟩⟩ m1 ⟨wsA, ws2A, hlenA, hlen2A, hsubA, hmA⟩
          rw [Blocks.get_here]
          exact qs_ins_phase_wp hLess hok hQ hn_gt1 hlenA hlen2A hsubA hmA
        · intro _ hAfterQs
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hn1_gt10 : 10 < (n - 1#64).toNat := by bv_omega
                have h262 : 2 ^ 62 < 2 ^ 64 := by decide
                let QsBrk :
                    (List (BitVec 32) × List (BitVec 32) × BitVec 64 × BitVec 64 × BitVec 64) →
                    Mem 64 → Prop := fun (wsA, ws2A, _, _, _) mA =>
                  wsA.length = ws1.length ∧ ws2A.length = ws2.length ∧
                  TransCandsSubset ws1 wsA n.toNat ∧ SortMem5 hp h wsA ws2A fl sc qs R mA
                let QsInv :
                    (BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 32) × List (BitVec 32)) →
                    Mem 64 → Prop := fun (sp, l, r, wsL, ws2L) mL =>
                  wsL.length = ws1.length ∧ ws2L.length = ws2.length ∧
                  TransCandsSubset ws1 wsL n.toNat ∧
                  QsStackInv n.toNat sp.toNat l.toNat r.toNat ws2L ∧
                  SortMem5 hp h wsL ws2L fl sc qs R mL
                refine wp_while_break_state
                  (brkTs := [i64, i64, i64]) (lpTs := [i64, i64, i64])
                  (fun (_, _, sp, l, r) => (sp, l, r, ())) QsBrk
                  (fun (sp, l, r, _, _) => (sp, l, r, ()))
                  (fun (sp, l, r, _, ws2L) =>
                    qsStackSpan ws2L (sp.toNat / 2) + (r.toNat - l.toNat + 1))
                  QsInv ?_ ?_ ?_
                · rintro B ⟨wsA, ws2A, _, _, _⟩ mA ⟨hlenA, hlen2A, hsubA, hmA⟩
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic => exact ⟨wsA, ws2A, hlenA, hlen2A, hsubA, hmA⟩
                · rintro B L ⟨sp, l, r, wsL, ws2L⟩ mL hB hL
                    ⟨hlenL, hlen2L, hsubL, hstkL, hmL⟩
                  rw [Blocks.get_here]
                  have hlr : l.toNat + 10 < r.toNat := hstkL.2.1
                  have hrn : r.toNat < n.toNat := hstkL.2.2.1
                  have hr_lt62 : r.toNat < 2 ^ 62 := by omega
                  have hl_lt62 : l.toNat < 2 ^ 62 := by omega
                  have hsub_eq : (r - l).toNat = r.toNat - l.toNat := by bv_omega
                  have hdiv_eq : ((r - l) / 2#64).toNat = (r.toNat - l.toNat) / 2 := by
                    rw [BitVec.toNat_udiv, hsub_eq]; rfl
                  have hm_eq : (l + (r - l) / 2#64).toNat = l.toNat + (r.toNat - l.toNat) / 2 := by
                    rw [BitVec.toNat_add, hdiv_eq, Nat.mod_eq_of_lt (by omega)]
                  have hr1_eq : (r - 1).toNat = r.toNat - 1 := by bv_omega
                  have hidx_m : ((l + (r - l) / 2#64) * 4#64).toNat / 4 =
                      l.toNat + (r.toNat - l.toNat) / 2 := by
                    rw [← hm_eq]; exact sort_idx4 hws1_lt (by omega)
                  have hidx_r1 : ((r - 1#64) * 4#64).toNat / 4 = r.toNat - 1 := by
                    have h1 : (r - 1#64).toNat = r.toNat - 1 := hr1_eq
                    rw [← h1]; exact sort_idx4 hws1_lt (by rw [h1]; omega)
                  have hidx_l : (l * 4#64).toNat / 4 = l.toNat := sort_idx4 hws1_lt (by omega)
                  have hidx_r : (r * 4#64).toNat / 4 = r.toNat := sort_idx4 hws1_lt (by omega)
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i _m1 pk1 pk1_h hpk1 _hm1 _m2 pk2 pk2_h hpk2 _hm2
                      have hsubM : TransCandsSubset ws1 pk2 n.toNat := by
                        rw [pk2_h, pk1_h]; simp only [hidx_m, hidx_r1]
                        exact transCandsSubset_swap hsubL (by omega) (by omega)
                          (by omega) (by omega)
                      have hlenM : pk2.length = ws1.length := by rw [hpk2, hpk1, hlenL]
                      let MedPost : List (BitVec 32) → Mem 64 → Prop := fun ws' m' =>
                        ws'.length = ws1.length ∧ TransCandsSubset ws1 ws' n.toNat ∧
                        SortMem5 hp h ws' ws2L fl sc qs R m'
                      refine wp_join_group (ts := [i32]) (fun _ m1 => ∃ ws1', MedPost ws1' m1) ?_ ?_
                      · rintro _ ⟨t1, ⟨⟩⟩ m1 ⟨ws1', hlen1', hsub1', hm1'⟩
                        rw [Blocks.get_here]
                        refine wp_join_group (ts := [i32])
                          (fun _ m2 => ∃ ws2', MedPost ws2' m2) ?_ ?_
                        · rintro _ ⟨t2, ⟨⟩⟩ m2 ⟨ws2', hlen2', hsub2', hm2'⟩
                          rw [Blocks.get_here]
                          refine wp_join_group (ts := [i32])
                            (fun _ m3 => ∃ ws3', MedPost ws3' m3) ?_ ?_
                          · rintro _ ⟨t3, ⟨⟩⟩ m3 ⟨ws3', hlen3', hsub3', hm3'⟩
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                let pivot := ws3'[r.toNat - 1]'(by omega)
                                have hpiv_fl := cand_lt_len hsub3' hok.cands_lt_fl
                                  (i := r.toNat - 1) (by omega) (by omega)
                                have hpiv_sc := cand_lt_len hsub3' hok.cands_lt_sc
                                  (i := r.toNat - 1) (by omega) (by omega)
                                have hpiv_qs := cand_lt_len hsub3' hok.cands_lt_qs
                                  (i := r.toNat - 1) (by omega) (by omega)
                                refine wp_join_group (ts := [i32, i64, i64])
                                  (fun (_, ipB, _) mB => ∃ wsB,
                                    l.toNat + 1 ≤ ipB.toNat ∧ ipB.toNat ≤ r.toNat - 1 ∧
                                    wsB.length = ws1.length ∧
                                    TransCandsSubset ws1 wsB n.toNat ∧
                                    SortMem5 hp h wsB ws2L fl sc qs R mB) ?_ ?_
                                · rintro _ ⟨_, ipB, _, ⟨⟩⟩ mB
                                    ⟨wsB, hl1_ipB, hipB_r1, hlenB, hsubB, hmB⟩
                                  rw [Blocks.get_here]
                                  exact qs_part_post_wp hok hlr hrn hl1_ipB hipB_r1 hlenB hlen2L
                                    hsubB hstkL hmB
                                    (fun wsA ws2A spA lA rA mA h1 h2 h3 h4 =>
                                      hB (wsA, ws2A, spA, lA, rA) mA ⟨h1, h2, h3, h4⟩)
                                    (fun spN lN rN wsS ws2N mN h1 h2 h3 h4 h5 h6 =>
                                      hL (spN, lN, rN, wsS, ws2N) mN h5 ⟨h1, h2, h3, h4, h6⟩)
                                · intro _ hBp
                                  have hip0_eq : (l + 1 - 1).toNat = l.toNat := by bv_omega
                                  simp only [hidx_r1] at hm3' ⊢
                                  refine qs_part_loop_wp hLess hok hlen3' hsub3' hpiv_fl
                                    hpiv_sc hpiv_qs hlr hrn
                                    (by rw [hip0_eq]; exact Nat.le_refl _)
                                    (by rw [hip0_eq, hr1_eq]; omega)
                                    (by rw [hr1_eq]; omega)
                                    (by rw [hr1_eq]; exact Nat.le_refl _)
                                    ⟨r.toNat - 1, by rw [hip0_eq]; omega, Nat.le_refl _,
                                     by
                                       rw [List.getElem?_eq_getElem (by omega),
                                         Option.getD_some]
                                       exact transLessBool_irrefl h fl sc qs _⟩
                                    hm3' (fun wsB tB ipB jpB mB h1 h2 h3 h4 h5 =>
                                      hBp (tB, ipB, jpB, PUnit.unit) mB ⟨wsB, h1, h2, h3, h4, h5⟩)
                          · intro _ hJ3
                            exact qs_med3_wp hLess hok hlen2' hsub2' hlr hrn hm2'
                              fun t3 ws3' m3 h1 h2 h3 => hJ3 (t3, ()) m3 ⟨ws3', h1, h2, h3⟩
                        · intro _ hJ2
                          exact qs_med2_wp hLess hok hlen1' hsub1' hlr hrn hm1'
                            fun t2 ws2' m2 h1 h2 h3 => hJ2 (t2, ()) m2 ⟨ws2', h1, h2, h3⟩
                      · intro _ hJ1
                        exact qs_med1_wp hLess hok hlenM hsubM hlr hrn
                          (by unfold SortMem5; framecalc)
                          fun t1 ws1' m1 h1 h2 h3 => hJ1 (t1, ()) m1 ⟨ws1', h1, h2, h3⟩
                · intro B L hB hL
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have h0_eq : (0#64).toNat = 0 := rfl
                      have hn1_eq : (n - 1#64).toNat = n.toNat - 1 := by bv_omega
                      refine hL (0#64, 0#64, n - 1#64, ws1, ws2) m0
                        ⟨rfl, rfl, TransCandsSubset.refl ws1 n.toNat,
                         ⟨rfl, by rw [h0_eq, hn1_eq]; omega, by rw [hn1_eq]; omega,
                          fun k hk => by rw [h0_eq] at hk; omega,
                          by change
                              qsStackSpan ws2 0 + ((n - 1#64).toNat - (0#64).toNat + 1) ≤ n.toNat
                             rw [h0_eq, hn1_eq]; simp only [qsStackSpan]; omega⟩, hm0⟩
            · ftactic => exact ⟨ws1, ws2, rfl, rfl, TransCandsSubset.refl ws1 n.toNat, hm0⟩

end LeanQbe.T.Examples.Kissat.Proofs.Transitive
