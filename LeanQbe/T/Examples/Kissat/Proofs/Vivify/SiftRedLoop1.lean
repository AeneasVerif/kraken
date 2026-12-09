/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SortHelpers
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_sift
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Mode-10 Loop-1 WP Helpers for `kissat_vivify_sort_sift`
(`Proofs.Vivify.SiftRedLoop1`)

Proves the `bi = 0 .. bn` incremental literal-sort loop for `mode = 10#64` (no header or watch
mutation). Zero `public section`, zero `Proof.*` imports, zero `FullMem`,
`framecalc.check = true`, `framecalc.canonAddr = true`.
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
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Src.Vivify

public abbrev qL {ts rs : List Ty} (op : OpCode ts rs) (args : Tup (Arg Val) ts)
    (k : Tup Val rs → Expr Val Cont []) : Expr Val Cont [] :=
  Expr.let_ { sig := ts, code := op, args := args } k

public abbrev qZ32 (a : Arg Val i32) := qL (OpCode.zext 32 64) (a, ())
public abbrev qA64 (a b : Arg Val i64) := qL (OpCode.add i64) (a, b, ())
public abbrev qM64 (a b : Arg Val i64) := qL (OpCode.mul i64) (a, b, ())
public abbrev qA32 (a b : Arg Val i32) := qL (OpCode.add i32) (a, b, ())
public abbrev qC32 (c : CmpOp) (a b : Arg Val i32) :=
  qL (OpCode.cmp c i32 Ty.bool rfl) (a, b, ())
public abbrev qC64 (c : CmpOp) (a b : Arg Val i64) :=
  qL (OpCode.cmp c i64 Ty.bool rfl) (a, b, ())

public abbrev RedMem (h : FullHdr) (vs : ArrVals) : Mem 64 → Prop :=
  array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
    array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
    array (t := i32) h.red_refs vs.red_refs ⋆ array (t := i32) h.scratch_buf vs.scratch_buf

private theorem red_arrset_redmem (h : FullHdr) (vs : ArrVals) :
    ArrSet h vivSortSiftArrs vs = RedMem h vs := by
  simp only [vivSortSiftArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

private theorem vivSiftCounts_sub : vivSiftCountsArrs ⊆ vivSortSiftArrs := by decide

private def RedSrchPres (h : FullHdr) (ar0 ar : List (BitVec 32)) : Prop :=
  arenaLargeSrchOk (arenaClauseRefs ar0 h.arena_len.toNat) ar0 →
    arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar

private def RedLoop1Inv (F_cur : List (List Nat)) (h : FullHdr) (hp bn : BitVec 64)
    (vs0 : ArrVals) (R : Mem 64 → Prop) (ar tmp : List (BitVec 32)) (m : Mem 64) : Prop :=
  let vs := { vs0 with arena := ar, tmp_lits := tmp }
  ArrLensOk h vivSortSiftArrs vs ∧
  ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
  ArenaVarsNodup h.arena_len.toNat ar ∧
  ArenaPermEq h.arena_len.toNat vs0.arena ar ∧
  RedSrchPres h vs0.arena ar ∧
  (∀ k < bn.toNat, (vs0.red_refs[k]?.getD 0#32).toNat ∈
    arenaClauseRefs ar h.arena_len.toNat) ∧
  (Eq (h.At hp) ⋆ RedMem h vs ⋆ R) m

private theorem red_copy_perm_slice {ar0 ar1 tmp0 tmp1 : List (BitVec 32)} {cref sz : Nat}
    (har0 : cref + 3 + sz ≤ ar0.length) (har1 : ar1.length = ar0.length)
    (htmp0 : sz ≤ tmp0.length) (htmp1 : sz ≤ tmp1.length)
    (hcp0 : ∀ j < sz, tmp0[j]? = ar0[cref + 3 + j]?)
    (hperm : (tmp1.take sz).Perm (tmp0.take sz))
    (hcp1 : ∀ j < sz, ar1[cref + 3 + j]? = tmp1[j]?) :
    ((ar1.drop (cref + 3)).take sz).Perm ((ar0.drop (cref + 3)).take sz) := by
  have heq0 : tmp0.take sz = (ar0.drop (cref + 3)).take sz := by
    refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    simp only [List.length_take] at hi
    rw [List.getElem_take, List.getElem_take, List.getElem_drop]
    have hg := hcp0 i (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hg
    exact Option.some.inj hg
  have heq1 : (ar1.drop (cref + 3)).take sz = tmp1.take sz := by
    refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    simp only [List.length_take, List.length_drop] at hi
    rw [List.getElem_take, List.getElem_drop, List.getElem_take]
    have hg := hcp1 i (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hg
    exact Option.some.inj hg
  rw [heq1, ← heq0]; exact hperm

private theorem red_lit_lt {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} (ha : ArenaClausesInv F_cur cv al ar)
    {cr j : Nat} (hcr : cr ∈ arenaClauseRefs ar al) (hng : arenaClauseGarb ar cr = false)
    (hj : j < arenaClauseSize ar cr) (har : cr + 3 + j < ar.length) :
    (ar[cr + 3 + j]'har).toNat < 2 * cv := by
  refine ha.lits_lt cr hcr hng _ ?_
  unfold arenaClauseLits
  refine List.mem_map.mpr ⟨ar[cr + 3 + j]'har, ?_, rfl⟩
  have hget : ((ar.drop (cr + 3)).take (arenaClauseSize ar cr))[j]? =
      some (ar[cr + 3 + j]'har) := by
    rw [List.getElem?_take_of_lt hj, List.getElem?_drop, List.getElem?_eq_getElem har]
  exact List.mem_of_getElem? hget

private theorem red_arrLens_set_ar_tmp {h : FullHdr} {vs : ArrVals}
    {ar' tmp' : List (BitVec 32)}
    (hlen : ArrLensOk h vivSortSiftArrs vs)
    (har : ar'.length = vs.arena.length) (htmp : tmp'.length = vs.tmp_lits.length) :
    ArrLensOk h vivSortSiftArrs { vs with arena := ar', tmp_lits := tmp' } := by
  intro a ha
  have h' := hlen a ha
  cases a <;> first
    | exact absurd ha (by decide)
    | (simp only [arrset_simp] at h' ⊢; first | exact har.trans h' | exact htmp.trans h' | exact h')

public abbrev redCopySortAst (h : FullHdr) (hp : BitVec 64) (cr sz : BitVec 32)
    (after : Expr Val Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p =>
    qC32 .ult (.var p.1) (.var sz) fun p1 => Expr.jnz (.var p1.1)
      (qZ32 (.var p.1) fun p2 => qM64 (.var p2.1) (.imm 4) fun p3 =>
      qA64 (.var h.tmp_lits) (.var p3.1) fun p4 =>
      qZ32 (.var cr) fun p5 => qA64 (.var p5.1) (.imm 3) fun p6 =>
      qZ32 (.var p.1) fun p7 => qA64 (.var p6.1) (.var p7.1) fun p8 =>
      qM64 (.var p8.1) (.imm 4) fun p9 => qA64 (.var h.arena) (.var p9.1) fun p10 =>
      Expr.load i32 (.var p10.1) fun ld =>
      Expr.store (t := i32) (.var ld) (.var p4.1)
        (qA32 (.var p.1) (.imm 1) fun pn => Expr.jump Js.1 (.var pn.1, ())))
      (Expr.call (as := [i64, i32]) (bs := []) "kissat_vivify_sort_by_counts"
        (.var hp, .var sz, ()) fun _ =>
       Expr.group (sig := [[i32]]) (fun Js2 => Blocks.cons (fun p =>
         qC32 .ult (.var p.1) (.var sz) fun p2 => Expr.jnz (.var p2.1)
           (qZ32 (.var cr) fun p3 => qA64 (.var p3.1) (.imm 3) fun p4 =>
           qZ32 (.var p.1) fun p5 => qA64 (.var p4.1) (.var p5.1) fun p6 =>
           qM64 (.var p6.1) (.imm 4) fun p7 => qA64 (.var h.arena) (.var p7.1) fun p8 =>
           qZ32 (.var p.1) fun p9 => qM64 (.var p9.1) (.imm 4) fun p10 =>
           qA64 (.var h.tmp_lits) (.var p10.1) fun p11 => Expr.load i32 (.var p11.1) fun ld =>
           Expr.store (t := i32) (.var ld) (.var p8.1)
             (qA32 (.var p.1) (.imm 1) fun pn => Expr.jump Js2.1 (.var pn.1, ())))
           after) Blocks.nil) fun Js2 => Expr.jump Js2.1 (.imm 0, ()))) Blocks.nil)
    fun Js => Expr.jump Js.1 (.imm 0, ())

private theorem red_copy_sort_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hSortCounts : Γ.Has "kissat_vivify_sort_by_counts" (vivSortCountsArrSetSpec vivSortSiftArrs))
    {F_cur : List (List Nat)} {h : FullHdr} {hp bn : BitVec 64}
    {vs0 : ArrVals} {R : Mem 64 → Prop} {ar1 tmp1 : List (BitVec 32)}
    {cr sz : BitVec 32} {m1 : Mem 64} {after : Expr Val Cont []}
    (hdb : DenseHdrBounds h)
    (hinv1 : RedLoop1Inv F_cur h hp bn vs0 R ar1 tmp1 m1)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs ar1 h.arena_len.toNat)
    (hng : arenaClauseGarb ar1 cr.toNat = false)
    (hsz_eq : arenaClauseSize ar1 cr.toNat = sz.toNat)
    (hsz_le_mx : sz.toNat ≤ h.max_vars.toNat)
    (hcr_end : cr.toNat + 3 + sz.toNat ≤ ar1.length)
    (hafter : ∀ ar2 tmp2 m2, RedLoop1Inv F_cur h hp bn vs0 R ar2 tmp2 m2 →
      wp Γ Q X after m2) :
    wp Γ Q X (redCopySortAst h hp cr sz after) m1 := by
  obtain ⟨hlen1, ha1, hnd1, hpe1, hsrch1, hrr1, hm1⟩ := hinv1
  dsimp only [redCopySortAst]
  have har1_len : ar1.length = h.arena_cap.toNat := hlen1 .arena (by decide)
  have htmp1_len : tmp1.length = h.max_vars.toNat := hlen1 .tmp_lits (by decide)
  have hmv_bd : h.max_vars.toNat < 2 * dimacsBound := hdb.max_vars_lt
  have hac_bd : h.arena_cap.toNat < 2 * dimacsBound := hdb.arena_cap_lt
  have hal_le : h.arena_len.toNat ≤ ar1.length := by rw [har1_len]; exact hdb.arena_len_le
  let Cp0Inv : BitVec 32 × List (BitVec 32) → Mem 64 → Prop := fun (k, tmpk) mk =>
    k.toNat ≤ sz.toNat ∧ tmpk.length = tmp1.length ∧
    (∀ j < k.toNat, tmpk[j]? = ar1[cr.toNat + 3 + j]?) ∧
    (Eq (h.At hp) ⋆ RedMem h { vs0 with arena := ar1, tmp_lits := tmpk } ⋆ R) mk
  refine wp_while_state (ts := [i32]) (α := BitVec 32 × List (BitVec 32))
    (fun s => (s.1, ())) (fun s => sz.toNat - s.1.toNat) Cp0Inv ?_ ?_
  · intro _ hLk
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hLk (0#32, tmp1) m1
          ⟨Nat.zero_le _, rfl, fun _ hj => absurd hj (by simp), hm1⟩
  · rintro _ ⟨k, tmpk⟩ mk ⟨hk_le, htmpk_l, hcp0, hmk⟩ hLk
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k.toNat < sz.toNat := by grind (instances := 0)
          have hk1 : (k + 1#32).toNat = k.toNat + 1 := by
            unfold dimacsBound at hmv_bd; grind (instances := 0)
          have hcr_idx : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 k).toNat =
              cr.toNat + 3 + k.toNat := by
            unfold dimacsBound at hac_bd; grind (instances := 0)
          have hk_ar : (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 k).toNat <
              ar1.length := by rw [hcr_idx]; omega
          have hk_tm : k.toNat < tmpk.length := by omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine hLk (k + 1#32, tmpk.set k.toNat ar1[cr.toNat + 3 + k.toNat]) _
                (by dsimp only; rw [hk1]; omega)
                ⟨by rw [hk1]; omega, by simp [htmpk_l], fun j hj => by
                  rw [hk1] at hj
                  by_cases hjk : j = k.toNat
                  · subst hjk
                    rw [List.getElem?_set_self hk_tm, List.getElem?_eq_getElem (by omega)]
                  · rw [List.getElem?_set_ne (Ne.symm hjk)]; exact hcp0 j (by omega), by
                    dsimp only [RedMem] at hmk ⊢
                    simp only [← hcr_idx]
                    framecalc⟩
      · ftactic =>
          have hk_eq : k.toNat = sz.toNat := by grind (instances := 0)
          rw [hk_eq] at hcp0
          let vsTmp : ArrVals := { vs0 with arena := ar1, tmp_lits := tmpk }
          have hlen_tmp : ArrLensOk h vivSortSiftArrs vsTmp := by
            have := red_arrLens_set_ar_tmp (vs := { vs0 with arena := ar1, tmp_lits := tmp1 })
              hlen1 (ar' := ar1) (tmp' := tmpk) rfl htmpk_l
            simpa [vsTmp] using this
          have htm_lits : ∀ j < sz.toNat,
              (vsTmp.tmp_lits[j]?.getD 0#32).toNat < 2 * h.max_vars.toNat := by
            intro j hj
            have hget := hcp0 j hj
            simp only [vsTmp, hget]
            have har_j : cr.toNat + 3 + j < ar1.length := by omega
            rw [List.getElem?_eq_getElem har_j, Option.getD_some]
            have hlt := red_lit_lt ha1 hcr_mem hng (hsz_eq ▸ hj) har_j
            have hcv_le := hdb.cur_vars_le
            omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_call_of_spec _ _ (hSortCounts _ _ _ X ?_)
              change (Eq (h.At hp) ⋆ RedMem h vsTmp ⋆ R) mk at hmk
              rw [← red_arrset_redmem] at hmk
              refine ⟨h, vsTmp, R, hmv_bd, fun a ha => hlen_tmp a (vivSiftCounts_sub ha),
                hsz_le_mx, htm_lits, hmk,
                fun tmpS mS htmpS_l hpermS _ hmS => ?_⟩
              rw [red_arrset_redmem] at hmS
              let Cp1Inv : BitVec 32 × List (BitVec 32) → Mem 64 → Prop := fun (k2, ark) mk2 =>
                k2.toNat ≤ sz.toNat ∧ ark.length = ar1.length ∧
                (∀ p, p < cr.toNat + 3 ∨ cr.toNat + 3 + sz.toNat ≤ p →
                  ark[p]? = ar1[p]?) ∧
                ark[cr.toNat + 2]? = ar1[cr.toNat + 2]? ∧
                (∀ j < k2.toNat, ark[cr.toNat + 3 + j]? = tmpS[j]?) ∧
                (Eq (h.At hp) ⋆
                  RedMem h { vs0 with arena := ark, tmp_lits := tmpS } ⋆ R) mk2
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_while_state (ts := [i32]) (α := BitVec 32 × List (BitVec 32))
                    (fun s => (s.1, ())) (fun s => sz.toNat - s.1.toNat) Cp1Inv ?_ ?_
                  · intro _ hLk2
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact hLk2 (0#32, ar1) mS
                          ⟨Nat.zero_le _, rfl, fun _ _ => rfl, rfl,
                           fun _ hj => absurd hj (by simp), hmS⟩
                  · rintro _ ⟨k2, ark⟩ mk2 ⟨hk2_le, hark_l, hout_k, h2_k, hcp1, hmk2⟩ hLk2
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hk2_lt : k2.toNat < sz.toNat := by grind (instances := 0)
                          have hk2_1 : (k2 + 1#32).toNat = k2.toNat + 1 := by
                            unfold dimacsBound at hmv_bd; grind (instances := 0)
                          have hcr_idx2 :
                              (BitVec.setWidth 64 cr + 3#64 + BitVec.setWidth 64 k2).toNat =
                              cr.toNat + 3 + k2.toNat := by
                            unfold dimacsBound at hac_bd; grind (instances := 0)
                          have hk2_ar : cr.toNat + 3 + k2.toNat < ark.length := by omega
                          have hk2_tm : k2.toNat < tmpS.length := by omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine hLk2 (k2 + 1#32,
                                ark.set (cr.toNat + 3 + k2.toNat) (tmpS[k2.toNat]'hk2_tm)) _
                                (by dsimp only; rw [hk2_1]; omega)
                                ⟨by rw [hk2_1]; omega, by simp [hark_l], fun p hp => by
                                  rw [List.getElem?_set_ne (by omega)]; exact hout_k p hp, by
                                  rw [List.getElem?_set_ne (by omega)]; exact h2_k, fun j hj => by
                                  rw [hk2_1] at hj
                                  by_cases hjk : j = k2.toNat
                                  · subst hjk
                                    rw [List.getElem?_set_self hk2_ar,
                                      List.getElem?_eq_getElem hk2_tm]
                                  · rw [List.getElem?_set_ne (by omega)]
                                    exact hcp1 j (by omega), by
                                  dsimp only [RedMem] at hmk2 ⊢
                                  simp only [← hcr_idx2]
                                  framecalc⟩
                      · ftactic =>
                          have hk2_eq : k2.toNat = sz.toNat := by grind (instances := 0)
                          rw [hk2_eq] at hcp1
                          have hperm_ar := red_copy_perm_slice hcr_end hark_l
                            (by omega) (by omega) hcp0 hpermS hcp1
                          have ⟨ha2, hnd2, hpe_step⟩ := viv_sort_modifyClauseBody hal_le hark_l
                            ha1 hnd1 hcr_mem (by rw [hsz_eq]; exact fun p hp => hout_k p (by
                              rcases hp with h1 | h2; exact .inl (by omega); exact .inr h2))
                            h2_k (by rw [hsz_eq]; exact hperm_ar)
                          have hpe2 : ArenaPermEq h.arena_len.toNat vs0.arena ark :=
                            arenaPermEq_trans hpe1 hpe_step
                          have hrefs_eq : arenaClauseRefs ark h.arena_len.toNat =
                              arenaClauseRefs ar1 h.arena_len.toNat := hpe_step.1
                          have hsrch2 : RedSrchPres h vs0.arena ark := fun hsrch0 => by
                            refine Dense.arenaLargeSrchOk_disj_upd ha1 hcr_mem (hsrch1 hsrch0)
                              hrefs_eq (fun idx hidx => hout_k idx (by
                                rcases hidx with h1 | h2
                                · left; omega
                                · right; rwa [← hsz_eq]))
                              (fun hng_k => by
                                rw [hout_k (cr.toNat + 1) (by left; omega), h2_k]
                                exact (hsrch1 hsrch0) cr.toNat hcr_mem (by
                                  change ((ar1[cr.toNat]?.getD 0#32 &&& 0x00080000#32) !=
                                    0#32) = false
                                  rw [← hout_k cr.toNat (by left; omega)]; exact hng_k))
                          have hrr2 : ∀ i < bn.toNat, (vs0.red_refs[i]?.getD 0#32).toNat ∈
                              arenaClauseRefs ark h.arena_len.toNat := fun i hi => by
                            rw [hrefs_eq]; exact hrr1 i hi
                          have hlen2 : ArrLensOk h vivSortSiftArrs
                              { vs0 with arena := ark, tmp_lits := tmpS } := by
                            have := red_arrLens_set_ar_tmp
                              (vs := { vs0 with arena := ar1, tmp_lits := tmp1 })
                              hlen1 (ar' := ark) (tmp' := tmpS) hark_l (by dsimp; omega)
                            simpa using this
                          exact hafter ark tmpS mk2
                            ⟨hlen2, ha2, hnd2, hpe2, hsrch2, hrr2, hmk2⟩

public abbrev redLoop1Ast (h : FullHdr) (hp bn : BitVec 64)
    (after : Expr Val Cont []) : Expr Val Cont [] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p =>
    qC64 .ult (.var p.1) (.var bn) fun p1 => Expr.jnz (.var p1.1)
      (qM64 (.var p.1) (.imm 4) fun p2 =>
      qA64 (.var h.red_refs) (.var p2.1) fun p3 => Expr.load i32 (.var p3.1) fun cr =>
      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        qA64 (.var p.1) (.imm 1) fun pn => Expr.jump Js.1 (.var pn.1, ())) Blocks.nil)
        fun Js1 =>
        qZ32 (.var cr) fun p4 => qA64 (.var p4.1) (.imm 3) fun p5 =>
        qA64 (.var hp) (.imm 48) fun p6 => Expr.load i64 (.var p6.1) fun al =>
        qC64 .ule (.var p5.1) (.var al) fun p7 => Expr.jnz (.var p7.1)
          (qZ32 (.var cr) fun p8 => qM64 (.var p8.1) (.imm 4) fun p9 =>
          qA64 (.var h.arena) (.var p9.1) fun pa => Expr.load i32 (.var pa.1) fun hdr =>
          qZ32 (.var cr) fun pb => qA64 (.var pb.1) (.imm 2) fun pc =>
          qM64 (.var pc.1) (.imm 4) fun pd => qA64 (.var h.arena) (.var pd.1) fun pe =>
          Expr.load i32 (.var pe.1) fun sz =>
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            Expr.jump Js1.1 ()) Blocks.nil) fun Js2 =>
          Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                      args := (.var hdr, .imm 524288, ()) } fun pf =>
          qC32 .eq (.var pf.1) (.imm 0) fun pg => Expr.jnz (.var pg.1)
            (qC32 .uge (.var sz) (.imm 3) fun ph => Expr.jnz (.var ph.1)
              (qZ32 (.var sz) fun pi =>
              qC64 .ule (.var pi.1) (.var h.cur_vars) fun pk => Expr.jnz (.var pk.1)
                (qZ32 (.var cr) fun pl => qA64 (.var pl.1) (.imm 3) fun pm =>
                qZ32 (.var sz) fun pn => qA64 (.var pm.1) (.var pn.1) fun po =>
                qA64 (.var hp) (.imm 48) fun pq => Expr.load i64 (.var pq.1) fun al2 =>
                qC64 .ule (.var po.1) (.var al2) fun pr => Expr.jnz (.var pr.1)
                  (qZ32 (.var cr) fun ps => qA64 (.var ps.1) (.imm 3) fun pt =>
                  qM64 (.var pt.1) (.imm 4) fun pu => qA64 (.var h.arena) (.var pu.1) fun pv =>
                  Expr.load i32 (.var pv.1) fun _old0 =>
                  qZ32 (.var cr) fun pw => qA64 (.var pw.1) (.imm 4) fun px =>
                  qM64 (.var px.1) (.imm 4) fun py => qA64 (.var h.arena) (.var py.1) fun pz =>
                  Expr.load i32 (.var pz.1) fun _old1 =>
                  redCopySortAst h hp cr sz (Expr.jump Js2.1 ()))
                  (Expr.jump Js2.1 ()))
                (Expr.jump Js2.1 ()))
              (Expr.jump Js2.1 ()))
            (Expr.jump Js2.1 ()))
          (Expr.jump Js1.1 ()))
      after) Blocks.nil)
    fun Js => Expr.jump Js.1 (.imm 0, ())

/-- WP soundness for `mode = 10#64` Loop 1 (in-place literal count-sort over `red_refs[0..<bn)`). -/
public theorem sift_red_loop1_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hSortCounts : Γ.Has "kissat_vivify_sort_by_counts" (vivSortCountsArrSetSpec vivSortSiftArrs))
    {F_cur : List (List Nat)} {h : FullHdr} {hp bn : BitVec 64}
    {vs0 : ArrVals} {R : Mem 64 → Prop} {m0 : Mem 64} {after : Expr Val Cont []}
    (hdb : DenseHdrBounds h) (hcb : VivCapBounds h)
    (hlen : ArrLensOk h vivSortSiftArrs vs0)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs0.arena)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs0.arena)
    (hbn_le : bn.toNat ≤ h.red_cap.toNat)
    (hmem0 : ∀ k < bn.toNat, (vs0.red_refs[k]?.getD 0#32).toNat ∈
      arenaClauseRefs vs0.arena h.arena_len.toNat)
    (hm0 : (Eq (h.At hp) ⋆ RedMem h vs0 ⋆ R) m0)
    (hafter : ∀ ar1 tmp1 m1,
      let vs1 := { vs0 with arena := ar1, tmp_lits := tmp1 }
      ArrLensOk h vivSortSiftArrs vs1 →
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar1 →
      ArenaVarsNodup h.arena_len.toNat ar1 →
      ArenaPermEq h.arena_len.toNat vs0.arena ar1 →
      (arenaLargeSrchOk (arenaClauseRefs vs0.arena h.arena_len.toNat) vs0.arena →
        arenaLargeSrchOk (arenaClauseRefs ar1 h.arena_len.toNat) ar1) →
      (∀ k < bn.toNat, (vs0.red_refs[k]?.getD 0#32).toNat ∈
        arenaClauseRefs ar1 h.arena_len.toNat) →
      (Eq (h.At hp) ⋆ RedMem h vs1 ⋆ R) m1 →
      wp Γ Q X after m1) :
    wp Γ Q X (redLoop1Ast h hp bn after) m0 := by
  have hrc_bd : h.red_cap.toNat < 2 * dimacsBound := hcb.red_cap_lt
  have hac_bd : h.arena_cap.toNat < 2 * dimacsBound := hdb.arena_cap_lt
  have hrr0_len : vs0.red_refs.length = h.red_cap.toNat := hlen .red_refs (by decide)
  let Loop1St := BitVec 64 × List (BitVec 32) × List (BitVec 32)
  let Inv1 : Loop1St → Mem 64 → Prop := fun (bi, ari, tmpi) mi =>
    bi.toNat ≤ bn.toNat ∧ RedLoop1Inv F_cur h hp bn vs0 R ari tmpi mi
  refine wp_while_state1 (α := Loop1St) (fun s => (s.1 : Val i64)) (fun s => bn.toNat - s.1.toNat)
    Inv1 ?_ ?_
  · intro _ hL
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hL (0#64, vs0.arena, vs0.tmp_lits) m0
          ⟨Nat.zero_le _,
           ⟨hlen, ha, hnd, ⟨rfl, fun _ _ => ⟨rfl, rfl, .refl _⟩⟩,
            fun hs => hs, hmem0, hm0⟩⟩
  · rintro _ ⟨bi, ari, tmpi⟩ mi ⟨hbi_le, hinv_i⟩ hL
    rw [Blocks.get_here]; dsimp only
    obtain ⟨hleni, hai, hndi, hpei, hsrchi, hrri, hmi⟩ := hinv_i
    have hari_len : ari.length = h.arena_cap.toNat := hleni .arena (by decide)
    have hal_le : h.arena_len.toNat ≤ ari.length := by rw [hari_len]; exact hdb.arena_len_le
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hbi_lt : bi.toNat < bn.toNat := by grind (instances := 0)
          have hbi_rr : bi.toNat < vs0.red_refs.length := by omega
          have hcr_mem : (vs0.red_refs[bi.toNat]'hbi_rr).toNat ∈
              arenaClauseRefs ari h.arena_len.toNat := by
            have hk := hrri bi.toNat hbi_lt
            rwa [List.getElem?_eq_getElem hbi_rr, Option.getD_some] at hk
          have hcr_bd := viv_sort_cref_bounds hai hal_le
            (by have := hdb.arena_len_le; have := hdb.arena_cap_lt; omega) hcr_mem
          have hbi1 : (bi + 1#64).toNat = bi.toNat + 1 := by
            unfold dimacsBound at hrc_bd; grind (instances := 0)
          let cr := vs0.red_refs[bi.toNat]'hbi_rr
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state0 (α := Unit) (fun _ mj =>
                ∃ arj tmpj, RedLoop1Inv F_cur h hp bn vs0 R arj tmpj mj) ?_ ?_
              · rintro _ _ mj ⟨arj, tmpj, hinv_j⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hL (bi + 1#64, arj, tmpj) mj (by dsimp only; rw [hbi1]; omega)
                      ⟨by rw [hbi1]; omega, hinv_j⟩
              · intro _ hJskip1
                have hskip1 : _ := hJskip1 () mi ⟨ari, tmpi,
                  ⟨hleni, hai, hndi, hpei, hsrchi, hrri, hmi⟩⟩
                have hcr3_64 : (BitVec.setWidth 64 cr + 3#64).toNat = cr.toNat + 3 := by
                  unfold dimacsBound at hac_bd; grind (instances := 0)
                have hcr3_le : cr.toNat + 3 ≤ h.arena_len.toNat := hcr_bd.1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_join_state0 (α := Unit) (fun _ mj =>
                        ∃ arj tmpj, RedLoop1Inv F_cur h hp bn vs0 R arj tmpj mj) ?_ ?_
                      · rintro _ _ mj hmj
                        rw [Blocks.get_here, wp_jump]; exact hJskip1 () mj hmj
                      · intro _ hJskip2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hhdr_ng : ((ari[cr.toNat]'(by omega)) &&&
                                  0x00080000#32) = 0#32 := by assumption
                              have hng : arenaClauseGarb ari cr.toNat = false := by
                                unfold arenaClauseGarb arenaHdr
                                rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hhdr_ng]
                                decide
                              let sz := ari[cr.toNat + 2]'(by omega)
                              have hsz_eq : arenaClauseSize ari cr.toNat = sz.toNat := by
                                unfold arenaClauseSize
                                rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                              have hsz_le_cv : sz.toNat ≤ h.cur_vars.toNat := by
                                have hcv_m : ari[vs0.red_refs[bi.toNat].toNat + 2].toNat %
                                    2 ^ 64 ≤ h.cur_vars.toNat := by assumption
                                have hsz_lt64 : sz.toNat < 2 ^ 64 := by omega
                                dsimp only [sz, cr] at hsz_lt64 ⊢
                                rwa [Nat.mod_eq_of_lt hsz_lt64] at hcv_m
                              have hsz_le_mx : sz.toNat ≤ h.max_vars.toNat := by
                                have := hdb.cur_vars_le; omega
                              have hcr_end : cr.toNat + 3 + sz.toNat ≤ ari.length := by
                                have h1 := hcr_bd.2.1; dsimp only [sz, cr]; omega
                              have hcr4_64 :
                                  (BitVec.setWidth 64 cr + 4#64).toNat = cr.toNat + 4 := by
                                unfold dimacsBound at hac_bd; grind (instances := 0)
                              have hsz_ge3 : 3 ≤ sz.toNat := by grind (instances := 0)
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine red_copy_sort_wp hSortCounts hdb
                                    ⟨hleni, hai, hndi, hpei, hsrchi, hrri, hmi⟩
                                    hcr_mem hng hsz_eq hsz_le_mx hcr_end
                                    fun ar2 tmp2 m2 hinv2 => ?_
                                  rw [wp_jump]
                                  exact hJskip2 () m2 ⟨ar2, tmp2, hinv2⟩
                          all_goals ftactic => exact hJskip2 () mi ⟨ari, tmpi,
                              ⟨hleni, hai, hndi, hpei, hsrchi, hrri, hmi⟩⟩
                  all_goals ftactic => exact hskip1
      · ftactic =>
          exact hafter ari tmpi mi hleni hai hndi hpei hsrchi hrri hmi

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
