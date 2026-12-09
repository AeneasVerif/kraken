/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Factor.CommitWatchHelpers
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_commit
public import LeanQbe.T.Examples.Kissat.Src.Factor
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

open _root_.Std.ExtHashMap
open _root_.LeanQbe.T
open _root_.LeanQbe.T.FC
open scoped _root_.LeanQbe.T.FC
open _root_.LeanQbe.T.Examples.Kissat
open _root_.LeanQbe.T.Examples.Kissat.Proofs.Clause
open _root_.LeanQbe.T.Examples.Kissat.Proofs.Watch
open scoped _root_.LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open _root_.LeanQbe.T.Examples.Kissat.Spec
open _root_.LeanQbe.T.Examples.Kissat.Spec.Arena
open _root_.LeanQbe.T.Examples.Kissat.Spec.Backtrack
open _root_.LeanQbe.T.Examples.Kissat.Spec.Dense
open _root_.LeanQbe.T.Examples.Kissat.Spec.Factor
open _root_.LeanQbe.T.Examples.Kissat.Spec.Watch

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

/-! ## 1. Pure BVA Extension, Quotient, and `TmpCopyInv` / `ArenaCopyInv` Helpers -/

public theorem list_nodup_lt_length_le : ∀ (n : Nat) (xs : List Nat),
    xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n
  | 0, xs, _, hlt => by
    cases xs with
    | nil => exact Nat.le_refl 0
    | cons x _ => exact absurd (hlt x (.head _)) (Nat.not_lt_zero _)
  | n + 1, xs, hnd, hlt => by
    by_cases hmem : n ∈ xs
    · have hnd' : (xs.erase n).Nodup := hnd.erase n
      have hlt' : ∀ x ∈ xs.erase n, x < n := by
        intro x hx
        have hne : x ≠ n := fun heq => hnd.not_mem_erase (heq ▸ hx)
        have hx0 := hlt x (List.mem_of_mem_erase hx)
        omega
      have ih := list_nodup_lt_length_le n (xs.erase n) hnd' hlt'
      rw [List.length_erase_of_mem hmem] at ih
      have hpos : 0 < xs.length := List.length_pos_of_mem hmem
      omega
    · have hlt' : ∀ x ∈ xs, x < n := by
        intro x hx
        have hne : x ≠ n := fun heq => hmem (heq ▸ hx)
        have hx0 := hlt x hx
        omega
      exact Nat.le_trans (list_nodup_lt_length_le n xs hnd hlt') (Nat.le_succ n)

private theorem nat_two_mul_add_one_xor_one (n : Nat) : (2 * n + 1) ^^^ 1 = 2 * n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    have hpow : 1 < 2 ^ (i + 1) := Nat.one_lt_two_pow (Nat.succ_ne_zero i)
    have h1 : (1 : Nat).testBit (i + 1) = false := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hpow]
    rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
    have hdiv1 : (2 * n + 1) / 2 = n := by omega
    have hdiv2 : (2 * n) / 2 = n := by omega
    rw [hdiv1, hdiv2]

public theorem arenaVarsNodup_size_le {F_cur : List (List Nat)} {cv mv al cref : Nat}
    {ar : List (BitVec 32)}
    (hci : ArenaClausesInv F_cur cv al ar) (hnd : ArenaVarsNodup al ar)
    (hcm : cv ≤ mv) (hal : al ≤ ar.length) (href : cref ∈ arenaClauseRefs ar al)
    (hng : arenaClauseGarb ar cref = false) :
    arenaClauseSize ar cref ≤ mv := by
  have hwf := hci.refs_wf cref href
  have hsz_eq : (arenaClauseLits ar cref).length = arenaClauseSize ar cref := by
    simp only [arenaClauseLits, List.length_map, List.length_take, List.length_drop]
    have h1 := hwf.1; have h2 := hwf.2.2.1; have h3 := hwf.2.2.2.1
    omega
  rw [← hsz_eq]
  have hvars_nd : (List.map (fun x => x / 2) (arenaClauseLits ar cref)).Nodup :=
    hnd cref href hng
  have hvars_lt : ∀ v ∈ List.map (fun x => x / 2) (arenaClauseLits ar cref), v < mv := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨l, hl, rfl⟩
    have hlt := hci.lits_lt cref href hng l hl
    omega
  have hlen := list_nodup_lt_length_le mv _ hvars_nd hvars_lt
  simpa only [List.length_map] using hlen

public theorem commit_bvaExtend_ok {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {vs0 : ArrVals} {bk bump : Nat}
    (hw : FactorWitnessInv F0 F_cur h0 vs0)
    (hm : FactorBvaMatrixInv F_cur h0 vs0 (bk + 1) bump) :
    let fv := h0.cur_vars.toNat
    let fvLit := 2 * fv + 1
    let F_cur' := bvaExtendFormula F_cur fvLit (bvaFactors vs0.scratch_buf bk) (bvaQuotients hm)
    Ref.ExtUnsatSound F0 (fv + 1) F_cur' ∧
      (Ref.cnfOfClauses F_cur').Entails (Ref.cnfOfClauses F_cur) ∧
      (∀ t, t ≤ bk →
        (Ref.cnfOfClauses F_cur').EntailsClause
          (Ref.cnfClause [2 * fv, (vs0.scratch_buf[t]?.getD 0#32).toNat])) ∧
      (∀ (m : Nat)
        (hm_lt : m <
          (vs0.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat + bk]?.getD 0#32).toNat),
        (Ref.cnfOfClauses F_cur').EntailsClause
          (Ref.cnfClause (fvLit :: (bvaQuotients hm)[m]'(by
            rw [bvaQuotients_length]; exact hm_lt)))) := by
  intro fv fvLit F_cur'
  have hdiv : fvLit / 2 = fv := by omega
  have hxor : fvLit ^^^ 1 = 2 * fv := nat_two_mul_add_one_xor_one fv
  have hfac_lt : ∀ f ∈ bvaFactors vs0.scratch_buf bk, f < 2 * fv := by
    intro f hf
    rcases (bvaFactors_mem_iff).mp hf with ⟨q, hq, rfl⟩
    exact (hm.2.2.2.2.2 q (by omega)).1
  have hq_lt : ∀ res ∈ bvaQuotients hm, ∀ x ∈ res, x < 2 * fv := by
    intro res hres x hx
    have hlen := bvaQuotients_length hm
    rcases List.mem_iff_getElem.mp hres with ⟨m, hm_lt, rfl⟩
    rw [hlen] at hm_lt
    exact (bvaQuotients_spec hm hm_lt).1 x hx
  have hent_fr : ∀ f ∈ bvaFactors vs0.scratch_buf bk, ∀ res ∈ bvaQuotients hm,
      (Ref.cnfOfClauses F_cur).EntailsClause (Ref.cnfClause (f :: res)) := by
    intro f hf res hres
    exact bvaQuotients_mem_entails hm hres hf
  refine ⟨extUnsatSound_bvaExtend hw.ext_sound hdiv hfac_lt hq_lt hent_fr,
    bvaExtendFormula_entails F_cur fvLit _ _, ?_, ?_⟩
  · intro t ht
    have hf : (vs0.scratch_buf[t]?.getD 0#32).toNat ∈ bvaFactors vs0.scratch_buf bk :=
      (bvaFactors_mem_iff).mpr ⟨t, ht, rfl⟩
    simpa only [hxor] using bvaExtendFormula_entails_bin F_cur fvLit _ _ hf
  · intro m hm_lt
    exact bvaExtendFormula_entails_quot F_cur fvLit _ _ (bvaQuotients_getElem_mem hm hm_lt)

public theorem commit_bvaExtend_bin_quot {F_cur : List (List Nat)}
    {h0 : FullHdr} {vs0 : ArrVals} {bk bump m : Nat}
    (hm : FactorBvaMatrixInv F_cur h0 vs0 (bk + 1) bump)
    (hm_lt : m <
      (vs0.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat + bk]?.getD 0#32).toNat)
    (hbin :
      (vs0.scratch_buf[
        (vs0.scratch_buf[factorStepsCap h0.scratch_cap.toNat + bk]?.getD 0#32).toNat + m
      ]?.getD 0#32) &&& 0x80000000#32 ≠ 0#32) :
    let fv := h0.cur_vars.toNat
    let fvLit := 2 * fv + 1
    let F_cur' := bvaExtendFormula F_cur fvLit (bvaFactors vs0.scratch_buf bk) (bvaQuotients hm)
    let ro := (vs0.scratch_buf[factorStepsCap h0.scratch_cap.toNat + bk]?.getD 0#32).toNat
    let e := vs0.scratch_buf[ro + m]?.getD 0#32
    (e &&& 0x7FFFFFFF#32).toNat < 2 * fv ∧
      (Ref.cnfOfClauses F_cur').EntailsClause
        (Ref.cnfClause [fvLit, (e &&& 0x7FFFFFFF#32).toNat]) := by
  intro fv fvLit F_cur' ro e
  have hsp := bvaQuotients_spec hm hm_lt
  have hrow := hsp.2.2.1
  dsimp only [FactorRowEntryOk] at hrow
  simp only [hbin, ne_eq, not_false_eq_true, ↓reduceIte] at hrow
  obtain ⟨hq_lt, hres_eq, _⟩ := hrow
  have hmem := bvaQuotients_getElem_mem hm hm_lt
  rw [hres_eq] at hmem
  exact ⟨hq_lt, bvaExtendFormula_entails_quot F_cur fvLit _ _ hmem⟩

/-! ## 2. `CommitMem` Carved Active-Array Layout & Bridging -/

@[expose] public def commitActiveArrs : List ArrayFieldTag :=
  [.values, .watch_vec, .arena, .watch_stk, .tmp_lits, .wsort, .flags, .repr, .scratch_buf]

@[expose] public def commitRestArrs : List ArrayFieldTag :=
  factorCommitArrs.filter (fun x => decide (¬x ∈ commitActiveArrs))

public abbrev CommitMem (hp : BitVec 64) (h h_arr : FullHdr) (vs_rest vs : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h_arr.values vs.values ⋆
    array (t := i32) h_arr.watch_vec vs.watch_vec ⋆ array (t := i32) h_arr.arena vs.arena ⋆
    array (t := i32) h_arr.watch_stk vs.watch_stk ⋆ array (t := i32) h_arr.tmp_lits vs.tmp_lits ⋆
    array (t := i32) h_arr.wsort vs.wsort ⋆ array (t := i32) h_arr.flags vs.flags ⋆
    array (t := i32) h_arr.repr vs.repr ⋆ array (t := i32) h_arr.scratch_buf vs.scratch_buf ⋆
    (ArrSet h_arr commitRestArrs vs_rest ⋆ R)

fc_unfold CommitMem

public theorem commitMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorCommitArrs vs ⋆ R) m) :
    CommitMem hp h h vs vs R m := by
  have hc := arrSet_carve_sep (sub := commitActiveArrs) (parent := factorCommitArrs)
    (by decide) (by decide) (by decide) hm
  simpa only [CommitMem, commitActiveArrs, commitRestArrs, ArrSet.cons, ArrSet.nil,
    arrset_simp, sep_emp, sep_assoc] using hc

public theorem commitMem_to_arrSet {hp : BitVec 64} {h h0 : FullHdr} {vs_rest vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h0.CfgEq h)
    (hrest : ∀ a ∈ factorCommitArrs, ¬a ∈ commitActiveArrs → vs.get a = vs_rest.get a)
    (hm : CommitMem hp h h0 vs_rest vs R m) :
    (Eq (h.At hp) ⋆ ArrSet h factorCommitArrs vs ⋆ R) m := by
  have hm' :
      (Eq (h.At hp) ⋆ ArrSet h commitActiveArrs vs ⋆
        (ArrSet h0 commitRestArrs vs_rest ⋆ R)) m := by
    have h1 : h.values = h0.values := congrArg FullHdrCfg.values hcfg
    have h2 : h.watch_vec = h0.watch_vec := congrArg FullHdrCfg.watch_vec hcfg
    have h3 : h.arena = h0.arena := congrArg FullHdrCfg.arena hcfg
    have h4 : h.watch_stk = h0.watch_stk := congrArg FullHdrCfg.watch_stk hcfg
    have h5 : h.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hcfg
    have h6 : h.wsort = h0.wsort := congrArg FullHdrCfg.wsort hcfg
    have h7 : h.flags = h0.flags := congrArg FullHdrCfg.flags hcfg
    have h8 : h.repr = h0.repr := congrArg FullHdrCfg.repr hcfg
    have h9 : h.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hcfg
    simp only [commitActiveArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, sep_assoc]
    simpa only [CommitMem, sep_assoc] using hm
  exact arrSet_uncarve_sep (sub := commitActiveArrs)
    (by decide) (by decide) (by decide) hcfg hrest hm'

/-! ## 3. Phase 1 Loop Helpers (Pass 1A, Pass 1B, Pass 2A, Pass 2B, Watch Reserve) -/

public abbrev caIncWsort {rs : List Ty} (wsort_p : Val i64) (l : Val i32)
    (k : Expr Val Cont rs) : Expr Val Cont rs :=
  cwZIdx32Ptr wsort_p l fun p1 => cwZIdx32 wsort_p l fun v =>
  cwB (.add i32) (.var v) (.imm 1#32) fun v1 => .store (.var v1) (.var p1) k

public abbrev caPass1BInner {rs : List Ty} (ar_p wsort_p : Val i64) (e flit csz : Val i32)
    (cont : Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [[i32]]) (fun Js => .cons (fun p =>
    cwB (.cmp .ult i32) (.var p.1) (.var csz) fun c => .jnz (.var c)
      (cwU (.zext 32 64) (.var e) fun ze => cwB (.add i64) (.var ze) (.imm 3#64) fun ze3 =>
       cwU (.zext 32 64) (.var p.1) fun zp => cwB (.add i64) (.var ze3) (.var zp) fun ai =>
       cwIdx32 ar_p ai fun ld => .group (sig := [[]]) (fun _Js2 => .cons (fun _ =>
         cwB (.add i32) (.var p.1) (.imm 1#32) fun p1 => .jump Js.1 (.var p1, ())) .nil)
         (fun Js2 => cwB (.cmp .ne i32) (.var ld) (.var flit) fun cne => .jnz (.var cne)
           (caIncWsort wsort_p ld (.jump Js2.1 ())) (.jump Js2.1 ())))
      cont) .nil) fun Js => .jump Js.1 (.imm 0#32, ())

public abbrev caWatAdd {rs : List Ty} (wsort_p wv_p : Val i64) (l cnt : Val i32)
    (wat : Val i64) (jOut : Cont [i64]) : Expr Val Cont rs :=
  cwB (.cmp .ugt i32) (.var cnt) (.imm 0#32) fun c => .jnz (.var c)
    (cwU (.zext 32 64) (.var l) fun zl => cwU (.sext 32 64) (.imm 1#32) fun s1 =>
     cwB (.shl i64) (.var zl) (.var s1) fun sh1 => cwB (.add i64) (.var sh1) (.imm 1#64) fun wi =>
     cwIdx32 wv_p wi fun wv => cwU (.zext 32 64) (.var wv) fun zw =>
     cwU (.zext 32 64) (.var cnt) fun zc => cwB (.add i64) (.var zw) (.var zc) fun sm =>
     cwU (.sext 32 64) (.imm 2#32) fun s2 => cwB (.shl i64) (.var sm) (.var s2) fun sh2 =>
     cwB (.add i64) (.var wat) (.var sh2) fun w1 => cwB (.add i64) (.var w1) (.imm 2#64) fun wn =>
     cwZIdx32Ptr wsort_p l fun wp1 => .store (.imm (t := i32) 0#32) (.var wp1)
       (.jump jOut (.var wn, ())))
    (.jump jOut (.var wat, ()))

public abbrev caPass2BInner {rs : List Ty} (ar_p wsort_p wv_p : Val i64)
    (e flit csz : Val i32) (wat0 : Val i64) (cont : Val i64 → Expr Val Cont rs) :
    Expr Val Cont rs :=
  .group (sig := [[i64, i32]]) (fun Js => .cons (fun p =>
    cwB (.cmp .ult i32) (.var p.2.1) (.var csz) fun c => .jnz (.var c)
      (cwU (.zext 32 64) (.var e) fun ze => cwB (.add i64) (.var ze) (.imm 3#64) fun ze3 =>
       cwU (.zext 32 64) (.var p.2.1) fun zp => cwB (.add i64) (.var ze3) (.var zp) fun ai =>
       cwIdx32 ar_p ai fun lit => .group (sig := [[i64]]) (fun _Js2 => .cons (fun p8 =>
         cwB (.add i32) (.var p.2.1) (.imm 1#32) fun p9 =>
         .jump Js.1 (.var p8.1, .var p9, ())) .nil)
         (fun Js2 => cwB (.cmp .ne i32) (.var lit) (.var flit) fun cne => .jnz (.var cne)
           (cwZIdx32 wsort_p lit fun ld2 => .group (sig := [[i64]]) (fun _Js3 => .cons
             (fun p14 => .jump Js2.1 (.var p14.1, ())) .nil)
             (fun Js3 => caWatAdd wsort_p wv_p lit ld2 p.1 Js3.1))
           (.jump Js2.1 (.var p.1, ()))))
      (cont p.1)) .nil) fun Js => .jump Js.1 (.var wat0, .imm 0#32, ())

private theorem ca_bv32_mod {i : Nat} (hi : i < 2 ^ 32) : (BitVec.ofNat 32 i).toNat = i := by
  simp [Nat.mod_eq_of_lt hi]

private theorem ca_bv32_succ {i : Nat} (hi : i + 1 < 2 ^ 32) (hm : (BitVec.ofNat 32 i).toNat = i) :
    BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, hm, Nat.mod_eq_of_lt hi]

private theorem ca_bv32_eq {i : Nat} {x : BitVec 32} (hm : (BitVec.ofNat 32 i).toNat = i)
    (hx : i = x.toNat) : BitVec.ofNat 32 i = x :=
  BitVec.eq_of_toNat_eq (hm.trans hx)

private theorem ca_getD_lt {xs : List (BitVec 32)} {i b : Nat} (hi : i < xs.length)
    (h : (xs[i]?.getD 0#32).toNat < b) : (xs[i]'hi).toNat < b := by
  rwa [List.getElem?_eq_getElem hi, Option.getD_some] at h

private theorem ca_getD_le {xs : List (BitVec 32)} {i a b : Nat} (hi : i < xs.length)
    (h : a + (xs[i]?.getD 0#32).toNat ≤ b) : a + (xs[i]'hi).toNat ≤ b := by
  rwa [List.getElem?_eq_getElem hi, Option.getD_some] at h

public theorem commitPass1A {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (sb_p wsort_p : Val i64) (mn32 : Val i32)
    (sb wsort : List (BitVec 32)) (R : Mem 64 → Prop) (cont : Expr Val Cont rs)
    (hm : (array (t := i32) sb_p sb ⋆ array (t := i32) wsort_p wsort ⋆ R) m)
    (hmn : mn32.toNat ≤ sb.length)
    (hlt : ∀ i < mn32.toNat, (sb[i]?.getD 0#32).toNat < wsort.length)
    (hcont : ∀ (wsort' : List (BitVec 32)) (m' : Mem 64),
      wsort'.length = wsort.length →
      (array (t := i32) sb_p sb ⋆ array (t := i32) wsort_p wsort' ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X
      (.group (sig := [[i32]])
        (fun Js => .cons (fun p =>
          cwB (.cmp .ult i32) (.var p.1) (.var mn32) fun c => .jnz (.var c)
            (cwZIdx32 sb_p p.1 fun ld => caIncWsort wsort_p ld
              (cwB (.add i32) (.var p.1) (.imm 1#32) fun p12 => .jump Js.1 (.var p12, ())))
            cont) .nil) (fun Js => .jump Js.1 (.imm 0#32, ()))) m := by
  refine wp_while_state1 (t := i32) (fun st : Nat × List (BitVec 32) => BitVec.ofNat 32 st.1)
    (fun st => mn32.toNat - st.1) (fun (i, wsort1) m1 =>
      i ≤ mn32.toNat ∧ wsort1.length = wsort.length ∧
      (array (t := i32) sb_p sb ⋆ array (t := i32) wsort_p wsort1 ⋆ R) m1) ?_ ?_
  · intro J hJ; sym => fsteps_nogrp; ftactic => exact hJ (0, wsort) m ⟨Nat.zero_le _, rfl, hm⟩
  · intro J ⟨i, wsort1⟩ m1 ⟨hi_le, hlen1, hm1⟩ ih
    rw [Blocks.get_here]; dsimp only
    have himn := ca_bv32_mod (Nat.lt_of_le_of_lt hi_le mn32.isLt)
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i < mn32.toNat := by simp only [BitVec.toNat_ofNat] at himn; omega
          have hlit_lt : (sb[i]'(by omega)).toNat < wsort1.length :=
            hlen1 ▸ ca_getD_lt (by omega) (hlt i hi_lt)
          sym => fsteps_nogrp; ftactic =>
            rw [ca_bv32_succ (Nat.lt_of_le_of_lt hi_lt mn32.isLt) himn]
            refine ih (i + 1, _) _ (by dsimp; omega) ⟨by omega, ?_, by framecalc⟩
            omega
      · ftactic => exact hcont wsort1 m1 hlen1 hm1

public theorem commitPass1BInner {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} (ar_p wsort_p : Val i64) (e flit csz : Val i32)
    (ar wsort : List (BitVec 32)) (R : Mem 64 → Prop) (cont : Expr Val Cont rs)
    (hm : (array (t := i32) ar_p ar ⋆ array (t := i32) wsort_p wsort ⋆ R) m)
    (har : e.toNat + 3 + csz.toNat ≤ ar.length)
    (hlt : ∀ k < csz.toNat, (ar[e.toNat + 3 + k]?.getD 0#32).toNat < wsort.length)
    (hcont : ∀ (wsort' : List (BitVec 32)) (m' : Mem 64),
      wsort'.length = wsort.length →
      (array (t := i32) ar_p ar ⋆ array (t := i32) wsort_p wsort' ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (caPass1BInner ar_p wsort_p e flit csz cont) m := by
  refine wp_while_state1 (t := i32) (fun st : Nat × List (BitVec 32) => BitVec.ofNat 32 st.1)
    (fun st => csz.toNat - st.1) (fun (k, wsort1) m1 =>
      k ≤ csz.toNat ∧ wsort1.length = wsort.length ∧
      (array (t := i32) ar_p ar ⋆ array (t := i32) wsort_p wsort1 ⋆ R) m1) ?_ ?_
  · intro J hJ; sym => fsteps_nogrp; ftactic => exact hJ (0, wsort) m ⟨Nat.zero_le _, rfl, hm⟩
  · intro J ⟨k, wsort1⟩ m1 ⟨hk_le, hlen1, hm1⟩ ih
    rw [Blocks.get_here]; dsimp only
    have hkmn := ca_bv32_mod (Nat.lt_of_le_of_lt hk_le csz.isLt)
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k < csz.toNat := by simp only [BitVec.toNat_ofNat] at hkmn; omega
          have hlit_lt : (ar[e.toNat + 3 + k]'(by omega)).toNat < wsort1.length :=
            hlen1 ▸ ca_getD_lt (by omega) (hlt k hk_lt)
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_state0 (α := List (BitVec 32)) (fun wsort2 m2 =>
              wsort2.length = wsort.length ∧
              (array (t := i32) ar_p ar ⋆ array (t := i32) wsort_p wsort2 ⋆ R) m2) ?_ ?_
            · intro _ wsort2 m2 ⟨hlen2, hm2⟩; rw [Blocks.get_here]
              sym => fsteps_nogrp; ftactic =>
                rw [ca_bv32_succ (Nat.lt_of_le_of_lt hk_lt csz.isLt) hkmn]
                exact ih (k + 1, wsort2) m2 (by dsimp; omega) ⟨by omega, hlen2, hm2⟩
            · intro J2 hJ2
              sym =>
                fsteps_nogrp
                · ftactic => refine hJ2 _ _ ⟨?_, by framecalc⟩; omega
                · ftactic => exact hJ2 wsort1 m1 ⟨hlen1, hm1⟩
      · ftactic => exact hcont wsort1 m1 hlen1 hm1

public theorem commitPass1B {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (best_k ro_best qn_best : Val i32) (ar_p sb_p wsort_p : Val i64)
    (ar sb wsort : List (BitVec 32)) (R : Mem 64 → Prop)
    (cont : Tup Val [i64, i32] → Expr Val Cont rs)
    (hm : (array (t := i32) ar_p ar ⋆ array (t := i32) sb_p sb ⋆
      array (t := i32) wsort_p wsort ⋆ R) m)
    (hbk : best_k.toNat < sb.length) (hsb : sb.length < 2 ^ 32)
    (hro : ro_best.toNat + qn_best.toNat ≤ sb.length)
    (hlt_bin : ∀ q < qn_best.toNat,
      let e := sb[ro_best.toNat + q]?.getD 0#32
      e &&& 0x80000000#32 ≠ 0#32 → (e &&& 0x7FFFFFFF#32).toNat < wsort.length)
    (h_large : ∀ q < qn_best.toNat,
      let e := sb[ro_best.toNat + q]?.getD 0#32
      e &&& 0x80000000#32 = 0#32 → e.toNat + 3 ≤ ar.length ∧
        let csz := (ar[e.toNat + 2]?.getD 0#32).toNat
        e.toNat + 3 + csz ≤ ar.length ∧
        ∀ k < csz, (ar[e.toNat + 3 + k]?.getD 0#32).toNat < wsort.length)
    (hcont : ∀ (aw : Val i64) (wsort' : List (BitVec 32)) (m' : Mem 64),
      wsort'.length = wsort.length →
      (array (t := i32) ar_p ar ⋆ array (t := i32) sb_p sb ⋆
        array (t := i32) wsort_p wsort' ⋆ R) m' →
      wp Γ Q X (cont (aw, qn_best, ())) m') :
    wp Γ Q X
      (.group (sig := [[i64, i32]]) (fun Js => .cons (fun p =>
        cwB (.cmp .ult i32) (.var p.2.1) (.var qn_best) fun c => .jnz (.var c)
          (cwB (.add i32) (.var ro_best) (.var p.2.1) fun si => cwZIdx32 sb_p si fun ld =>
           .group (sig := [[i64]]) (fun _Js2 => .cons (fun p6 =>
             cwB (.add i32) (.var p.2.1) (.imm 1#32) fun p7 =>
             .jump Js.1 (.var p6.1, .var p7, ())) .nil)
             (fun Js2 => cwB (.and i32) (.var ld) (.imm 0x80000000#32) fun msk =>
              cwB (.cmp .ne i32) (.var msk) (.imm 0#32) fun cbin => .jnz (.var cbin)
                (cwB (.and i32) (.var ld) (.imm 0x7FFFFFFF#32) fun lit =>
                 caIncWsort wsort_p lit (.jump Js2.1 (.var p.1, ())))
                (cwU (.zext 32 64) (.var ld) fun zl =>
                 cwB (.add i64) (.var zl) (.imm 2#64) fun csi =>
                 cwIdx32 ar_p csi fun csz => cwB (.add i64) (.var p.1) (.imm 3#64) fun aw3 =>
                 cwU (.zext 32 64) (.var csz) fun zc =>
                 cwB (.add i64) (.var aw3) (.var zc) fun awn =>
                 cwZIdx32 sb_p best_k fun flit =>
                 caPass1BInner ar_p wsort_p ld flit csz (.jump Js2.1 (.var awn, ())))))
          (cont p)) .nil) (fun Js => .jump Js.1 (.imm 0x10#64, .imm 0#32, ()))) m := by
  refine wp_while_state (ts := [i64, i32])
    (fun st : BitVec 64 × Nat × List (BitVec 32) => (st.1, BitVec.ofNat 32 st.2.1, ()))
    (fun st => qn_best.toNat - st.2.1) (fun (aw, q, wsort1) m1 =>
      q ≤ qn_best.toNat ∧ wsort1.length = wsort.length ∧
      (array (t := i32) ar_p ar ⋆ array (t := i32) sb_p sb ⋆
        array (t := i32) wsort_p wsort1 ⋆ R) m1) ?_ ?_
  · intro J hJ
    sym => fsteps_nogrp; ftactic => exact hJ (0x10#64, 0, wsort) m ⟨Nat.zero_le _, rfl, hm⟩
  · intro J ⟨aw, q, wsort1⟩ m1 ⟨hq_le, hlen1, hm1⟩ ih
    rw [Blocks.get_here]; dsimp only
    have hqmn := ca_bv32_mod (Nat.lt_of_le_of_lt hq_le qn_best.isLt)
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hq_lt : q < qn_best.toNat := by simp only [BitVec.toNat_ofNat] at hqmn; omega
          have hidx_eq : (ro_best + BitVec.ofNat 32 q).toNat = ro_best.toNat + q := by
            rw [BitVec.toNat_add, hqmn, Nat.mod_eq_of_lt (by omega)]
          have hidx_lt : (ro_best + BitVec.ofNat 32 q).toNat < sb.length := by omega
          let e := sb[ro_best.toNat + q]'(by omega)
          have he_eq : sb[(ro_best + BitVec.ofNat 32 q).toNat]'(by omega) = e := by
            simp only [e, hidx_eq]
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_state1 (t := i64) (fun st : BitVec 64 × List (BitVec 32) => st.1)
              (fun (aw', wsort2) m2 => wsort2.length = wsort.length ∧ (array (t := i32) ar_p ar ⋆
                array (t := i32) sb_p sb ⋆ array (t := i32) wsort_p wsort2 ⋆ R) m2) ?_ ?_
            · intro _ ⟨aw', wsort2⟩ m2 ⟨hlen2, hm2⟩; rw [Blocks.get_here]; dsimp only
              sym => fsteps_nogrp; ftactic =>
                rw [ca_bv32_succ (Nat.lt_of_le_of_lt hq_lt qn_best.isLt) hqmn]
                exact ih (aw', q + 1, wsort2) m2 (by dsimp; omega) ⟨by omega, hlen2, hm2⟩
            · intro J2 hJ2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hbin := hlt_bin q hq_lt
                    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hbin
                    have hlit := hbin (by simpa only [he_eq] using ‹_›)
                    sym => fsteps_nogrp; ftactic =>
                      refine hJ2 (aw, _) _ ⟨?_, by framecalc⟩; omega
                · ftactic =>
                    have hlg := h_large q hq_lt
                    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hlg
                    obtain ⟨he3, he_csz, he_lits⟩ := hlg (by simpa only [he_eq] using ‹_›)
                    sym => fsteps_nogrp; ftactic =>
                      have hcsz_bnd : e.toNat + 3 + (ar[e.toNat + 2]'(by dsimp [e]; omega)).toNat ≤
                          ar.length := ca_getD_le (by dsimp [e]; omega) he_csz
                      refine commitPass1BInner (m := m1) ar_p wsort_p e (sb[best_k.toNat]'hbk)
                        (ar[e.toNat + 2]'(by dsimp [e]; omega)) ar wsort1
                        (array (t := i32) sb_p sb ⋆ R) _ (by framecalc) hcsz_bnd
                        (fun k hk => by
                          rw [List.getElem?_eq_getElem (by omega),
                            Option.getD_some] at he_lits
                          exact hlen1 ▸ he_lits k hk) fun wsort2 m2 hlen2 hm2 => ?_
                      sym => fsteps_nogrp; ftactic =>
                        exact hJ2 (_, wsort2) m2 ⟨hlen2.trans hlen1, by framecalc⟩
      · ftactic =>
          rw [ca_bv32_eq (x := qn_best) hqmn (by simp only [BitVec.toNat_ofNat] at hqmn; omega)]
          exact hcont aw wsort1 m1 hlen1 hm1

private theorem bv64_shl1_add1_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< BitVec.signExtend 64 1#32 + 1#64).toNat = 2 * x.toNat + 1 := by
  have hx : x.toNat < 2 ^ 32 := x.isLt
  have hse : BitVec.signExtend 64 1#32 = 1#64 := by decide
  rw [hse, BitVec.toNat_add]
  have hsh : BitVec.setWidth 64 x <<< 1#64 = BitVec.setWidth 64 x <<< (1 : Nat) := rfl
  rw [hsh, BitVec.toNat_shiftLeft]
  simp [Nat.shiftLeft_eq]
  omega

private theorem ca_watAdd_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {wsort_p wv_p : Val i64} {l cnt : Val i32} {wat : Val i64} {jOut : Cont [i64]}
    {wsort1 wv : List (BitVec 32)} {R : Mem 64 → Prop}
    (hm : (array (t := i32) wsort_p wsort1 ⋆ array (t := i32) wv_p wv ⋆ R) m)
    (hl_ws : l.toNat < wsort1.length) (hl_wv : 2 * l.toNat + 1 < wv.length)
    (hj : ∀ (wat' : Val i64) (wsort2 : List (BitVec 32)) (m2 : Mem 64),
      wsort2.length = wsort1.length →
      (array (t := i32) wsort_p wsort2 ⋆ array (t := i32) wv_p wv ⋆ R) m2 → jOut (wat', ()) m2) :
    wp Γ Q X (caWatAdd wsort_p wv_p l cnt wat jOut) m := by
  have hwv_idx : (BitVec.setWidth 64 l <<< BitVec.signExtend 64 1#32 + 1#64).toNat <
      wv.length := by rw [bv64_shl1_add1_toNat]; exact hl_wv
  sym =>
    fsteps_nogrp
    · ftactic => sym => fsteps_nogrp; ftactic => exact hj _ _ _ (by omega) (by framecalc)
    · ftactic => exact hj wat wsort1 m rfl hm

public theorem commitPass2A {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (sb_p wsort_p wv_p : Val i64) (mn32 : Val i32) (wat0 : Val i64)
    (sb wsort wv : List (BitVec 32)) (R : Mem 64 → Prop)
    (cont : Tup Val [i64, i32] → Expr Val Cont rs)
    (hm : (array (t := i32) sb_p sb ⋆ array (t := i32) wsort_p wsort ⋆
      array (t := i32) wv_p wv ⋆ R) m)
    (hmn : mn32.toNat ≤ sb.length)
    (hlt_wsort : ∀ i < mn32.toNat, (sb[i]?.getD 0#32).toNat < wsort.length)
    (hlt_wv : ∀ i < mn32.toNat, 2 * (sb[i]?.getD 0#32).toNat + 1 < wv.length)
    (hcont : ∀ (wat' : Val i64) (wsort' : List (BitVec 32)) (m' : Mem 64),
      wsort'.length = wsort.length →
      (array (t := i32) sb_p sb ⋆ array (t := i32) wsort_p wsort' ⋆
        array (t := i32) wv_p wv ⋆ R) m' →
      wp Γ Q X (cont (wat', mn32, ())) m') :
    wp Γ Q X
      (.group (sig := [[i64, i32]]) (fun Js => .cons (fun p =>
        cwB (.cmp .ult i32) (.var p.2.1) (.var mn32) fun c => .jnz (.var c)
          (cwZIdx32 sb_p p.2.1 fun ld => cwZIdx32 wsort_p ld fun ld2 =>
           .group (sig := [[i64]]) (fun _Js2 => .cons (fun p8 =>
             cwB (.add i32) (.var p.2.1) (.imm 1#32) fun p9 =>
             .jump Js.1 (.var p8.1, .var p9, ())) .nil)
             (fun Js2 => caWatAdd wsort_p wv_p ld ld2 p.1 Js2.1))
          (cont p)) .nil) (fun Js => .jump Js.1 (.var wat0, .imm 0#32, ()))) m := by
  refine wp_while_state (ts := [i64, i32])
    (fun st : BitVec 64 × Nat × List (BitVec 32) => (st.1, BitVec.ofNat 32 st.2.1, ()))
    (fun st => mn32.toNat - st.2.1) (fun (wat, i, wsort1) m1 =>
      i ≤ mn32.toNat ∧ wsort1.length = wsort.length ∧
      (array (t := i32) sb_p sb ⋆ array (t := i32) wsort_p wsort1 ⋆
        array (t := i32) wv_p wv ⋆ R) m1) ?_ ?_
  · intro J hJ; sym => fsteps_nogrp; ftactic => exact hJ (wat0, 0, wsort) m ⟨Nat.zero_le _, rfl, hm⟩
  · intro J ⟨wat, i, wsort1⟩ m1 ⟨hi_le, hlen1, hm1⟩ ih
    rw [Blocks.get_here]; dsimp only
    have himn := ca_bv32_mod (Nat.lt_of_le_of_lt hi_le mn32.isLt)
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i < mn32.toNat := by simp only [BitVec.toNat_ofNat] at himn; omega
          have hlit_ws : (sb[i]'(by omega)).toNat < wsort1.length :=
            hlen1 ▸ ca_getD_lt (by omega) (hlt_wsort i hi_lt)
          have hlit_wv : 2 * (sb[i]'(by omega)).toNat + 1 < wv.length := by
            have := hlt_wv i hi_lt
            rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at this
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_state1 (t := i64) (fun st : BitVec 64 × List (BitVec 32) => st.1)
              (fun (wat', wsort2) m2 => wsort2.length = wsort.length ∧ (array (t := i32) sb_p sb ⋆
                array (t := i32) wsort_p wsort2 ⋆ array (t := i32) wv_p wv ⋆ R) m2) ?_ ?_
            · intro _ ⟨wat', wsort2⟩ m2 ⟨hlen2, hm2⟩; rw [Blocks.get_here]; dsimp only
              sym => fsteps_nogrp; ftactic =>
                rw [ca_bv32_succ (Nat.lt_of_le_of_lt hi_lt mn32.isLt) himn]
                exact ih (wat', i + 1, wsort2) m2 (by dsimp; omega) ⟨by omega, hlen2, hm2⟩
            · intro J2 hJ2
              exact ca_watAdd_step (wsort_p := wsort_p) (wv_p := wv_p)
                (R := array (t := i32) sb_p sb ⋆ R) (by framecalc using hm1)
                hlit_ws hlit_wv fun wat' wsort2 m2 hlen2 hm2 =>
                hJ2 (wat', wsort2) m2 ⟨hlen2.trans hlen1, by framecalc using hm2⟩
      · ftactic =>
          rw [ca_bv32_eq (x := mn32) himn (by simp only [BitVec.toNat_ofNat] at himn; omega)]
          exact hcont wat wsort1 m1 hlen1 hm1

public theorem commitPass2BInner {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} (ar_p wsort_p wv_p : Val i64) (e flit csz : Val i32) (wat0 : Val i64)
    (ar wsort wv : List (BitVec 32)) (R : Mem 64 → Prop)
    (cont : Val i64 → Expr Val Cont rs)
    (hm : (array (t := i32) ar_p ar ⋆ array (t := i32) wsort_p wsort ⋆
      array (t := i32) wv_p wv ⋆ R) m)
    (har : e.toNat + 3 + csz.toNat ≤ ar.length)
    (hlt_wsort : ∀ k < csz.toNat, (ar[e.toNat + 3 + k]?.getD 0#32).toNat < wsort.length)
    (hlt_wv : ∀ k < csz.toNat, 2 * (ar[e.toNat + 3 + k]?.getD 0#32).toNat + 1 < wv.length)
    (hcont : ∀ (wat' : Val i64) (wsort' : List (BitVec 32)) (m' : Mem 64),
      wsort'.length = wsort.length →
      (array (t := i32) ar_p ar ⋆ array (t := i32) wsort_p wsort' ⋆
        array (t := i32) wv_p wv ⋆ R) m' →
      wp Γ Q X (cont wat') m') :
    wp Γ Q X (caPass2BInner ar_p wsort_p wv_p e flit csz wat0 cont) m := by
  refine wp_while_state (ts := [i64, i32])
    (fun st : BitVec 64 × Nat × List (BitVec 32) => (st.1, BitVec.ofNat 32 st.2.1, ()))
    (fun st => csz.toNat - st.2.1) (fun (wat, k, wsort1) m1 =>
      k ≤ csz.toNat ∧ wsort1.length = wsort.length ∧
      (array (t := i32) ar_p ar ⋆ array (t := i32) wsort_p wsort1 ⋆
        array (t := i32) wv_p wv ⋆ R) m1) ?_ ?_
  · intro J hJ; sym => fsteps_nogrp; ftactic => exact hJ (wat0, 0, wsort) m ⟨Nat.zero_le _, rfl, hm⟩
  · intro J ⟨wat, k, wsort1⟩ m1 ⟨hk_le, hlen1, hm1⟩ ih
    rw [Blocks.get_here]; dsimp only
    have hkmn := ca_bv32_mod (Nat.lt_of_le_of_lt hk_le csz.isLt)
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k < csz.toNat := by simp only [BitVec.toNat_ofNat] at hkmn; omega
          have hlit_ws : (ar[e.toNat + 3 + k]'(by omega)).toNat < wsort1.length :=
            hlen1 ▸ ca_getD_lt (by omega) (hlt_wsort k hk_lt)
          have hlit_wv : 2 * (ar[e.toNat + 3 + k]'(by omega)).toNat + 1 < wv.length := by
            have := hlt_wv k hk_lt
            rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at this
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_state1 (t := i64) (fun st : BitVec 64 × List (BitVec 32) => st.1)
              (fun (wat', wsort2) m2 => wsort2.length = wsort.length ∧ (array (t := i32) ar_p ar ⋆
                array (t := i32) wsort_p wsort2 ⋆ array (t := i32) wv_p wv ⋆ R) m2) ?_ ?_
            · intro _ ⟨wat', wsort2⟩ m2 ⟨hlen2, hm2⟩; rw [Blocks.get_here]; dsimp only
              sym => fsteps_nogrp; ftactic =>
                rw [ca_bv32_succ (Nat.lt_of_le_of_lt hk_lt csz.isLt) hkmn]
                exact ih (wat', k + 1, wsort2) m2 (by dsimp; omega) ⟨by omega, hlen2, hm2⟩
            · intro J2 hJ2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_join_state1 (t := i64) (fun st : BitVec 64 × List (BitVec 32) => st.1)
                      (fun (wat2, wsort2) m2 => wsort2.length = wsort.length ∧
                        (array (t := i32) ar_p ar ⋆ array (t := i32) wsort_p wsort2 ⋆
                          array (t := i32) wv_p wv ⋆ R) m2) ?_ ?_
                    · intro _ ⟨wat2, wsort2⟩ m2 ⟨hlen2, hm2⟩; rw [Blocks.get_here]; dsimp only
                      sym => fsteps_nogrp; ftactic => exact hJ2 (wat2, wsort2) m2 ⟨hlen2, hm2⟩
                    · intro J3 hJ3
                      exact ca_watAdd_step (wsort_p := wsort_p) (wv_p := wv_p)
                        (R := array (t := i32) ar_p ar ⋆ R) (by framecalc using hm1)
                        (by simpa only [Nat.add_right_comm] using hlit_ws)
                        (by simpa only [Nat.add_right_comm] using hlit_wv)
                        fun wat2 wsort2 m2 hlen2 hm2 =>
                        hJ3 (wat2, wsort2) m2 ⟨hlen2.trans hlen1, by framecalc using hm2⟩
                · ftactic => exact hJ2 (wat, wsort1) m1 ⟨hlen1, hm1⟩
      · ftactic => exact hcont wat wsort1 m1 hlen1 hm1

public theorem commitPass2B {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (best_k ro_best qn_best : Val i32) (ar_p sb_p wsort_p wv_p : Val i64) (wat0 : Val i64)
    (ar sb wsort wv : List (BitVec 32)) (R : Mem 64 → Prop)
    (cont : Tup Val [i64, i32] → Expr Val Cont rs)
    (hm : (array (t := i32) ar_p ar ⋆ array (t := i32) sb_p sb ⋆
      array (t := i32) wsort_p wsort ⋆ array (t := i32) wv_p wv ⋆ R) m)
    (hbk : best_k.toNat < sb.length) (hsb : sb.length < 2 ^ 32)
    (hro : ro_best.toNat + qn_best.toNat ≤ sb.length)
    (hbin : ∀ q < qn_best.toNat,
      let e := sb[ro_best.toNat + q]?.getD 0#32
      e &&& 0x80000000#32 ≠ 0#32 → let lit := (e &&& 0x7FFFFFFF#32).toNat
      lit < wsort.length ∧ 2 * lit + 1 < wv.length)
    (h_large : ∀ q < qn_best.toNat,
      let e := sb[ro_best.toNat + q]?.getD 0#32
      e &&& 0x80000000#32 = 0#32 → e.toNat + 3 ≤ ar.length ∧
        let csz := (ar[e.toNat + 2]?.getD 0#32).toNat
        e.toNat + 3 + csz ≤ ar.length ∧ ∀ k < csz,
          let lit := (ar[e.toNat + 3 + k]?.getD 0#32).toNat
          lit < wsort.length ∧ 2 * lit + 1 < wv.length)
    (hcont : ∀ (wat' : Val i64) (wsort' : List (BitVec 32)) (m' : Mem 64),
      wsort'.length = wsort.length →
      (array (t := i32) ar_p ar ⋆ array (t := i32) sb_p sb ⋆
        array (t := i32) wsort_p wsort' ⋆ array (t := i32) wv_p wv ⋆ R) m' →
      wp Γ Q X (cont (wat', qn_best, ())) m') :
    wp Γ Q X
      (.group (sig := [[i64, i32]]) (fun Js => .cons (fun p =>
        cwB (.cmp .ult i32) (.var p.2.1) (.var qn_best) fun c => .jnz (.var c)
          (cwB (.add i32) (.var ro_best) (.var p.2.1) fun si => cwZIdx32 sb_p si fun ld =>
           .group (sig := [[i64]]) (fun _Js2 => .cons (fun p6 =>
             cwB (.add i32) (.var p.2.1) (.imm 1#32) fun p7 =>
             .jump Js.1 (.var p6.1, .var p7, ())) .nil)
             (fun Js2 => cwB (.and i32) (.var ld) (.imm 0x80000000#32) fun msk =>
              cwB (.cmp .ne i32) (.var msk) (.imm 0#32) fun cbin => .jnz (.var cbin)
                (cwB (.and i32) (.var ld) (.imm 0x7FFFFFFF#32) fun lit =>
                 cwZIdx32 wsort_p lit fun ld2 => .group (sig := [[i64]]) (fun _Js3 => .cons
                   (fun p14 => .jump Js2.1 (.var p14.1, ())) .nil)
                   (fun Js3 => caWatAdd wsort_p wv_p lit ld2 p.1 Js3.1))
                (cwU (.zext 32 64) (.var ld) fun zl =>
                 cwB (.add i64) (.var zl) (.imm 2#64) fun csi =>
                 cwIdx32 ar_p csi fun csz => cwZIdx32 sb_p best_k fun flit =>
                 caPass2BInner ar_p wsort_p wv_p ld flit csz p.1
                   (fun w => .jump Js2.1 (.var w, ())))))
          (cont p)) .nil) (fun Js => .jump Js.1 (.var wat0, .imm 0#32, ()))) m := by
  refine wp_while_state (ts := [i64, i32])
    (fun st : BitVec 64 × Nat × List (BitVec 32) => (st.1, BitVec.ofNat 32 st.2.1, ()))
    (fun st => qn_best.toNat - st.2.1) (fun (wat, q, wsort1) m1 =>
      q ≤ qn_best.toNat ∧ wsort1.length = wsort.length ∧
      (array (t := i32) ar_p ar ⋆ array (t := i32) sb_p sb ⋆
        array (t := i32) wsort_p wsort1 ⋆ array (t := i32) wv_p wv ⋆ R) m1) ?_ ?_
  · intro J hJ; sym => fsteps_nogrp; ftactic => exact hJ (wat0, 0, wsort) m ⟨Nat.zero_le _, rfl, hm⟩
  · intro J ⟨wat, q, wsort1⟩ m1 ⟨hq_le, hlen1, hm1⟩ ih
    rw [Blocks.get_here]; dsimp only
    have hqmn := ca_bv32_mod (Nat.lt_of_le_of_lt hq_le qn_best.isLt)
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hq_lt : q < qn_best.toNat := by simp only [BitVec.toNat_ofNat] at hqmn; omega
          have hidx_eq : (ro_best + BitVec.ofNat 32 q).toNat = ro_best.toNat + q := by
            rw [BitVec.toNat_add, hqmn, Nat.mod_eq_of_lt (by omega)]
          have hidx_lt : (ro_best + BitVec.ofNat 32 q).toNat < sb.length := by omega
          let e := sb[ro_best.toNat + q]'(by omega)
          have he_eq : sb[(ro_best + BitVec.ofNat 32 q).toNat]'(by omega) = e := by
            simp only [e, hidx_eq]
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_state1 (t := i64) (fun st : BitVec 64 × List (BitVec 32) => st.1)
              (fun (wat', wsort2) m2 => wsort2.length = wsort.length ∧ (array (t := i32) ar_p ar ⋆
                array (t := i32) sb_p sb ⋆ array (t := i32) wsort_p wsort2 ⋆
                array (t := i32) wv_p wv ⋆ R) m2) ?_ ?_
            · intro _ ⟨wat', wsort2⟩ m2 ⟨hlen2, hm2⟩; rw [Blocks.get_here]; dsimp only
              sym => fsteps_nogrp; ftactic =>
                rw [ca_bv32_succ (Nat.lt_of_le_of_lt hq_lt qn_best.isLt) hqmn]
                exact ih (wat', q + 1, wsort2) m2 (by dsimp; omega) ⟨by omega, hlen2, hm2⟩
            · intro J2 hJ2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hbn := hbin q hq_lt
                    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hbn
                    obtain ⟨hlit_ws, hlit_wv⟩ := hbn (by simpa only [he_eq] using ‹_›)
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_join_state1 (t := i64)
                        (fun st : BitVec 64 × List (BitVec 32) => st.1)
                        (fun (wat2, wsort2) m2 => wsort2.length = wsort.length ∧
                          (array (t := i32) ar_p ar ⋆ array (t := i32) sb_p sb ⋆
                            array (t := i32) wsort_p wsort2 ⋆
                            array (t := i32) wv_p wv ⋆ R) m2) ?_ ?_
                      · intro _ ⟨wat2, wsort2⟩ m2 ⟨hlen2, hm2⟩; rw [Blocks.get_here]; dsimp only
                        sym => fsteps_nogrp; ftactic => exact hJ2 (wat2, wsort2) m2 ⟨hlen2, hm2⟩
                      · intro J3 hJ3
                        exact ca_watAdd_step (wsort_p := wsort_p) (wv_p := wv_p)
                          (R := array (t := i32) ar_p ar ⋆ array (t := i32) sb_p sb ⋆ R)
                          (by framecalc using hm1) (hlen1 ▸ hlit_ws) hlit_wv
                          fun wat2 wsort2 m2 hlen2 hm2 =>
                          hJ3 (wat2, wsort2) m2 ⟨hlen2.trans hlen1, by framecalc using hm2⟩
                · ftactic =>
                    have hlg := h_large q hq_lt
                    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hlg
                    obtain ⟨he3, he_csz, he_lits⟩ := hlg (by simpa only [he_eq] using ‹_›)
                    sym => fsteps_nogrp; ftactic =>
                      have hcsz_bnd : e.toNat + 3 + (ar[e.toNat + 2]'(by dsimp [e]; omega)).toNat ≤
                          ar.length := ca_getD_le (by dsimp [e]; omega) he_csz
                      refine commitPass2BInner (m := m1) ar_p wsort_p wv_p e (sb[best_k.toNat]'hbk)
                        (ar[e.toNat + 2]'(by dsimp [e]; omega)) wat ar wsort1 wv
                        (array (t := i32) sb_p sb ⋆ R)
                        (fun w => .jump (ts := [i64]) J2 (.var w, ()))
                        (by framecalc) hcsz_bnd
                        (fun k hk => by
                          rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at he_lits
                          exact hlen1 ▸ (he_lits k hk).1)
                        (fun k hk => by
                          rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at he_lits
                          exact (he_lits k hk).2) fun wat2 wsort2 m2 hlen2 hm2 => ?_
                      sym => fsteps_nogrp; ftactic =>
                        exact hJ2 (wat2, wsort2) m2 ⟨hlen2.trans hlen1, by framecalc⟩
      · ftactic =>
          rw [ca_bv32_eq (x := qn_best) hqmn (by simp only [BitVec.toNat_ofNat] at hqmn; omega)]
          exact hcont wat wsort1 m1 hlen1 hm1

public theorem commit_val_eq_255 {v : BitVec 8}
    (hv : v = 0#8 ∨ v = 1#8 ∨ v = 255#8)
    (hlt : BitVec.slt (BitVec.signExtend 32 v) 0#32 = true) : v = 255#8 := by
  rcases hv with rfl | rfl | rfl
  · exfalso; revert hlt; decide
  · exfalso; revert hlt; decide
  · rfl

public theorem commit_val_eq_0 {v : BitVec 8}
    (hv : v = 0#8 ∨ v = 1#8 ∨ v = 255#8)
    (h1 : ¬(BitVec.slt 0#32 (BitVec.signExtend 32 v) = true))
    (h2 : ¬(BitVec.slt (BitVec.signExtend 32 v) 0#32 = true)) : v = 0#8 := by
  rcases hv with rfl | rfl | rfl
  · rfl
  · exfalso; apply h1; decide
  · exfalso; apply h2; decide

public theorem commit_bin_entails_unit {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : FactorWitnessInv F0 F_cur h vs)
    {a b : Nat} (ha : a < 2 * h.cur_vars.toNat)
    (hent : (Ref.cnfOfClauses F_cur).EntailsClause (Ref.cnfClause [a, b]))
    (hcase : a = b ∨ vs.values[a]?.getD 0#8 = 255#8) :
    (Ref.cnfOfClauses F_cur).EntailsClause (Ref.cnfClause [b]) := by
  rcases hcase with rfl | hneg
  · exact Clause.entails_unit_self hent
  · exact Clause.entails_unit_of_fals hent (factorWitnessInv_false_entails_unit hw ha hneg)

public theorem commit_lt_two_pow_31_sub_1 {h : FullHdr} (hb : FactorHdrBounds h)
    {l : BitVec 32} (hl : l.toNat < 2 * h.cur_vars.toNat) : l.toNat < 2 ^ 31 - 1 := by
  have := hb.toDenseHdrBounds.max_vars_lt
  have := hb.toDenseHdrBounds.cur_vars_le
  simp only [Ref.dimacsBound] at *
  omega

public theorem commit_init_fresh_step {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs vs1 : ArrVals} {bk bump : Nat}
    (hc : CommitState F0 F_cur h0 vs0 h vs)
    (hcv : h.cur_vars.toNat < h.max_vars.toNat)
    (hm : FactorBvaMatrixInv F_cur h vs (bk + 1) bump)
    {unass' hl' qf' ql' : BitVec 64}
    (hlens : ArrLensOk (((((h.set_cur_vars (h.cur_vars + 1#64)).set_unassigned unass').set_heap_len
      hl').set_q_first qf').set_q_last ql') factorCommitArrs vs1)
    (hpres : ∀ a ∈ factorCommitArrs, a ∉ factorInitFreshArrs → vs1.get a = vs.get a)
    (hv0 : vs1.values[2 * h.cur_vars.toNat]?.getD 1#8 = 0#8)
    (hv1 : vs1.values[2 * h.cur_vars.toNat + 1]?.getD 1#8 = 0#8)
    (hvo : ∀ l < vs.values.length, l / 2 ≠ h.cur_vars.toNat → vs1.values[l]? = vs.values[l]?)
    (hm0 : vs1.mark[h.cur_vars.toNat]?.getD 1#8 = 0#8)
    (hmo : ∀ v < vs.mark.length, v ≠ h.cur_vars.toNat → vs1.mark[v]? = vs.mark[v]?)
    (hlvo : ∀ v < vs.level.length, v ≠ h.cur_vars.toNat → vs1.level[v]? = vs.level[v]?)
    (hrso : ∀ v < vs.reason.length, v ≠ h.cur_vars.toNat → vs1.reason[v]? = vs.reason[v]?)
    (hwv0 : ∀ k < 4, vs1.watch_vec[4 * h.cur_vars.toNat + k]?.getD 1#32 = 0#32)
    (hwvo : ∀ i < vs.watch_vec.length, i / 4 ≠ h.cur_vars.toNat →
      vs1.watch_vec[i]? = vs.watch_vec[i]?)
    (hgu23 : vs1.glue_used[23]? = vs.glue_used[23]?)
    {repr' wsort' : List (BitVec 32)}
    (hrlen : repr'.length = vs1.repr.length) (hwlen : wsort'.length = vs1.wsort.length) :
    let h1 := ((((h.set_cur_vars (h.cur_vars + 1#64)).set_unassigned unass').set_heap_len
      hl').set_q_first qf').set_q_last ql'
    let fvLit := 2 * h.cur_vars.toNat + 1
    let F_cur' := bvaExtendFormula F_cur fvLit (bvaFactors vs.scratch_buf bk) (bvaQuotients hm)
    CommitState F0 F_cur' h0 vs0 h1 ((vs1.set .repr repr').set .wsort wsort') := by
  obtain ⟨hsnd, hent, _⟩ := commit_bvaExtend_ok hc.wit hm
  have hc1 := commitState_init_fresh hc hcv hlens hpres hv0 hv1 hvo hm0 hmo hlvo hrso
    hwv0 hwvo hgu23 hsnd hent
  exact commitState_set_wsort (commitState_set_repr hc1 hrlen) hwlen

/-! ## 4. Shared Phase Packages, Flag Updates, and Epilogue Helpers -/

public structure CommitPkg (F0 : Std.Sat.CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (hp cv al rsz : Val i64) (ar sb : List (BitVec 32))
    (R : Mem 64 → Prop) (h : FullHdr) (vs : ArrVals) (m : Mem 64) : Prop where
  st : CommitState F0 F_cur h0 vs0 h vs
  hcv : h.cur_vars = cv
  hal : h.arena_len = al
  hrsz : h.res_sz = rsz
  har : vs.arena = ar
  hsb : vs.scratch_buf = sb
  mem : CommitMem hp h h vs vs R m

public structure Commit2bPkg (F0 : Std.Sat.CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (hp cv rsz : Val i64) (R : Mem 64 → Prop)
    (h : FullHdr) (vs : ArrVals) (m : Mem 64) : Prop where
  st : CommitState F0 F_cur h0 vs0 h vs
  hcv : h.cur_vars = cv
  hrsz : h.res_sz = rsz
  hpfx : ∀ i : Nat, i < h0.arena_len.toNat → vs.arena[i]? = vs0.arena[i]?
  hsb : vs.scratch_buf = vs0.scratch_buf
  mem : CommitMem hp h h vs vs R m

public structure Commit4Pkg (F0 : Std.Sat.CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (hp : Val i64) (bk bk2_nat : Nat)
    (R : Mem 64 → Prop) (h : FullHdr) (vs : ArrVals) (m : Mem 64) : Prop where
  st : CommitState F0 F_cur h0 vs0 h vs
  hcv : h.cur_vars.toNat = h0.cur_vars.toNat + 1
  comm : FactorBvaCommittedOk h vs bk
  hqn : ∀ r ≤ bk,
    (vs.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat + r]?.getD 0#32).toNat = bk2_nat
  mem : CommitMem hp h h vs vs R m

private theorem ca_commitMem_upd32 {hp : BitVec 64} {h' h : FullHdr} {vs : ArrVals}
    {tag : ArrayFieldTag} {xs : List (Val tag.elemTy)} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h.CfgEq h') (htag : tag ∈ commitActiveArrs)
    (hm : CommitMem hp h' h vs (vs.set tag xs) R m) :
    CommitMem hp h' h' (vs.set tag xs) (vs.set tag xs) R m :=
  commitMem_of_arrSet (commitMem_to_arrSet hcfg (fun a _ ha => by
    have hne : a ≠ tag := fun heq => ha (heq ▸ htag)
    cases a <;> cases tag <;> first | rfl | exact absurd rfl hne) hm)

public theorem commitMem_set_hdr {hp : BitVec 64} {h' h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h.CfgEq h')
    (hm : CommitMem hp h' h vs vs R m) : CommitMem hp h' h' vs vs R m :=
  commitMem_of_arrSet (commitMem_to_arrSet hcfg (fun _ _ _ => rfl) hm)

public theorem wp_join_pkg {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {hp cv al rsz : Val i64} {ar sb : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Tup Val [Ty.bool, i64] → Expr Val Cont rs}
    {entry : Tup Cont [[Ty.bool, i64]] → Expr Val Cont rs}
    (hb : ∀ (d : Val Ty.bool) (r : Val i64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CommitPkg F0 F_cur h0 vs0 hp cv al rsz ar sb R h' vs' m' → wp Γ Q X (k (d, r, ())) m')
    (he : ∀ (J : Cont [Ty.bool, i64]),
      (∀ d r h' vs' m', CommitPkg F0 F_cur h0 vs0 hp cv al rsz ar sb R h' vs' m' →
        J (d, r, ()) m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[Ty.bool, i64]]) (fun _J => .cons k .nil) entry) m :=
  wp_join_state (ts := [Ty.bool, i64])
    (fun st : Bool × BitVec 64 × FullHdr × ArrVals => (st.1, st.2.1, ()))
    (fun (_, _, h', vs') m' => CommitPkg F0 F_cur h0 vs0 hp cv al rsz ar sb R h' vs' m')
    (fun _ ⟨d, r, h', vs'⟩ m' pkg => by rw [Blocks.get_here]; exact hb d r h' vs' m' pkg)
    (fun J hJ => he J fun d r h' vs' m' pkg => hJ (d, r, h', vs') m' pkg)

public theorem wp_join_bpkg {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {hp cv al rsz fl : Val i64} {ar sb : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Tup Val [Ty.bool, Ty.bool] → Expr Val Cont rs}
    {entry : Tup Cont [[Ty.bool, Ty.bool]] → Expr Val Cont rs}
    (hb : ∀ (d r : Val Ty.bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      h'.flags = fl → CommitPkg F0 F_cur h0 vs0 hp cv al rsz ar sb R h' vs' m' →
      wp Γ Q X (k (d, r, ())) m')
    (he : ∀ (J : Cont [Ty.bool, Ty.bool]),
      (∀ d r h' vs' m', h'.flags = fl →
        CommitPkg F0 F_cur h0 vs0 hp cv al rsz ar sb R h' vs' m' → J (d, r, ()) m') →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[Ty.bool, Ty.bool]]) (fun _J => .cons k .nil) entry) m :=
  wp_join_state (ts := [Ty.bool, Ty.bool])
    (fun st : Bool × Bool × FullHdr × ArrVals => (st.1, st.2.1, ()))
    (fun (_, _, h', vs') m' => h'.flags = fl ∧
      CommitPkg F0 F_cur h0 vs0 hp cv al rsz ar sb R h' vs' m')
    (fun _ ⟨d, r, h', vs'⟩ m' ⟨hfl, pkg⟩ => by
      rw [Blocks.get_here]; exact hb d r h' vs' m' hfl pkg)
    (fun J hJ => he J fun d r h' vs' m' hfl pkg => hJ (d, r, h', vs') m' ⟨hfl, pkg⟩)

public theorem commitMem_lwp {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : CommitMem hp h h vs vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.arena vs.arena ⋆ (array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.wsort vs.wsort ⋆ array (t := i32) h.flags vs.flags ⋆
      array (t := i32) h.repr vs.repr ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h commitRestArrs vs ⋆ R)) m := by
  dsimp only [CommitMem] at hm; framecalc using hm

public theorem commitMem_ltc {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : CommitMem hp h h vs vs R m) :
    (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.repr vs.repr ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ArrSet h commitRestArrs vs ⋆ R)) m := by
  dsimp only [CommitMem] at hm; framecalc using hm

public theorem commitMem_tl_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {tl' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.tmp_lits tl' ⋆
      (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.repr vs.repr ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ArrSet h commitRestArrs vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ ArrSet h factorCommitArrs (vs.set .tmp_lits tl') ⋆ R) m :=
  commitMem_to_arrSet rfl (fun a _ ha => by
    cases a <;> first | rfl | exact absurd (by decide : _ ∈ commitActiveArrs) ha)
    (by dsimp only [CommitMem, ArrVals.set]; framecalc using hm)

public theorem commitMem_set_arena_mem {hp : BitVec 64} {h_al h : FullHdr} {vs : ArrVals}
    {ar' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h.CfgEq h_al)
    (hm : (array (t := i32) h.arena ar' ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (Eq (h_al.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.repr vs.repr ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ArrSet h commitRestArrs vs ⋆ R)) m) :
    CommitMem hp h_al h_al (vs.set .arena ar') (vs.set .arena ar') R m :=
  have htmp : CommitMem hp h_al h vs (vs.set .arena ar') R m := by
    dsimp only [CommitMem, ArrVals.set]; framecalc using hm
  ca_commitMem_upd32 (tag := .arena) hcfg (by decide) htmp

public theorem commitMem_alloc_to_lac {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ar1 : List (BitVec 32)} {al' : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((h.set_arena_len al').At hp) ⋆ ArrSet (h.set_arena_len al')
      factorCommitArrs (vs.set .arena ar1) ⋆ R) m) :
    (array (t := i32) h.arena ar1 ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (Eq ((h.set_arena_len al').At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.repr vs.repr ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ArrSet h commitRestArrs vs ⋆ R)) m := by
  have hm1 := commitMem_of_arrSet hm
  dsimp only [CommitMem, commitRestArrs, ArrSet.cons, ArrSet.nil, arrAtom, ArrVals.set] at hm1 ⊢
  framecalc using hm1

public theorem commitMem_set_wsort {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ws' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : CommitMem hp h h (vs.set .wsort ws') (vs.set .wsort ws') R m) :
    CommitMem hp h h (vs.set .wsort ws') (vs.set .wsort ws') R m := hm

public theorem commitMem_set_flags_mem {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {fl' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.wsort vs.wsort ⋆ array (t := i32) h.flags fl' ⋆
      array (t := i32) h.repr vs.repr ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (ArrSet h commitRestArrs vs ⋆ R)) m) :
    CommitMem hp h h (vs.set .flags fl') (vs.set .flags fl') R m := by
  dsimp only [CommitMem, ArrVals.set]; framecalc using hm

public theorem commitMem_set_sb_mem {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {sb' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.scratch_buf sb' ⋆ (Eq (h.At hp) ⋆
      array (t := i8) h.values vs.values ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.wsort vs.wsort ⋆
      array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.repr vs.repr ⋆
      ArrSet h commitRestArrs vs ⋆ R)) m) :
    CommitMem hp h h (vs.set .scratch_buf sb') (vs.set .scratch_buf sb') R m := by
  dsimp only [CommitMem, ArrVals.set]; framecalc using hm

public theorem commitMem_mark_garb {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ar' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((h.set_arena_garbage h.arena_garbage).At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.arena ar' ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.wsort vs.wsort ⋆ array (t := i32) h.flags vs.flags ⋆
      array (t := i32) h.repr vs.repr ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (ArrSet h commitRestArrs vs ⋆ R)) m) :
    CommitMem hp (h.set_arena_garbage h.arena_garbage) (h.set_arena_garbage h.arena_garbage)
      (vs.set .arena ar') (vs.set .arena ar') R m :=
  have htmp : CommitMem hp (h.set_arena_garbage h.arena_garbage) h vs (vs.set .arena ar') R m := by
    dsimp only [CommitMem, ArrVals.set]; framecalc using hm
  ca_commitMem_upd32 (tag := .arena) (by cases h; rfl) (by decide) htmp

public theorem commitMem_set_repr_mem {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {rep' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.wsort vs.wsort ⋆ array (t := i32) h.flags vs.flags ⋆
      array (t := i32) h.repr rep' ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (ArrSet h commitRestArrs vs ⋆ R)) m) :
    CommitMem hp h h (vs.set .repr rep') (vs.set .repr rep') R m := by
  dsimp only [CommitMem, ArrVals.set]; framecalc using hm

public theorem phase1_reserve {Γ : Env} {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp wat : Val i64}
    {R : Mem 64 → Prop} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64}
    (hFill : Γ.Has "kissat_fill_u64" Limits.fillU64Spec)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    (hcState : CommitState F0 F_cur h0 vs0 h vs) (hm : CommitMem hp h h vs vs R m)
    (cont : Arg Val Ty.bool → Expr Val Cont [Ty.bool])
    (hcont : ∀ (a : Arg Val Ty.bool) (defr : Val Ty.bool) (h' : FullHdr) (vs' : ArrVals)
      (m' : Mem 64), (a = .var defr ∨ (defr = false ∧ a = .imm false)) →
      CommitState F0 F_cur h0 vs0 h' vs' → h'.cur_vars = h.cur_vars →
      h'.arena_len = h.arena_len → h'.res_sz = h.res_sz → vs'.arena = vs.arena →
      vs'.scratch_buf = vs.scratch_buf → CommitMem hp h' h' vs' vs' R m' →
      wp Γ Q X (cont a) m')
    (hQ_fail : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CommitState F0 F_cur h0 vs0 h' vs' →
      (Eq (h'.At hp) ⋆ ArrSet h' factorCommitArrs vs' ⋆ R) m' → Q (false, ()) m') :
    wp Γ Q X
      (.group (sig := [[]]) (fun _Js5 => .cons (fun _ => .group (sig := [[Ty.bool]])
        (fun _Js6 => .cons (fun defr => .group (sig := [[]]) (fun _Js7 => .cons (fun _ =>
          .group (sig := [[]]) (fun _Js8 => .cons (fun _ => .ret (.imm false, ())) .nil)
            (fun Js8 => .jnz (.var defr.1)
              (cwFld hp 0x308#64 fun cv =>
               .call (as := [i64, i64, i64]) (bs := []) "kissat_fill_u64"
                 (.var h.wsort, .var cv, .imm 0#64, ()) fun _ => .jump Js8.1 ())
              (.jump Js8.1 ()))) .nil) (fun Js7 =>
          cwFld hp 0x28#64 fun wc => cwFld hp 0x38#64 fun wl =>
          cwB (.cmp .ult i64) (.var wc) (.var wl) fun p3 => .jnz (.var p3) (.jump Js7.1 ())
            (cwFld hp 0x28#64 fun wc2 => cwFld hp 0x38#64 fun wl2 =>
             cwB (.sub i64) (.var wc2) (.var wl2) fun p6 =>
             cwB (.cmp .ult i64) (.var p6) (.var wat) fun p7 =>
             .jnz (.var p7) (.jump Js7.1 ()) (cont (.var defr.1))))) .nil)
        (fun Js6 => cwFld hp 0x1d0#64 fun wu =>
          cwB (.cmp .ugt i64) (.var wu) (.imm 0#64) fun p2 => .jnz (.var p2)
            (.call (as := [i64]) (bs := []) "kissat_defrag_vectors"
               (.var hp, ()) fun _ => .jump Js6.1 (.imm true, ()))
            (.jump Js6.1 (.imm false, ())))) .nil) (fun Js5 =>
        cwFld hp 0x28#64 fun wc => cwFld hp 0x38#64 fun wl =>
        cwB (.cmp .ult i64) (.var wc) (.var wl) fun p3 => .jnz (.var p3) (.jump Js5.1 ())
          (cwFld hp 0x28#64 fun wc2 => cwFld hp 0x38#64 fun wl2 =>
           cwB (.sub i64) (.var wc2) (.var wl2) fun p6 =>
           cwB (.cmp .ult i64) (.var p6) (.var wat) fun p7 =>
           .jnz (.var p7) (.jump Js5.1 ()) (cont (.imm false))))) m := by
  have hFill32 := fillU64I32_of_spec hFill
  have hDefragArr := defragVectorsArr_of_spec factorCommitArrs hDefrag
  refine wp_join_state0 (α := Unit) (fun _ m1 => CommitMem hp h h vs vs R m1) ?_ ?_
  · intro _ _ m1 hm1; rw [Blocks.get_here]; try dsimp only
    refine wp_join_state1 (t := Ty.bool) (fun st : Bool × FullHdr × ArrVals => st.1)
      (fun (_, h1, vs1) m2 =>
        h1.wsort = h.wsort ∧ h1.cur_vars = h.cur_vars ∧ h1.arena_len = h.arena_len ∧
        h1.res_sz = h.res_sz ∧ vs1.arena = vs.arena ∧ vs1.scratch_buf = vs.scratch_buf ∧
        CommitState F0 F_cur h0 vs0 h1 vs1 ∧ CommitMem hp h1 h1 vs1 vs1 R m2) ?_ ?_
    · intro _ ⟨defr, h1, vs1⟩ m2 ⟨_, hcv1, hal1, hrsz1, har1, hsb1, hc1, hm2⟩
      rw [Blocks.get_here]; dsimp only
      refine wp_join_state0 (α := Unit) (fun _ m3 => CommitMem hp h1 h1 vs1 vs1 R m3) ?_ ?_
      · intro _ _ m3 hm3; rw [Blocks.get_here]; try dsimp only
        refine wp_join_state0 (α := List (BitVec 32)) (fun ws' m4 => ws'.length = vs1.wsort.length ∧
          (array (t := i32) h1.wsort ws' ⋆ (Eq (h1.At hp) ⋆
            array (t := i8) h1.values vs1.values ⋆ array (t := i32) h1.watch_vec vs1.watch_vec ⋆
            array (t := i32) h1.arena vs1.arena ⋆ array (t := i32) h1.watch_stk vs1.watch_stk ⋆
            array (t := i32) h1.tmp_lits vs1.tmp_lits ⋆ array (t := i32) h1.flags vs1.flags ⋆
            array (t := i32) h1.repr vs1.repr ⋆ array (t := i32) h1.scratch_buf vs1.scratch_buf ⋆
            ArrSet h1 commitRestArrs vs1 ⋆ R)) m4) ?_ ?_
        · intro _ ws' m4 ⟨hlen', hm4⟩; rw [Blocks.get_here]; try dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              have hm4' : CommitMem hp h1 h1 (vs1.set .wsort ws') (vs1.set .wsort ws') R m4 := by
                dsimp only [CommitMem, ArrVals.set] at hm4 ⊢; framecalc
              exact hQ_fail h1 (vs1.set .wsort ws') m4 (commitState_set_wsort hc1 hlen')
                (commitMem_to_arrSet rfl (fun _ _ _ => rfl) hm4')
        · intro J8 hJ8
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hws_len : vs1.wsort.length = 2 * h1.max_vars.toNat :=
                  hc1.lens .wsort (by decide)
                have hcv_le := hc1.bounds.toDenseHdrBounds.cur_vars_le
                have hmv_lt := hc1.bounds.toDenseHdrBounds.max_vars_lt
                simp only [Ref.dimacsBound] at hmv_lt
                refine FC.Head.head_wp_call
                  (vs := (h.wsort, h1.cur_vars, 0#64, PUnit.unit)) rfl (hFill32 _ _ _ _ ?_)
                refine ⟨vs1.wsort, _, by omega, by omega, by omega, by framecalc, ?_⟩
                intro ws' m4 hlen' _ _ hm4
                sym => fsteps_nogrp; ftactic => exact hJ8 ws' m4 ⟨hlen', by framecalc⟩
            · ftactic => exact hJ8 vs1.wsort m3 ⟨rfl, by framecalc⟩
      · intro J7 hJ7
        sym =>
          fsteps_nogrp
          · ftactic => exact hJ7 () m2 hm2
          · ftactic => exact hJ7 () m2 hm2
          · ftactic =>
              exact hcont (.var _) _ h1 vs1 m2 (Or.inl rfl) hc1 hcv1 hal1 hrsz1 har1 hsb1 hm2
    · intro J5 hJ5
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hm_arr := commitMem_to_arrSet rfl (fun _ _ _ => rfl) hm1
            refine FC.Head.head_wp_call (vs := (hp, ())) rfl (hDefragArr _ _ _ _ ?_)
            refine ⟨h, vs, R, by decide, by decide, watchHdrBounds_of_factor hcState.bounds,
              hcState.lens, hcState.wit.watches.layout, hm_arr, ?_⟩
            intro wvec' wstk' wsort' wlen' m2 _ _ hwb hlens' hlay _ hsl hm2
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hJ5 (true, defragHdr h wlen',
                  ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort')
                  m2 ⟨rfl, rfl, rfl, rfl, rfl, rfl,
                    commitState_defrag hcState hwb hlens' hlay hsl, commitMem_of_arrSet hm2⟩
        · ftactic => exact hJ5 (false, h, vs) m1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, hcState, hm1⟩
  · intro J5 hJ5
    sym =>
      fsteps_nogrp
      · ftactic => exact hJ5 () m hm
      · ftactic => exact hJ5 () m hm
      · ftactic =>
          exact hcont (.imm false) false h vs m (Or.inr ⟨rfl, rfl⟩) hcState rfl rfl rfl rfl rfl hm

public abbrev litFbitExpr {rs : List Ty} (l : Val i32) (k : Val i32 → Expr Val Cont rs) :
    Expr Val Cont rs :=
  .group (sig := [[i32]]) (fun _J => .cons (fun fb => k fb.1) .nil) fun J =>
    cwB (.and i32) (.var l) (.imm 1#32) fun b1 => cwB (.cmp .ne i32) (.var b1) (.imm 0#32)
      fun b2 => .jnz (.var b2) (.jump J.1 (.imm 0x40#32, ())) (.jump J.1 (.imm 0x20#32, ()))

public theorem lit_fbit_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {l : Val i32} (cont : Val i32 → Expr Val Cont rs)
    (hcont : ∀ fb : Val i32, wp Γ Q X (cont fb) m) : wp Γ Q X (litFbitExpr l cont) m := by
  unfold litFbitExpr
  refine wp_join_state1 (t := i32) (fun x => x) (fun _ m1 => m1 = m) ?_ ?_
  · intro _ fb m1 hm1; subst m1; rw [Blocks.get_here]; dsimp only; exact hcont fb
  · intro J hJ; sym => fsteps_nogrp <;> ftactic => rfl

public abbrev updOneFlagExpr {rs : List Ty} (fl_ptr : Val i64) (l : Val i32)
    (bitArg : Arg Val i32) (k : Expr Val Cont rs) : Expr Val Cont rs :=
  cwB (.lshr i32) (.var l) (.imm 1#32) fun v1 => cwZIdx32Ptr fl_ptr v1 fun ad1 =>
  cwB (.lshr i32) (.var l) (.imm 1#32) fun v2 => cwZIdx32 fl_ptr v2 fun fl =>
  cwB (.or i32) (.var fl) (.imm 0x8#32) fun o1 => cwB (.or i32) (.var o1) (.imm 0x10#32) fun o2 =>
  cwB (.or i32) (.var o2) bitArg fun o3 => .store (.var o3) (.var ad1) k

public theorem upd_one_flag_finish {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp : Val i64} {R : Mem 64 → Prop}
    {P : Prop} {m' : Mem 64} {fl' : List (BitVec 32)} (hc : CommitState F0 F_cur h0 vs0 h vs)
    (hm' : CommitMem hp h h (vs.set .flags fl') (vs.set .flags fl') R m')
    (hlen : fl'.length = vs.flags.length)
    (hk : ∀ vs', CommitState F0 F_cur h0 vs0 h vs' → vs'.arena = vs.arena →
      vs'.scratch_buf = vs.scratch_buf → CommitMem hp h h vs' vs' R m' → P) : P :=
  hk (vs.set .flags fl') (commitState_set_flags hc hlen) rfl rfl hm'

public theorem upd_one_flag_ok {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp fl_ptr : Val i64} {l : Val i32}
    {bitArg : Arg Val i32} {R : Mem 64 → Prop} (k : Expr Val Cont rs)
    (hc : CommitState F0 F_cur h0 vs0 h vs) (hm : CommitMem hp h h vs vs R m)
    (hfl : h.flags = fl_ptr) (hl : l.toNat < 2 * h.cur_vars.toNat)
    (hk : ∀ vs' m', CommitState F0 F_cur h0 vs0 h vs' → vs'.arena = vs.arena →
      vs'.scratch_buf = vs.scratch_buf → CommitMem hp h h vs' vs' R m' → wp Γ Q X k m') :
    wp Γ Q X (updOneFlagExpr fl_ptr l bitArg k) m := by
  unfold updOneFlagExpr
  have hfl_len : vs.flags.length = h.max_vars.toNat := hc.lens .flags (by decide)
  have hcv_le := hc.bounds.toDenseHdrBounds.cur_vars_le
  have hv_lt : (l >>> 1#32).toNat < vs.flags.length := by rw [bv32_var_toNat]; omega
  dsimp only [CommitMem] at hm; rw [← hfl]
  cases bitArg <;> (sym =>
    fsteps_nogrp
    ftactic =>
      exact upd_one_flag_finish (hp := hp) (R := R) hc
        (by dsimp only [CommitMem, ArrVals.set]; framecalc) (by assumption)
        (fun vs' h1 h2 h3 h4 => hk vs' _ h1 h2 h3 h4))

public abbrev checkFailRetExpr {rs : List Ty} (res hp : Val i64)
    (onFail onOk : Expr Val Cont rs) : Expr Val Cont rs :=
  cwB (.cmp .eq i64) (.var res) (.imm 2#64) fun c1 => .jnz (.var c1) onFail
    (cwB (.cmp .eq i64) (.var res) (.imm 0x14#64) fun c2 => .jnz (.var c2) onFail
       (cwFld hp 0x2f8#64 fun oom => cwB (.cmp .ne i64) (.var oom) (.imm 0#64) fun c3 =>
        .jnz (.var c3) onFail onOk))

public theorem check_fail_ret_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {hp res : Val i64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {onFail onOk : Expr Val Cont rs} (hm : CommitMem hp h h vs vs R m)
    (honFail : wp Γ Q X onFail m) (honOk : wp Γ Q X onOk m) :
    wp Γ Q X (checkFailRetExpr res hp onFail onOk) m := by
  unfold checkFailRetExpr
  have hm' := hm; dsimp only [CommitMem] at hm'
  sym =>
    fsteps_nogrp
    · ftactic => exact honFail
    · ftactic => exact honFail
    · ftactic => exact honFail
    · ftactic => exact honOk

public theorem phase2a_load_flit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {hp : Val i64} {h : FullHdr} {vs : ArrVals} {bk1 idx : Val i32} {bk : Nat}
    {R : Mem 64 → Prop} (k : Val i32 → Expr Val Cont rs)
    (hm : CommitMem hp h h vs vs R m) (hsb_len : bk < vs.scratch_buf.length)
    (hbk1 : bk1.toNat = bk + 1) (hlt : idx.toNat < bk + 1)
    (hk : wp Γ Q X (k (vs.scratch_buf[bk - idx.toNat]?.getD 0#32)) m) :
    wp Γ Q X (cwB (.sub i32) (.var bk1) (.imm 1#32) fun bk =>
      cwB (.sub i32) (.var bk) (.var idx) fun off => cwZIdx32 h.scratch_buf off k) m := by
  have hsub1 : (bk1 - 1#32).toNat = bk := by rw [BitVec.toNat_sub]; simp [hbk1]; omega
  have hsub2 : ((bk1 - 1#32) - idx).toNat = bk - idx.toNat := by
    rw [BitVec.toNat_sub, hsub1]; have := idx.isLt; omega
  have hidx_eq : (BitVec.setWidth 64 (bk1 - 1#32 - idx)).toNat = bk - idx.toNat := by
    rw [BitVec.toNat_setWidth, hsub2, Nat.mod_eq_of_lt (by have := bk1.isLt; omega)]
  have hoff_lt : (BitVec.setWidth 64 (bk1 - 1#32 - idx)).toNat < vs.scratch_buf.length := by
    rw [hidx_eq]; omega
  have hb : bk1.toNat - 1 - idx.toNat = bk - idx.toNat := by omega
  dsimp only [CommitMem] at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hk; simp only [hb]; exact hk

public theorem phase2b_load_sb {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {hp : Val i64} {h : FullHdr} {vs : ArrVals} {qoff idx : Val i32} {R : Mem 64 → Prop}
    (k : Val i32 → Expr Val Cont rs) (hm : CommitMem hp h h vs vs R m)
    (hqi : (qoff + idx).toNat = qoff.toNat + idx.toNat)
    (hlt : qoff.toNat + idx.toNat < vs.scratch_buf.length)
    (hk : wp Γ Q X (k (vs.scratch_buf[qoff.toNat + idx.toNat]?.getD 0#32)) m) :
    wp Γ Q X (cwB (.add i32) (.var qoff) (.var idx) fun qi => cwZIdx32 h.scratch_buf qi k) m := by
  have hidx_eq : (BitVec.setWidth 64 (qoff + idx)).toNat = qoff.toNat + idx.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (qoff + idx).isLt (by decide)), hqi]
  have hq_lt : (BitVec.setWidth 64 (qoff + idx)).toNat < vs.scratch_buf.length := by
    rw [hidx_eq]; exact hlt
  rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hk
  dsimp only [CommitMem] at hm; sym => fsteps_nogrp; ftactic => exact hk

public theorem phase2b_load_large {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {hp : Val i64} {h : FullHdr} {vs : ArrVals} {x mn : Val i32} {R : Mem 64 → Prop}
    (k : Val i32 → Val i32 → Expr Val Cont rs) (hm : CommitMem hp h h vs vs R m)
    (hxa : (BitVec.setWidth 64 x + 2#64).toNat = x.toNat + 2)
    (har : x.toNat + 2 < vs.arena.length) (hmn_lt : mn.toNat < vs.scratch_buf.length)
    (hk : wp Γ Q X (k (vs.arena[x.toNat + 2]?.getD 0#32)
      (vs.scratch_buf[mn.toNat]?.getD 0#32)) m) :
    wp Γ Q X (cwU (.zext 32 64) (.var x) fun c64 => cwB (.add i64) (.var c64) (.imm 2#64) fun c2 =>
      cwIdx32 h.arena c2 fun len => cwZIdx32 h.scratch_buf mn fun f_bk => k len f_bk) m := by
  have hc2 : (BitVec.setWidth 64 x + 2#64).toNat < vs.arena.length := by rw [hxa]; exact har
  have hm64 : (BitVec.setWidth 64 mn).toNat = mn.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans mn.isLt (by decide))]
  have hm_lt' : (BitVec.setWidth 64 mn).toNat < vs.scratch_buf.length := by rw [hm64]; exact hmn_lt
  rw [List.getElem?_eq_getElem har, Option.getD_some,
      List.getElem?_eq_getElem hmn_lt, Option.getD_some] at hk
  dsimp only [CommitMem] at hm; sym => fsteps_nogrp; ftactic => exact hk

public theorem factorRowRefOk_large_props {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {cref : BitVec 32}
    (st : CommitState F0 F_cur h0 vs0 h vs)
    (hro : FactorRowRefOk h.cur_vars.toNat h.max_vars.toNat h.arena_len.toNat vs.arena cref)
    (hnb : (cref &&& 0x80000000#32) = 0#32) :
    let len := arenaClauseSize vs.arena cref.toNat
    cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
    cref.toNat + 3 + len ≤ vs.arena.length ∧ cref.toNat + 2 < vs.arena.length ∧
    (∀ j < len, (vs.arena[cref.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) := by
  have hne : ¬((cref &&& 0x80000000#32) ≠ 0#32) := fun h => h hnb
  unfold FactorRowRefOk at hro; rw [ite_eq_right hne] at hro
  rcases hro with ⟨href, _, hlits⟩
  have hwf := st.wit.arena.refs_wf cref.toNat href
  have hwf_a := hwf.2.2.1; have hwf_b := hwf.2.2.2.1
  have hal_len : h.arena_len.toNat ≤ vs.arena.length := by
    have ha := st.bounds.toDenseHdrBounds.arena_len_le
    have hb : vs.arena.length = h.arena_cap.toNat := st.lens .arena (by decide)
    omega
  have hbd : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ vs.arena.length := by omega
  refine ⟨href, hbd, by omega, fun j hj => ?_⟩
  have hmem : (vs.arena[cref.toNat + 3 + j]?.getD 0#32).toNat ∈
      arenaClauseLits vs.arena cref.toNat := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; simp only [arenaClauseLits]
    apply List.mem_map_of_mem
    have hm0 := List.getElem_mem (l := List.take (arenaClauseSize vs.arena cref.toNat)
      (List.drop (cref.toNat + 3) vs.arena)) (n := j) (by simp; omega)
    rwa [List.getElem_take, List.getElem_drop] at hm0
  exact hlits _ hmem

public abbrev epilogueCommonExpr {rs : List Ty} (hp ws_p : Val i64)
    (defr : Val Ty.bool) (gd id : Val i64) (cont : Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [[]]) (fun _J1 => .cons (fun _ =>
    .group (sig := [[]]) (fun _J2 => .cons (fun _ =>
      .group (sig := [[]]) (fun _J3 => .cons (fun _ => cont) .nil)
        (fun J3 => .jnz (.var defr)
          (cwFld hp 0x308#64 fun cv =>
           .call (as := [i64, i64, i64]) (bs := []) "kissat_fill_u64"
             (.var ws_p, .var cv, .imm 0#64, ()) fun _ => .jump J3.1 ())
          (.jump J3.1 ()))) .nil)
      (fun J2 => cwB (.cmp .ugt i64) (.var id) (.imm 0#64) fun cid => .jnz (.var cid)
        (cwFld hp 0x1e8#64 fun v => cwB (.add i64) (.var v) (.var id) fun v1 =>
         cwSetFld hp 0x1e8#64 (.var v1) (.jump J2.1 ()))
        (.jump J2.1 ()))) .nil)
    (fun J1 => cwB (.cmp .ugt i64) (.var gd) (.imm 0#64) fun cgd => .jnz (.var cgd)
      (cwFld hp 0x1d8#64 fun v => cwB (.add i64) (.var v) (.var gd) fun v1 =>
       cwSetFld hp 0x1d8#64 (.var v1) (.jump J1.1 ()))
      (.jump J1.1 ()))

public theorem epilogue_hdr_fin {hp : BitVec 64} {h' h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {P : Prop} {m : Mem 64} (hcfg : h.CfgEq h')
    (hk : CommitMem hp h' h' vs vs R m → P) (hm : CommitMem hp h' h vs vs R m) : P :=
  hk (commitMem_set_hdr hcfg hm)

public theorem epilogue_common_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {hp ws_p : Val i64} {defr : Val Ty.bool} {gd id : Val i64}
    {R : Mem 64 → Prop} {cont : Expr Val Cont rs}
    (hws : ws_p = h.wsort) (hFill : Γ.Has "kissat_fill_u64" Limits.fillU64Spec)
    (st : CommitState F0 F_cur h0 vs0 h vs) (hm : CommitMem hp h h vs vs R m)
    (hcont : ∀ h' vs' m', CommitState F0 F_cur h0 vs0 h' vs' →
      h'.max_vars = h.max_vars → h'.cur_vars = h.cur_vars →
      h'.arena_len = h.arena_len → h'.scratch_cap = h.scratch_cap →
      h'.res_sz = h.res_sz → h'.repr = h.repr →
      vs'.arena = vs.arena → vs'.scratch_buf = vs.scratch_buf → vs'.repr = vs.repr →
      CommitMem hp h' h' vs' vs' R m' → wp Γ Q X cont m') :
    wp Γ Q X (epilogueCommonExpr hp ws_p defr gd id cont) m := by
  unfold epilogueCommonExpr
  have hFill32 := fillU64I32_of_spec hFill
  refine wp_join_state0 (α := FullHdr) (fun h1 m1 =>
    CommitState F0 F_cur h0 vs0 h1 vs ∧ h1.max_vars = h.max_vars ∧ h1.cur_vars = h.cur_vars ∧
    h1.arena_len = h.arena_len ∧ h1.scratch_cap = h.scratch_cap ∧ h1.res_sz = h.res_sz ∧
    h1.repr = h.repr ∧ h1.wsort = h.wsort ∧ CommitMem hp h1 h1 vs vs R m1) ?_ ?_
  · intro _ h1 m1 ⟨st1, hmv1, hcv1, hal1, hsc1, hrsz1, hrep1, hws1, hm1⟩
    rw [Blocks.get_here]; try dsimp only
    refine wp_join_state0 (α := FullHdr) (fun h2 m2 =>
      CommitState F0 F_cur h0 vs0 h2 vs ∧ h2.max_vars = h.max_vars ∧ h2.cur_vars = h.cur_vars ∧
      h2.arena_len = h.arena_len ∧ h2.scratch_cap = h.scratch_cap ∧ h2.res_sz = h.res_sz ∧
      h2.repr = h.repr ∧ h2.wsort = h.wsort ∧ CommitMem hp h2 h2 vs vs R m2) ?_ ?_
    · intro _ h2 m2 ⟨st2, hmv2, hcv2, hal2, hsc2, hrsz2, hrep2, hws2, hm2⟩
      rw [Blocks.get_here]; try dsimp only
      refine wp_join_state0 (α := ArrVals) (fun vs3 m3 =>
        CommitState F0 F_cur h0 vs0 h2 vs3 ∧ vs3.arena = vs.arena ∧
        vs3.scratch_buf = vs.scratch_buf ∧ vs3.repr = vs.repr ∧
        CommitMem hp h2 h2 vs3 vs3 R m3) ?_ ?_
      · intro _ vs3 m3 ⟨st3, ha3, hsb3, hrep3, hm3⟩; rw [Blocks.get_here]; try dsimp only
        exact hcont h2 vs3 m3 st3 hmv2 hcv2 hal2 hsc2 hrsz2 hrep2 ha3 hsb3 hrep3 hm3
      · intro J3 hJ3
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hws_len : vs.wsort.length = 2 * h2.max_vars.toNat := st2.lens .wsort (by decide)
              have hcv_le := st2.bounds.toDenseHdrBounds.cur_vars_le
              have hmv_lt := st2.bounds.toDenseHdrBounds.max_vars_lt
              simp only [Ref.dimacsBound] at hmv_lt
              rw [hws, ← hws2]
              refine FC.Head.head_wp_call
                (vs := (h2.wsort, h2.cur_vars, 0#64, ())) rfl (hFill32 _ _ _ _ ?_)
              refine ⟨vs.wsort, _, by omega, by omega, by omega, by framecalc, ?_⟩
              intro ws' m3 hlen' _ _ hm3
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact hJ3 (vs.set .wsort ws') m3 ⟨commitState_set_wsort st2 hlen', rfl, rfl, rfl,
                    commitMem_set_wsort
                      (by dsimp only [CommitMem, ArrVals.set]; framecalc using hm3)⟩
          · ftactic => exact hJ3 vs m2 ⟨st2, rfl, rfl, rfl, hm2⟩
    · intro J2 hJ2
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine epilogue_hdr_fin (h' := h1.set_num_irred (h1.num_irred + id)) rfl
              (fun hm2' => hJ2 (h1.set_num_irred (h1.num_irred + id)) _
                ⟨commitState_set_num_irred st1 _, hmv1, hcv1, hal1, hsc1, hrsz1, hrep1,
                  hws1, hm2'⟩) (by dsimp only [CommitMem]; framecalc)
        · ftactic => exact hJ2 h1 m1 ⟨st1, hmv1, hcv1, hal1, hsc1, hrsz1, hrep1, hws1, hm1⟩
  · intro J1 hJ1
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine epilogue_hdr_fin (h' := h.set_arena_garbage (h.arena_garbage + gd)) rfl
            (fun hm1' => hJ1 (h.set_arena_garbage (h.arena_garbage + gd)) _
              ⟨commitState_set_arena_garbage st _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm1'⟩)
            (by dsimp only [CommitMem]; framecalc)
      · ftactic => exact hJ1 h m ⟨st, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm⟩

public theorem epilogue_bva_fin {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {rep' : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post [Ty.bool]} {m : Mem 64}
    (hk : ∀ rep', rep'.length = vs.repr.length →
      CommitMem hp (h.set_bva_cnt (h.bva_cnt + 1#64)) (h.set_bva_cnt (h.bva_cnt + 1#64))
        (vs.set .repr rep') (vs.set .repr rep') R m → Q (true, ()) m)
    (hlen : rep'.length = vs.repr.length)
    (hm : (Eq ((h.set_bva_cnt (h.bva_cnt + 1#64)).At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.wsort vs.wsort ⋆ array (t := i32) h.flags vs.flags ⋆
      array (t := i32) h.repr rep' ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (ArrSet h commitRestArrs vs ⋆ R)) m) : Q (true, ()) m :=
  hk rep' hlen (ca_commitMem_upd32 (tag := .repr) rfl (by decide) (commitMem_set_repr_mem hm))

public theorem epilogue_ret_true {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {m : Mem 64} {F0 : Std.Sat.CNF Nat} {F1_cur : List (List Nat)} {h0 h2 : FullHdr}
    {vs0 vs2 : ArrVals} {hp : Val i64} {bk32 bk2 fvLit0 bk1 : Val i32} {bk : Nat}
    {R : Mem 64 → Prop}
    (st2 : CommitState F0 F1_cur h0 vs0 h2 vs2) (hm2 : CommitMem hp h2 h2 vs2 vs2 R m)
    (h2comm : FactorBvaCommittedOk h2 vs2 bk) (h2cv : h2.cur_vars.toNat = h0.cur_vars.toNat + 1)
    (hbk_toNat : bk32.toNat = bk) (hfv_lit : fvLit0.toNat = 2 * h0.cur_vars.toNat)
    (hQ : ∀ (ok' : Bool) (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc'
        oom' bva' rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      have h' := factorCommitHdr h0 cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql'
        inc' oom' bva' rsz';
      FactorHdrBounds h' → ArrLensOk h' factorCommitArrs vs' →
      (∃ F_cur', FactorWitnessInv F0 F_cur' h' vs') →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena → MrkZero h' vs' → h'.dense_mode ≠ 0#64 →
      h0.cur_vars.toNat ≤ h'.cur_vars.toNat → h0.arena_len.toNat ≤ h'.arena_len.toNat →
      (∀ r ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      h0.trail_end.toNat ≤ h'.trail_end.toNat →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (ok' = true → h'.cur_vars.toNat = h0.cur_vars.toNat + 1 ∧
        FactorBvaCommittedOk h' vs' bk32.toNat) →
      (Eq (h'.At hp) ⋆ ArrSet h' factorCommitArrs vs' ⋆ R) m' → Q (ok', ()) m') :
    wp Γ Q X (cwZIdx32Ptr h2.repr fvLit0 fun v117 => .store (.var bk1) (.var v117)
      (cwB (.xor i32) (.var fvLit0) (.imm 1#32) fun v118 =>
       cwZIdx32Ptr h2.repr v118 fun v121 => .store (.var bk2) (.var v121)
       (cwFld hp 0x450#64 fun v123 => cwB (.add i64) (.var v123) (.imm 1#64) fun v124 =>
        cwSetFld hp 0x450#64 (.var v124) (.ret (.imm true, ()))))) m := by
  have h2r_len : vs2.repr.length = 2 * h2.max_vars.toNat := st2.lens .repr (by decide)
  have hcv_le := st2.bounds.toDenseHdrBounds.cur_vars_le
  have hfv1_nat := bv32_even_xor_1 hfv_lit
  have hfv0_lt : fvLit0.toNat < vs2.repr.length := by omega
  have hfv1_lt : (fvLit0 ^^^ 1#32).toNat < vs2.repr.length := by omega
  dsimp only [CommitMem] at hm2
  sym =>
    fsteps_nogrp
    ftactic =>
      try rw [wp_ret]
      refine epilogue_bva_fin (hp := hp) (h := h2) (vs := vs2) (fun rep' hlen' hm3' => ?_)
        ?_ (by framecalc)
      · have st3 := commitState_set_repr st2 hlen'
        have h3comm : FactorBvaCommittedOk (h2.set_bva_cnt (h2.bva_cnt + 1#64))
            (vs2.set .repr rep') bk32.toNat := by
          rw [hbk_toNat]
          exact factorBvaCommittedOk_of_pres h2comm rfl rfl rfl rfl rfl rfl rfl
        exact commitState_to_Q (commitState_set_bva_cnt st3 (h2.bva_cnt + 1#64)) true
          (fun _ => ⟨h2cv, h3comm⟩)
          (commitMem_to_arrSet (FullHdr.CfgEq.refl _) (fun _ _ _ => rfl) hm3') hQ
      · omega

end LeanQbe.T.Examples.Kissat.Proofs.Factor
