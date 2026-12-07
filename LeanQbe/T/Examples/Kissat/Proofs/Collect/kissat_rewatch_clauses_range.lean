/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_clauses_range
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.RewatchHelpers
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_rewatch_clauses_range`
(`Proofs.Collect.kissat_rewatch_clauses_range`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect

fc_unfold RewatchMem

private theorem bv64_add1_toNat {p : Nat} (h : p + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 p + 1).toNat = p + 1 := by bv_omega

private theorem bv64_add2_toNat {p : Nat} (h : p + 2 < 2 ^ 64) :
    (BitVec.ofNat 64 p + 2).toNat = p + 2 := by bv_omega

private theorem bv64_add3_toNat {p : Nat} (h : p + 3 < 2 ^ 64) :
    (BitVec.ofNat 64 p + 3).toNat = p + 3 := by bv_omega

private theorem bv64_add4_toNat {p : Nat} (h : p + 4 < 2 ^ 64) :
    (BitVec.ofNat 64 p + 4).toNat = p + 4 := by bv_omega

private theorem bv64_add3_zext_idx_toNat {p i : Nat} (hi : i < 2 ^ 32)
    (hp : p + 3 + i < 2 ^ 64) :
    (BitVec.ofNat 64 p + 3 + BitVec.setWidth 64 (BitVec.ofNat 32 i)).toNat = p + 3 + i := by
  have h1 : (BitVec.setWidth 64 (BitVec.ofNat 32 i)).toNat = i := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi,
      Nat.mod_eq_of_lt (by omega)]
  bv_omega

private theorem bv64_add3_sz_toNat {p : Nat} {sz : BitVec 32} (hp : p + 3 + sz.toNat < 2 ^ 64) :
    (BitVec.ofNat 64 p + 3 + BitVec.setWidth 64 sz).toNat = p + 3 + sz.toNat := by
  have h1 : (BitVec.setWidth 64 sz).toNat = sz.toNat := rw_bv64_setWidth32_toNat sz
  bv_omega

private theorem bv64_ofNat_toNat_eq (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem rw_hdr_arena_cap (h : FullHdr) (wl wu oom : BitVec 64) :
    (collectRewatchHdr h wl wu oom).arena_cap = h.arena_cap := by cases h; rfl

private theorem rw_hdr_arena_len (h : FullHdr) (wl wu oom : BitVec 64) :
    (collectRewatchHdr h wl wu oom).arena_len = h.arena_len := by cases h; rfl

private theorem rw_hdr_max_vars (h : FullHdr) (wl wu oom : BitVec 64) :
    (collectRewatchHdr h wl wu oom).max_vars = h.max_vars := by cases h; rfl

private theorem rw_hdr_wcap (h : FullHdr) (wl wu oom : BitVec 64) :
    (collectRewatchHdr h wl wu oom).wcap = h.wcap := by cases h; rfl

private theorem rw_hdr_cur_vars (h : FullHdr) (wl wu oom : BitVec 64) :
    (collectRewatchHdr h wl wu oom).cur_vars = h.cur_vars := by cases h; rfl

private theorem rw_hdr_arena_len' (h : FullHdr) (wl wu oom : BitVec 64) :
    (collectRewatchHdr h wl wu oom).arena_len = h.arena_len := by cases h; rfl

private theorem rw_hdr_oom (h : FullHdr) (wl wu oom : BitVec 64) :
    (collectRewatchHdr h wl wu oom).oom = oom := by cases h; rfl

private theorem rw_swap_ar_preserves {F_cur : List (List Nat)} {cv alen wl acap : Nat}
    {oom : BitVec 64} {ar0 ar wvec wstk : List (BitVec 32)} {start p sz a b : Nat}
    (hal_le : alen ≤ acap) (_har0 : ar0.length = acap) (har : ar.length = acap)
    (hstart : start ≤ p) (hp_ref : p ∈ arenaClauseRefs ar alen)
    (hno0 : ∀ r ∈ arenaClauseRefs ar0 alen,
      arenaHdr ar r = arenaHdr ar0 r ∧ arenaClauseSize ar r = arenaClauseSize ar0 r ∧
      (start ≤ r → arenaClauseGarb ar r = false ∧ (arenaHdr ar r &&& 0x00800000#32) = 0#32))
    (hinv : ArenaClausesInv F_cur cv alen ar)
    (hw : WatchesInv F_cur cv alen wl ar wvec wstk)
    (hperm_prev : ArenaPermEq alen ar0 ar)
    (hsz_eq : arenaClauseSize ar p = sz)
    (ha : a < sz) (hb : b < sz) (hfit : p + 3 + sz ≤ alen)
    (hsrch : Arena.arenaLargeSrchOk (arenaClauseRefs ar alen) ar)
    (hwok : ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar alen) ar oom cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)))
    (hlt : ∀ l < 2 * cv, ∀ pr ∈ Arena.arenaWatchLargePairs wstk (watchOff wvec l)
      (watchSize wvec l), pr.2.toNat < p) :
    let pa := p + 3 + a
    let pb := p + 3 + b
    let ar1 := (ar.set pa (ar[pb]'(by omega))).set pb (ar[pa]'(by omega))
    ar1.length = acap ∧
    (p ∈ arenaClauseRefs ar1 alen) ∧
    ArenaClausesInv F_cur cv alen ar1 ∧
    WatchesInv F_cur cv alen wl ar1 wvec wstk ∧
    ArenaPermEq alen ar0 ar1 ∧
    (∀ r ∈ arenaClauseRefs ar0 alen,
      arenaHdr ar1 r = arenaHdr ar0 r ∧ arenaClauseSize ar1 r = arenaClauseSize ar0 r ∧
      (start ≤ r → arenaClauseGarb ar1 r = false ∧ (arenaHdr ar1 r &&& 0x00800000#32) = 0#32)) ∧
    Arena.arenaLargeSrchOk (arenaClauseRefs ar1 alen) ar1 ∧
    ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar1 alen) ar1 oom cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)) := by
  intro pa pb ar1
  have har1 : ar1.length = acap := by simp [ar1, har]
  have hno_p : arenaClauseGarb ar p = false ∧ (arenaHdr ar p &&& 0x00800000#32) = 0#32 :=
    (hno0 p (hperm_prev.1 ▸ hp_ref)).2.2 hstart
  have hout : ∀ idx, idx < p + 1 ∨ p + 3 + sz ≤ idx → ar1[idx]? = ar[idx]? := by
    intro idx hi
    simp only [ar1, pa, pb]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hout_p3 : ∀ idx, idx < p + 3 ∨ p + 3 + sz ≤ idx → ar1[idx]? = ar[idx]? := by
    intro idx hi
    simp only [ar1, pa, pb]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have h2eq : ar1[p + 2]? = ar[p + 2]? := by
    simp only [ar1, pa, pb]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have h2lits : (((ar1.drop (p + 3)).take sz).map BitVec.toNat) = arenaClauseLits ar1 p := by
    unfold arenaClauseLits arenaClauseSize
    have hsz1 : (ar1[p + 2]?.getD 0#32).toNat = sz := by
      rw [h2eq]; exact hsz_eq
    rw [hsz1]
  have hperm := rw_swap_clause_lits_perm (by rw [har]; omega) ha hb hsz_eq h2lits
  obtain ⟨hrefs1, hinv1, hw1, hperm1, hmeta1, _⟩ :=
    rw_arena_modify_body hal_le har har1 hp_ref hno_p hinv hw hsz_eq hout h2eq hperm
  have hsrch1 : Arena.arenaLargeSrchOk (arenaClauseRefs ar1 alen) ar1 := by
    refine rw_arenaLargeSrchOk_reloc hsrch hrefs1 (fun r hr => (hmeta1 r hr).1)
      (fun r hr => (hmeta1 r hr).2) fun r hr _ => Or.inl (hout_p3 (r + 1) ?_)
    by_cases hrp : r = p
    · subst hrp; exact Or.inl (by omega)
    · have hwf : ∀ x ∈ arenaClauseRefs ar alen,
          x + 3 ≤ arenaNextOff ar alen x ∧ arenaNextOff ar alen x ≤ alen :=
        fun x hx => ⟨by have := (hinv.refs_wf x hx).2.2.1; omega, (hinv.refs_wf x hx).2.2.2.1⟩
      rcases Nat.lt_or_gt_of_ne hrp with hlt' | hgt'
      · have := rw_refs_disjoint hwf hr hp_ref hlt'; exact Or.inl (by omega)
      · have := rw_refs_disjoint hwf hp_ref hr hgt'
        have hn_p : arenaNextOff ar alen p = p + 3 + sz := by
          rw [rw_arenaNextOff_no_shrk hno_p.2
            (by have := (hinv.refs_wf p hp_ref).2.2.1
                have := (hinv.refs_wf p hp_ref).2.2.2.1; omega), hsz_eq]
        exact Or.inr (by omega)
  have hwok1 := rw_watchLargePairsOk_ar_prefix hp_ref hinv hrefs1 hout hlt hwok
  refine ⟨har1, hrefs1 ▸ hp_ref, hinv1, hw1,
    rw_arenaPermEq_trans hperm_prev hperm1, fun r hr0 => ?_, hsrch1, hwok1⟩
  have hr : r ∈ arenaClauseRefs ar alen := hperm_prev.1.symm ▸ hr0
  obtain ⟨hh1, hs1⟩ := hmeta1 r hr
  obtain ⟨hh0, hs0, hst0⟩ := hno0 r hr0
  refine ⟨hh1.trans hh0, hs1.trans hs0, fun hsr => ?_⟩
  obtain ⟨hg0, hsh0⟩ := hst0 hsr
  exact ⟨by unfold arenaClauseGarb; rw [hh1]; exact hg0, by rw [hh1]; exact hsh0⟩

private theorem rw_set_p1_preserves {F_cur : List (List Nat)} {cv alen wl acap : Nat}
    {oom : BitVec 64} {ar0 ar wvec wstk : List (BitVec 32)} {start p sz : Nat}
    (hal_le : alen ≤ acap) (_har0 : ar0.length = acap) (har : ar.length = acap)
    (hstart : start ≤ p) (hp_ref : p ∈ arenaClauseRefs ar alen)
    (hno0 : ∀ r ∈ arenaClauseRefs ar0 alen,
      arenaHdr ar r = arenaHdr ar0 r ∧ arenaClauseSize ar r = arenaClauseSize ar0 r ∧
      (start ≤ r → arenaClauseGarb ar r = false ∧ (arenaHdr ar r &&& 0x00800000#32) = 0#32))
    (hinv : ArenaClausesInv F_cur cv alen ar)
    (hw : WatchesInv F_cur cv alen wl ar wvec wstk)
    (hperm_prev : ArenaPermEq alen ar0 ar)
    (hsz_eq : arenaClauseSize ar p = sz) (h3 : 3 ≤ sz) (_hfit : p + 3 + sz ≤ alen)
    (hsrch : Arena.arenaLargeSrchOk (arenaClauseRefs ar alen) ar)
    (hwok : ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar alen) ar oom cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)))
    (hlt : ∀ l < 2 * cv, ∀ pr ∈ Arena.arenaWatchLargePairs wstk (watchOff wvec l)
      (watchSize wvec l), pr.2.toNat < p) :
    let ar1 := ar.set (p + 1) 2#32
    ar1.length = acap ∧
    (p ∈ arenaClauseRefs ar1 alen) ∧
    ArenaClausesInv F_cur cv alen ar1 ∧
    WatchesInv F_cur cv alen wl ar1 wvec wstk ∧
    ArenaPermEq alen ar0 ar1 ∧
    (∀ r ∈ arenaClauseRefs ar0 alen,
      arenaHdr ar1 r = arenaHdr ar0 r ∧ arenaClauseSize ar1 r = arenaClauseSize ar0 r) ∧
    Arena.arenaLargeSrchOk (arenaClauseRefs ar1 alen) ar1 ∧
    ∀ l < 2 * cv, Arena.arenaWatchLargePairsOk (arenaClauseRefs ar1 alen) ar1 oom cv l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)) := by
  intro ar1
  have har1 : ar1.length = acap := by simp [ar1, har]
  have hno_p : arenaClauseGarb ar p = false ∧ (arenaHdr ar p &&& 0x00800000#32) = 0#32 :=
    (hno0 p (hperm_prev.1 ▸ hp_ref)).2.2 hstart
  have hout : ∀ idx, idx < p + 1 ∨ p + 3 + sz ≤ idx → ar1[idx]? = ar[idx]? := by
    intro idx hi
    simp only [ar1]
    exact List.getElem?_set_ne (by omega)
  have h2eq : ar1[p + 2]? = ar[p + 2]? := by
    simp only [ar1]
    exact List.getElem?_set_ne (by omega)
  have hperm : (arenaClauseLits ar1 p).Perm (arenaClauseLits ar p) := by
    have hl : arenaClauseLits ar1 p = arenaClauseLits ar p := by
      unfold arenaClauseLits arenaClauseSize
      rw [h2eq]
      have hdrop : ar1.drop (p + 3) = ar.drop (p + 3) := by
        refine List.ext_getElem (by simp [har, har1]) fun i hi1 hi2 => ?_
        simp only [List.getElem_drop, ar1, List.getElem_set_ne (by omega : p + 1 ≠ p + 3 + i)]
      rw [hdrop]
    rw [hl]
  obtain ⟨hrefs1, hinv1, hw1, hperm1, hmeta1, hr1_eq⟩ :=
    rw_arena_modify_body hal_le har har1 hp_ref hno_p hinv hw hsz_eq hout h2eq hperm
  have hsrch1 : Arena.arenaLargeSrchOk (arenaClauseRefs ar1 alen) ar1 := by
    refine rw_arenaLargeSrchOk_reloc hsrch hrefs1 (fun r hr => (hmeta1 r hr).1)
      (fun r hr => (hmeta1 r hr).2) fun r hr _ => by
        by_cases hrp : r = p
        · subst hrp
          have hp1_len : r + 1 < ar.length := by omega
          have h2eq' : (ar1[r + 1]?.getD 0#32).toNat = 2 := by
            simp only [ar1, List.getElem?_set_self hp1_len, Option.getD_some]; rfl
          refine Or.inr ⟨by omega, ?_⟩
          rw [h2eq', (hmeta1 r hr).2, hsz_eq]; omega
        · exact Or.inl (hr1_eq r hr hrp)
  have hwok1 := rw_watchLargePairsOk_ar_prefix hp_ref hinv hrefs1 hout hlt hwok
  refine ⟨har1, hrefs1 ▸ hp_ref, hinv1, hw1,
    rw_arenaPermEq_trans hperm_prev hperm1, fun r hr0 => ?_, hsrch1, hwok1⟩
  have hr : r ∈ arenaClauseRefs ar alen := hperm_prev.1.symm ▸ hr0
  obtain ⟨hh1, hs1⟩ := hmeta1 r hr
  obtain ⟨hh0, hs0, _⟩ := hno0 r hr0
  exact ⟨hh1.trans hh0, hs1.trans hs0⟩

private theorem rw_lit_in_bounds {F_cur : List (List Nat)} {cv alen p sz j h_max_vars : Nat}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)} {lvl : List (BitVec 32)}
    (hinv : ArenaClausesInv F_cur cv alen ar) (hp_ref : p ∈ arenaClauseRefs ar alen)
    (hng : arenaClauseGarb ar p = false) (hsz : arenaClauseSize ar p = sz)
    (hfit : p + 3 + sz ≤ alen) (hal : alen ≤ ar.length) (hj : j < sz)
    (hv_len : vals.length = 2 * h_max_vars) (hl_len : lvl.length = h_max_vars)
    (hcv : cv ≤ h_max_vars) :
    let lit := ar[p + 3 + j]'(by omega)
    lit.toNat < 2 * cv ∧ lit.toNat < vals.length ∧ lit.toNat / 2 < lvl.length := by
  intro lit
  have hmem : lit.toNat ∈ arenaClauseLits ar p := by
    unfold arenaClauseLits
    rw [hsz, List.mem_map]
    refine ⟨lit, ?_, rfl⟩
    rw [List.mem_take_iff_getElem]
    refine ⟨j, by simp [List.length_drop]; omega, ?_⟩
    simp [lit]
  have hlt := hinv.lits_lt p hp_ref hng lit.toNat hmem
  exact ⟨hlt, by omega, by omega⟩

private theorem rewatch_i0_loop_wp {Γ : Env}
    (hRank : Γ.Has "kissat_collect_lit_rank" collectLitRankSpec)
    {hp : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)}
    {vs : ArrVals} {R : Mem 64 → Prop}
    {wl wu : BitVec 64} {ar wvec wstk wsort : List (BitVec 32)} {mp : Mem 64}
    {p sz : Nat} {szv : BitVec 32} {r0 : BitVec 64}
    (hszv : szv.toNat = sz) (_h3 : 3 ≤ sz)
    (hac : h.arena_cap.toNat < 2 * dimacsBound) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (halle : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (har_l : ar.length = h.arena_cap.toNat)
    (hv_l : vs.values.length = 2 * h.max_vars.toNat)
    (hlvl_l : vs.level.length = h.max_vars.toNat)
    (hinv : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hp_ref : p ∈ arenaClauseRefs ar h.arena_len.toNat)
    (hng : arenaClauseGarb ar p = false)
    (hsz_eq : arenaClauseSize ar p = sz) (hfit : p + 3 + sz ≤ h.arena_len.toNat)
    (hmp : RewatchMem hp h wl wu h.oom ar vs.values vs.level wvec wstk wsort R mp)
    {Q : Post [Ty.bool]} {X : XPost}
    {afterExpr : Tup Val [i32, i32, i64] → Expr Val Cont [Ty.bool]}
    (hAfter : ∀ (ii i0 : Nat) (rcur : BitVec 64), i0 < sz →
      wp Γ Q X (afterExpr (BitVec.ofNat 32 ii, BitVec.ofNat 32 i0, rcur, PUnit.unit)) mp) :
    wp Γ Q X
      (Expr.group (sig := [[i32, i32, i64]])
        (fun _JsB => Blocks.cons afterExpr Blocks.nil)
        fun (JsB : Tup Cont [[i32, i32, i64]]) =>
        Expr.group (sig := [[i32, i32, i64]])
          (fun JsL =>
            Blocks.cons
              (fun (st : Tup Val [i32, i32, i64]) =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
                    args := (Arg.var st.fst, Arg.var szv, PUnit.unit) }
                  fun c =>
                  Expr.jnz (Arg.var c.fst)
                    (Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var (BitVec.ofNat 64 p), Arg.imm 3, PUnit.unit) }
                      fun p1 =>
                      Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64,
                          args := (Arg.var st.fst, PUnit.unit) }
                        fun p2 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var p1.fst, Arg.var p2.fst, PUnit.unit) }
                          fun p3 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p3.fst, Arg.imm 4, PUnit.unit) }
                            fun p4 =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var h.arena, Arg.var p4.fst, PUnit.unit) }
                              fun p5 =>
                              Expr.load i32 (Arg.var p5.fst) fun li =>
                                Expr.let_
                                  { sig := [i32], code := OpCode.zext 32 64,
                                    args := (Arg.var li, PUnit.unit) }
                                  fun q6 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var h.values, Arg.var q6.fst, PUnit.unit) }
                                    fun q7 =>
                                    Expr.load i8 (Arg.var q7.fst) fun vl =>
                                      Expr.let_
                                        { sig := [i32], code := OpCode.trunc 32 8,
                                          args := (Arg.imm 0, PUnit.unit) }
                                        fun z0 =>
                                        Expr.let_
                                          { sig := [i8], code := OpCode.sext 8 32,
                                            args := (Arg.var vl, PUnit.unit) }
                                          fun s1 =>
                                          Expr.let_
                                            { sig := [i8], code := OpCode.sext 8 32,
                                              args := (Arg.var z0.fst, PUnit.unit) }
                                            fun s2 =>
                                            Expr.let_
                                              { sig := [i32, i32],
                                                code := OpCode.cmp .eq i32 Ty.bool rfl,
                                                args := (Arg.var s1.fst, Arg.var s2.fst,
                                                  PUnit.unit) }
                                              fun c2 =>
                                              Expr.jnz (Arg.var c2.fst)
                                                (Expr.jump JsB.fst (Arg.var st.fst,
                                                  Arg.var st.fst, Arg.var st.snd.snd.fst,
                                                  PUnit.unit))
                                                (Expr.call (as := [i64, i64, i32]) (bs := [i64])
                                                  "kissat_collect_lit_rank"
                                                  (Arg.var h.values, Arg.var h.level, Arg.var li,
                                                    PUnit.unit)
                                                  fun rk =>
                                                  Expr.group (sig := [[i32, i64]])
                                                    (fun _Ju =>
                                                      Blocks.cons
                                                        (fun upd : Tup Val [i32, i64] =>
                                                          Expr.let_
                                                            { sig := [i32, i32],
                                                              code := OpCode.add i32,
                                                              args := (Arg.var st.fst, Arg.imm 1,
                                                                PUnit.unit) }
                                                            fun ni =>
                                                            Expr.jump JsL.fst (Arg.var ni.fst,
                                                              Arg.var upd.fst,
                                                              Arg.var upd.snd.fst, PUnit.unit))
                                                        Blocks.nil)
                                                    fun (Ju : Tup Cont [[i32, i64]]) =>
                                                    Expr.let_
                                                      { sig := [i64, i64],
                                                        code := OpCode.cmp .ugt i64 Ty.bool rfl,
                                                        args := (Arg.var rk.fst,
                                                          Arg.var st.snd.snd.fst, PUnit.unit) }
                                                      fun cmp =>
                                                      Expr.jnz (Arg.var cmp.fst)
                                                        (Expr.jump Ju.fst (Arg.var st.fst,
                                                          Arg.var rk.fst, PUnit.unit))
                                                        (Expr.jump Ju.fst (Arg.var st.snd.fst,
                                                          Arg.var st.snd.snd.fst, PUnit.unit))))
                    (Expr.jump JsB.fst (Arg.var st.fst, Arg.var st.snd.fst,
                      Arg.var st.snd.snd.fst, PUnit.unit)))
              Blocks.nil)
          fun JsL => Expr.jump JsL.fst (Arg.imm 1, Arg.imm 0, Arg.var r0, PUnit.unit))
      mp := by
  unfold dimacsBound at hac
  refine wp_while_break_state
    (brkTs := [i32, i32, i64]) (lpTs := [i32, i32, i64])
    (fun st : Nat × Nat × BitVec 64 =>
      (BitVec.ofNat 32 st.1, BitVec.ofNat 32 st.2.1, st.2.2, PUnit.unit))
    (fun st mB => st.2.1 < sz ∧ mB = mp)
    (fun st : Nat × Nat × BitVec 64 =>
      (BitVec.ofNat 32 st.1, BitVec.ofNat 32 st.2.1, st.2.2, PUnit.unit))
    (fun st => sz - st.1)
    (fun st mL => 1 ≤ st.1 ∧ st.1 ≤ sz ∧ st.2.1 < sz ∧ mL = mp)
    ?_ ?_ ?_
  · intro B ⟨ib, i0b, rb⟩ mB ⟨hi0b, hmB⟩
    subst mB
    rw [Blocks.get_here]
    exact hAfter ib i0b rb hi0b
  · intro B L ⟨ii, i0, rcur⟩ mL hB hL ⟨h1le, hii_le, hi0_lt, hmL⟩
    subst mL
    dsimp only at h1le hii_le hi0_lt
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hii_to : (BitVec.ofNat 32 ii).toNat = ii := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hii_lt : ii < sz := by rw [← hszv, ← hii_to]; bv_omega
          have hidx_eq : (BitVec.ofNat 64 p + 3 + BitVec.setWidth 64 (BitVec.ofNat 32 ii)).toNat =
              p + 3 + ii :=
            bv64_add3_zext_idx_toNat (by omega) (by omega)
          have hidx_lt :
              (BitVec.ofNat 64 p + 3 + BitVec.setWidth 64 (BitVec.ofNat 32 ii)).toNat <
                ar.length := by
            rw [hidx_eq]; omega
          have hlit_bd := rw_lit_in_bounds hinv hp_ref hng hsz_eq hfit (by omega) hii_lt hv_l hlvl_l
            hcv
          sym =>
            fsteps_nogrp
            · ftactic => exact hB (ii, ii, rcur) mp ⟨hii_lt, rfl⟩
            · ftactic =>
                refine LeanQbe.T.wp_call_of_spec _ _ ?_
                refine hRank (h.values, h.level, ar[p + ii + 3]'(by omega), ()) mp _ X
                  ⟨vs.values, vs.level, _, ?_, ?_, by framecalc, fun rk => ?_⟩
                · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlit_bd.2.1
                · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlit_bd.2.2
                · refine wp_join_state_pure (ts := [i32, i64]) (α := Nat × BitVec 64)
                    (fun st => (BitVec.ofNat 32 st.1, st.2, PUnit.unit))
                    (fun st => st.1 < sz) ?_ ?_
                  · intro _ ⟨i0', rcur'⟩ hi0'
                    dsimp only at hi0'
                    rw [Blocks.get_here]
                    sym =>
                      fsteps
                      ftactic =>
                        rw [show BitVec.ofNat 32 ii + 1 = BitVec.ofNat 32 (ii + 1) from
                          (BitVec.ofNat_add _ _).symm]
                        exact hL (ii + 1, i0', rcur') mp (by dsimp only; omega)
                          ⟨by dsimp only; omega, by dsimp only; omega, hi0', rfl⟩
                  · intro Js1 hJs1
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact hJs1 (ii, rk) hii_lt
                      · ftactic => exact hJs1 (i0, rcur) hi0_lt
      · ftactic => exact hB (ii, i0, rcur) mp ⟨hi0_lt, rfl⟩
  · intro B L _hB hL
    sym =>
      fsteps
      ftactic => exact hL (1, 0, r0) mp ⟨by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, rfl⟩

private theorem rewatch_push_pair_wp {Γ : Env}
    (hPush : Γ.Has "kissat_push_watch_impl" pushWatchImplSpec)
    {hp : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)}
    {vs : ArrVals} {R : Mem 64 → Prop}
    {wl wu : BitVec 64} {ar0 ar wvec wstk wsort : List (BitVec 32)} {mp : Mem 64}
    {start p sz : Nat} {szv : BitVec 32}
    (hszv : szv.toNat = sz) (h3 : 3 ≤ sz) (hstart : start ≤ p)
    (hbm : WatchArenaBounds (collectRewatchHdr h wl wu h.oom))
    (hlen : ArrLensOk h collectRewatchArrs vs)
    (har0 : ar0.length = h.arena_cap.toNat) (har_l : ar.length = h.arena_cap.toNat)
    (hwv_l : wvec.length = 4 * h.max_vars.toNat) (hwl_l : wstk.length = h.wcap.toNat)
    (hws_l : wsort.length = 2 * h.max_vars.toNat)
    (hinv : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hw : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl.toNat ar wvec wstk)
    (hperm : ArenaPermEq h.arena_len.toNat ar0 ar)
    (hp_ref : p ∈ arenaClauseRefs ar h.arena_len.toNat)
    (hno0 : ∀ r ∈ arenaClauseRefs ar0 h.arena_len.toNat,
      arenaHdr ar r = arenaHdr ar0 r ∧ arenaClauseSize ar r = arenaClauseSize ar0 r ∧
      (start ≤ r → arenaClauseGarb ar r = false ∧ (arenaHdr ar r &&& 0x00800000#32) = 0#32))
    (hsz_eq : arenaClauseSize ar p = sz) (hfit : p + 3 + sz ≤ h.arena_len.toNat)
    (hnd0 : ArenaVarsNodup h.arena_len.toNat ar0)
    (hsrch : Arena.arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar)
    (hwok : ∀ l < 2 * h.cur_vars.toNat, Arena.arenaWatchLargePairsOk
      (arenaClauseRefs ar h.arena_len.toNat) ar h.oom h.cur_vars.toNat l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)))
    (hlt : ∀ l < 2 * h.cur_vars.toNat, ∀ pr ∈ Arena.arenaWatchLargePairs wstk
      (watchOff wvec l) (watchSize wvec l), pr.2.toNat < p)
    (hmp : RewatchMem hp h wl wu h.oom ar vs.values vs.level wvec wstk wsort R mp)
    {Q : Post [Ty.bool]} {X : XPost}
    (hQ : ∀ (ok : Bool) (arena' wvec' wstk' wsort' : List (BitVec 32))
      (wlen' wu' oom' : BitVec 64) (m' : Mem 64),
      let h' := collectRewatchHdr h wlen' wu' oom'
      let vs' :=
        (((vs.set .arena arena').set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
      WatchArenaBounds h' →
      ArrLensOk h' collectRewatchArrs vs' →
      ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat arena' →
      WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat arena' wvec' wstk' →
      ArenaPermEq h.arena_len.toNat ar0 arena' →
      (∀ r ∈ arenaClauseRefs ar0 h.arena_len.toNat,
        arenaHdr arena' r = arenaHdr ar0 r ∧ arenaClauseSize arena' r = arenaClauseSize ar0 r) →
      Arena.arenaLargeSrchOk (arenaClauseRefs arena' h'.arena_len.toNat) arena' →
      DenseWatchLargeOk h' vs' →
      (ok = false → oom' = 1#64) → (ok = true → oom' = h.oom) →
      (Eq (h'.At hp) ⋆ ArrSet h' collectRewatchArrs vs' ⋆ R) m' → Q (ok, ()) m')
    {nextJ : Cont [i64]}
    (hNext : ∀ (ar1 wvec2 wstk2 wsort2 : List (BitVec 32)) (wl2 wu2 : BitVec 64) (m2 : Mem 64),
      p + 3 + sz ≤ h.arena_len.toNat →
      WatchArenaBounds (collectRewatchHdr h wl2 wu2 h.oom) →
      ar1.length = h.arena_cap.toNat → wvec2.length = 4 * h.max_vars.toNat →
      wstk2.length = h.wcap.toNat → wsort2.length = 2 * h.max_vars.toNat →
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar1 →
      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl2.toNat ar1 wvec2 wstk2 →
      ArenaPermEq h.arena_len.toNat ar0 ar1 →
      (∀ r ∈ arenaClauseRefs ar0 h.arena_len.toNat,
        arenaHdr ar1 r = arenaHdr ar0 r ∧ arenaClauseSize ar1 r = arenaClauseSize ar0 r ∧
        (start ≤ r →
          arenaClauseGarb ar1 r = false ∧ (arenaHdr ar1 r &&& 0x00800000#32) = 0#32)) →
      Arena.arenaLargeSrchOk (arenaClauseRefs ar1 h.arena_len.toNat) ar1 →
      (∀ l < 2 * h.cur_vars.toNat, Arena.arenaWatchLargePairsOk
        (arenaClauseRefs ar1 h.arena_len.toNat) ar1 h.oom h.cur_vars.toNat l
        (Arena.arenaWatchLargePairs wstk2 (watchOff wvec2 l) (watchSize wvec2 l))) →
      (∀ l < 2 * h.cur_vars.toNat, ∀ pr ∈ Arena.arenaWatchLargePairs wstk2
        (watchOff wvec2 l) (watchSize wvec2 l), pr.2.toNat < p + 3 + sz) →
      RewatchMem hp h wl2 wu2 h.oom ar1 vs.values vs.level wvec2 wstk2 wsort2 R m2 →
      nextJ (BitVec.ofNat 64 (p + 3 + sz), PUnit.unit) m2) :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (BitVec.ofNat 64 p), Arg.imm 1, PUnit.unit) }
        fun p6 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p6.fst, Arg.imm 4, ()) }
          fun p7 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var h.arena, Arg.var p7.fst, PUnit.unit) }
            fun p8 =>
            Expr.store (t := i32) (Arg.imm 2) (Arg.var p8.fst)
              (Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (BitVec.ofNat 64 p), Arg.imm 3, PUnit.unit) }
                fun p9 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p9.fst, Arg.imm 4, PUnit.unit) }
                  fun p10 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var h.arena, Arg.var p10.fst, PUnit.unit) }
                    fun p11 =>
                    Expr.load i32 (Arg.var p11.fst) fun ld1 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var (BitVec.ofNat 64 p), Arg.imm 4, PUnit.unit) }
                        fun p12 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p12.fst, Arg.imm 4, PUnit.unit) }
                          fun p13 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var h.arena, Arg.var p13.fst, PUnit.unit) }
                            fun p14 =>
                            Expr.load i32 (Arg.var p14.fst) fun ld2 =>
                              Expr.group (sig := [[]])
                                (fun _Js =>
                                  Blocks.cons
                                    (fun _ =>
                                      Expr.let_
                                        { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var hp, Arg.imm 760, PUnit.unit) }
                                        fun po =>
                                        Expr.store (t := i64) (Arg.imm 1) (Arg.var po.fst)
                                          (Expr.ret (Arg.imm false, PUnit.unit)))
                                    Blocks.nil)
                                fun (Js : Tup Cont [[]]) =>
                                Expr.let_
                                  { sig := [i32, i32], code := OpCode.and i32,
                                    args := (Arg.var ld2, Arg.imm 2147483647, PUnit.unit) }
                                  fun w0a =>
                                  Expr.let_
                                    { sig := [i64], code := OpCode.trunc 64 32,
                                      args := (Arg.var (BitVec.ofNat 64 p), PUnit.unit) }
                                    fun cr1 =>
                                    Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool])
                                      "kissat_push_watch_impl"
                                      (Arg.var hp, Arg.var ld1, Arg.var w0a.fst, Arg.var cr1.fst,
                                        Arg.imm 2, PUnit.unit)
                                      fun ok1 =>
                                      Expr.jnz (Arg.var ok1.fst)
                                        (Expr.let_
                                          { sig := [i32, i32], code := OpCode.and i32,
                                            args := (Arg.var ld1, Arg.imm 2147483647, PUnit.unit) }
                                          fun w0b =>
                                          Expr.let_
                                            { sig := [i64], code := OpCode.trunc 64 32,
                                              args := (Arg.var (BitVec.ofNat 64 p), PUnit.unit) }
                                            fun cr2 =>
                                            Expr.call (as := [i64, i32, i32, i32, i32])
                                              (bs := [.bool]) "kissat_push_watch_impl"
                                              (Arg.var hp, Arg.var ld2, Arg.var w0b.fst,
                                                Arg.var cr2.fst, Arg.imm 2, PUnit.unit)
                                              fun ok2 =>
                                              Expr.jnz (Arg.var ok2.fst)
                                                (Expr.let_
                                                  { sig := [i64, i64], code := OpCode.add i64,
                                                    args := (Arg.var (BitVec.ofNat 64 p), Arg.imm 3,
                                                      PUnit.unit) }
                                                  fun pn1 =>
                                                  Expr.let_
                                                    { sig := [i32], code := OpCode.zext 32 64,
                                                      args := (Arg.var szv, PUnit.unit) }
                                                    fun pn2 =>
                                                    Expr.let_
                                                      { sig := [i64, i64], code := OpCode.add i64,
                                                        args := (Arg.var pn1.fst, Arg.var pn2.fst,
                                                          PUnit.unit) }
                                                      fun pn3 =>
                                                      Expr.jump nextJ (Arg.var pn3.fst, PUnit.unit))
                                                (Expr.jump Js.fst PUnit.unit))
                                        (Expr.jump Js.fst PUnit.unit)))
      mp := by
  have hac : h.arena_cap.toNat < 2 * dimacsBound := by
    rw [← rw_hdr_arena_cap h wl wu h.oom]; exact hbm.arena_cap_lt
  have halle : h.arena_len.toNat ≤ h.arena_cap.toNat := by
    rw [← rw_hdr_arena_len h wl wu h.oom, ← rw_hdr_arena_cap h wl wu h.oom]; exact hbm.arena_len_le
  have hmx : h.max_vars.toNat < 2 * dimacsBound := by
    rw [← rw_hdr_max_vars h wl wu h.oom]; exact hbm.hdr.max_vars_lt
  have hwc : h.wcap.toNat < 2 * dimacsBound := by
    rw [← rw_hdr_wcap h wl wu h.oom]; exact hbm.hdr.wcap_lt
  unfold dimacsBound at hac hmx hwc
  have hp1_idx : (BitVec.ofNat 64 p + 1).toNat = p + 1 := bv64_add1_toNat (by omega)
  have hp3_idx : (BitVec.ofNat 64 p + 3).toNat = p + 3 := bv64_add3_toNat (by omega)
  have hp4_idx : (BitVec.ofNat 64 p + 4).toNat = p + 4 := bv64_add4_toNat (by omega)
  have hp1_lt : (BitVec.ofNat 64 p + 1).toNat < ar.length := by rw [hp1_idx]; omega
  obtain ⟨har1_l, hp_ref1, hinv1, hw1, hperm1, hmeta1, hsrch1, hwok1⟩ :=
    rw_set_p1_preserves halle har0 har_l hstart hp_ref hno0 hinv hw hperm hsz_eq h3 hfit hsrch hwok
      hlt
  let ar1 := ar.set (p + 1) 2#32
  have hPushR := pushWatchImplRewatchSpec_of_spec hPush
  have hcr := rw_u32_ofNat_lt hac (by omega : p < h.arena_cap.toNat)
  let l0 := ar1[p + 3]'(by simp [ar1, har_l]; omega)
  let l1 := ar1[p + 4]'(by simp [ar1, har_l]; omega)
  have hng1 : arenaClauseGarb ar1 p = false := by
    rw [arenaClauseGarb, (hmeta1 p (hperm.1 ▸ hp_ref)).1, ← (hno0 p (hperm.1 ▸ hp_ref)).1]
    exact ((hno0 p (hperm.1 ▸ hp_ref)).2.2 hstart).1
  have hsz1 : arenaClauseSize ar1 p = sz :=
    (hmeta1 p (hperm.1 ▸ hp_ref)).2.trans ((hno0 p (hperm.1 ▸ hp_ref)).2.1.symm.trans hsz_eq)
  have hlits1 := rw_clause_first_two_lits (rw_arenaVarsNodup_of_perm hnd0 hperm1) hinv1 hp_ref1
    hng1 halle har1_l hsz1 h3 hfit
  have hw0a := rw_bv32_large_props l1
  have hw0b := rw_bv32_large_props l0
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join0 (fun mO => ∃ wvecO wstkO wsortO wlO wuO,
        WatchArenaBounds (collectRewatchHdr h wlO wuO h.oom) ∧
        wvecO.length = 4 * h.max_vars.toNat ∧ wstkO.length = h.wcap.toNat ∧
        wsortO.length = 2 * h.max_vars.toNat ∧
        WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlO.toNat ar1 wvecO wstkO ∧
        (∀ l < 2 * h.cur_vars.toNat, Arena.arenaWatchLargePairsOk
          (arenaClauseRefs ar1 h.arena_len.toNat) ar1 1#64 h.cur_vars.toNat l
          (Arena.arenaWatchLargePairs wstkO (watchOff wvecO l) (watchSize wvecO l))) ∧
        RewatchMem hp h wlO wuO h.oom ar1 vs.values vs.level wvecO wstkO wsortO R mO) ?_ ?_
      · intro _ mO ⟨wvecO, wstkO, wsortO, wlO, wuO, hbmO, hwvO, hwlO, hwsO, hwO, hwokO, hmO⟩
        rw [Blocks.get_here]
        sym =>
          fsteps
          ftactic =>
            refine hQ false ar1 wvecO wstkO wsortO wlO wuO 1#64 _
              (rewatch_watchArenaBounds_upd hbmO hbmO.hdr.wlen_le)
              (rewatch_arrLensOk_upd hlen har1_l hwvO hwlO hwsO)
              hinv1 hwO hperm1 (fun r hr => hmeta1 r hr)
              (by simpa [rw_hdr_arena_len'] using hsrch1)
              (fun _ l hl => by
                rw [rw_hdr_arena_len', rw_hdr_cur_vars, rw_hdr_oom]
                exact hwokO l hl)
              (fun _ => rfl) (fun h => by contradiction)
              (rewatchMem_to_arrSet ?_)
            framecalc
      · intro Jo hJo
        have hcr_ref : (BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat ∈
            arenaClauseRefs ar1 h.arena_len.toNat := by
          rw [hcr.1]; exact hp_ref1
        have hcv : h.cur_vars.toNat ≤ h.max_vars.toNat := by
          have hcv_eq : (collectRewatchHdr h wl wu h.oom).cur_vars = h.cur_vars := by cases h; rfl
          have hmv_eq : (collectRewatchHdr h wl wu h.oom).max_vars = h.max_vars := by cases h; rfl
          have h0 := hbm.hdr.cur_vars_le
          rwa [hcv_eq, hmv_eq] at h0
        have hw0a_lt : (l1 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat := by
          have h1 : l1.toNat < 2 * h.cur_vars.toNat := hlits1.2.1
          have h31 : l1.toNat < 2147483648 := by omega
          have heq : (l1 &&& 0x7FFFFFFF#32).toNat = l1.toNat := by grind (instances := 0)
          omega
        have hw0b_lt : (l0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat := by
          have h0 : l0.toNat < 2 * h.cur_vars.toNat := hlits1.1
          have h31 : l0.toNat < 2147483648 := by omega
          have heq : (l0 &&& 0x7FFFFFFF#32).toNat = l0.toNat := by grind (instances := 0)
          omega
        have htr_p : (BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat = p := hcr.1
        have hlit0_mem :
            (ar1[(BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat + 3]?.getD 0#32).toNat =
              l0.toNat ∨
            (ar1[(BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat + 4]?.getD 0#32).toNat =
              l0.toNat :=
          Or.inl (by
            rw [htr_p, List.getElem?_eq_getElem (by simp [ar1, har_l]; omega)]
            rfl)
        have hlit1_mem :
            (ar1[(BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat + 3]?.getD 0#32).toNat =
              l1.toNat ∨
            (ar1[(BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat + 4]?.getD 0#32).toNat =
              l1.toNat :=
          Or.inr (by
            rw [htr_p, List.getElem?_eq_getElem (by simp [ar1, har_l]; omega)]
            rfl)
        have hfresh1 : ∀ pr ∈ Arena.arenaWatchLargePairs wstk (watchOff wvec l0.toNat)
            (watchSize wvec l0.toNat),
            pr.2.toNat ≠ (BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat := by
          intro pr hpr
          have := hlt l0.toNat hlits1.1 pr hpr
          rw [hcr.1]; omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine LeanQbe.T.wp_call_of_spec _ _ ?_
            refine hPushR (hp, l0, l1 &&& 0x7FFFFFFF#32,
                BitVec.truncate 32 (BitVec.ofNat 64 p), 2#32, ()) _ _ X
              ⟨collectRewatchHdr h wl wu h.oom,
                (((vs.set .arena ar1).set .watch_vec wvec).set .watch_stk wstk).set .wsort wsort,
                R, hbm.hdr, rewatch_arrLensOk_upd hlen har1_l hwv_l hwl_l hws_l, hw1.layout,
                fun h => by simp at h,
                fun _ => ⟨hw0a.2, hcr.2.2⟩,
                ?_,
                fun ok1 wvec1 wstk1 wsort1 wl1 wu1 m1 hb1 hlen1 hlay1 hoth1 hok1 hfail1 hm1 => ?_⟩
            · refine rewatchMem_to_push_pre ?_
              have har1_eq : ar.set (BitVec.ofNat 64 p + 1).toNat 2#32 = ar1 := by
                simp only [ar1, hp1_idx]
              rw [← har1_eq]; framecalc
            have hwv1 : wvec1.length = 4 * h.max_vars.toNat := by
              have := hlen1 .watch_vec (by decide); exact this
            have hwl1 : wstk1.length = h.wcap.toNat := by
              have := hlen1 .watch_stk (by decide); exact this
            have hws1 : wsort1.length = 2 * h.max_vars.toNat := by
              have := hlen1 .wsort (by decide); exact this
            have hm1' := rewatchMem_of_push_post hm1
            have hw1' : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl1.toNat ar1
                wvec1 wstk1 :=
              rw_pushWatch_preserves_watchesInv hw1 hlay1 hw0a.1 hcr.2.1 hcr_ref hoth1 hok1
                (fun h => (hfail1 h).1)
            have hwok1_res := rw_pushWatch_preserves_watchLargePairsOk hw1 hwok1 hw0a.1 hw0a_lt
              hcr_ref hlit0_mem hfresh1 hoth1 hok1 (fun h => (hfail1 h).1)
            have hbm1 : WatchArenaBounds (collectRewatchHdr h wl1 wu1 h.oom) :=
              rewatch_watchArenaBounds_upd hbm hb1.wlen_le
            cases ok1 with
            | false =>
              sym =>
                fsteps
                ftactic =>
                  exact ⟨wvec1, wstk1, wsort1, wl1, wu1, hbm1, hwv1, hwl1, hws1, hw1',
                    hwok1_res.2 rfl, hm1'⟩
            | true =>
              have hwok1' := hwok1_res.1 rfl
              have hfresh2 : ∀ pr ∈ Arena.arenaWatchLargePairs wstk1 (watchOff wvec1 l1.toNat)
                  (watchSize wvec1 l1.toNat),
                  pr.2.toNat ≠ (BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat := by
                have ho := hoth1 l1.toNat hlits1.2.1 (Ne.symm hlits1.2.2)
                rw [ho.1, fb_wlp_congr ho.2]
                intro pr hpr
                have := hlt l1.toNat hlits1.2.1 pr hpr
                rw [hcr.1]; omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine LeanQbe.T.wp_call_of_spec _ _ ?_
                  refine hPushR (hp, l1, l0 &&& 0x7FFFFFFF#32,
                      BitVec.truncate 32 (BitVec.ofNat 64 p), 2#32, ()) _ _ X
                    ⟨collectRewatchHdr h wl1 wu1 h.oom,
                      (((vs.set .arena ar1).set .watch_vec wvec1).set .watch_stk wstk1).set
                        .wsort wsort1,
                      R, hbm1.hdr, rewatch_arrLensOk_upd hlen har1_l hwv1 hwl1 hws1, hw1'.layout,
                      fun h => by simp at h,
                      fun _ => ⟨hw0b.2, hcr.2.2⟩,
                      ?_,
                      fun ok2 wvec2 wstk2 wsort2 wl2 wu2 m2 hb2 hlen2 hlay2 hoth2 hok2 hfail2 hm2 =>
                        ?_⟩
                  · exact rewatchMem_to_push_pre hm1'
                  have hwv2 : wvec2.length = 4 * h.max_vars.toNat := by
                    have := hlen2 .watch_vec (by decide); exact this
                  have hwl2 : wstk2.length = h.wcap.toNat := by
                    have := hlen2 .watch_stk (by decide); exact this
                  have hws2 : wsort2.length = 2 * h.max_vars.toNat := by
                    have := hlen2 .wsort (by decide); exact this
                  have hm2' := rewatchMem_of_push_post hm2
                  have hw2' : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl2.toNat ar1
                      wvec2 wstk2 :=
                    rw_pushWatch_preserves_watchesInv hw1' hlay2 hw0b.1 hcr.2.1 hcr_ref hoth2 hok2
                      (fun h => (hfail2 h).1)
                  have hwok2_res := rw_pushWatch_preserves_watchLargePairsOk hw1' hwok1' hw0b.1
                    hw0b_lt hcr_ref hlit1_mem hfresh2 hoth2 hok2 (fun h => (hfail2 h).1)
                  have hbm2 : WatchArenaBounds (collectRewatchHdr h wl2 wu2 h.oom) :=
                    rewatch_watchArenaBounds_upd hbm hb2.wlen_le
                  cases ok2 with
                  | false =>
                    sym =>
                      fsteps
                      ftactic =>
                        exact ⟨wvec2, wstk2, wsort2, wl2, wu2, hbm2, hwv2, hwl2, hws2, hw2',
                          hwok2_res.2 rfl, hm2'⟩
                  | true =>
                    have hwok2' := hwok2_res.1 rfl
                    have hlt2 : ∀ l < 2 * h.cur_vars.toNat, ∀ pr ∈ Arena.arenaWatchLargePairs wstk2
                        (watchOff wvec2 l) (watchSize wvec2 l), pr.2.toNat < p + 3 + sz := by
                      intro l hl pr hpr
                      by_cases hll1 : l = l1.toNat
                      · subst hll1
                        obtain ⟨_, _, hsz2, hws2, hw0_2, hcr_2⟩ := hok2 rfl
                        have hsz2' : watchSize wvec2 l1.toNat = watchSize wvec1 l1.toNat + 2 := hsz2
                        have hws2' : ∀ k < watchSize wvec1 l1.toNat,
                            wstk2[watchOff wvec2 l1.toNat + k]? =
                              wstk1[watchOff wvec1 l1.toNat + k]? := hws2
                        have hw0_2' : wstk2[watchOff wvec2 l1.toNat + watchSize wvec1 l1.toNat]? =
                            some (l0 &&& 0x7FFFFFFF#32) := hw0_2
                        have hcr_2' :
                            wstk2[watchOff wvec2 l1.toNat + watchSize wvec1 l1.toNat + 1]? =
                              some (BitVec.truncate 32 (BitVec.ofNat 64 p)) := hcr_2 rfl
                        rw [hsz2', rw_wlp_append_large hws2' (hw1'.slices l1.toNat hl) hw0_2'
                          hcr_2' hw0b.1] at hpr
                        rcases List.mem_append.mp hpr with hm | hm
                        · obtain ⟨hosz1, hows1⟩ := hoth1 l1.toNat hlits1.2.1 (Ne.symm hlits1.2.2)
                          have hosz1' : watchSize wvec1 l1.toNat = watchSize wvec l1.toNat := hosz1
                          have hows1' : ∀ k < watchSize wvec l1.toNat,
                              wstk1[watchOff wvec1 l1.toNat + k]? =
                                wstk[watchOff wvec l1.toNat + k]? := hows1
                          rw [hosz1', fb_wlp_congr hows1'] at hm
                          have := hlt l1.toNat hlits1.2.1 pr hm; omega
                        · simp only [List.mem_singleton] at hm; subst hm; rw [hcr.1]; omega
                      · obtain ⟨hosz2, hows2⟩ := hoth2 l hl hll1
                        have hosz2' : watchSize wvec2 l = watchSize wvec1 l := hosz2
                        have hows2' : ∀ k < watchSize wvec1 l,
                            wstk2[watchOff wvec2 l + k]? = wstk1[watchOff wvec1 l + k]? := hows2
                        rw [hosz2', fb_wlp_congr hows2'] at hpr
                        by_cases hll0 : l = l0.toNat
                        · subst hll0
                          obtain ⟨_, _, hsz1, hws1, hw0_1, hcr_1⟩ := hok1 rfl
                          have hsz1' :
                              watchSize wvec1 l0.toNat = watchSize wvec l0.toNat + 2 := hsz1
                          have hws1' : ∀ k < watchSize wvec l0.toNat,
                              wstk1[watchOff wvec1 l0.toNat + k]? =
                                wstk[watchOff wvec l0.toNat + k]? := hws1
                          have hw0_1' : wstk1[watchOff wvec1 l0.toNat + watchSize wvec l0.toNat]? =
                              some (l1 &&& 0x7FFFFFFF#32) := hw0_1
                          have hcr_1' :
                              wstk1[watchOff wvec1 l0.toNat + watchSize wvec l0.toNat + 1]? =
                                some (BitVec.truncate 32 (BitVec.ofNat 64 p)) := hcr_1 rfl
                          rw [hsz1', rw_wlp_append_large hws1' (hw1.slices l0.toNat hl) hw0_1'
                            hcr_1' hw0a.1] at hpr
                          rcases List.mem_append.mp hpr with hm | hm
                          · have := hlt l0.toNat hlits1.1 pr hm; omega
                          · simp only [List.mem_singleton] at hm; subst hm; rw [hcr.1]; omega
                        · obtain ⟨hosz1, hows1⟩ := hoth1 l hl hll0
                          have hosz1' : watchSize wvec1 l = watchSize wvec l := hosz1
                          have hows1' : ∀ k < watchSize wvec l,
                              wstk1[watchOff wvec1 l + k]? =
                                wstk[watchOff wvec l + k]? := hows1
                          rw [hosz1', fb_wlp_congr hows1'] at hpr
                          have := hlt l hl pr hpr; omega
                    sym =>
                      fsteps
                      ftactic =>
                        have hno1 : ∀ r ∈ arenaClauseRefs ar0 h.arena_len.toNat,
                            arenaHdr ar1 r = arenaHdr ar0 r ∧
                            arenaClauseSize ar1 r = arenaClauseSize ar0 r ∧
                            (start ≤ r →
                              arenaClauseGarb ar1 r = false ∧
                              (arenaHdr ar1 r &&& 0x00800000#32) = 0#32) := by
                          intro r hr0
                          obtain ⟨hh1, hs1⟩ := hmeta1 r hr0
                          obtain ⟨hh0, hs0, hst0⟩ := hno0 r hr0
                          refine ⟨hh1, hs1, fun hsr => ?_⟩
                          obtain ⟨hg0, hsh0⟩ := hst0 hsr
                          exact ⟨by unfold arenaClauseGarb; rw [hh1, ← hh0]; exact hg0,
                            by rw [hh1, ← hh0]; exact hsh0⟩
                        have hnext_bv : BitVec.ofNat 64 p + 3 + BitVec.setWidth 64 szv =
                            BitVec.ofNat 64 (p + 3 + sz) := by
                          apply BitVec.eq_of_toNat_eq
                          rw [bv64_add3_sz_toNat (by omega), hszv, BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by omega)]
                        rw [hnext_bv]
                        exact hNext ar1 wvec2 wstk2 wsort2 wl2 wu2 m2 hfit hbm2 har1_l hwv2 hwl2
                          hws2 hinv1 hw2' hperm1 hno1 hsrch1 hwok2' hlt2 hm2'

private theorem rewatch_i1_loop_wp {Γ : Env}
    (hRank : Γ.Has "kissat_collect_lit_rank" collectLitRankSpec)
    {hp : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)}
    {vs : ArrVals} {R : Mem 64 → Prop}
    {wl wu : BitVec 64} {ar0' wvec wstk wsort : List (BitVec 32)} {m0' : Mem 64}
    {p sz : Nat} {szv : BitVec 32} {sie1 : Val .bool} {r1 : BitVec 64}
    (hszv : szv.toNat = sz) (_h3 : 3 ≤ sz)
    (hac : h.arena_cap.toNat < 2 * dimacsBound) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (halle : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (har0' : ar0'.length = h.arena_cap.toNat)
    (hv_l : vs.values.length = 2 * h.max_vars.toNat) (hlvl_l : vs.level.length = h.max_vars.toNat)
    (hinv0' : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar0')
    (hp_ref0' : p ∈ arenaClauseRefs ar0' h.arena_len.toNat)
    (hng0' : arenaClauseGarb ar0' p = false)
    (hsz0' : arenaClauseSize ar0' p = sz) (hfit : p + 3 + sz ≤ h.arena_len.toNat)
    (hm0' : RewatchMem hp h wl wu h.oom ar0' vs.values vs.level wvec wstk wsort R m0')
    {Q : Post [Ty.bool]} {X : XPost} {JsA : Cont [i32, i32]}
    (hJafter : ∀ (st : Nat × Nat), 1 ≤ st.2 ∧ st.2 < sz →
      JsA (BitVec.ofNat 32 st.1, BitVec.ofNat 32 st.2, PUnit.unit) m0') :
    wp Γ Q X
      (Expr.group (sig := [[i32, i32, i64]])
        (fun _Js2 =>
          Blocks.cons
            (fun b => Expr.jump JsA (Arg.var b.fst, Arg.var b.snd.fst, PUnit.unit))
            Blocks.nil)
        fun (Js2 : Tup Cont [[i32, i32, i64]]) =>
        Expr.group (sig := [[i32, i32, i64]])
          (fun JsL =>
            Blocks.cons
              (fun p16 =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
                    args := (Arg.var p16.fst, Arg.var szv, PUnit.unit) }
                  fun c =>
                  Expr.jnz (Arg.var c.fst)
                    (Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var (BitVec.ofNat 64 p), Arg.imm 3, PUnit.unit) }
                      fun q1 =>
                      Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64,
                          args := (Arg.var p16.fst, PUnit.unit) }
                        fun q2 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var q1.fst, Arg.var q2.fst, PUnit.unit) }
                          fun q3 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var q3.fst, Arg.imm 4, PUnit.unit) }
                            fun q4 =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var h.arena, Arg.var q4.fst, PUnit.unit) }
                              fun q5 =>
                              Expr.load i32 (Arg.var q5.fst) fun li =>
                                Expr.group (sig := [[]])
                                  (fun _Jk =>
                                    Blocks.cons
                                      (fun _ =>
                                        Expr.call (as := [i64, i64, i32]) (bs := [i64])
                                          "kissat_collect_lit_rank"
                                          (Arg.var h.values, Arg.var h.level, Arg.var li,
                                            PUnit.unit)
                                          fun rk =>
                                          Expr.group (sig := [[i32, i64]])
                                            (fun _Ju =>
                                              Blocks.cons
                                                (fun u =>
                                                  Expr.let_
                                                    { sig := [i32, i32], code := OpCode.add i32,
                                                      args := (Arg.var p16.fst, Arg.imm 1,
                                                        PUnit.unit) }
                                                    fun ni =>
                                                    Expr.jump JsL.fst
                                                      (Arg.var ni.fst, Arg.var u.fst,
                                                        Arg.var u.snd.fst, PUnit.unit))
                                                Blocks.nil)
                                            fun (Ju : Tup Cont [[i32, i64]]) =>
                                            Expr.let_
                                              { sig := [i64, i64],
                                                code := OpCode.cmp .ugt i64 Ty.bool rfl,
                                                args := (Arg.var rk.fst, Arg.var p16.snd.snd.fst,
                                                  PUnit.unit) }
                                              fun c1 =>
                                              Expr.jnz (Arg.var c1.fst)
                                                (Expr.jump Ju.fst (Arg.var p16.fst, Arg.var rk.fst,
                                                  PUnit.unit))
                                                (Expr.jump Ju.fst (Arg.var p16.snd.fst,
                                                  Arg.var p16.snd.snd.fst, PUnit.unit)))
                                      Blocks.nil)
                                  fun (Jk : Tup Cont [[]]) =>
                                  Expr.jnz (Arg.var sie1)
                                    (Expr.let_
                                      { sig := [i32], code := OpCode.zext 32 64,
                                        args := (Arg.var li, PUnit.unit) }
                                      fun q6 =>
                                      Expr.let_
                                        { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var h.values, Arg.var q6.fst, PUnit.unit) }
                                        fun q7 =>
                                        Expr.load i8 (Arg.var q7.fst) fun vl =>
                                          Expr.let_
                                            { sig := [i32], code := OpCode.trunc 32 8,
                                              args := (Arg.imm 0, PUnit.unit) }
                                            fun z0 =>
                                            Expr.let_
                                              { sig := [i8], code := OpCode.sext 8 32,
                                                args := (Arg.var vl, PUnit.unit) }
                                              fun s1 =>
                                              Expr.let_
                                                { sig := [i8], code := OpCode.sext 8 32,
                                                  args := (Arg.var z0.fst, PUnit.unit) }
                                                fun s2 =>
                                                Expr.let_
                                                  { sig := [i32, i32],
                                                    code := OpCode.cmp .sge i32 Ty.bool rfl,
                                                    args := (Arg.var s1.fst, Arg.var s2.fst,
                                                      PUnit.unit) }
                                                  fun c2 =>
                                                  Expr.jnz (Arg.var c2.fst)
                                                    (Expr.jump Js2.fst (Arg.var p16.fst,
                                                      Arg.var p16.fst, Arg.var p16.snd.snd.fst,
                                                      PUnit.unit))
                                                    (Expr.jump Jk.fst PUnit.unit))
                                    (Expr.jump Jk.fst PUnit.unit))
                    (Expr.jump Js2.fst (Arg.var p16.fst, Arg.var p16.snd.fst,
                      Arg.var p16.snd.snd.fst, PUnit.unit)))
              Blocks.nil)
          fun (JsL : Tup Cont [[i32, i32, i64]]) =>
          Expr.jump JsL.fst (Arg.imm 2, Arg.imm 1, Arg.var r1, PUnit.unit))
      m0' := by
  unfold dimacsBound at hac
  refine wp_while_break_state
    (brkTs := [i32, i32, i64]) (lpTs := [i32, i32, i64])
    (fun st : Nat × Nat × BitVec 64 =>
      (BitVec.ofNat 32 st.1, BitVec.ofNat 32 st.2.1, st.2.2, PUnit.unit))
    (fun st mB => 1 ≤ st.2.1 ∧ st.2.1 < sz ∧ mB = m0')
    (fun st : Nat × Nat × BitVec 64 =>
      (BitVec.ofNat 32 st.1, BitVec.ofNat 32 st.2.1, st.2.2, PUnit.unit))
    (fun st => sz - st.1)
    (fun st mL => 2 ≤ st.1 ∧ st.1 ≤ sz ∧ 1 ≤ st.2.1 ∧ st.2.1 < sz ∧ mL = m0')
    ?_ ?_ ?_
  · intro B ⟨ib, i1b, rb⟩ mB ⟨h1, h2, hmB⟩
    subst mB
    rw [Blocks.get_here]
    sym =>
      fsteps
      ftactic => exact hJafter (ib, i1b) ⟨h1, h2⟩
  · intro B L ⟨ii, i1, rcur⟩ mL hB hL ⟨h2le, hiile, h1le, hi1lt, hmL⟩
    subst mL
    dsimp only at h2le hiile h1le hi1lt
    have h1ii : 1 ≤ ii := Nat.le_trans (by decide) h2le
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hii_to : (BitVec.ofNat 32 ii).toNat = ii := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hii_lt : ii < sz := by rw [← hszv, ← hii_to]; bv_omega
          have hidx_eq : (BitVec.ofNat 64 p + 3 +
              BitVec.setWidth 64 (BitVec.ofNat 32 ii)).toNat = p + 3 + ii :=
            bv64_add3_zext_idx_toNat (by omega) (by omega)
          have hidx_lt : (BitVec.ofNat 64 p + 3 +
              BitVec.setWidth 64 (BitVec.ofNat 32 ii)).toNat < ar0'.length := by
            rw [hidx_eq]; omega
          have hbd_i := rw_lit_in_bounds hinv0' hp_ref0' hng0' hsz0' hfit (by omega) hii_lt
            hv_l hlvl_l hcv
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join0 (fun mN => mN = m0') (fun _ mN hmN => ?_) ?_
              · subst mN
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    have hl_eq : ar0'[p + ii + 3]'(by omega) = ar0'[p + 3 + ii]'(by omega) := by
                      congr 1; omega
                    refine LeanQbe.T.wp_call_of_spec _ _ ?_
                    refine hRank (h.values, h.level, ar0'[p + ii + 3]'(by omega), ()) m0' _ X
                      ⟨vs.values, vs.level, _, by rw [hl_eq]; exact hbd_i.2.1,
                        by rw [hl_eq]; exact hbd_i.2.2, by framecalc, fun rk => ?_⟩
                    refine wp_join_state_pure (ts := [i32, i64]) (α := Nat × BitVec 64)
                      (fun st => (BitVec.ofNat 32 st.1, st.2, PUnit.unit))
                      (fun st => 1 ≤ st.1 ∧ st.1 < sz) ?_ ?_
                    · intro _ ⟨i1', rcur'⟩ ⟨h1', h2'⟩
                      dsimp only at h1' h2'
                      rw [Blocks.get_here]
                      sym =>
                        fsteps
                        ftactic =>
                          rw [show BitVec.ofNat 32 ii + 1 = BitVec.ofNat 32 (ii + 1) from
                            (BitVec.ofNat_add _ _).symm]
                          exact hL (ii + 1, i1', rcur') m0' (by dsimp only; omega)
                            ⟨by dsimp only; omega, by dsimp only; omega, h1', h2', rfl⟩
                    · intro Jk hJk
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact hJk (ii, rk) ⟨by omega, hii_lt⟩
                        · ftactic => exact hJk (i1, rcur) ⟨h1le, hi1lt⟩
              · intro Jb hJb
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hB (ii, ii, rcur) m0' ⟨h1ii, hii_lt, rfl⟩
                  · ftactic => rfl
                  · ftactic => rfl
      · ftactic => exact hB (ii, i1, rcur) m0' ⟨h1le, hi1lt, rfl⟩
  · intro B L hB hL
    sym =>
      fsteps
      ftactic => exact hL (2, 1, r1) m0' ⟨by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, by dsimp only; omega, rfl⟩

private theorem rewatch_i1_phase_wp {Γ : Env}
    (hRank : Γ.Has "kissat_collect_lit_rank" collectLitRankSpec)
    {hp : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)}
    {vs : ArrVals} {R : Mem 64 → Prop}
    {wl wu : BitVec 64} {ar0 ar0' wvec wstk wsort : List (BitVec 32)} {m0' : Mem 64}
    {start p sz : Nat} {szv szv' : BitVec 32} {sie1 : Val .bool}
    (hszv : szv.toNat = sz) (h3 : 3 ≤ sz) (hstart : start ≤ p)
    (hac : h.arena_cap.toNat < 2 * dimacsBound) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (halle : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (har0 : ar0.length = h.arena_cap.toNat) (har0' : ar0'.length = h.arena_cap.toNat)
    (hv_l : vs.values.length = 2 * h.max_vars.toNat) (hlvl_l : vs.level.length = h.max_vars.toNat)
    (hinv0' : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar0')
    (hw0' : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl.toNat ar0' wvec wstk)
    (hperm0' : ArenaPermEq h.arena_len.toNat ar0 ar0')
    (hp_ref0' : p ∈ arenaClauseRefs ar0' h.arena_len.toNat)
    (hno0' : ∀ r ∈ arenaClauseRefs ar0 h.arena_len.toNat,
      arenaHdr ar0' r = arenaHdr ar0 r ∧ arenaClauseSize ar0' r = arenaClauseSize ar0 r ∧
      (start ≤ r → arenaClauseGarb ar0' r = false ∧ (arenaHdr ar0' r &&& 0x00800000#32) = 0#32))
    (hsz0' : arenaClauseSize ar0' p = sz) (hfit : p + 3 + sz ≤ h.arena_len.toNat)
    (hsrch0' : Arena.arenaLargeSrchOk (arenaClauseRefs ar0' h.arena_len.toNat) ar0')
    (hwok0' : ∀ l < 2 * h.cur_vars.toNat, Arena.arenaWatchLargePairsOk
      (arenaClauseRefs ar0' h.arena_len.toNat) ar0' h.oom h.cur_vars.toNat l
      (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)))
    (hlt_p : ∀ l < 2 * h.cur_vars.toNat, ∀ pr ∈ Arena.arenaWatchLargePairs wstk
      (watchOff wvec l) (watchSize wvec l), pr.2.toNat < p)
    (hm0' : RewatchMem hp h wl wu h.oom ar0' vs.values vs.level wvec wstk wsort R m0')
    {Q : Post [Ty.bool]} {X : XPost} {Js1 : Cont []}
    (hJs1 : ∀ (arS : List (BitVec 32)) (mS : Mem 64),
      arS.length = h.arena_cap.toNat → p ∈ arenaClauseRefs arS h.arena_len.toNat →
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat arS →
      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl.toNat arS wvec wstk →
      ArenaPermEq h.arena_len.toNat ar0 arS →
      (∀ r ∈ arenaClauseRefs ar0 h.arena_len.toNat,
        arenaHdr arS r = arenaHdr ar0 r ∧ arenaClauseSize arS r = arenaClauseSize ar0 r ∧
        (start ≤ r → arenaClauseGarb arS r = false ∧ (arenaHdr arS r &&& 0x00800000#32) = 0#32)) →
      arenaClauseSize arS p = sz →
      Arena.arenaLargeSrchOk (arenaClauseRefs arS h.arena_len.toNat) arS →
      (∀ l < 2 * h.cur_vars.toNat, Arena.arenaWatchLargePairsOk
        (arenaClauseRefs arS h.arena_len.toNat) arS h.oom h.cur_vars.toNat l
        (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l))) →
      RewatchMem hp h wl wu h.oom arS vs.values vs.level wvec wstk wsort R mS →
      Js1 () mS) :
    wp Γ Q X
      (Expr.group (sig := [[i32, i32]])
        (fun _JsA =>
          Blocks.cons
            (fun (p11 : Tup Val [i32, i32]) =>
              Expr.group (sig := [[]])
                (fun _Js_sw1 => Blocks.cons (fun _ => Expr.jump Js1 PUnit.unit) Blocks.nil)
                fun (Js_sw1 : Tup Cont [[]]) =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool rfl,
                    args := (Arg.var p11.snd.fst, Arg.imm 1, PUnit.unit) }
                  fun p12 =>
                  Expr.jnz (Arg.var p12.fst)
                    (Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var (BitVec.ofNat 64 p), Arg.imm 4, PUnit.unit) }
                      fun p13 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p13.fst, Arg.imm 4, PUnit.unit) }
                        fun p14 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var h.arena, Arg.var p14.fst, PUnit.unit) }
                          fun p15 =>
                          Expr.load i32 (Arg.var p15.fst) fun ld =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var (BitVec.ofNat 64 p), Arg.imm 4, PUnit.unit) }
                              fun p16 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var p16.fst, Arg.imm 4, PUnit.unit) }
                                fun p17 =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var h.arena, Arg.var p17.fst, PUnit.unit) }
                                  fun p18 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var (BitVec.ofNat 64 p), Arg.imm 3, PUnit.unit) }
                                    fun p19 =>
                                    Expr.let_
                                      { sig := [i32], code := OpCode.zext 32 64,
                                        args := (Arg.var p11.snd.fst, PUnit.unit) }
                                      fun p20 =>
                                      Expr.let_
                                        { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var p19.fst, Arg.var p20.fst, PUnit.unit) }
                                        fun p21 =>
                                        Expr.let_
                                          { sig := [i64, i64], code := OpCode.mul i64,
                                            args := (Arg.var p21.fst, Arg.imm 4, PUnit.unit) }
                                          fun p22 =>
                                          Expr.let_
                                            { sig := [i64, i64], code := OpCode.add i64,
                                              args := (Arg.var h.arena, Arg.var p22.fst,
                                                PUnit.unit) }
                                            fun p23 =>
                                            Expr.load i32 (Arg.var p23.fst) fun ld1 =>
                                              Expr.store (Arg.var ld1) (Arg.var p18.fst)
                                                (Expr.let_
                                                  { sig := [i64, i64], code := OpCode.add i64,
                                                    args := (Arg.var (BitVec.ofNat 64 p),
                                                      Arg.imm 3, PUnit.unit) }
                                                  fun p24 =>
                                                  Expr.let_
                                                    { sig := [i32], code := OpCode.zext 32 64,
                                                      args := (Arg.var p11.snd.fst, PUnit.unit) }
                                                    fun p25 =>
                                                    Expr.let_
                                                      { sig := [i64, i64], code := OpCode.add i64,
                                                        args := (Arg.var p24.fst, Arg.var p25.fst,
                                                          PUnit.unit) }
                                                      fun p26 =>
                                                      Expr.let_
                                                        { sig := [i64, i64], code := OpCode.mul i64,
                                                          args := (Arg.var p26.fst, Arg.imm 4,
                                                            PUnit.unit) }
                                                        fun p27 =>
                                                        Expr.let_
                                                          { sig := [i64, i64],
                                                            code := OpCode.add i64,
                                                            args := (Arg.var h.arena,
                                                              Arg.var p27.fst, PUnit.unit) }
                                                          fun p28 =>
                                                          Expr.store (Arg.var ld)
                                                            (Arg.var p28.fst)
                                                            (Expr.jump Js_sw1.fst PUnit.unit)))
                    (Expr.jump Js_sw1.fst PUnit.unit))
            Blocks.nil)
        fun (JsA : Tup Cont [[i32, i32]]) =>
        Expr.group (sig := [[]])
          (fun _Js1i =>
            Blocks.cons
              (fun _ =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (BitVec.ofNat 64 p), Arg.imm 4, PUnit.unit) }
                  fun p12 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p12.fst, Arg.imm 4, PUnit.unit) }
                    fun p13 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var h.arena, Arg.var p13.fst, PUnit.unit) }
                      fun p14 =>
                      Expr.load i32 (Arg.var p14.fst) fun ld =>
                        Expr.call (as := [i64, i64, i32]) (bs := [i64])
                          "kissat_collect_lit_rank"
                          (Arg.var h.values, Arg.var h.level, Arg.var ld, PUnit.unit)
                          fun p15 =>
                          Expr.group (sig := [[i32, i32, i64]])
                            (fun _Js2 =>
                              Blocks.cons
                                (fun b => Expr.jump JsA.fst (Arg.var b.fst, Arg.var b.snd.fst, ()))
                                Blocks.nil)
                            fun (Js2 : Tup Cont [[i32, i32, i64]]) =>
                            Expr.group (sig := [[i32, i32, i64]])
                              (fun JsL =>
                                Blocks.cons
                                  (fun p16 =>
                                    Expr.let_
                                      { sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
                                        args := (Arg.var p16.fst, Arg.var szv, PUnit.unit) }
                                      fun c =>
                                      Expr.jnz (Arg.var c.fst)
                                        (Expr.let_
                                          { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var (BitVec.ofNat 64 p), Arg.imm 3,
                                              PUnit.unit) }
                                          fun q1 =>
                                          Expr.let_
                                            { sig := [i32], code := OpCode.zext 32 64,
                                              args := (Arg.var p16.fst, PUnit.unit) }
                                            fun q2 =>
                                            Expr.let_
                                              { sig := [i64, i64], code := OpCode.add i64,
                                                args := (Arg.var q1.fst, Arg.var q2.fst,
                                                  PUnit.unit) }
                                              fun q3 =>
                                              Expr.let_
                                                { sig := [i64, i64], code := OpCode.mul i64,
                                                  args := (Arg.var q3.fst, Arg.imm 4, PUnit.unit) }
                                                fun q4 =>
                                                Expr.let_
                                                  { sig := [i64, i64], code := OpCode.add i64,
                                                    args := (Arg.var h.arena, Arg.var q4.fst,
                                                      PUnit.unit) }
                                                  fun q5 =>
                                                  Expr.load i32 (Arg.var q5.fst) fun li =>
                                                    Expr.group (sig := [[]])
                                                      (fun _Jk =>
                                                        Blocks.cons
                                                          (fun _ =>
                                                            Expr.call
                                                              (as := [i64, i64, i32]) (bs := [i64])
                                                              "kissat_collect_lit_rank"
                                                              (Arg.var h.values, Arg.var h.level,
                                                                Arg.var li, PUnit.unit)
                                                              fun rk =>
                                                              Expr.group (sig := [[i32, i64]])
                                                                (fun _Ju =>
                                                                  Blocks.cons
                                                                    (fun u =>
                                                                      Expr.let_
                                                                        { sig := [i32, i32],
                                                                          code := OpCode.add i32,
                                                                          args :=
                                                                            (Arg.var p16.fst,
                                                                              Arg.imm 1,
                                                                              PUnit.unit) }
                                                                        fun ni =>
                                                                        Expr.jump JsL.fst
                                                                          (Arg.var ni.fst,
                                                                            Arg.var u.fst,
                                                                            Arg.var u.snd.fst,
                                                                            PUnit.unit))
                                                                    Blocks.nil)
                                                                fun (Ju : Tup Cont [[i32, i64]]) =>
                                                                Expr.let_
                                                                  { sig := [i64, i64],
                                                                    code := OpCode.cmp .ugt i64
                                                                      Ty.bool rfl,
                                                                    args := (Arg.var rk.fst,
                                                                      Arg.var p16.snd.snd.fst,
                                                                      PUnit.unit) }
                                                                  fun c1 =>
                                                                  Expr.jnz (Arg.var c1.fst)
                                                                    (Expr.jump Ju.fst
                                                                      (Arg.var p16.fst,
                                                                        Arg.var rk.fst, PUnit.unit))
                                                                    (Expr.jump Ju.fst
                                                                      (Arg.var p16.snd.fst,
                                                                        Arg.var p16.snd.snd.fst,
                                                                        PUnit.unit)))
                                                          Blocks.nil)
                                                      fun (Jk : Tup Cont [[]]) =>
                                                      Expr.jnz (Arg.var sie1)
                                                        (Expr.let_
                                                          { sig := [i32],
                                                            code := OpCode.zext 32 64,
                                                            args := (Arg.var li, PUnit.unit) }
                                                          fun q6 =>
                                                          Expr.let_
                                                            { sig := [i64, i64],
                                                              code := OpCode.add i64,
                                                              args := (Arg.var h.values,
                                                                Arg.var q6.fst, PUnit.unit) }
                                                            fun q7 =>
                                                            Expr.load i8 (Arg.var q7.fst) fun vl =>
                                                              Expr.let_
                                                                { sig := [i32],
                                                                  code := OpCode.trunc 32 8,
                                                                  args := (Arg.imm 0, PUnit.unit) }
                                                                fun z0 =>
                                                                Expr.let_
                                                                  { sig := [i8],
                                                                    code := OpCode.sext 8 32,
                                                                    args := (Arg.var vl,
                                                                      PUnit.unit) }
                                                                  fun s1 =>
                                                                  Expr.let_
                                                                    { sig := [i8],
                                                                      code := OpCode.sext 8 32,
                                                                      args := (Arg.var z0.fst,
                                                                        PUnit.unit) }
                                                                    fun s2 =>
                                                                    Expr.let_
                                                                      { sig := [i32, i32],
                                                                        code := OpCode.cmp .sge i32
                                                                          Ty.bool rfl,
                                                                        args := (Arg.var s1.fst,
                                                                          Arg.var s2.fst,
                                                                          PUnit.unit) }
                                                                      fun c2 =>
                                                                      Expr.jnz (Arg.var c2.fst)
                                                                        (Expr.jump Js2.fst
                                                                          (Arg.var p16.fst,
                                                                            Arg.var p16.fst,
                                                                            Arg.var p16.snd.snd.fst,
                                                                            PUnit.unit))
                                                                        (Expr.jump Jk.fst
                                                                          PUnit.unit))
                                                        (Expr.jump Jk.fst PUnit.unit))
                                        (Expr.jump Js2.fst
                                          (Arg.var p16.fst, Arg.var p16.snd.fst,
                                            Arg.var p16.snd.snd.fst, PUnit.unit)))
                                  Blocks.nil)
                              fun (JsL : Tup Cont [[i32, i32, i64]]) =>
                              Expr.jump JsL.fst (Arg.imm 2, Arg.imm 1, Arg.var p15.fst, PUnit.unit))
              Blocks.nil)
          fun (Js1i : Tup Cont [[]]) =>
          Expr.jnz (Arg.var sie1)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (BitVec.ofNat 64 p), Arg.imm 4, PUnit.unit) }
              fun q1 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var q1.fst, Arg.imm 4, PUnit.unit) }
                fun q2 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var h.arena, Arg.var q2.fst, PUnit.unit) }
                  fun q3 =>
                  Expr.load i32 (Arg.var q3.fst) fun ld =>
                    Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, PUnit.unit) }
                      fun q4 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var h.values, Arg.var q4.fst, PUnit.unit) }
                        fun q5 =>
                        Expr.load i8 (Arg.var q5.fst) fun vl =>
                          Expr.let_
                            { sig := [i32], code := OpCode.trunc 32 8,
                              args := (Arg.imm 0, PUnit.unit) }
                            fun z0 =>
                            Expr.let_
                              { sig := [i8], code := OpCode.sext 8 32,
                                args := (Arg.var vl, PUnit.unit) }
                              fun s1 =>
                              Expr.let_
                                { sig := [i8], code := OpCode.sext 8 32,
                                  args := (Arg.var z0.fst, PUnit.unit) }
                                fun s2 =>
                                Expr.let_
                                  { sig := [i32, i32], code := OpCode.cmp .slt i32 Ty.bool rfl,
                                    args := (Arg.var s1.fst, Arg.var s2.fst, PUnit.unit) }
                                  fun c =>
                                  Expr.jnz (Arg.var c.fst)
                                    (Expr.jump Js1i.fst PUnit.unit)
                                    (Expr.jump JsA.fst (Arg.var szv', Arg.imm 1, PUnit.unit)))
            (Expr.jump Js1i.fst PUnit.unit))
      m0' := by
  unfold dimacsBound at hac
  have hng0' : arenaClauseGarb ar0' p = false := ((hno0' p (hperm0'.1 ▸ hp_ref0')).2.2 hstart).1
  have hp4_idx : (BitVec.ofNat 64 p + 4).toNat = p + 4 := bv64_add4_toNat (by omega)
  have hp4_lt0 : (BitVec.ofNat 64 p + 4).toNat < ar0'.length := by rw [hp4_idx]; omega
  refine wp_join_state_pure (ts := [i32, i32]) (α := Nat × Nat)
    (fun st => (BitVec.ofNat 32 st.1, BitVec.ofNat 32 st.2, PUnit.unit))
    (fun st => 1 ≤ st.2 ∧ st.2 < sz) ?_ ?_
  · intro _ ⟨_, i1⟩ hi1
    dsimp only at hi1
    rw [Blocks.get_here]
    refine wp_join0 (fun mS => ∃ arS,
        arS.length = h.arena_cap.toNat ∧ p ∈ arenaClauseRefs arS h.arena_len.toNat ∧
        ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat arS ∧
        WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl.toNat arS wvec wstk ∧
        ArenaPermEq h.arena_len.toNat ar0 arS ∧
        (∀ r ∈ arenaClauseRefs ar0 h.arena_len.toNat,
          arenaHdr arS r = arenaHdr ar0 r ∧ arenaClauseSize arS r = arenaClauseSize ar0 r ∧
          (start ≤ r → arenaClauseGarb arS r = false ∧ (arenaHdr arS r &&& 0x00800000#32) = 0#32)) ∧
        arenaClauseSize arS p = sz ∧
        Arena.arenaLargeSrchOk (arenaClauseRefs arS h.arena_len.toNat) arS ∧
        (∀ l < 2 * h.cur_vars.toNat, Arena.arenaWatchLargePairsOk
          (arenaClauseRefs arS h.arena_len.toNat) arS h.oom h.cur_vars.toNat l
          (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l))) ∧
        RewatchMem hp h wl wu h.oom arS vs.values vs.level wvec wstk wsort R mS) ?_ ?_
    · intro _ mS ⟨arS, harS, hp_refS, hinvS, hwS, hpermS, hnoS, hszS, hsrchS, hwokS, hmS⟩
      rw [Blocks.get_here]
      sym =>
        fsteps
        ftactic =>
          exact hJs1 arS mS harS hp_refS hinvS hwS hpermS hnoS hszS hsrchS hwokS hmS
    · intro Js_sw _hJs_sw
      sym =>
        fsteps_nogrp
        · ftactic =>
            obtain ⟨harS, hp_refS, hinvS, hwS, hpermS, hnoS, hsrchS, hwokS⟩ :=
              rw_swap_ar_preserves halle har0 har0' hstart hp_ref0' hno0' hinv0' hw0' hperm0' hsz0'
                (by omega : 1 < sz) hi1.2 hfit hsrch0' hwok0' hlt_p
            have hsw_idx : (ar0'.set (p + 4) (ar0'[p + 3 + i1]'(by omega))).set (p + 3 + i1)
                (ar0'[p + 4]'(by omega)) =
                (ar0'.set (p + 4) (ar0'[p + i1 + 3]'(by omega))).set (p + i1 + 3)
                  (ar0'[p + 4]'(by omega)) := by
              simp only [show p + 3 + i1 = p + i1 + 3 by omega]
            have hszS : arenaClauseSize ((ar0'.set (p + 4) (ar0'[p + 3 + i1]'(by omega))).set
                (p + 3 + i1) (ar0'[p + 4]'(by omega))) p = sz :=
              (hnoS p (hperm0'.1 ▸ hp_ref0')).2.1.trans
                ((hno0' p (hperm0'.1 ▸ hp_ref0')).2.1.symm.trans hsz0')
            rw [hsw_idx] at harS hp_refS hinvS hwS hpermS hnoS hszS hsrchS hwokS
            refine ⟨_, harS, hp_refS, hinvS, hwS, hpermS, hnoS, hszS, hsrchS, hwokS, ?_⟩
            framecalc
        · ftactic =>
            exact ⟨ar0', har0', hp_ref0', hinv0', hw0', hperm0', hno0', hsz0', hsrch0', hwok0',
              hm0'⟩
  · intro Jafter hJafter
    refine wp_join0 (fun mJ => mJ = m0') (fun _ mJ hmJ => ?_) ?_
    · subst mJ
      rw [Blocks.get_here]
      have hbd_v4 := rw_lit_in_bounds hinv0' hp_ref0' hng0' hsz0' hfit (by omega)
        (by omega : 1 < sz) hv_l hlvl_l hcv
      sym =>
        fsteps_nogrp
        ftactic =>
          refine LeanQbe.T.wp_call_of_spec _ _ ?_
          refine hRank (h.values, h.level, ar0'[p + 4]'(by omega), ()) m0' _ X
            ⟨vs.values, vs.level, _, by simpa using hbd_v4.2.1, by simpa using hbd_v4.2.2,
              by framecalc, fun r1 => ?_⟩
          exact rewatch_i1_loop_wp hRank hszv h3 hac hcv halle har0' hv_l hlvl_l hinv0' hp_ref0'
            hng0' hsz0' hfit hm0' hJafter
    · intro Jif1 _hJif1
      have hbd_v4 := rw_lit_in_bounds hinv0' hp_ref0' hng0' hsz0' hfit (by omega)
        (by omega : 1 < sz) hv_l hlvl_l hcv
      sym =>
        fsteps_nogrp
        · ftactic => rfl
        · ftactic =>
            have hszv'_eq : BitVec.ofNat 32 szv'.toNat = szv' := by
              apply BitVec.eq_of_toNat_eq; simp
            rw [← hszv'_eq]
            exact hJafter (szv'.toNat, 1) ⟨by dsimp only; omega, by dsimp only; omega⟩
        · ftactic => rfl

private def RewatchPost (hp : BitVec 64) (h : FullHdr) (F_cur : List (List Nat)) (vs : ArrVals)
    (R : Mem 64 → Prop) (Q : Post [Ty.bool]) : Prop :=
  ∀ (ok : Bool) (arena' wvec' wstk' wsort' : List (BitVec 32))
    (wlen' wu' oom' : BitVec 64) (m' : Mem 64),
    let h' := collectRewatchHdr h wlen' wu' oom'
    let vs' :=
      (((vs.set .arena arena').set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
    WatchArenaBounds h' →
    ArrLensOk h' collectRewatchArrs vs' →
    ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat arena' →
    WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat arena' wvec' wstk' →
    ArenaPermEq h.arena_len.toNat vs.arena arena' →
    (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      arenaHdr arena' r = arenaHdr vs.arena r ∧
      arenaClauseSize arena' r = arenaClauseSize vs.arena r) →
    Arena.arenaLargeSrchOk (arenaClauseRefs arena' h'.arena_len.toNat) arena' →
    DenseWatchLargeOk h' vs' →
    (ok = false → oom' = 1#64) → (ok = true → oom' = h.oom) →
    (Eq (h'.At hp) ⋆ ArrSet h' collectRewatchArrs vs' ⋆ R) m' → Q (ok, ()) m'

private def RewatchNoGarb (start alen : Nat) (ar0 ar : List (BitVec 32)) : Prop :=
  ∀ r ∈ arenaClauseRefs ar0 alen,
    arenaHdr ar r = arenaHdr ar0 r ∧ arenaClauseSize ar r = arenaClauseSize ar0 r ∧
    (start ≤ r → arenaClauseGarb ar r = false ∧ (arenaHdr ar r &&& 0x00800000#32) = 0#32)

private def RewatchOuterState (start : Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (hp : BitVec 64) (R : Mem 64 → Prop)
    (st : Nat × List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × List (BitVec 32) ×
      BitVec 64 × BitVec 64) (mp : Mem 64) : Prop :=
  let (p, ar, wvec, wstk, wsort, wl, wu) := st
  start ≤ p ∧
  p ≤ h.arena_len.toNat ∧
  (p < h.arena_len.toNat → p ∈ arenaClauseRefs ar h.arena_len.toNat) ∧
  WatchArenaBounds (collectRewatchHdr h wl wu h.oom) ∧
  ar.length = h.arena_cap.toNat ∧ wvec.length = 4 * h.max_vars.toNat ∧
  wstk.length = h.wcap.toNat ∧ wsort.length = 2 * h.max_vars.toNat ∧
  ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
  WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl.toNat ar wvec wstk ∧
  ArenaPermEq h.arena_len.toNat vs.arena ar ∧
  RewatchNoGarb start h.arena_len.toNat vs.arena ar ∧
  Arena.arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar ∧
  (∀ l < 2 * h.cur_vars.toNat, Arena.arenaWatchLargePairsOk
    (arenaClauseRefs ar h.arena_len.toNat) ar h.oom h.cur_vars.toNat l
    (Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l))) ∧
  (∀ l < 2 * h.cur_vars.toNat, ∀ pr ∈ Arena.arenaWatchLargePairs wstk
    (watchOff wvec l) (watchSize wvec l), pr.2.toNat < p) ∧
  RewatchMem hp h wl wu h.oom ar vs.values vs.level wvec wstk wsort R mp

public theorem kissat_rewatch_clauses_range_wp (Γ : Env)
    (hRank : Γ.Has "kissat_collect_lit_rank" collectLitRankSpec)
    (hPush : Γ.Has "kissat_push_watch_impl" pushWatchImplSpec) :
    ∀ xs m Q X, rewatchClausesRangeSpec xs m Q X →
      Func.wp Γ kissat_rewatch_clauses_range_body xs m Q X := by
  rintro ⟨hp, start, dst, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vs, R, hb, hlen, hst_le, hst_mem, hdst_eq, hdm, hnd, hsrch, hdwl, hlt,
      hinv, hw, hno, hm, hQ⟩
  change BitVec 64 at hp start dst
  have hm0 := rewatchMem_of_arrSet hm
  clear hm
  have hmx := hb.hdr.max_vars_lt; have hac := hb.arena_cap_lt; have hwc := hb.hdr.wcap_lt
  unfold dimacsBound at hmx hac hwc
  have hcv := hb.hdr.cur_vars_le; have halle := hb.arena_len_le; have hwle := hb.hdr.wlen_le
  have har_len := hlen .arena (by decide)
  have hv_len := hlen .values (by decide)
  have hlvl_len := hlen .level (by decide)
  have hwv_len := hlen .watch_vec (by decide)
  have hwl_len := hlen .watch_stk (by decide)
  have hws_len := hlen .wsort (by decide)
  change vs.arena.length = h.arena_cap.toNat at har_len
  change vs.values.length = 2 * h.max_vars.toNat at hv_len
  change vs.level.length = h.max_vars.toNat at hlvl_len
  change vs.watch_vec.length = 4 * h.max_vars.toNat at hwv_len
  change vs.watch_stk.length = h.wcap.toNat at hwl_len
  change vs.wsort.length = 2 * h.max_vars.toNat at hws_len
  have hno_init : RewatchNoGarb start.toNat h.arena_len.toNat vs.arena vs.arena :=
    fun r hr => ⟨rfl, rfl, fun hsr => hno r hr hsr⟩
  have hInv0 : RewatchOuterState start.toNat F_cur h vs hp R
      (start.toNat, vs.arena, vs.watch_vec, vs.watch_stk, vs.wsort, h.wlen, h.wusable) m :=
    ⟨Nat.le_refl _, hst_le, hst_mem, hb, har_len, hwv_len, hwl_len, hws_len, hinv, hw,
      rw_arenaPermEq_refl h.arena_len.toNat vs.arena, hno_init, hsrch, hdwl hdm, hlt, hm0⟩
  have hQ' : RewatchPost hp h F_cur vs R Q := hQ
  clear hQ hinv hw hno hsrch hdwl hlt hdm hst_le hst_mem hno_init
  dsimp only [Func.wp, kissat_rewatch_clauses_range_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      clear hm0
      refine wp_while_state1 (t := i64)
        (α := Nat × List (BitVec 32) × List (BitVec 32) × List (BitVec 32) ×
          List (BitVec 32) × BitVec 64 × BitVec 64)
        (fun st => BitVec.ofNat 64 st.1) (fun st => h.arena_len.toNat - st.1)
        (RewatchOuterState start.toNat F_cur h vs hp R) ?_ ?_
      · intro J hJ
        sym =>
          fsteps
          ftactic =>
            rw [← bv64_ofNat_toNat_eq start]
            exact hJ _ m hInv0
      · intro J ⟨p, ar, wvec, wstk, wsort, wl, wu⟩ mp hInv ih
        obtain ⟨hst_p, hp_le, hp_mem, hbm, har_l, hwv_l, hwl_l, hws_l,
          hinv_p, hw_p, hperm_p, hno_p, hsrch_p, hwok_p, hlt_p, hmp⟩ := hInv
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hlt : p < h.arena_len.toNat := by bv_omega
              have hp_ref : p ∈ arenaClauseRefs ar h.arena_len.toNat := hp_mem hlt
              have hrw := hinv_p.refs_wf p hp_ref
              have hp2_idx : (BitVec.ofNat 64 p + 2).toNat = p + 2 := bv64_add2_toNat (by omega)
              have hp2_lt : (BitVec.ofNat 64 p + 2).toNat < ar.length := by rw [hp2_idx]; omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  obtain ⟨sz, hsz_def⟩ : ∃ sz, sz = (ar[p + 2]'(by omega)).toNat := ⟨_, rfl⟩
                  have hszv : (ar[p + 2]'(by omega)).toNat = sz := hsz_def.symm
                  have hsz_eq : arenaClauseSize ar p = sz := by
                    unfold arenaClauseSize
                    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                    exact hszv
                  have h3 : 3 ≤ sz := by rw [← hsz_eq]; exact hrw.2.1
                  have hfit : p + 3 + sz ≤ h.arena_len.toNat := by
                    rw [← hsz_eq]; have := hrw.2.2.1; have := hrw.2.2.2.1; omega
                  have hno_p' := hno_p
                  unfold RewatchNoGarb at hno_p'
                  have hng_p : arenaClauseGarb ar p = false :=
                    ((hno_p' p (hperm_p.1 ▸ hp_ref)).2.2 hst_p).1
                  refine wp_join0 (fun mS => ∃ arS,
                      arS.length = h.arena_cap.toNat ∧ p ∈ arenaClauseRefs arS h.arena_len.toNat ∧
                      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat arS ∧
                      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl.toNat arS wvec wstk ∧
                      ArenaPermEq h.arena_len.toNat vs.arena arS ∧
                      RewatchNoGarb start.toNat h.arena_len.toNat vs.arena arS ∧
                      arenaClauseSize arS p = sz ∧
                      Arena.arenaLargeSrchOk (arenaClauseRefs arS h.arena_len.toNat) arS ∧
                      (∀ l < 2 * h.cur_vars.toNat, Arena.arenaWatchLargePairsOk
                        (arenaClauseRefs arS h.arena_len.toNat) arS h.oom h.cur_vars.toNat l
                        (Arena.arenaWatchLargePairs wstk (watchOff wvec l)
                          (watchSize wvec l))) ∧
                      RewatchMem hp h wl wu h.oom arS vs.values vs.level wvec wstk wsort R mS) ?_ ?_
                  · intro _ mS ⟨arS, harS, hp_refS, hinvS, hwS, hpermS, hnoS, hszS, hsrchS, hwokS,
                        hmS⟩
                    rw [Blocks.get_here]
                    refine rewatch_push_pair_wp hPush hszv h3 hst_p hbm hlen har_len harS hwv_l
                      hwl_l hws_l hinvS hwS hpermS hp_refS hnoS hszS hfit hnd hsrchS hwokS hlt_p
                      hmS hQ' ?_
                    intro ar2 wvec2 wstk2 wsort2 wl2 wu2 m2 hfit2 hbm2 har2 hwv2 hwl2 hws2 hinv2
                      hw2 hperm2 hno2 hsrch2 hwok2 hlt2 hm2
                    refine ih (p + 3 + sz, ar2, wvec2, wstk2, wsort2, wl2, wu2) m2
                      (by dsimp only; omega)
                      ⟨by omega, hfit2, fun hlt2' => ?_, hbm2, har2, hwv2, hwl2, hws2, hinv2, hw2,
                        hperm2, hno2, hsrch2, hwok2, hlt2, hm2⟩
                    have hsh2 : (arenaHdr ar2 p &&& 0x00800000#32) = 0#32 :=
                      ((hno2 p (hperm_p.1 ▸ hp_ref)).2.2 hst_p).2
                    exact rw_next_ref_mem hinv2 hsh2 (hperm2.1 ▸ hperm_p.1 ▸ hp_ref)
                      (by rw [(hno2 p (hperm_p.1 ▸ hp_ref)).2.1,
                        ← (hno_p' p (hperm_p.1 ▸ hp_ref)).2.1, hsz_eq]) hlt2'
                  · intro Js1 hJs1
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hp3_idx : (BitVec.ofNat 64 p + 3).toNat = p + 3 :=
                            bv64_add3_toNat (by omega)
                          have hp3_lt : (BitVec.ofNat 64 p + 3).toNat < ar.length := by
                            rw [hp3_idx]; omega
                          have hbd0 := rw_lit_in_bounds hinv_p hp_ref hng_p hsz_eq hfit (by omega)
                            (by omega : 0 < sz) hv_len hlvl_len hcv
                          refine wp_join_group (ts := [i32])
                            (fun (_ii, ()) m0' => ∃ ar0',
                              ar0'.length = h.arena_cap.toNat ∧
                              p ∈ arenaClauseRefs ar0' h.arena_len.toNat ∧
                              ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar0' ∧
                              WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl.toNat ar0'
                                wvec wstk ∧
                              ArenaPermEq h.arena_len.toNat vs.arena ar0' ∧
                              RewatchNoGarb start.toNat h.arena_len.toNat vs.arena ar0' ∧
                              arenaClauseSize ar0' p = sz ∧
                              Arena.arenaLargeSrchOk
                                (arenaClauseRefs ar0' h.arena_len.toNat) ar0' ∧
                              (∀ l < 2 * h.cur_vars.toNat, Arena.arenaWatchLargePairsOk
                                (arenaClauseRefs ar0' h.arena_len.toNat) ar0' h.oom
                                h.cur_vars.toNat l (Arena.arenaWatchLargePairs wstk
                                  (watchOff wvec l) (watchSize wvec l))) ∧
                              RewatchMem hp h wl wu h.oom ar0' vs.values vs.level wvec wstk
                                wsort R m0') ?_ ?_
                          · intro _ ⟨_ii, ()⟩ m0' ⟨ar0', har0', hp_ref0', hinv0', hw0', hperm0',
                                hno0', hsz0', hsrch0', hwok0', hm0'⟩
                            rw [Blocks.get_here]
                            have hno0'' := hno0'
                            unfold RewatchNoGarb at hno0''
                            have hp3_lt0 : (BitVec.ofNat 64 p + 3).toNat < ar0'.length := by
                              rw [hp3_idx]; omega
                            have hng0' : arenaClauseGarb ar0' p = false :=
                              ((hno0'' p (hperm0'.1 ▸ hp_ref0')).2.2 hst_p).1
                            have hbd_v3 := rw_lit_in_bounds hinv0' hp_ref0' hng0' hsz0' hfit
                              (by omega) (by omega : 0 < sz) hv_len hlvl_len hcv
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                dsimp only
                                exact rewatch_i1_phase_wp hRank hszv h3 hst_p hac hcv halle
                                  har_len har0' hv_len hlvl_len hinv0' hw0' hperm0' hp_ref0'
                                  hno0'' hsz0' hfit hsrch0' hwok0' hlt_p hm0'
                                  (fun arS mS harS hp_refS hinvS hwS hpermS hnoS hszS hsrchS
                                    hwokS hmS =>
                                    hJs1 _ ⟨arS, harS, hp_refS, hinvS, hwS, hpermS, hnoS,
                                      hszS, hsrchS, hwokS, hmS⟩)
                          · intro Ji0 hJi0
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine LeanQbe.T.wp_call_of_spec _ _ ?_
                                  refine hRank (h.values, h.level, ar[p + 3]'(by omega), ()) mp _ X
                                    ⟨vs.values, vs.level, _, by simpa using hbd0.2.1,
                                      by simpa using hbd0.2.2, by framecalc, fun r0 => ?_⟩
                                  refine rewatch_i0_loop_wp hRank hszv h3 hac hcv halle har_l hv_len
                                    hlvl_len hinv_p hp_ref hng_p hsz_eq hfit hmp
                                    (fun ii i0 _ hi0 => ?_)
                                  refine wp_join0 (fun m0' => ∃ ar0',
                                      ar0'.length = h.arena_cap.toNat ∧
                                      p ∈ arenaClauseRefs ar0' h.arena_len.toNat ∧
                                      ArenaClausesInv F_cur h.cur_vars.toNat
                                        h.arena_len.toNat ar0' ∧
                                      WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wl.toNat
                                        ar0' wvec wstk ∧
                                      ArenaPermEq h.arena_len.toNat vs.arena ar0' ∧
                                      RewatchNoGarb start.toNat h.arena_len.toNat vs.arena ar0' ∧
                                      arenaClauseSize ar0' p = sz ∧
                                      Arena.arenaLargeSrchOk
                                        (arenaClauseRefs ar0' h.arena_len.toNat) ar0' ∧
                                      (∀ l < 2 * h.cur_vars.toNat, Arena.arenaWatchLargePairsOk
                                        (arenaClauseRefs ar0' h.arena_len.toNat) ar0' h.oom
                                        h.cur_vars.toNat l (Arena.arenaWatchLargePairs wstk
                                          (watchOff wvec l) (watchSize wvec l))) ∧
                                      RewatchMem hp h wl wu h.oom ar0' vs.values vs.level wvec wstk
                                        wsort R m0') ?_ ?_
                                  · intro _ m0' h0'
                                    rw [Blocks.get_here]
                                    sym =>
                                      fsteps
                                      ftactic => exact h0'
                                  · intro Jsw0 _hJsw0
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hp3_idx : (BitVec.ofNat 64 p + 3).toNat = p + 3 :=
                                            bv64_add3_toNat (by omega)
                                          have hpi0_idx : (BitVec.ofNat 64 p + 3 +
                                              BitVec.setWidth 64 (BitVec.ofNat 32 i0)).toNat =
                                              p + 3 + i0 :=
                                            bv64_add3_zext_idx_toNat (by omega) (by omega)
                                          have hp3_lt0 :
                                              (BitVec.ofNat 64 p + 3).toNat < ar.length := by
                                            rw [hp3_idx]; omega
                                          have hpi0_lt0 : (BitVec.ofNat 64 p + 3 +
                                              BitVec.setWidth 64 (BitVec.ofNat 32 i0)).toNat <
                                              ar.length := by
                                            rw [hpi0_idx]; omega
                                          obtain ⟨har0', hp_ref0', hinv0', hw0', hperm0', hno0',
                                              hsrch0', hwok0'⟩ :=
                                            rw_swap_ar_preserves halle har_len har_l hst_p hp_ref
                                              hno_p' hinv_p hw_p hperm_p hsz_eq (by omega : 0 < sz)
                                              hi0 hfit hsrch_p hwok_p hlt_p
                                          have hsz0' : arenaClauseSize ((ar.set (p + 3)
                                              (ar[p + 3 + i0]'(by omega))).set (p + 3 + i0)
                                              (ar[p + 3]'(by omega))) p = sz :=
                                            ((hno0' p (hperm_p.1 ▸ hp_ref)).2.1.trans
                                              (hno_p' p (hperm_p.1 ▸ hp_ref)).2.1.symm).trans hsz_eq
                                          have hsw0_idx : (ar.set (p + 3)
                                              (ar[p + 3 + i0]'(by omega))).set (p + 3 + i0)
                                              (ar[p + 3]'(by omega)) =
                                              (ar.set (p + 3) (ar[p + i0 + 3]'(by omega))).set
                                                (p + i0 + 3) (ar[p + 3]'(by omega)) := by
                                            simp only [show p + 3 + i0 = p + i0 + 3 by omega]
                                          rw [hsw0_idx] at har0' hp_ref0' hinv0' hw0'
                                          rw [hsw0_idx] at hperm0' hno0' hsz0' hsrch0' hwok0'
                                          refine ⟨_, har0', hp_ref0', hinv0', hw0', hperm0',
                                            hno0', hsz0', hsrch0', hwok0', ?_⟩
                                          framecalc
                                      · ftactic =>
                                          exact ⟨ar, har_l, hp_ref, hinv_p, hw_p, hperm_p,
                                            hno_p, hsz_eq, hsrch_p, hwok_p, hmp⟩
                              · ftactic =>
                                  exact ⟨ar, har_l, hp_ref, hinv_p, hw_p, hperm_p,
                                    hno_p, hsz_eq, hsrch_p, hwok_p, hmp⟩
          · ftactic =>
              have hp_eq : p = h.arena_len.toNat := by bv_omega
              subst hp_eq
              exact hQ' true ar wvec wstk wsort wl wu h.oom _ hbm
                (rewatch_arrLensOk_upd hlen har_l hwv_l hwl_l hws_l) hinv_p hw_p hperm_p
                (fun r hr => ⟨(hno_p r hr).1, (hno_p r hr).2.1⟩)
                (by simpa [rw_hdr_arena_len'] using hsrch_p)
                (fun _ l hl => by
                  rw [rw_hdr_arena_len', rw_hdr_cur_vars, rw_hdr_oom]
                  exact hwok_p l hl)
                (fun h => by contradiction) (fun _ => rfl) (rewatchMem_to_arrSet hmp)

end LeanQbe.T.Examples.Kissat.Proofs.Collect
