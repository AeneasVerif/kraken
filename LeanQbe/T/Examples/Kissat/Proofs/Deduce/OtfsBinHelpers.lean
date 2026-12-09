/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_binary_on_the_fly_strengthen
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_dec_clause_count
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Src.Deduce
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Helper Lemmas & Tail WP for `kissat_binary_on_the_fly_strengthen`
(`Proofs.Deduce.OtfsBinHelpers`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Deduce
open LeanQbe.T.Examples.Kissat.Src.Deduce
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. `ArrSet` Carves & Pure `BitVec` / Watch / Literal Helpers -/

public theorem otfsBin_arrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h otfsBinArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆
        array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i32) h.wsort vs.wsort ⋆
        array (t := i32) h.glue_used vs.glue_used) := by
  simp only [otfsBinArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

public theorem otfsBin_carve_defrag (h : FullHdr) (vs : ArrVals) :
    ArrSet h otfsBinArrs vs =
      (ArrSet h defragArrs vs ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.glue_used vs.glue_used) := by
  have hc := ArrSet.carve (h := h) (as := otfsBinArrs) (vs := vs) defragArrs
    defragArrs_sub_otfsBin otfsBinArrs_nodup defragArrs_nodup
  rw [hc]
  have hrest : otfsBinArrs.filter (· ∉ defragArrs) = [.arena, .level, .flags, .glue_used] := by
    decide
  rw [hrest]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

public theorem otfsBin_carve_unwatch (h : FullHdr) (vs : ArrVals) :
    ArrSet h otfsBinArrs vs =
      (ArrSet h unwatchArrs vs ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i32) h.level vs.level ⋆ array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.wsort vs.wsort ⋆ array (t := i32) h.glue_used vs.glue_used) := by
  have hc := ArrSet.carve (h := h) (as := otfsBinArrs) (vs := vs) unwatchArrs
    unwatchArrs_sub_otfsBin otfsBinArrs_nodup unwatchArrs_nodup
  rw [hc]
  have hrest : otfsBinArrs.filter (· ∉ unwatchArrs) =
      [.arena, .level, .flags, .wsort, .glue_used] := by
    decide
  rw [hrest]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

public theorem otfsBin_carve_arena (h : FullHdr) (vs : ArrVals) :
    ArrSet h otfsBinArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆
        array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort ⋆
        array (t := i32) h.glue_used vs.glue_used) :=
  otfsBin_arrSet_eq h vs

public theorem otfsBin_list_idx_congr {α : Type _} {xs : List α} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (h : i = j) :
    xs[i]'hi = xs[j]'hj := by
  subst h; rfl

public theorem otfsBin_bv32_shl1_toNat (x : BitVec 64) (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1#32 : BitVec 32).signExtend 64).toNat = 2 * x.toNat := by
  have hs : (1#32 : BitVec 32).signExtend 64 = 1#64 := by decide
  have h1 : x <<< 1#64 = x <<< (1 : Nat) := by apply BitVec.eq_of_toNat_eq; simp
  rw [hs, h1, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
    Nat.mod_eq_of_lt h]

public theorem otfsBin_bv32_shl1_add1_toNat (x : BitVec 64) (h : 2 * x.toNat + 1 < 2 ^ 64) :
    ((x <<< (1#32 : BitVec 32).signExtend 64) + 1#64).toNat = 2 * x.toNat + 1 := by
  have hs := otfsBin_bv32_shl1_toNat x (by omega)
  rw [BitVec.toNat_add, hs, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

public theorem otfsBin_binMask_props {l : BitVec 32} (hlt : l.toNat < 2 ^ 31 - 1) :
    let b := (l &&& pwLitMask) ||| pwBinFlag
    b ≠ 0xFFFFFFFF#32 ∧ (b &&& pwBinFlag) ≠ 0#32 ∧ (b &&& pwLitMask).toNat = l.toNat := by
  have hl_and : l &&& pwLitMask = l := by
    apply BitVec.eq_of_toNat_eq
    rw [bv32_and_lo31_toNat, Nat.mod_eq_of_lt (by omega)]
  have hb_and : ((l &&& pwLitMask) ||| pwBinFlag) &&& pwLitMask = l := by
    have hbp : (pwBinFlag &&& pwLitMask) = 0#32 := by decide
    have h_dist : ∀ a b c : BitVec 32, (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
      intro a b c; ext i hi
      rw [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_or, BitVec.getElem_and,
        BitVec.getElem_and, Bool.and_or_distrib_right]
    rw [hl_and, h_dist, hbp, BitVec.or_zero, hl_and]
  have h1 : ((l &&& pwLitMask) ||| pwBinFlag) ≠ 0xFFFFFFFF#32 := by
    intro heq
    have hc := congrArg (· &&& pwLitMask) heq
    rw [hb_and, show (0xFFFFFFFF#32 : BitVec 32) &&& pwLitMask = pwLitMask from by decide] at hc
    have ht := congrArg BitVec.toNat hc
    change l.toNat = 2 ^ 31 - 1 at ht
    omega
  have h2 : (((l &&& pwLitMask) ||| pwBinFlag) &&& pwBinFlag) ≠ 0#32 := by
    intro heq
    have h31 : ((((l &&& pwLitMask) ||| pwBinFlag) &&& pwBinFlag)[31]) = (0#32 : BitVec 32)[31] :=
      congrArg (·[31]) heq
    have hpw : pwBinFlag[31] = true := by
      rw [BitVec.getElem_eq_testBit_toNat, show (pwBinFlag : BitVec 32).toNat = 2 ^ 31 from rfl,
        Nat.testBit_two_pow_self]
    rw [BitVec.getElem_and, BitVec.getElem_or, hpw, Bool.or_true, Bool.true_and,
      BitVec.getElem_zero] at h31
    cases h31
  exact ⟨h1, h2, by rw [hb_and]⟩

public theorem otfsBin_watchSlice_tail {F_cur : List (List Nat)} {h : FullHdr}
    {ar wstk : List (BitVec 32)} {lit p len : Nat}
    (hs : SparseWatchSliceOk F_cur h ar wstk lit p len) (hlen : 0 < len) :
    (∃ w0, wstk[p]? = some w0 ∧ (w0 &&& pwBinFlag) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
      (w0 &&& pwLitMask).toNat < 2 * h.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& pwLitMask).toNat]) ∧
      SparseWatchSliceOk F_cur h ar wstk lit (p + 1) (len - 1)) ∨
    (2 ≤ len ∧ ∃ w0 cr, wstk[p]? = some w0 ∧ wstk[p + 1]? = some cr ∧
      (w0 &&& pwBinFlag) = 0#32 ∧ cr.toNat < 0x80000000 ∧
      cr.toNat ∈ arenaClauseRefs h ar ∧
      SparseWatchSliceOk F_cur h ar wstk lit (p + 2) (len - 2)) := by
  cases hs with
  | empty => omega
  | bin hp hflag hne hlt hent hrest =>
    exact Or.inl ⟨_, hp, hflag, hne, hlt, hent, by simpa using hrest⟩
  | large hp hp1 hflag hlt href hrest =>
    exact Or.inr ⟨Nat.le_add_left 2 _, _, _, hp, hp1, hflag, hlt, href, by simpa using hrest⟩

public theorem otfsBin_sz_lits_info {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} {cref : BitVec 32}
    (hok : OtfsBinOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (hng : arenaClauseGarb vs.arena cref.toNat = false) :
    let old_sz := arenaClauseSize vs.arena cref.toNat
    cref.toNat + 3 + old_sz ≤ vs.arena.length ∧
    cref.toNat + 2 < vs.arena.length ∧
    (∀ hbd2 : cref.toNat + 2 < vs.arena.length,
      vs.arena[cref.toNat + 2]'hbd2 = BitVec.ofNat 32 old_sz) ∧
    (∀ j (_hj : j < old_sz) (hbj : cref.toNat + 3 + j < vs.arena.length),
      let ot := vs.arena[cref.toNat + 3 + j]'hbj
      ot.toNat ∈ arenaClauseLits vs.arena cref.toNat ∧ ot.toNat < 2 * h.cur_vars.toNat ∧
      ot ≠ 0xFFFFFFFF#32) := by
  have hwf := hw.arena.refs_wf cref.toNat hcref
  have har_len := hok.arena_len_arr; have har_le := hok.arena_len_le
  have hcv_le := hok.cur_vars_le; have hmv := hok.max_vars_lt; unfold dimacsBound at hmv
  have h2cv_lt : 2 * h.cur_vars.toNat < 2 ^ 31 - 1 := by omega
  refine ⟨by omega, by omega, fun hbd2 => ?_, fun j hj hbj => ?_⟩
  · apply BitVec.eq_of_toNat_eq
    have hlt32 : arenaClauseSize vs.arena cref.toNat < 2 ^ 32 :=
      (vs.arena[cref.toNat + 2]?.getD 0#32).isLt
    rw [bv32_ofNat_toNat hlt32]
    have hg : vs.arena[cref.toNat + 2]? = some (vs.arena[cref.toNat + 2]'hbd2) :=
      List.getElem?_eq_getElem hbd2
    unfold arenaClauseSize; rw [hg, Option.getD_some]
  · have hmem : (vs.arena[cref.toNat + 3 + j]'hbj).toNat ∈
        arenaClauseLits vs.arena cref.toNat := by
      unfold arenaClauseLits
      rw [List.mem_map]
      refine ⟨vs.arena[cref.toNat + 3 + j]'hbj, ?_, rfl⟩
      rw [List.mem_take_iff_getElem]
      refine ⟨j, by simp [List.length_drop]; omega, ?_⟩
      simp [List.getElem_drop]
    have hlt := hw.arena.lits_lt cref.toNat hcref hng _ hmem
    have hne : vs.arena[cref.toNat + 3 + j]'hbj ≠ 0xFFFFFFFF#32 := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      change (vs.arena[cref.toNat + 3 + j]'hbj).toNat = 2 ^ 32 - 1 at ht
      omega
    exact ⟨hmem, hlt, hne⟩

private theorem nodup_map_getElem_inj {α β : Type} (f : α → β) :
    ∀ {xs : List α} {j1 j2 : Nat} (h1 : j1 < xs.length) (h2 : j2 < xs.length),
      (xs.map f).Nodup → f (xs[j1]'h1) = f (xs[j2]'h2) → j1 = j2
  | [], _, _, h1, _, _, _ => by simp at h1
  | _ :: _, 0, 0, _, _, _, _ => rfl
  | _ :: xs, 0, j2 + 1, _, h2, hnd, heq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    exact absurd (List.mem_map.mpr ⟨xs[j2]'(by simpa using h2), List.getElem_mem .., heq.symm⟩)
      hnd.1
  | _ :: xs, j1 + 1, 0, h1, _, hnd, heq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    exact absurd (List.mem_map.mpr ⟨xs[j1]'(by simpa using h1), List.getElem_mem .., heq⟩) hnd.1
  | _ :: xs, j1 + 1, j2 + 1, h1, h2, hnd, heq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    exact congrArg Nat.succ (nodup_map_getElem_inj f (by simpa using h1) (by simpa using h2)
      hnd.2 heq)

public theorem otfsBin_lits_nodup {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} {cref : BitVec 32}
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hsz_lt_ar : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ vs.arena.length) :
    ∀ j1 j2 (h1 : j1 < arenaClauseSize vs.arena cref.toNat)
      (h2 : j2 < arenaClauseSize vs.arena cref.toNat), j1 ≠ j2 →
      vs.arena[cref.toNat + 3 + j1]'(by omega) ≠
      vs.arena[cref.toNat + 3 + j2]'(by omega) := by
  intro j1 j2 h1 h2 hne heq
  have hndc := hw.arena_nodup cref.toNat hcref hng
  let old_sz := arenaClauseSize vs.arena cref.toNat
  let raw := (vs.arena.drop (cref.toNat + 3)).take old_sz
  have hraw_len : raw.length = old_sz := by simp [raw, List.length_take, List.length_drop]; omega
  have hnd_raw : (raw.map fun l : BitVec 32 => l.toNat / 2).Nodup := by
    simpa [arenaClauseLits, raw, List.map_map, Function.comp_def] using hndc
  have hraw_eq : ∀ j (hj : j < old_sz),
      raw[j]'(hraw_len ▸ hj) = vs.arena[cref.toNat + 3 + j]'(by omega) :=
    fun j hj => by simp [raw, List.getElem_take, List.getElem_drop]
  exact hne (nodup_map_getElem_inj (fun l : BitVec 32 => l.toNat / 2)
    (hraw_len ▸ h1) (hraw_len ▸ h2) hnd_raw (by rw [hraw_eq j1 h1, hraw_eq j2 h2, heq]))

private theorem otfsBin_bv32_neq_ff {x : BitVec 32} (h : x.toNat < 2 ^ 31 - 1) :
    x ≠ 0xFFFFFFFF#32 := by
  intro heq; have ht := congrArg BitVec.toNat heq; change x.toNat = 2 ^ 32 - 1 at ht; omega

private theorem otfsBin_list_set_congr {α : Type _} {xs : List α} {i j : Nat} {a b : α}
    (hij : i = j) (hab : a = b) : xs.set i a = xs.set j b := by
  subst hij; subst hab; rfl

public theorem otfsBin_nonactive_on_trail {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut idx_u : Nat} {h : FullHdr} {vs : ArrVals} {cref uip : BitVec 32}
    (hok : OtfsBinOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hiu_cut : idx_u < cut) (hiu_te : idx_u < h.trail_end.toNat)
    (ht_u : (vs.trail[idx_u]?.getD 0#32).toNat = uip.toNat)
    (hr_u : vs.reason[uip.toNat / 2]?.getD 0xFFFFFFFF#32 = cref)
    (hlev_u : (vs.level[uip.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena) :
    ∀ idx < h.trail_end.toNat,
      (idx < min cut idx_u ∨
        (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat <
          h.cur_level.toNat) →
      let rsn := vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& pwBinFlag) = 0#32 → rsn.toNat ≠ cref.toNat := by
  have hwf := hw.arena.refs_wf cref.toNat hcref
  have hac := hok.arena_cap_lt; have hal := hok.arena_len_le
  unfold dimacsBound at hac
  have hcref_lt : cref.toNat < 2 ^ 31 - 1 := by have := hwf.1; omega
  have hcref_ne : cref ≠ 0xFFFFFFFF#32 := otfsBin_bv32_neq_ff hcref_lt
  have hcref_lg : (cref &&& pwBinFlag) = 0#32 :=
    (bv32_lt_highbit_iff cref).mp (by omega)
  have hmem_u : uip.toNat ∈ arenaClauseLits vs.arena cref.toNat := by
    have hm := hw.reason_lit_mem_cut idx_u hiu_cut
    dsimp only at hm; rw [ht_u, hr_u] at hm; exact hm hcref_ne hcref_lg
  intro idx hidx hc rsn hne hlg heq
  have hcheck : (rsn.toNat ∈ arenaClauseRefs h vs.arena ∧
      arenaClauseGarb vs.arena rsn.toNat = false ∧
      ∀ q ∈ arenaClauseLits vs.arena rsn.toNat,
        q = (vs.trail[idx]?.getD 0#32).toNat ∨
        (vs.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs.values[q]?.getD 0#8 = 0xFF#8 ∨
        ∃ m < idx, (vs.trail[m]?.getD 0#32).toNat = q ^^^ 1 ∧
          (vs.level[q / 2]?.getD 0#32).toNat ≤
            (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat) → False := by
    intro ⟨_, _, hl_inv⟩
    rw [heq] at hl_inv
    rcases hl_inv uip.toNat hmem_u with h1 | ⟨_, hff⟩ | ⟨m, hm, hmeq, hle_lvl⟩
    · have hveq : (vs.trail[idx]?.getD 0#32).toNat / 2 =
          (vs.trail[idx_u]?.getD 0#32).toNat / 2 := by rw [← h1, ht_u]
      have hieq := hw.trail_vars_nodup idx idx_u hidx hiu_te hveq
      rcases hc with hlt | hlow
      · omega
      · rw [hieq, ht_u, hlev_u] at hlow; omega
    · have htu_val := hw.trail_vals_true idx_u hiu_te
      rw [ht_u] at htu_val
      rw [htu_val] at hff; cases hff
    · have hm_eq := hw.trail_vars_nodup m idx_u (by omega) hiu_te
        (by rw [hmeq, nat_xor1_div2, ht_u])
      rcases hc with h1 | h2
      · omega
      · rw [hlev_u] at hle_lvl; omega
  rcases hc with hlt | hlow
  · have hri := hw.reason_inv_cut idx (Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)) hne
    dsimp only at hri
    rw [ite_eq_right (fun h => h hlg)] at hri
    exact hcheck hri
  · have hri := hw.reason_inv_below idx hidx hlow hne
    dsimp only at hri
    rw [ite_eq_right (fun h => h hlg)] at hri
    exact hcheck hri

/-! ## 2. Exit, Witness-Update & Shared WP Helpers -/

public theorem otfsBin_hdrPres_upd (h : FullHdr)
    (wl wu nb ag ct cl0 cl1 cr oom oc : BitVec 64) :
    let h' := (((((((((h.set_wlen wl).set_wusable wu).set_num_binary nb).set_arena_garbage
      ag).set_confl_type ct).set_confl_lit0 cl0).set_confl_lit1 cl1).set_confl_ref
      cr).set_oom oom).set_otfs_cnt oc
    OtfsBinHdrPres h h' := by
  cases h; exact ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

public theorem otfsBin_ok_upd {h : FullHdr} {vs : ArrVals}
    (wl wu nb ag ct cl0 cl1 cr oom oc : BitVec 64)
    {ar' wv' ws' wso' : List (BitVec 32)}
    (hok : OtfsBinOk h vs) (hwl : wl.toNat ≤ h.wcap.toNat)
    (har : ar'.length = h.arena_cap.toNat)
    (hwv : wv'.length = 4 * h.max_vars.toNat)
    (hws : ws'.length = h.wcap.toNat)
    (hwso : wso'.length = 2 * h.max_vars.toNat) :
    let h' := (((((((((h.set_wlen wl).set_wusable wu).set_num_binary nb).set_arena_garbage
      ag).set_confl_type ct).set_confl_lit0 cl0).set_confl_lit1 cl1).set_confl_ref
      cr).set_oom oom).set_otfs_cnt oc
    let vs' := { vs with arena := ar', watch_vec := wv', watch_stk := ws', wsort := wso' }
    OtfsBinOk h' vs' := by
  cases h
  exact ⟨⟨hok.max_vars_lt, hok.arena_cap_lt, hok.cur_vars_le, hok.arena_len_le, hok.trail_end_le,
    har⟩, hok.wcap_lt, hwl, hok.level_len, hok.flags_len, hwv, hws, hwso, hok.glue_used_len⟩

public theorem otfsBin_cut_with_watches {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h h' : FullHdr} {vs : ArrVals} {wv' ws' wso' : List (BitVec 32)}
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hte : h'.trail_end = h.trail_end) (hcl : h'.cur_level = h.cur_level)
    (hdm : h'.dense_mode = h.dense_mode) (hinc : h'.inconsistent = h.inconsistent)
    (hwat : SparseWatchesInv F_cur h' vs.arena wv' ws') :
    DeduceCutCoreInvW F0 F_cur cut h'
      { vs with watch_vec := wv', watch_stk := ws', wsort := wso' } := by
  have har_refs : arenaClauseRefs h' vs.arena = arenaClauseRefs h vs.arena := by
    unfold arenaClauseRefs; rw [hal]
  exact
    { ext_sound := by rw [hcv]; exact hw.ext_sound
      inconsistent_sound := fun hne => hw.inconsistent_sound (hinc ▸ hne)
      dense_zero := hdm ▸ hw.dense_zero
      arena :=
        { len_ok := by rw [hal]; exact hw.arena.len_ok
          refs_wf := fun r hr => by rw [har_refs] at hr; rw [hal]; exact hw.arena.refs_wf r hr
          shrk_term := fun r hr hsh => by
            rw [har_refs] at hr; rw [hal]; exact hw.arena.shrk_term r hr hsh
          lits_lt := fun r hr hng => by
            rw [har_refs] at hr; rw [hcv]; exact hw.arena.lits_lt r hr hng
          entails := fun r hr hng => by rw [har_refs] at hr; exact hw.arena.entails r hr hng }
      arena_nodup := fun r hr hng => by rw [har_refs] at hr; exact hw.arena_nodup r hr hng
      watches := hwat
      cur_level_le := by rw [hcl, hte]; exact hw.cur_level_le
      trail_lits_lt := fun i hi => by
        rw [hte] at hi; rw [hcv]; exact hw.trail_lits_lt i hi
      trail_vars_nodup := fun i j hi hj => by
        rw [hte] at hi hj; exact hw.trail_vars_nodup i j hi hj
      vals_domain := fun l hl => by rw [hcv] at hl; exact hw.vals_domain l hl
      vals_neg_iff := fun l hl => by rw [hcv] at hl; exact hw.vals_neg_iff l hl
      trail_vals_true := fun i hi => by rw [hte] at hi; exact hw.trail_vals_true i hi
      vals_pos_on_trail := fun l hl hpos hpl => by
        rw [hcv] at hl; rw [hte]; exact hw.vals_pos_on_trail l hl hpos hpl
      vals_lvl_le := fun l hl hv => by
        rw [hcv] at hl; rw [hcl]; exact hw.vals_lvl_le l hl hv
      dec_earliest := fun i j hi hj => by
        rw [hte] at hi hj; exact hw.dec_earliest i j hi hj
      levels_inhabited := fun L h1 hle => by
        rw [hcl] at hle; rw [hte]; exact hw.levels_inhabited L h1 hle
      vals_level0_sound := fun l hl h0 hl0 => by
        rw [hcv] at hl; exact hw.vals_level0_sound l hl h0 hl0
      trail_pos_inv := fun i hi => by rw [hte] at hi; exact hw.trail_pos_inv i hi
      vals_level0_rsn_none := fun l hl h0 hl0 => by
        rw [hcv] at hl; exact hw.vals_level0_rsn_none l hl h0 hl0
      frame_trail_lt := fun L hL => by
        rw [hcl] at hL; rw [hte]; exact hw.frame_trail_lt L hL
      frame_trail_mono := fun L1 L2 h12 hL2 => by
        rw [hcl] at hL2; exact hw.frame_trail_mono L1 L2 h12 hL2
      frame_trail_before_lt := fun L h1 hL => by
        rw [hcl] at hL; exact hw.frame_trail_before_lt L h1 hL
      reason_inv_below := fun idx hi hlt hne => by
        rw [hte] at hi; rw [hcl] at hlt
        have hr := hw.reason_inv_below idx hi hlt hne
        dsimp only at hr ⊢
        split at hr <;> split
        · rw [hcv]; exact hr
        · rename_i h1 h2; exact absurd h1 h2
        · rename_i h1 h2; exact absurd h2 h1
        · rw [har_refs]; exact hr
      reason_lit_mem_below := fun idx hi hlt hne hlg => by
        rw [hte] at hi; rw [hcl] at hlt; exact hw.reason_lit_mem_below idx hi hlt hne hlg
      cut_le := by rw [hte]; exact hw.cut_le
      reason_inv_cut := fun idx hi hne => by
        have hr := hw.reason_inv_cut idx hi hne
        dsimp only at hr ⊢
        split at hr <;> split
        · rw [hcv]; exact hr
        · rename_i h1 h2; exact absurd h1 h2
        · rename_i h1 h2; exact absurd h2 h1
        · rw [har_refs]; exact hr
      reason_lit_mem_cut := hw.reason_lit_mem_cut }

public theorem otfsBin_oom_exit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut idx_u : Nat} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [.bool]}
    {wl wu : BitVec 64} {wv ws wso : List (BitVec 32)} {cref : BitVec 32} {m' : Mem 64}
    (hiu : idx_u < cut) (hwl : wl.toNat ≤ h.wcap.toNat)
    (hwv : wv.length = 4 * h.max_vars.toNat) (hws : ws.length = h.wcap.toNat)
    (hwso : wso.length = 2 * h.max_vars.toNat)
    (hok : OtfsBinOk h vs)
    (hw_in : DeduceCutCoreInvW F0 F_cur cut ((h.set_wlen wl).set_wusable wu)
      { vs with watch_vec := wv, watch_stk := ws, wsort := wso })
    (hlp_in : SparseWatchLargePairs0 h vs →
      SparseWatchLargePairs0 ((h.set_wlen wl).set_wusable wu)
        { vs with watch_vec := wv, watch_stk := ws, wsort := wso })
    (hm' : (Eq ((((h.set_wlen wl).set_wusable wu).set_oom 1#64).At hp) ⋆
      ArrSet (((h.set_wlen wl).set_wusable wu).set_oom 1#64) otfsBinArrs
        { vs with watch_vec := wv, watch_stk := ws, wsort := wso } ⋆ R) m')
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (arena' wvec' wstk' wsort' : List (BitVec 32))
      (m'' : Mem 64),
      let vs' := { vs with arena := arena', watch_vec := wvec',
                            watch_stk := wstk', wsort := wsort' }
      OtfsBinHdrPres h h' → OtfsBinOk h' vs' →
      DeduceCutCoreInvW F0 F_cur idx_u h' vs' →
      (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h' vs') →
      arenaClauseRefs h' arena' = arenaClauseRefs h vs.arena →
      (∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref.toNat →
        arenaClauseGarb arena' r = arenaClauseGarb vs.arena r) →
      (ok = true → h'.confl_type = 1#64 ∧ DeduceConflictOkCut F_cur idx_u h' vs') →
      (Eq (h'.At hp) ⋆ ArrSet h' otfsBinArrs vs' ⋆ R) m'' → Q (ok, ()) m'') :
    Q (false, ()) m' := by
  let h' := ((h.set_wlen wl).set_wusable wu).set_oom 1#64
  have hpres : OtfsBinHdrPres h h' := by
    cases h; exact ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hok' : OtfsBinOk h' ({ vs with watch_vec := wv, watch_stk := ws, wsort := wso }) := by
    have h0 := otfsBin_ok_upd wl wu h.num_binary h.arena_garbage h.confl_type h.confl_lit0
      h.confl_lit1 h.confl_ref 1#64 h.otfs_cnt hok hwl hok.arena_len_arr hwv hws hwso
    have heq : (((((((((h.set_wlen wl).set_wusable wu).set_num_binary
        h.num_binary).set_arena_garbage h.arena_garbage).set_confl_type
        h.confl_type).set_confl_lit0 h.confl_lit0).set_confl_lit1
        h.confl_lit1).set_confl_ref h.confl_ref).set_oom 1#64).set_otfs_cnt h.otfs_cnt = h' := by
      cases h; rfl
    rwa [heq] at h0
  have hwat' : SparseWatchesInv F_cur h' vs.arena wv ws :=
    { hw_in.watches with
      bounds := fun l hl => hw_in.watches.bounds l (by cases h; exact hl)
      pos_off := fun l hl => hw_in.watches.pos_off l (by cases h; exact hl)
      disjoint := fun l1 l2 h1 h2 =>
        hw_in.watches.disjoint l1 l2 (by cases h; exact h1) (by cases h; exact h2)
      no_sentinel := fun l hl => hw_in.watches.no_sentinel l (by cases h; exact hl)
      slices := fun l hl => sparseWatchSliceOk_mono (by cases h; exact Nat.le_refl _)
        (fun r hr => by unfold arenaClauseRefs at hr ⊢; cases h; exact hr)
        (fun _ _ _ => rfl) (hw_in.watches.slices l (by cases h; exact hl))
      srch_ok := by unfold arenaClauseRefs; cases h; exact hw_in.watches.srch_ok
      large_pairs_ok := fun l hl => by
        have hp0 := hw_in.watches.large_pairs_ok l (by cases h; exact hl)
        have hoom' : h'.oom = 1#64 := by cases h; rfl
        refine ⟨hp0.1, fun pr hmem => ⟨by cases h; exact (hp0.2 pr hmem).1,
          by unfold arenaClauseRefs; cases h; exact (hp0.2 pr hmem).2.1,
          fun ho => absurd (hoom' ▸ ho) (by decide)⟩⟩ }
  have hw' := deduceCutCoreInvW_shrink_cut
    (otfsBin_cut_with_watches (h := (h.set_wlen wl).set_wusable wu) (h' := h')
      (vs := { vs with watch_vec := wv, watch_stk := ws, wsort := wso }) (wso' := wso) hw_in
      (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
      (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) hwat')
    (Nat.le_of_lt hiu)
  exact hQ false h' vs.arena wv ws wso m' hpres hok' hw'
    (fun hlp => SparseWatchLargePairs0.congr (by cases h; rfl) (by cases h; rfl)
      (by cases h; rfl) rfl rfl rfl (hlp_in hlp))
    (by unfold arenaClauseRefs; rw [show h'.arena_len = h.arena_len from by cases h; rfl])
    (fun _ _ _ => rfl) (fun hc => by cases hc) hm'

public theorem otfsBin_push_witness {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut : Nat} {h_in : FullHdr} {vs_in : ArrVals}
    {wl' wu' : BitVec 64} {wv' ws' wso' : List (BitVec 32)}
    {ok : Bool} {lit b : BitVec 32} {ol : Nat}
    (hw_in : DeduceCutCoreInvW F0 F_cur cut h_in vs_in)
    (hlit_lt : lit.toNat < 2 * h_in.cur_vars.toNat)
    (hol_lt : ol < 2 * h_in.cur_vars.toNat)
    (hb_p : b ≠ 0xFFFFFFFF#32 ∧ (b &&& pwBinFlag) ≠ 0#32 ∧ (b &&& pwLitMask).toNat = ol)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat, ol]))
    (hpost : PushWatchPost h_in vs_in.watch_vec vs_in.watch_stk lit b 0#32 1#32 ok
      wl' wv' ws' wso') :
    let h' := (h_in.set_wlen wl').set_wusable wu'
    let vs' := { vs_in with watch_vec := wv', watch_stk := ws', wsort := wso' }
    DeduceCutCoreInvW F0 F_cur cut h' vs' := by
  intro h' vs'
  rcases hpost with ⟨_, _, _, _, hlay', hother, hokt, hokf⟩
  have hcv : h'.cur_vars = h_in.cur_vars := by cases h_in; rfl
  have hal : h'.arena_len = h_in.arena_len := by cases h_in; rfl
  have hlay'' : WatchStackLayout h' wv' ws' := by
    have hb := hlay'.bounds; have hp := hlay'.pos_off; have hd := hlay'.disjoint
    have hn := hlay'.no_sentinel
    have hcv1 : h'.cur_vars = (h_in.set_wlen wl').cur_vars := by cases h_in; rfl
    have hwl1 : h'.wlen = (h_in.set_wlen wl').wlen := by cases h_in; rfl
    exact ⟨fun l hl => by rw [hcv1] at hl; rw [hwl1]; exact hb l hl,
      fun l hl => by rw [hcv1] at hl; exact hp l hl,
      fun l1 l2 h1 h2 => by rw [hcv1] at h1 h2; exact hd l1 l2 h1 h2,
      fun l hl => by rw [hcv1] at hl; exact hn l hl⟩
  have hwat' : SparseWatchesInv F_cur h' vs_in.arena wv' ws' := by
    by_cases hokb : ok = true
    · obtain ⟨_, _, hsz, hpref, hnew, _⟩ := hokt hokb
      exact sparseWatchesInv_push_bin hw_in.watches hcv hal hlay'' hlit_lt
        hb_p.2.1 hb_p.1 (by rw [hb_p.2.2]; exact hol_lt) (by rw [hb_p.2.2]; exact hent)
        hother (by simpa using hsz) hpref hnew
    · have hsame := hokf (Bool.eq_false_iff.mpr hokb) hlit_lt
      exact sparseWatchesInv_of_defrag hw_in.watches hcv hal hlay'' fun l hl =>
        if hle : l = lit.toNat then by subst l; exact hsame else hother l hl hle
  exact otfsBin_cut_with_watches hw_in hcv hal (by cases h_in; rfl) (by cases h_in; rfl)
    (by cases h_in; rfl) (by cases h_in; rfl) hwat'

public theorem otfsBin_push_large0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut : Nat} {h_in : FullHdr} {vs_in : ArrVals}
    {wl' wu' : BitVec 64} {wv' ws' wso' : List (BitVec 32)}
    {ok : Bool} {lit b : BitVec 32}
    (hw_in : DeduceCutCoreInvW F0 F_cur cut h_in vs_in)
    (hlit_lt : lit.toNat < 2 * h_in.cur_vars.toNat)
    (hb_bin : (b &&& pwBinFlag) ≠ 0#32)
    (hpost : PushWatchPost h_in vs_in.watch_vec vs_in.watch_stk lit b 0#32 1#32 ok
      wl' wv' ws' wso') :
    let h' := (h_in.set_wlen wl').set_wusable wu'
    let vs' := { vs_in with watch_vec := wv', watch_stk := ws', wsort := wso' }
    SparseWatchLargePairs0 h_in vs_in → SparseWatchLargePairs0 h' vs' := by
  intro h' vs' hlp
  rcases hpost with ⟨_, _, _, _, _, hother, hokt, hokf⟩
  have hcv : h'.cur_vars = h_in.cur_vars := by cases h_in; rfl
  have hal : h'.arena_len = h_in.arena_len := by cases h_in; rfl
  have hdm : h'.dense_mode = h_in.dense_mode := by cases h_in; rfl
  refine sparseWatchLargePairs0_of_sublist hlp hcv hal hdm rfl fun l hl => ?_
  by_cases hokb : ok = true
  · obtain ⟨_, _, hsz, hpref, hnew, _⟩ := hokt hokb
    by_cases hle : l = lit.toNat
    · subst hle; dsimp only [vs']
      have hsz1 : watchSize wv' lit.toNat = watchSize vs_in.watch_vec lit.toNat + 1 := by
        simpa using hsz
      rw [hsz1]
      have hpre := sparseWatchSliceOk_reloc (by rw [hcv]; exact Nat.le_refl _)
        (fun r hr => by unfold arenaClauseRefs at hr ⊢; rwa [hal]) hpref
        (hw_in.watches.slices lit.toNat hlit_lt)
      have happ := arenaWatchLargePairs_append_bin hpre (by simpa using hnew)
        (by simpa [pwBinFlag] using hb_bin)
      rw [happ, arenaWatchLargePairs_congr_slice hpref]
      exact List.Sublist.refl _
    · obtain ⟨hsz', hk⟩ := hother l hl hle
      dsimp only [vs']; rw [hsz', arenaWatchLargePairs_congr_slice hk]
      exact List.Sublist.refl _
  · have hsame := hokf (Bool.eq_false_iff.mpr hokb) hlit_lt
    by_cases hle : l = lit.toNat
    · subst hle; dsimp only [vs']; rw [hsame.1, arenaWatchLargePairs_congr_slice hsame.2]
      exact List.Sublist.refl _
    · obtain ⟨hsz', hk⟩ := hother l hl hle
      dsimp only [vs']; rw [hsz', arenaWatchLargePairs_congr_slice hk]
      exact List.Sublist.refl _

private theorem otfs_extSet64List_23 (gu : List (BitVec 32)) (val : BitVec 64) :
    (Spec.Limits.extSet64List gu 24 val)[23]? = gu[23]? := by
  simp only [Spec.Limits.extSet64List]
  rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]

public theorem otfsBin_mark_fin {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut idx_u : Nat} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [.bool]}
    {wl4 wu4 nb4 ni5 nr5 gsz : BitVec 64} {fl5 wv4 ws4 wso4 gu5 : List (BitVec 32)}
    {m' : Mem 64} {cref uip f0 f1 : BitVec 32}
    (hok : OtfsBinOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (_hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hiu_cut : idx_u < cut) (hiu_te : idx_u < h.trail_end.toNat)
    (ht_u : (vs.trail[idx_u]?.getD 0#32).toNat = uip.toNat)
    (hr_u : vs.reason[uip.toNat / 2]?.getD 0xFFFFFFFF#32 = cref)
    (hlev_u : (vs.level[uip.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    (hf0_m : f0.toNat ∈ arenaClauseLits vs.arena cref.toNat)
    (hf1_m : f1.toNat ∈ arenaClauseLits vs.arena cref.toNat)
    (hf0_u : f0 ≠ uip) (hf1_u : f1 ≠ uip)
    (hf0_lt : f0.toNat < 2 * h.cur_vars.toNat) (hf1_lt : f1.toNat < 2 * h.cur_vars.toNat)
    (hent_f : (cnfOfClauses F_cur).EntailsClause (cnfClause [f0.toNat, f1.toNat]))
    (hcr0_bd : (cref.setWidth 64).toNat < vs.arena.length)
    (hwl4 : wl4.toNat ≤ h.wcap.toNat)
    (hfl5 : fl5.length = h.max_vars.toNat)
    (hwv4 : wv4.length = 4 * h.max_vars.toNat)
    (hws4 : ws4.length = h.wcap.toNat)
    (hwso4 : wso4.length = 2 * h.max_vars.toNat)
    (hgu5 : gu5.length = 64) (hgu5_23 : gu5[23]? = vs.glue_used[23]?)
    (hw4 : DeduceCutCoreInvW F0 F_cur cut (((h.set_wlen wl4).set_wusable wu4).set_num_binary nb4)
      { vs with watch_vec := wv4, watch_stk := ws4, wsort := wso4 })
    (hlp4 : SparseWatchLargePairs0 h vs →
      SparseWatchLargePairs0 (((h.set_wlen wl4).set_wusable wu4).set_num_binary nb4)
        { vs with watch_vec := wv4, watch_stk := ws4, wsort := wso4 })
    (hm' :
      let h4 := ((((h.set_wlen wl4).set_wusable wu4).set_num_binary nb4).set_num_irred
        ni5).set_num_redundant nr5
      let ar5 := vs.arena.set (cref.setWidth 64).toNat
        (vs.arena[(cref.setWidth 64).toNat]'hcr0_bd ||| phGarb)
      let ag5 := h.arena_garbage + gsz
      let h5 := (((((h4.set_arena_garbage ag5).set_confl_type 1#64).set_confl_lit0
        (f0.setWidth 64)).set_confl_lit1 (f1.setWidth 64)).set_confl_ref
        0xFFFFFFFF#64).set_otfs_cnt (h.otfs_cnt + 1#64)
      let vs5 := { vs with flags := fl5, arena := ar5, watch_vec := wv4,
                            watch_stk := ws4, wsort := wso4, glue_used := gu5 }
      (Eq (h5.At hp) ⋆ ArrSet h5 otfsBinArrs vs5 ⋆ R) m')
    (hQ : ∀ (ok : Bool) (h' : FullHdr)
      (flags' arena' wvec' wstk' wsort' gu' : List (BitVec 32)) (m'' : Mem 64),
      let vs' := { vs with flags := flags', arena := arena', watch_vec := wvec',
                            watch_stk := wstk', wsort := wsort', glue_used := gu' }
      OtfsBinHdrPres h h' → OtfsBinOk h' vs' →
      DeduceCutCoreInvW F0 F_cur idx_u h' vs' →
      (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h' vs') →
      arenaClauseRefs h' arena' = arenaClauseRefs h vs.arena →
      gu'[23]? = vs.glue_used[23]? →
      (∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref.toNat →
        arenaClauseGarb arena' r = arenaClauseGarb vs.arena r) →
      (ok = true → h'.confl_type = 1#64 ∧ DeduceConflictOkCut F_cur idx_u h' vs') →
      (Eq (h'.At hp) ⋆ ArrSet h' otfsBinArrs vs' ⋆ R) m'' → Q (ok, ()) m'') :
    Q (true, ()) m' := by
  let h4 := ((h.set_wlen wl4).set_wusable wu4).set_num_binary nb4
  let vs4 := { vs with watch_vec := wv4, watch_stk := ws4, wsort := wso4 }
  have har_len := hok.arena_len_arr; have har_le := hok.arena_len_le
  have hac := hok.arena_cap_lt; unfold dimacsBound at hac
  have hok4 : OtfsBinOk h4 vs4 := by
    cases h; exact ⟨⟨hok.max_vars_lt, hok.arena_cap_lt, hok.cur_vars_le, hok.arena_len_le,
      hok.trail_end_le, har_len⟩, hok.wcap_lt, hwl4, hok.level_len, hok.flags_len,
      hwv4, hws4, hwso4, hok.glue_used_len⟩
  have hna := otfsBin_nonactive_on_trail hok4 hw4 hiu_cut (by cases h; exact hiu_te)
    ht_u hr_u (by cases h; exact hlev_u)
    (by unfold arenaClauseRefs at hcref ⊢; cases h; exact hcref)
  have hcr_z : (cref.setWidth 64).toNat = cref.toNat := bv32_setWidth64_toNat cref
  have hcr_lt_len : cref.toNat < vs.arena.length := hcr_z ▸ hcr0_bd
  have hd_c : arenaHdr vs.arena cref.toNat = vs.arena[cref.toNat]'hcr_lt_len := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hcr_lt_len, Option.getD_some]
  let ag5 := h.arena_garbage + gsz
  let h4d := (h4.set_num_irred ni5).set_num_redundant nr5
  let h5 := (((((h4d.set_arena_garbage ag5).set_confl_type 1#64).set_confl_lit0
    (f0.setWidth 64)).set_confl_lit1 (f1.setWidth 64)).set_confl_ref
    0xFFFFFFFF#64).set_otfs_cnt (h.otfs_cnt + 1#64)
  let ar5 := vs.arena.set (cref.setWidth 64).toNat
    (vs.arena[(cref.setWidth 64).toNat]'hcr0_bd ||| phGarb)
  have har5_eq : ar5 = vs.arena.set cref.toNat (arenaHdr vs.arena cref.toNat ||| phGarb) := by
    dsimp only [ar5]
    exact otfsBin_list_set_congr hcr_z (congrArg (· ||| phGarb)
      ((otfsBin_list_idx_congr hcr0_bd hcr_lt_len hcr_z).trans hd_c.symm))
  have hmg5 := markGarb_preserves_cutCore (h' := h5)
    (deduceCutCoreInvW_shrink_cut hw4 (Nat.le_of_lt hiu_cut))
    (by dsimp only [vs4, h5, h4d, h4]; cases h; rw [har_len]; exact har_le)
    (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
    (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
    (by unfold arenaClauseRefs at hcref ⊢; cases h; exact hcref)
    (fun idx hidx hc => hna idx hidx (hc.elim
      (fun hlt => Or.inl (Nat.lt_min.mpr ⟨Nat.lt_trans hlt hiu_cut, hlt⟩)) Or.inr))
  dsimp only [vs4] at hmg5
  rw [← har5_eq] at hmg5
  obtain ⟨hw5_0, hrefs5, hpres5⟩ := hmg5
  have hwf := hw.arena.refs_wf cref.toNat hcref
  have hcr_lt : cref.toNat < 2 ^ 31 - 1 := by omega
  have hcref_ne : cref ≠ 0xFFFFFFFF#32 := otfsBin_bv32_neq_ff hcr_lt
  have hcref_lg : (cref &&& pwBinFlag) = 0#32 := (bv32_lt_highbit_iff cref).mp (by omega)
  have hri := hw.reason_inv_cut idx_u hiu_cut
  dsimp only at hri; rw [ht_u, hr_u] at hri
  have hri := hri hcref_ne
  simp only [hcref_lg, ne_eq, not_true_eq_false, ↓reduceIte] at hri
  let vs5 := { vs with flags := fl5, arena := ar5, watch_vec := wv4,
                        watch_stk := ws4, wsort := wso4, glue_used := gu5 }
  have hw5 : DeduceCutCoreInvW F0 F_cur idx_u h5 vs5 :=
    { ext_sound := hw5_0.ext_sound
      inconsistent_sound := hw5_0.inconsistent_sound
      dense_zero := hw5_0.dense_zero
      arena := hw5_0.arena
      arena_nodup := hw5_0.arena_nodup
      watches := hw5_0.watches
      cur_level_le := hw5_0.cur_level_le
      trail_lits_lt := hw5_0.trail_lits_lt
      trail_vars_nodup := hw5_0.trail_vars_nodup
      vals_domain := hw5_0.vals_domain
      vals_neg_iff := hw5_0.vals_neg_iff
      trail_vals_true := hw5_0.trail_vals_true
      vals_pos_on_trail := hw5_0.vals_pos_on_trail
      vals_lvl_le := hw5_0.vals_lvl_le
      dec_earliest := hw5_0.dec_earliest
      levels_inhabited := hw5_0.levels_inhabited
      vals_level0_sound := hw5_0.vals_level0_sound
      trail_pos_inv := hw5_0.trail_pos_inv
      vals_level0_rsn_none := hw5_0.vals_level0_rsn_none
      frame_trail_lt := hw5_0.frame_trail_lt
      frame_trail_mono := hw5_0.frame_trail_mono
      frame_trail_before_lt := hw5_0.frame_trail_before_lt
      reason_inv_below := hw5_0.reason_inv_below
      reason_lit_mem_below := hw5_0.reason_lit_mem_below
      cut_le := hw5_0.cut_le
      reason_inv_cut := hw5_0.reason_inv_cut
      reason_lit_mem_cut := hw5_0.reason_lit_mem_cut }
  have har5_len : ar5.length = h.arena_cap.toNat := by
    dsimp only [ar5]; rw [List.length_set, har_len]
  have hconfl_ok : DeduceConflictOkCut F_cur idx_u h5 vs5 := by
    simp only [DeduceConflictOkCut, DeduceConflictOkW]
    have hct5 : h5.confl_type = 1#64 := by cases h; rfl
    have hcl0_5 : h5.confl_lit0 = f0.setWidth 64 := by cases h; rfl
    have hcl1_5 : h5.confl_lit1 = f1.setWidth 64 := by cases h; rfl
    have hcv5 : h5.cur_vars = h.cur_vars := by cases h; rfl
    have hclv5 : h5.cur_level = h.cur_level := by cases h; rfl
    have hto0 : (f0.setWidth 64).toNat = f0.toNat := bv32_setWidth64_toNat f0
    have hto1 : (f1.setWidth 64).toNat = f1.toNat := bv32_setWidth64_toNat f1
    have hm_ex (f : BitVec 32) (hfm : f.toNat ∈ arenaClauseLits vs.arena cref.toNat)
        (hfu : f ≠ uip) (hflt : f.toNat < 2 * h.cur_vars.toNat) :
        vs.values[f.toNat]?.getD 0#8 = 0xFF#8 ∧
        ((vs.level[f.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat →
          ∃ m < idx_u, (vs.trail[m]?.getD 0#32).toNat = f.toNat ^^^ 1) := by
      have hneq : f.toNat ≠ uip.toNat := fun he => hfu (BitVec.eq_of_toNat_eq he)
      rcases (hri.2.2 f.toNat hfm).resolve_left hneq with ⟨hf0, hfv⟩ | ⟨m0, hm0, hm0_eq, _⟩
      · have hcl_pos : 0 < h.cur_level.toNat := by
          have htu_val := hw.trail_vals_true idx_u hiu_te
          rw [ht_u] at htu_val
          have htu_lt := hw.trail_lits_lt idx_u hiu_te
          rw [ht_u] at htu_lt
          by_cases h0 : h.cur_level.toNat = 0
          · have hlev0 : (vs.level[uip.toNat / 2]?.getD 0#32).toNat = 0 := by omega
            have hrsn := hw.vals_level0_rsn_none uip.toNat htu_lt htu_val hlev0
            rw [hr_u] at hrsn; exact False.elim (hcref_ne hrsn)
          · omega
        exact ⟨hfv, fun hcur => by omega⟩
      · have hm0_val := hw.trail_vals_true m0 (Nat.lt_trans hm0 hiu_te)
        rw [hm0_eq] at hm0_val
        have hfv := (hw.vals_neg_iff f.toNat hflt).mpr hm0_val
        exact ⟨hfv, fun _ => ⟨m0, hm0, hm0_eq⟩⟩
    have p0 := hm_ex f0 hf0_m hf0_u hf0_lt
    have p1 := hm_ex f1 hf1_m hf1_u hf1_lt
    rw [hct5, hcl0_5, hcl1_5, hcv5, hclv5, hto0, hto1]
    simp only [↓reduceIte]
    exact ⟨Or.inl ⟨trivial, hf0_lt, hf1_lt, p0.1, p1.1, hent_f⟩, p0.2, p1.2⟩
  have hpres5_hdr : OtfsBinHdrPres h h5 := by
    cases h; exact ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hok5 : OtfsBinOk h5 vs5 := by
    cases h; exact ⟨⟨hok.max_vars_lt, hok.arena_cap_lt, hok.cur_vars_le, hok.arena_len_le,
      hok.trail_end_le, har5_len⟩, hok.wcap_lt, hwl4, hok.level_len,
      hfl5, hwv4, hws4, hwso4, hgu5⟩
  have hrefs5' : arenaClauseRefs h5 ar5 = arenaClauseRefs h vs.arena := by
    rw [hrefs5]; unfold arenaClauseRefs; rw [show h4.arena_len = h.arena_len from by cases h; rfl]
  have hlp5 : SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h5 vs5 := fun hlp hdm5 l hl => by
    have h4p := hlp4 hlp (by cases h; exact hdm5) l (by cases h; exact hl)
    refine ⟨h4p.1, fun pr hmem => ?_⟩
    have hpr := h4p.2 pr hmem
    have hpr_ref4 : pr.2.toNat ∈ arenaClauseRefs h4 vs.arena := hpr.2.1
    have hpr_ref : pr.2.toNat ∈ arenaClauseRefs h5 ar5 := by
      rw [hrefs5']; unfold arenaClauseRefs at hpr_ref4 ⊢
      rw [show h.arena_len = h4.arena_len from by cases h; rfl]; exact hpr_ref4
    refine ⟨by cases h; exact hpr.1, hpr_ref, fun _ hng_pr => ?_⟩
    dsimp only [vs5] at hng_pr
    have hne_c : pr.2.toNat ≠ cref.toNat := fun heq => by
      have h19 : ((arenaHdr vs.arena cref.toNat ||| phGarb) &&& 0x00080000#32) ≠ 0#32 :=
        (bv32_or_garb_bits (arenaHdr vs.arena cref.toNat)).1
      have har5_c : ar5[pr.2.toNat]?.getD 0#32 = arenaHdr vs.arena cref.toNat ||| phGarb := by
        rw [har5_eq, heq, List.getElem?_set_self hcr_lt_len, Option.getD_some]
      rw [har5_c] at hng_pr; simp only [bne_eq_false_iff_eq] at hng_pr
      exact absurd hng_pr h19
    obtain ⟨hsz_pr, hlits_pr, hgb_pr⟩ := hpres5 pr.2.toNat hpr_ref4
    have hgb_vs : arenaClauseGarb vs.arena pr.2.toNat = false := by
      have h1 := hgb_pr hne_c
      unfold arenaClauseGarb arenaHdr at h1 ⊢
      exact h1.symm.trans hng_pr
    have hwf_pr := hw4.arena.refs_wf pr.2.toNat hpr_ref4
    have hwf_5 := hw5.arena.refs_wf pr.2.toNat hpr_ref
    dsimp only [vs4, vs5] at hwf_pr hwf_5 hlits_pr hsz_pr
    have hal4 :
        (((h.set_wlen wl4).set_wusable wu4).set_num_binary nb4).arena_len = h.arena_len := by
      cases h; rfl
    have hal5 : h5.arena_len = h.arena_len := by cases h; rfl
    rw [hal4] at hwf_pr
    rw [hal5] at hwf_5
    have hget_lit : ∀ k < 2, (ar5[pr.2.toNat + 3 + k]?.getD 0#32).toNat =
        (vs.arena[pr.2.toNat + 3 + k]?.getD 0#32).toNat := fun k hk => by
      have hlen_a : pr.2.toNat + 3 + k < vs.arena.length := by
        have := hwf_pr.2.1; have := hwf_pr.2.2.1; have := hwf_pr.2.2.2.1; omega
      have hlen_5 : pr.2.toNat + 3 + k < ar5.length := by
        have : ar5.length = vs.arena.length := by rw [har5_eq, List.length_set]
        have := hwf_5.2.1; have := hwf_5.2.2.1; have := hwf_5.2.2.2.1; omega
      have hk_sz : k < arenaClauseSize vs.arena pr.2.toNat := by have := hwf_pr.2.1; omega
      have hk_sz5 : k < arenaClauseSize ar5 pr.2.toNat := by rw [hsz_pr]; exact hk_sz
      have hcong := congrArg (·[k]?) hlits_pr
      unfold arenaClauseLits at hcong
      rw [List.getElem?_map, List.getElem?_take_of_lt hk_sz5, List.getElem?_drop,
        List.getElem?_map, List.getElem?_take_of_lt hk_sz, List.getElem?_drop,
        List.getElem?_eq_getElem hlen_5, List.getElem?_eq_getElem hlen_a] at hcong
      simp only [Option.map_some, Option.some.injEq] at hcong
      rw [List.getElem?_eq_getElem hlen_5, List.getElem?_eq_getElem hlen_a,
        Option.getD_some, Option.getD_some]
      exact hcong
    have he0 := hget_lit 0 (by omega); simp only [Nat.add_zero] at he0
    have he1 := hget_lit 1 (by omega)
    rw [show pr.2.toNat + 3 + 1 = pr.2.toNat + 4 by omega] at he1
    change (ar5[pr.2.toNat + 3]?.getD 0#32).toNat = l ∨
      (ar5[pr.2.toNat + 4]?.getD 0#32).toNat = l
    rw [he0, he1]
    exact hpr.2.2 rfl hgb_vs
  exact hQ true h5 fl5 ar5 wv4 ws4 wso4 gu5 m' hpres5_hdr hok5 hw5 hlp5 hrefs5' hgu5_23
    (fun r hr hne => (hpres5 r (by
      unfold arenaClauseRefs at hr ⊢
      rw [show h4.arena_len = h.arena_len from by cases h; rfl]; exact hr)).2.2 hne)
    (fun _ => ⟨by cases h; rfl, hconfl_ok⟩) hm'

public theorem otfsBin_wstack_ensure2_ret_false_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {Jd : Cont []}
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    (hok : OtfsBinOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h otfsBinArrs vs ⋆ R) m)
    (hOom : ∀ (wl_i wu_i : BitVec 64) (wv_i ws_i wso_i : List (BitVec 32)) (ml_o : Mem 64),
      let h_o := ((h.set_wlen wl_i).set_wusable wu_i).set_oom 1#64
      let vs_i := { vs with watch_vec := wv_i, watch_stk := ws_i, wsort := wso_i }
      wl_i.toNat ≤ h.wcap.toNat → wv_i.length = 4 * h.max_vars.toNat →
      ws_i.length = h.wcap.toNat → wso_i.length = 2 * h.max_vars.toNat →
      DeduceCutCoreInvW F0 F_cur cut ((h.set_wlen wl_i).set_wusable wu_i) vs_i →
      (SparseWatchLargePairs0 h vs →
        SparseWatchLargePairs0 ((h.set_wlen wl_i).set_wusable wu_i) vs_i) →
      (Eq (h_o.At hp) ⋆ ArrSet h_o otfsBinArrs vs_i ⋆ R) ml_o →
      Q (false, ()) ml_o)
    (hJd : ∀ xs ml_d,
      (∃ (wl_d wu_d : BitVec 64) (wv_d ws_d wso_d : List (BitVec 32)),
        let h_d := (h.set_wlen wl_d).set_wusable wu_d
        let vs_d := { vs with watch_vec := wv_d, watch_stk := ws_d, wsort := wso_d }
        wl_d.toNat ≤ h.wcap.toNat ∧ wv_d.length = 4 * h.max_vars.toNat ∧
        ws_d.length = h.wcap.toNat ∧ wso_d.length = 2 * h.max_vars.toNat ∧
        DeduceCutCoreInvW F0 F_cur cut h_d vs_d ∧
        (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h_d vs_d) ∧
        (Eq (h_d.At hp) ⋆ ArrSet h_d otfsBinArrs vs_d ⋆ R) ml_d) →
      Jd xs ml_d) :
    wp Γ Q X
      (Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 40, ())) fun p_19 =>
       Expr.load i64 (Arg.var p_19.fst) fun ld =>
       Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 56, ())) fun p_20 =>
       Expr.load i64 (Arg.var p_20.fst) fun ld_5 =>
       Expr.let_ (Op.mk (.sub i64) (Arg.var ld, Arg.var ld_5, ())) fun p_21 =>
       Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var p_21.fst, Arg.imm 2, ())) fun p_22 =>
       Expr.jnz (Arg.var p_22.fst)
         (Expr.group (fun (_ : Tup Cont [[]]) =>
             Blocks.cons (fun (_ : Tup Val []) =>
               Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 40, ())) fun p_24 =>
               Expr.load i64 (Arg.var p_24.fst) fun ld =>
               Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 56, ())) fun p_25 =>
               Expr.load i64 (Arg.var p_25.fst) fun ld_6 =>
               Expr.let_ (Op.mk (.sub i64) (Arg.var ld, Arg.var ld_6, ())) fun p_26 =>
               Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl)
                 (Arg.var p_26.fst, Arg.imm 2, ())) fun p_27 =>
               Expr.jnz (Arg.var p_27.fst)
                 (Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 760, ())) fun p =>
                  Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst)
                    (Expr.ret (Arg.imm false, ())))
                 (Expr.jump Jd ())) Blocks.nil)
           fun Js =>
           Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 464, ())) fun p_23 =>
           Expr.load i64 (Arg.var p_23.fst) fun ld =>
           Expr.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p_24 =>
           Expr.jnz (Arg.var p_24.fst)
             (Expr.call (rs := [.bool]) (as := [i64]) (bs := [])
               "kissat_defrag_vectors" (Arg.var hp, ()) fun (_ : Tup Val []) =>
               Expr.jump Js.fst ())
             (Expr.jump Js.fst ()))
         (Expr.jump Jd ())) m := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_join_group (ts := []) (fun () ml_i =>
          ∃ (wl_i wu_i : BitVec 64) (wv_i ws_i wso_i : List (BitVec 32)),
            let h_i := (h.set_wlen wl_i).set_wusable wu_i
            let vs_i := { vs with watch_vec := wv_i, watch_stk := ws_i, wsort := wso_i }
            wl_i.toNat ≤ h.wcap.toNat ∧ wv_i.length = 4 * h.max_vars.toNat ∧
            ws_i.length = h.wcap.toNat ∧ wso_i.length = 2 * h.max_vars.toNat ∧
            DeduceCutCoreInvW F0 F_cur cut h_i vs_i ∧
            (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h_i vs_i) ∧
            (Eq (h_i.At hp) ⋆ ArrSet h_i otfsBinArrs vs_i ⋆ R) ml_i) ?_ ?_
        · rintro _ ⟨⟩ ml_i ⟨wl_i, wu_i, wv_i, ws_i, wso_i, hwl_i, hwv_i, hws_i, hwso_i, hw_i,
            hlp_i, hm_i⟩
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine hOom wl_i wu_i wv_i ws_i wso_i _ hwl_i hwv_i hws_i hwso_i hw_i hlp_i ?_
                have hset_eq : ArrSet (((h.set_wlen wl_i).set_wusable wu_i).set_oom 1#64)
                    otfsBinArrs { vs with watch_vec := wv_i, watch_stk := ws_i, wsort := wso_i } =
                    ArrSet ((h.set_wlen wl_i).set_wusable wu_i) otfsBinArrs
                      { vs with watch_vec := wv_i, watch_stk := ws_i, wsort := wso_i } := by
                  cases h; rfl
                rw [hset_eq]
                framecalc
            · ftactic =>
                exact ⟨wl_i, wu_i, wv_i, ws_i, wso_i, hwl_i, hwv_i, hws_i, hwso_i, hw_i, hlp_i,
                  hm_i⟩
        · intro _ hJi
          sym =>
            fsteps_nogrp
            · ftactic =>
                rw [otfsBin_carve_defrag, sep_assoc, sep_assoc, sep_assoc, sep_assoc] at hm
                refine wp_call_of_spec _ _ (hDefrag _ _ _ _ ⟨h, vs,
                  (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆
                    array (t := i32) h.flags vs.flags ⋆
                    array (t := i32) h.glue_used vs.glue_used ⋆ R),
                  hok.max_vars_lt, hok.wcap_lt, hok.cur_vars_le, hok.wlen_le, hok.watch_vec_len,
                  hok.watch_stk_len, hok.wsort_len, SparseWatchesInv.layout hw.watches,
                  (by dsimp only [Arg.val]; framecalc),
                  fun wl_i wv_i ws_i wso_i m_i hwl_i _ hwv_i hws_i hwso_i hlay_i hslices
                      hm_i => ?_⟩)
                dsimp only [Arg.val] at hm_i
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    have hwat_i := sparseWatchesInv_of_defrag hw.watches (by cases h; rfl)
                      (by cases h; rfl) hlay_i hslices
                    have hw_i := otfsBin_cut_with_watches (h := h)
                      (h' := (h.set_wlen wl_i).set_wusable 0#64) (wso' := wso_i) hw
                      (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
                      (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) hwat_i
                    have hlp_i : SparseWatchLargePairs0 h vs →
                        SparseWatchLargePairs0 ((h.set_wlen wl_i).set_wusable 0#64)
                          { vs with watch_vec := wv_i, watch_stk := ws_i, wsort := wso_i } :=
                      fun hlp => sparseWatchLargePairs0_of_sublist hlp (by cases h; rfl)
                        (by cases h; rfl) (by cases h; rfl) rfl fun l hl => by
                          obtain ⟨hsz, hk⟩ := hslices l hl
                          dsimp only; rw [hsz, arenaWatchLargePairs_congr_slice hk]
                          exact List.Sublist.refl _
                    refine ⟨wl_i, 0#64, wv_i, ws_i, wso_i, hwl_i, hwv_i, hws_i, hwso_i, hw_i, hlp_i,
                      ?_⟩
                    have h_al : ((h.set_wlen wl_i).set_wusable 0#64).arena = h.arena ∧
                        ((h.set_wlen wl_i).set_wusable 0#64).level = h.level ∧
                        ((h.set_wlen wl_i).set_wusable 0#64).flags = h.flags ∧
                        ((h.set_wlen wl_i).set_wusable 0#64).glue_used = h.glue_used := by
                      cases h; exact ⟨rfl, rfl, rfl, rfl⟩
                    rw [otfsBin_carve_defrag, h_al.1, h_al.2.1, h_al.2.2.1, h_al.2.2.2]
                    framecalc
            · ftactic =>
                exact ⟨h.wlen, h.wusable, vs.watch_vec, vs.watch_stk, vs.wsort,
                  hok.wlen_le, hok.watch_vec_len, hok.watch_stk_len, hok.wsort_len, hw,
                  fun hlp => hlp, hm⟩
    · ftactic =>
        exact ⟨h.wlen, h.wusable, vs.watch_vec, vs.watch_stk, vs.wsort,
          hok.wlen_le, hok.watch_vec_len, hok.watch_stk_len, hok.wsort_len, hw,
          fun hlp => hlp, hm⟩

private theorem otfsBin_decClauseCountHdr_eq (h : FullHdr) (hdr_bot : BitVec 32) :
    ∃ ni nr : BitVec 64, decClauseCountHdr h hdr_bot =
      (h.set_num_irred ni).set_num_redundant nr := by
  unfold decClauseCountHdr
  split
  · exact ⟨h.num_irred, h.num_redundant, by cases h; rfl⟩
  · split
    · split
      · exact ⟨h.num_irred, h.num_redundant - 1#64, by cases h; rfl⟩
      · exact ⟨h.num_irred, h.num_redundant, by cases h; rfl⟩
    · split
      · exact ⟨h.num_irred - 1#64, h.num_redundant, by cases h; rfl⟩
      · exact ⟨h.num_irred, h.num_redundant, by cases h; rfl⟩

private theorem otfsBin_tail_hdr_fields (h h4 : FullHdr) (vs : ArrVals)
    (ni5 nr5 : BitVec 64) (f0 f1 : BitVec 32) (gsz : BitVec 64)
    (fl_c ar_x wv4 ws4 wso2 gu_c : List (BitVec 32))
    (h_ar : h4.arena = h.arena) (h_lv : h4.level = h.level) (h_fl : h4.flags = h.flags)
    (h_ws : h4.wsort = h.wsort) (h_gu : h4.glue_used = h.glue_used) :
    let h5 := (((((((h4.set_num_irred ni5).set_num_redundant nr5).set_arena_garbage
      (h.arena_garbage + gsz)).set_confl_type
      1#64).set_confl_lit0 (BitVec.setWidth 64 f0)).set_confl_lit1
      (BitVec.setWidth 64 f1)).set_confl_ref 0xFFFFFFFF#64).set_otfs_cnt
      (h.otfs_cnt + 1#64)
    h5.arena = h.arena ∧ h5.level = h.level ∧ h5.flags = h.flags ∧
    h5.wsort = h.wsort ∧ h5.glue_used = h.glue_used ∧
    ArrSet h5 unwatchArrs
      { vs with
        flags := fl_c, arena := ar_x, watch_vec := wv4, watch_stk := ws4,
        wsort := wso2, glue_used := gu_c } =
      ArrSet h4 unwatchArrs { vs with watch_vec := wv4, watch_stk := ws4, wsort := wso2 } := by
  refine ⟨by cases h4; exact h_ar, by cases h4; exact h_lv, by cases h4; exact h_fl,
    by cases h4; exact h_ws, by cases h4; exact h_gu, by cases h4; rfl⟩

public theorem otfsBin_tail_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx_u : Nat}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {wl2 wu2 nb2 : BitVec 64} {wv2 ws2 wso2 : List (BitVec 32)}
    {cref uip f0 f1 : BitVec 32} {m2 : Mem 64}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hUnw : Γ.Has "kissat_unwatch_large" unwatchLargeSpec)
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (hok : OtfsBinOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcref : cref.toNat ∈ arenaClauseRefs h vs.arena)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (huip_lt : uip.toNat < 2 * h.cur_vars.toNat)
    (hiu_cut : idx_u < cut) (hiu_te : idx_u < h.trail_end.toNat)
    (ht_u : (vs.trail[idx_u]?.getD 0#32).toNat = uip.toNat)
    (hr_u : vs.reason[uip.toNat / 2]?.getD 0xFFFFFFFF#32 = cref)
    (hlev_u : (vs.level[uip.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    (hf0_m : f0.toNat ∈ arenaClauseLits vs.arena cref.toNat)
    (hf1_m : f1.toNat ∈ arenaClauseLits vs.arena cref.toNat)
    (hf0_u : f0 ≠ uip) (hf1_u : f1 ≠ uip)
    (hf0_lt : f0.toNat < 2 * h.cur_vars.toNat) (hf1_lt : f1.toNat < 2 * h.cur_vars.toNat)
    (hent_f : (cnfOfClauses F_cur).EntailsClause (cnfClause [f0.toNat, f1.toNat]))
    (hwl2 : wl2.toNat ≤ h.wcap.toNat)
    (hwv2 : wv2.length = 4 * h.max_vars.toNat)
    (hws2 : ws2.length = h.wcap.toNat)
    (hwso2 : wso2.length = 2 * h.max_vars.toNat)
    (hw2 : DeduceCutCoreInvW F0 F_cur cut (((h.set_wlen wl2).set_wusable wu2).set_num_binary nb2)
      { vs with watch_vec := wv2, watch_stk := ws2, wsort := wso2 })
    (hlp2 : SparseWatchLargePairs0 h vs →
      SparseWatchLargePairs0 (((h.set_wlen wl2).set_wusable wu2).set_num_binary nb2)
        { vs with watch_vec := wv2, watch_stk := ws2, wsort := wso2 })
    (hm2 :
      let h2 := ((h.set_wlen wl2).set_wusable wu2).set_num_binary nb2
      let vs2 := { vs with watch_vec := wv2, watch_stk := ws2, wsort := wso2 }
      (Eq (h2.At hp) ⋆ ArrSet h2 otfsBinArrs vs2 ⋆ R) m2)
    (hQ : ∀ (ok : Bool) (h' : FullHdr)
      (flags' arena' wvec' wstk' wsort' gu' : List (BitVec 32)) (m'' : Mem 64),
      let vs' := { vs with flags := flags', arena := arena', watch_vec := wvec',
                            watch_stk := wstk', wsort := wsort', glue_used := gu' }
      OtfsBinHdrPres h h' → OtfsBinOk h' vs' →
      DeduceCutCoreInvW F0 F_cur idx_u h' vs' →
      (SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h' vs') →
      arenaClauseRefs h' arena' = arenaClauseRefs h vs.arena →
      gu'[23]? = vs.glue_used[23]? →
      (∀ r ∈ arenaClauseRefs h vs.arena, r ≠ cref.toNat →
        arenaClauseGarb arena' r = arenaClauseGarb vs.arena r) →
      (ok = true → h'.confl_type = 1#64 ∧ DeduceConflictOkCut F_cur idx_u h' vs') →
      (Eq (h'.At hp) ⋆ ArrSet h' otfsBinArrs vs' ⋆ R) m'' → Q (ok, ()) m'') :
    wp Γ Q X
      (.let_ (Op.mk (.zext 32 64) (Arg.var cref, ())) fun p_h0 =>
       .let_ (Op.mk (.mul i64) (Arg.var p_h0.fst, Arg.imm 4, ())) fun p_h1 =>
       .let_ (Op.mk (.add i64) (Arg.var h.arena, Arg.var p_h1.fst, ())) fun p_h2 =>
       .load i32 (Arg.var p_h2.fst) fun ld_hdr =>
       .let_ (Op.mk (.zext 32 64) (Arg.var cref, ())) fun p_44 =>
       .let_ (Op.mk (.add i64) (Arg.var p_44.fst, Arg.imm 3, ())) fun p_45 =>
       .let_ (Op.mk (.mul i64) (Arg.var p_45.fst, Arg.imm 4, ())) fun p_46 =>
       .let_ (Op.mk (.add i64) (Arg.var h.arena, Arg.var p_46.fst, ())) fun p_47 =>
       .load i32 (Arg.var p_47.fst) fun ld_9 =>
       .call (as := [i64, i32, i32]) (bs := []) "kissat_unwatch_large"
         (Arg.var hp, Arg.var ld_9, Arg.var cref, ()) fun _ =>
       .let_ (Op.mk (.zext 32 64) (Arg.var cref, ())) fun p_49 =>
       .let_ (Op.mk (.add i64) (Arg.var p_49.fst, Arg.imm 4, ())) fun p_50 =>
       .let_ (Op.mk (.mul i64) (Arg.var p_50.fst, Arg.imm 4, ())) fun p_51 =>
       .let_ (Op.mk (.add i64) (Arg.var h.arena, Arg.var p_51.fst, ())) fun p_52 =>
       .load i32 (Arg.var p_52.fst) fun ld_10 =>
       .call (as := [i64, i32, i32]) (bs := []) "kissat_unwatch_large"
         (Arg.var hp, Arg.var ld_10, Arg.var cref, ()) fun _ =>
       .let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 800, ())) fun p_fl =>
       .load i64 (Arg.var p_fl.fst) fun ld_flp =>
       .group (sig := [[]])
         (fun _Js =>
           Blocks.cons
             (fun _ =>
               .call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
                 (Arg.var hp, Arg.var f0, ()) fun _ =>
               .call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
                 (Arg.var hp, Arg.var f1, ()) fun _ =>
               .call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
                 (Arg.var hp, Arg.var cref, ()) fun p_54 =>
               .let_ (Op.mk (.zext 32 64) (Arg.var p_54.fst, ())) fun p_55 =>
               .let_ (Op.mk (.zext 32 64) (Arg.var cref, ())) fun p_56 =>
               .let_ (Op.mk (.sub i64) (Arg.var p_55.fst, Arg.var p_56.fst, ())) fun p_57 =>
               .call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
                 (Arg.var hp, Arg.var ld_hdr, ()) fun _ =>
               .let_ (Op.mk (.zext 32 64) (Arg.var cref, ())) fun p_58 =>
               .let_ (Op.mk (.mul i64) (Arg.var p_58.fst, Arg.imm 4, ())) fun p_59 =>
               .let_ (Op.mk (.add i64) (Arg.var h.arena, Arg.var p_59.fst, ())) fun p_60 =>
               .let_ (Op.mk (.or i32) (Arg.var ld_hdr, Arg.imm 524288#32, ())) fun p_64 =>
               .store (Arg.var p_64.fst) (Arg.var p_60.fst)
               (.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 472, ())) fun p_65 =>
                .load i64 (Arg.var p_65.fst) fun ld =>
                .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var p_57.fst, ())) fun p_66 =>
                .let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 472, ())) fun p_67 =>
                .store (Arg.var p_66.fst) (Arg.var p_67.fst)
                (.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 528, ())) fun p_68 =>
                 .store (Arg.imm (t := i64) 1#64) (Arg.var p_68.fst)
                 (.let_ (Op.mk (.zext 32 64) (Arg.var f0, ())) fun p_69 =>
                  .let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 536, ())) fun p_70 =>
                  .store (Arg.var p_69.fst) (Arg.var p_70.fst)
                  (.let_ (Op.mk (.zext 32 64) (Arg.var f1, ())) fun p_71 =>
                   .let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 544, ())) fun p_72 =>
                   .store (Arg.var p_71.fst) (Arg.var p_72.fst)
                   (.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 176, ())) fun p_73 =>
                    .store (Arg.imm (t := i64) 0xFFFFFFFF#64) (Arg.var p_73.fst)
                    (.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 960, ())) fun p_74 =>
                     .load i64 (Arg.var p_74.fst) fun ld =>
                     .let_ (Op.mk (.add i64) (Arg.var ld, Arg.imm 1#64, ())) fun p_75 =>
                     .let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 960, ())) fun p =>
                     .store (Arg.var p_75.fst) (Arg.var p.fst)
                     (.ret (Arg.imm true, ())))))))))
             Blocks.nil)
         fun Js =>
         .let_ (Op.mk (.and i32) (Arg.var ld_hdr, Arg.imm 4194304#32, ())) fun p_r0 =>
         .let_ (Op.mk (.cmp .eq i32 .bool) (Arg.var p_r0.fst, Arg.imm 0#32, ())) fun p_r1 =>
         .jnz (Arg.var p_r1.fst)
           (.let_ (Op.mk (.lshr i32) (Arg.var uip, Arg.imm 1#32, ())) fun p_u0 =>
            .let_ (Op.mk (.zext 32 64) (Arg.var p_u0.fst, ())) fun p_u1 =>
            .let_ (Op.mk (.mul i64) (Arg.var p_u1.fst, Arg.imm 4, ())) fun p_u2 =>
            .let_ (Op.mk (.add i64) (Arg.var ld_flp, Arg.var p_u2.fst, ())) fun p_dst =>
            .let_ (Op.mk (.lshr i32) (Arg.var uip, Arg.imm 1#32, ())) fun p_v0 =>
            .let_ (Op.mk (.zext 32 64) (Arg.var p_v0.fst, ())) fun p_v1 =>
            .let_ (Op.mk (.mul i64) (Arg.var p_v1.fst, Arg.imm 4, ())) fun p_v2 =>
            .let_ (Op.mk (.add i64) (Arg.var ld_flp, Arg.var p_v2.fst, ())) fun p_src =>
            .load i32 (Arg.var p_src.fst) fun ld_fl =>
            .let_ (Op.mk (.or i32) (Arg.var ld_fl, Arg.imm 16#32, ())) fun p_or =>
            .store (Arg.var p_or.fst) (Arg.var p_dst.fst)
            (.jump Js.fst ()))
           (.jump Js.fst ())) m2 := by
  have hwf := hw.arena.refs_wf cref.toNat hcref
  have har_len := hok.arena_len_arr; have har_le := hok.arena_len_le
  have hac := hok.arena_cap_lt; have hmv := hok.max_vars_lt
  unfold dimacsBound at hac hmv
  have hcv_le := hok.cur_vars_le; have hfl_len := hok.flags_len
  let h2 := ((h.set_wlen wl2).set_wusable wu2).set_num_binary nb2
  let vs2 := { vs with watch_vec := wv2, watch_stk := ws2, wsort := wso2 }
  have hcr_z : (cref.setWidth 64).toNat = cref.toNat := bv32_setWidth64_toNat cref
  have hcr0_bd : (cref.setWidth 64).toNat < vs.arena.length := by rw [hcr_z, har_len]; omega
  have hcr0_mul4 : (cref.setWidth 64 * 4#64).toNat / 4 = (cref.setWidth 64).toNat := by
    rw [BitVec.toNat_mul, hcr_z, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hcr3_bd : ((cref.setWidth 64 + 3#64) * 4#64).toNat / 4 < vs.arena.length := by
    rw [BitVec.toNat_mul, BitVec.toNat_add, hcr_z,
      show (3#64 : BitVec 64).toNat = 3 from rfl,
      show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have huip_half : (uip >>> 1#32).toNat = uip.toNat / 2 := by
    have h1 : uip >>> 1#32 = uip >>> (1 : Nat) := rfl
    rw [h1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have huip_z : ((uip >>> 1#32).setWidth 64).toNat = uip.toNat / 2 := by
    rw [bv32_setWidth64_toNat, huip_half]
  have huip_mul4 : ((uip >>> 1#32).setWidth 64 * 4#64).toNat / 4 = uip.toNat / 2 := by
    rw [BitVec.toNat_mul, huip_z, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have huip_fl_bd : ((uip >>> 1#32).setWidth 64 * 4#64).toNat / 4 < vs.flags.length := by
    rw [huip_mul4, hfl_len]; omega
  have h2_mv : h2.max_vars = h.max_vars := by cases h; rfl
  have h2_wc : h2.wcap = h.wcap := by cases h; rfl
  have h2_cv : h2.cur_vars = h.cur_vars := by cases h; rfl
  have h2_wl : h2.wlen = wl2 := by cases h; rfl
  have h2_ar : h2.arena = h.arena := by cases h; rfl
  have h2_lv : h2.level = h.level := by cases h; rfl
  have h2_ws : h2.wsort = h.wsort := by cases h; rfl
  have h2_fl : h2.flags = h.flags := by cases h; rfl
  have h2_gu : h2.glue_used = h.glue_used := by cases h; rfl
  dsimp only at hm2
  rw [otfsBin_carve_unwatch, h2_ar, h2_lv, h2_fl, h2_ws, h2_gu,
    sep_assoc, sep_assoc, sep_assoc] at hm2
  have hdm2 : h2.dense_mode = 0#64 := by cases h; exact hw2.dense_zero
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hUnw _ _ _ _ ⟨h2, vs2,
        (array (t := i32) h.arena vs2.arena ⋆ array (t := i32) h.level vs2.level ⋆
          array (t := i32) h.flags vs2.flags ⋆ array (t := i32) h.wsort vs2.wsort ⋆
          array (t := i32) h.glue_used vs2.glue_used ⋆ R),
        (by rw [h2_mv]; exact hok.max_vars_lt), (by rw [h2_wc]; exact hok.wcap_lt),
        (by rw [h2_cv, h2_mv]; exact hok.cur_vars_le), (by rw [h2_wl, h2_wc]; exact hwl2),
        (by rw [h2_mv]; exact hwv2), (by rw [h2_wc]; exact hws2),
        SparseWatchesInv.layout hw2.watches, hdm2, ?_,
        fun wu3 wv3 ws3 m3 hwv3 hws3 hlay3 hsl3 hsub3 _hne3 hm3 => ?_⟩)
      · have hset2 : ArrSet h2 unwatchArrs vs2 = ArrSet h unwatchArrs vs2 := by cases h; rfl
        dsimp only [Arg.val]
        framecalc
      · let h3 := h2.set_wusable wu3
        let vs3 := { vs with watch_vec := wv3, watch_stk := ws3, wsort := wso2 }
        have hal30 : h2.arena_len.toNat < 2 ^ 30 := by
          have := Nat.lt_trans (Nat.lt_of_le_of_lt har_le hac)
            (by decide : 2 * dimacsBound < 2 ^ 30)
          rwa [show h2.arena_len = h.arena_len from by cases h; rfl]
        have hwat3 := sparseWatchesInv_of_sublist hw2.watches (by cases h; rfl)
          (by cases h; rfl) (by cases h; rfl) (hsl3 F_cur vs.arena hw2.watches.toSlices)
          (hsub3 hdm2 F_cur vs.arena hal30 hw2.watches.toSlices)
        have hlp3 : SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h3 vs3 := fun hlp =>
          sparseWatchLargePairs0_of_sublist (hlp2 hlp) (by cases h; rfl) (by cases h; rfl)
            (by cases h; rfl) rfl (hsub3 hdm2 F_cur vs.arena hal30 hw2.watches.toSlices)
        have hw3 : DeduceCutCoreInvW F0 F_cur cut h3 vs3 :=
          otfsBin_cut_with_watches (h := (((h.set_wlen wl2).set_wusable wu2).set_num_binary nb2))
            (h' := h3) (vs := vs2) (wso' := wso2) hw2
            (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
            (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) hwat3
        have h3_mv : h3.max_vars = h.max_vars := by cases h; rfl
        have h3_wc : h3.wcap = h.wcap := by cases h; rfl
        have h3_cv : h3.cur_vars = h.cur_vars := by cases h; rfl
        have h3_wl : h3.wlen = wl2 := by cases h; rfl
        have hdm3 : h3.dense_mode = 0#64 := by cases h; exact hw2.dense_zero
        have hcr4_bd : ((cref.setWidth 64 + 4#64) * 4#64).toNat / 4 < vs.arena.length := by
          rw [BitVec.toNat_mul, BitVec.toNat_add, hcr_z,
            show (4#64 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        dsimp only [Arg.val] at hm3
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_call_of_spec _ _ (hUnw _ _ _ _ ⟨h3, vs3,
              (array (t := i32) h.arena vs2.arena ⋆ array (t := i32) h.level vs2.level ⋆
                array (t := i32) h.flags vs2.flags ⋆ array (t := i32) h.wsort vs2.wsort ⋆
                array (t := i32) h.glue_used vs2.glue_used ⋆ R),
              (by rw [h3_mv]; exact hok.max_vars_lt), (by rw [h3_wc]; exact hok.wcap_lt),
              (by rw [h3_cv, h3_mv]; exact hok.cur_vars_le), (by rw [h3_wl, h3_wc]; exact hwl2),
              (by rw [h3_mv]; exact hwv3), (by rw [h3_wc]; exact hws3), hlay3, hdm3, ?_,
              fun wu4 wv4 ws4 m4 hwv4 hws4 hlay4 hsl4 hsub4 _hne4 hm4 => ?_⟩)
            · have hset3 : ArrSet h3 unwatchArrs vs3 = ArrSet h2 unwatchArrs vs3 := by
                cases h; rfl
              dsimp only [Arg.val]
              framecalc
            · let h4 := h3.set_wusable wu4
              let vs4 := { vs with watch_vec := wv4, watch_stk := ws4, wsort := wso2 }
              have hal3' : h3.arena_len.toNat < 2 ^ 30 := by
                rwa [show h3.arena_len = h2.arena_len from by cases h; rfl]
              have hdm3 : h3.dense_mode = 0#64 := by cases h; exact hw3.dense_zero
              have hwat4 := sparseWatchesInv_of_sublist hw3.watches (by cases h; rfl)
                (by cases h; rfl) (by cases h; rfl) (hsl4 F_cur vs.arena hw3.watches.toSlices)
                (hsub4 hdm3 F_cur vs.arena hal3' hw3.watches.toSlices)
              have hlp4 : SparseWatchLargePairs0 h vs → SparseWatchLargePairs0 h4 vs4 := fun hlp =>
                sparseWatchLargePairs0_of_sublist (hlp3 hlp) (by cases h; rfl) (by cases h; rfl)
                  (by cases h; rfl) rfl (hsub4 hdm3 F_cur vs.arena hal3' hw3.watches.toSlices)
              have hw4 : DeduceCutCoreInvW F0 F_cur cut h4 vs4 :=
                otfsBin_cut_with_watches (h := h3) (h' := h4) (vs := vs3) (wso' := wso2) hw3
                  (by cases h; rfl) (by cases h; rfl) (by cases h; rfl)
                  (by cases h; rfl) (by cases h; rfl) (by cases h; rfl) hwat4
              have h4_al : h4.arena_len = h.arena_len := by cases h; rfl
              have h4_ac : h4.arena_cap = h.arena_cap := by cases h; rfl
              have h4_ar : h4.arena = h.arena := by cases h; rfl
              have h4_lv : h4.level = h.level := by cases h; rfl
              have h4_fl : h4.flags = h.flags := by cases h; rfl
              have h4_ws : h4.wsort = h.wsort := by cases h; rfl
              have h4_gu : h4.glue_used = h.glue_used := by cases h; rfl
              have h4_cv : h4.cur_vars = h.cur_vars := by cases h; rfl
              have hset4 : ArrSet h4 unwatchArrs vs4 = ArrSet h3 unwatchArrs vs4 := by
                cases h; rfl
              dsimp only [Arg.val, vs3, vs2] at hm4
              rw [← h4_fl] at hm4
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group (ts := []) (fun () ml_fl =>
                    ∃ fl_a : List (BitVec 32),
                      fl_a.length = h.max_vars.toNat ∧
                      (Eq (h4.At hp) ⋆ ArrSet h4 unwatchArrs vs4 ⋆
                        array (t := i32) h.arena vs.arena ⋆
                        array (t := i32) h.level vs.level ⋆
                        array (t := i32) h.flags fl_a ⋆
                        array (t := i32) h.wsort wso2 ⋆
                        array (t := i32) h.glue_used vs.glue_used ⋆ R) ml_fl) ?_ ?_
                  · rintro _ ⟨⟩ ml_fl ⟨fl_a, hfl_a, hm_fl⟩
                    rw [Blocks.get_here]
                    have h4_cv_to : h4.cur_vars.toNat = h.cur_vars.toNat :=
                      congrArg BitVec.toNat h4_cv
                    have hf0_not : ¬ h4.cur_vars.toNat ≤ f0.toNat / 2 := by
                      rw [h4_cv_to]; omega
                    have hf1_not : ¬ h4.cur_vars.toNat ≤ f1.toNat / 2 := by
                      rw [h4_cv_to]; omega
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_call_of_spec _ _ (hMark _ _ _ _ ⟨h4, fl_a, vs.glue_used,
                          (ArrSet h4 unwatchArrs vs4 ⋆ array (t := i32) h.arena vs.arena ⋆
                            array (t := i32) h.level vs.level ⋆
                            array (t := i32) h.wsort wso2 ⋆ R),
                          (by rw [h4_cv]; omega), (by rw [h4_cv, hfl_a]; exact hcv_le),
                          hok.glue_used_len,
                          (by rw [h4_fl, h4_gu]; dsimp only [Arg.val]; framecalc), ?_⟩)
                        simp only [Arg.val, hf0_not, ↓reduceIte]
                        intro m_b hm_b
                        let v0 := f0.toNat / 2
                        let fv0 := fl_a[v0]?.getD 0#32
                        let fbit0 := if (f0 &&& 1#32) ≠ 0#32 then 64#32 else 32#32
                        let fl_b := fl_a.set v0 (fv0 ||| 8#32 ||| fbit0)
                        let gu_b := if (fv0 &&& fbit0) = 0#32 then
                          extSet64List vs.glue_used 24 (extGet64Val vs.glue_used 24 + 1#64)
                          else vs.glue_used
                        have hfl_b : fl_b.length = h.max_vars.toNat := by
                          dsimp only [fl_b]; rw [List.length_set]; exact hfl_a
                        have hgu_b : gu_b.length = 64 := by
                          dsimp only [gu_b]; split
                          · simp only [extSet64List, List.length_set, hok.glue_used_len]
                          · exact hok.glue_used_len
                        have hgu_b23 : gu_b[23]? = vs.glue_used[23]? := by
                          dsimp only [gu_b]; split
                          · exact otfs_extSet64List_23 _ _
                          · rfl
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_call_of_spec _ _ (hMark _ _ _ _ ⟨h4, fl_b, gu_b,
                              (ArrSet h4 unwatchArrs vs4 ⋆ array (t := i32) h.arena vs.arena ⋆
                                array (t := i32) h.level vs.level ⋆
                                array (t := i32) h.wsort wso2 ⋆ R),
                              (by rw [h4_cv]; omega), (by rw [h4_cv, hfl_b]; exact hcv_le),
                              hgu_b,
                              (by rw [h4_fl, h4_gu]; dsimp only [Arg.val]; framecalc), ?_⟩)
                            simp only [Arg.val, hf1_not, ↓reduceIte]
                            intro m_c hm_c
                            let v1 := f1.toNat / 2
                            let fv1 := fl_b[v1]?.getD 0#32
                            let fbit1 := if (f1 &&& 1#32) ≠ 0#32 then 64#32 else 32#32
                            let fl_c := fl_b.set v1 (fv1 ||| 8#32 ||| fbit1)
                            let gu_c := if (fv1 &&& fbit1) = 0#32 then
                              extSet64List gu_b 24 (extGet64Val gu_b 24 + 1#64) else gu_b
                            have hfl_c : fl_c.length = h.max_vars.toNat := by
                              dsimp only [fl_c]; rw [List.length_set]; exact hfl_b
                            have hgu_c : gu_c.length = 64 := by
                              dsimp only [gu_c]; split
                              · simp only [extSet64List, List.length_set, hgu_b]
                              · exact hgu_b
                            have hgu_c23 : gu_c[23]? = vs.glue_used[23]? := by
                              refine Eq.trans ?_ hgu_b23
                              dsimp only [gu_c]; split
                              · exact otfs_extSet64List_23 _ _
                              · rfl
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_call_of_spec _ _ (hNext _ _ _ _ ⟨h4, vs.arena,
                                  (array (t := i32) h.level vs.level ⋆
                                    ArrSet h4 unwatchArrs vs4 ⋆
                                    array (t := i32) h.flags fl_c ⋆
                                    array (t := i32) h.wsort wso2 ⋆
                                    array (t := i32) h.glue_used gu_c ⋆ R),
                                  ⟨by rw [h4_al, h4_ac]; exact har_le,
                                    by rw [h4_ac]; exact har_len,
                                    by rw [h4_ac]; exact Nat.lt_trans hac (by decide)⟩,
                                  ?_, ?_⟩)
                                · have har4_e : array (t := i32) h4.arena vs.arena =
                                      array (t := i32) h.arena vs.arena := by rw [h4_ar]
                                  dsimp only [Arg.val]
                                  rw [har4_e]
                                  framecalc
                                · let hdr_bot := vs.arena[cref.toNat]'
                                    (by rw [← hcr_z]; exact hcr0_bd)
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine wp_call_of_spec _ _ (hDec _ _ _ _ ⟨h4,
                                        (array (t := i32) h.arena vs.arena ⋆
                                          array (t := i32) h.level vs.level ⋆
                                          ArrSet h4 unwatchArrs vs4 ⋆
                                          array (t := i32) h.flags fl_c ⋆
                                          array (t := i32) h.wsort wso2 ⋆
                                          array (t := i32) h.glue_used gu_c ⋆ R),
                                        (by dsimp only [Arg.val]; framecalc), ?_⟩)
                                      intro m_e hm_e
                                      dsimp only [Arg.val] at hm_e
                                      obtain ⟨ni5, nr5, hdec_rw⟩ :=
                                        otfsBin_decClauseCountHdr_eq h4 hdr_bot
                                      dsimp only [hdr_bot] at hdec_rw
                                      rw [hdec_rw] at hm_e
                                      let h4d := (h4.set_num_irred ni5).set_num_redundant nr5
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          rename_i hmem
                                          let nxt := BitVec.ofNat 32
                                            (arenaNextOff vs.arena h4.arena_len.toNat cref.toNat)
                                          let gsz := nxt.setWidth 64 - cref.setWidth 64
                                          have h4_eq_w :
                                              ((h.set_wlen wl2).set_wusable wu4).set_num_binary
                                                nb2 = h4 := by cases h; rfl
                                          refine otfsBin_mark_fin (gsz := gsz)
                                            (ni5 := ni5) (nr5 := nr5)
                                            hok hw hcref hng hiu_cut hiu_te ht_u hr_u hlev_u
                                            hf0_m hf1_m hf0_u hf1_u hf0_lt hf1_lt hent_f hcr0_bd
                                            hwl2 hfl_c hwv4 hws4 hwso2 hgu_c hgu_c23
                                            (h4_eq_w.symm ▸ hw4) (h4_eq_w.symm ▸ hlp4) ?_ hQ
                                          dsimp only
                                          rw [otfsBin_carve_unwatch, sep_assoc, sep_assoc,
                                            sep_assoc]
                                          dsimp only [phGarb] at *
                                          have h5_hdr_eq :
                                              ((((((((((h.set_wlen wl2).set_wusable
                                                wu4).set_num_binary nb2).set_num_irred
                                                ni5).set_num_redundant nr5).set_arena_garbage
                                                (h.arena_garbage + gsz)).set_confl_type
                                                1#64).set_confl_lit0
                                                (f0.setWidth 64)).set_confl_lit1
                                                (f1.setWidth 64)).set_confl_ref
                                                0xFFFFFFFF#64).set_otfs_cnt
                                                (h.otfs_cnt + 1#64) =
                                              ((((((h4d.set_arena_garbage
                                                (h.arena_garbage +
                                                  (BitVec.setWidth 64 nxt -
                                                    BitVec.setWidth 64 cref))).set_confl_type
                                                1#64).set_confl_lit0
                                                (BitVec.setWidth 64 f0)).set_confl_lit1
                                                (BitVec.setWidth 64 f1)).set_confl_ref
                                                0xFFFFFFFF#64).set_otfs_cnt
                                                (h.otfs_cnt + 1#64)) := by
                                            cases h; rfl
                                          rw [h5_hdr_eq]
                                          dsimp only [h4d]
                                          obtain ⟨h5a, h5l, h5f, h5w, h5g, h5u⟩ :=
                                            otfsBin_tail_hdr_fields h h4 vs ni5 nr5 f0 f1
                                              (BitVec.setWidth 64 nxt - BitVec.setWidth 64 cref)
                                              fl_c _ wv4 ws4 wso2 gu_c
                                              h4_ar h4_lv h4_fl h4_ws h4_gu
                                          rw [h5a, h5l, h5f, h5w, h5g, h5u]
                                          dsimp only [nxt, Arg.val] at *
                                          framecalc
                  · intro Jfl hJfl
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          rename_i pk_fl _ hpk_fl hm_fl
                          refine ⟨pk_fl, hpk_fl.trans hfl_len, ?_⟩
                          rw [h4_fl] at hm_fl
                          framecalc
                      · ftactic =>
                          exact ⟨vs.flags, hfl_len, by rw [h4_fl] at hm4; framecalc⟩

@[expose] public def otfsBin_scan_expr (ar_ptr lvl_ptr : BitVec 64) (cref uip sz_v : BitVec 32)
    (J : Cont [i32, i32, i32]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32, i32]])
    (fun Js_1 =>
      Blocks.cons
        (fun p =>
          Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool) (Arg.var p.snd.fst, Arg.var sz_v, ()))
            fun p_1 =>
          Expr.jnz (Arg.var p_1.fst)
            (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var cref, ())) fun p_2 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_2.fst, Arg.imm 3, ())) fun p_3 =>
            Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p.snd.fst, ())) fun p_4 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_3.fst, Arg.var p_4.fst, ())) fun p_5 =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_5.fst, Arg.imm 4, ())) fun p_6 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ar_ptr, Arg.var p_6.fst, ())) fun p_7 =>
            Expr.load i32 (Arg.var p_7.fst) fun ld =>
            Expr.group (sig := [[i32, i32]])
              (fun Js =>
                Blocks.cons
                  (fun p_8 =>
                    Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p.snd.fst, Arg.imm 1, ()))
                      fun p =>
                    Expr.jump Js_1.fst (Arg.var p_8.fst, Arg.var p.fst, ()))
                  Blocks.nil)
              fun Js_2 =>
              Expr.let_ (Op.mk (OpCode.cmp .ne i32 .bool) (Arg.var ld, Arg.var uip, ())) fun p_8 =>
              Expr.jnz (Arg.var p_8.fst)
                (Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var ld, Arg.imm 1, ())) fun p_9 =>
                Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_9.fst, ())) fun p_10 =>
                Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_10.fst, Arg.imm 4, ())) fun p_11 =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var lvl_ptr, Arg.var p_11.fst, ()))
                  fun p_12 =>
                Expr.load i32 (Arg.var p_12.fst) fun ld_1 =>
                Expr.let_ (Op.mk (OpCode.cmp .ugt i32 .bool) (Arg.var ld_1, Arg.imm 0, ()))
                  fun p_13 =>
                Expr.jnz (Arg.var p_13.fst)
                  (Expr.let_ (Op.mk (OpCode.cmp .eq i32 .bool)
                      (Arg.var p.fst, Arg.imm 4294967295, ())) fun p_14 =>
                  Expr.jnz (Arg.var p_14.fst)
                    (Expr.jump Js_2.fst (Arg.var ld, Arg.imm 4294967295, ()))
                    (Expr.jump J (Arg.var p.fst, Arg.var ld, Arg.var p.snd.fst, ())))
                  (Expr.jump Js_2.fst (Arg.var p.fst, Arg.imm 4294967295, ())))
                (Expr.jump Js_2.fst (Arg.var p.fst, Arg.imm 4294967295, ())))
            (Expr.jump J (Arg.var p.fst, Arg.imm 4294967295, Arg.var p.snd.fst, ())))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 4294967295, Arg.imm 0, ())

public theorem otfsBin_scan_wp {Γ : Env} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    {cref uip sz_v : BitVec 32} {old_sz : Nat}
    (hsz_v : sz_v.toNat = old_sz) (hok : OtfsBinOk h vs)
    (hm : (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆ R) m)
    (hsz_lt_ar : cref.toNat + 3 + old_sz ≤ vs.arena.length)
    (P_lit : BitVec 32 → Prop)
    (hlits_info : ∀ (j : Nat) (_ : j < old_sz),
      let ot := vs.arena[cref.toNat + 3 + j]'(by omega)
      P_lit ot ∧ ot.toNat < 2 * h.cur_vars.toNat ∧ ot ≠ 0xFFFFFFFF#32)
    (hnodup_j : ∀ (j1 j2 : Nat) (_ : j1 < old_sz) (_ : j2 < old_sz), j1 ≠ j2 →
      vs.arena[cref.toNat + 3 + j1]'(by omega) ≠
        vs.arena[cref.toNat + 3 + j2]'(by omega))
    {J : Cont [i32, i32, i32]}
    (hJ_none : ∀ f0 iv, J (f0, 0xFFFFFFFF#32, iv, ()) m)
    (hJ_found : ∀ (i j : Nat), j < i → i < old_sz →
      let f0 := vs.arena[cref.toNat + 3 + j]?.getD 0#32
      let f1 := vs.arena[cref.toNat + 3 + i]?.getD 0#32
      P_lit f0 → P_lit f1 → f0 ≠ uip → f1 ≠ uip → f0 ≠ f1 →
      0 < (vs.level[f0.toNat / 2]?.getD 0#32).toNat →
      0 < (vs.level[f1.toNat / 2]?.getD 0#32).toNat →
      J (f0, f1, BitVec.ofNat 32 i, ()) m) :
    wp Γ Q X (otfsBin_scan_expr h.arena h.level cref uip sz_v J) m := by
  have hac := hok.arena_cap_lt; have har_len := hok.arena_len_arr
  have hcv_le := hok.cur_vars_le; have hlvl_len := hok.level_len
  unfold dimacsBound at hac
  have hcref_bd : cref.toNat + 3 + old_sz < 2 ^ 61 := by omega
  have h_old_32 : old_sz < 2 ^ 32 := by omega
  dsimp only [otfsBin_scan_expr]
  refine wp_loop_inv (ts := [i32, i32]) (fun (f0, iv, ()) ml => ∃ i : Nat,
    ml = m ∧ i ≤ old_sz ∧ iv = BitVec.ofNat 32 i ∧
    (f0 = 0xFFFFFFFF#32 ∨ ∃ j < i,
      f0 = vs.arena[cref.toNat + 3 + j]?.getD 0#32 ∧
      f0 ≠ uip ∧ 0 < (vs.level[f0.toNat / 2]?.getD 0#32).toNat))
    (fun (_, iv, ()) _ => old_sz - iv.toNat) ?_ ?_
  · intro _ hIn
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨0, rfl, Nat.zero_le _, rfl, Or.inl rfl⟩
  · rintro _ ⟨f0, iv, ⟨⟩⟩ ml ⟨i, hml_m, hile, rfl, hf0⟩ hIn
    subst ml
    rw [Blocks.get_here]
    by_cases hilt : i < old_sz
    · obtain ⟨hot_mem, hot_lt, _hot_ff⟩ := hlits_info i hilt
      let ot := vs.arena[cref.toNat + 3 + i]'(by omega)
      have hot_get : ot = vs.arena[cref.toNat + 3 + i]?.getD 0#32 := by
        dsimp only [ot]; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hcr_i_z : (cref.setWidth 64 + 3#64 + (BitVec.ofNat 32 i).setWidth 64).toNat =
          cref.toNat + 3 + i := by
        rw [BitVec.toNat_add, BitVec.toNat_add, bv32_setWidth64_toNat cref,
          bv32_setWidth64_toNat _, bv32_ofNat_toNat (by omega)]
        simp only [BitVec.reduceToNat]; omega
      have hcr_i_bd : ((cref.setWidth 64 + 3#64 +
          (BitVec.ofNat 32 i).setWidth 64) * 4#64).toNat / 4 = cref.toNat + 3 + i := by
        rw [BitVec.toNat_mul, hcr_i_z, show (4#64 : BitVec 64).toNat = 4 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
      have hot_c_bd : ((cref.setWidth 64 + 3#64 +
          (BitVec.ofNat 32 i).setWidth 64) * 4#64).toNat / 4 < vs.arena.length := by
        rw [hcr_i_bd]; omega
      have hot_c_eq : vs.arena[((cref.setWidth 64 + 3#64 +
          (BitVec.ofNat 32 i).setWidth 64) * 4#64).toNat / 4]'hot_c_bd = ot :=
        otfsBin_list_idx_congr hot_c_bd (by omega) hcr_i_bd
      have hot_lvl_lt : (vs.arena[((cref.setWidth 64 + 3#64 +
          (BitVec.ofNat 32 i).setWidth 64) * 4#64).toNat / 4]'hot_c_bd).toNat / 2 <
          h.max_vars.toNat := by
        rw [hot_c_eq]; exact Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hot_lt) hcv_le
      have hi32_lt : (BitVec.ofNat 32 i).toNat < sz_v.toNat := by
        rw [bv32_ofNat_toNat (by omega), hsz_v]; exact hilt
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (ts := [i32, i32]) (fun p ml_post =>
            let f0' := p.1
            ml_post = m ∧
            (f0' = 0xFFFFFFFF#32 ∨ ∃ j < i + 1,
              f0' = vs.arena[cref.toNat + 3 + j]?.getD 0#32 ∧
              f0' ≠ uip ∧ 0 < (vs.level[f0'.toNat / 2]?.getD 0#32).toNat)) ?_ ?_
          · rintro _ ⟨f0', _f1, ⟨⟩⟩ ml_post ⟨hml_p, hf0'⟩
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  change old_sz - (BitVec.ofNat 32 i + 1#32).toNat <
                    old_sz - (BitVec.ofNat 32 i).toNat
                  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                    bv32_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              · ftactic =>
                  refine ⟨i + 1, hml_p, by omega, ?_, hf0'⟩
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                    bv32_ofNat_toNat (by omega), bv32_ofNat_toNat (by omega),
                    Nat.mod_eq_of_lt (by omega)]
          · intro J2 hJ2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hot_c'' : vs.arena[cref.toNat + i + 3]'(by omega) = ot :=
                    otfsBin_list_idx_congr (by omega) (by omega) (by omega)
                  have hot_v_lvl : ot.toNat / 2 < vs.level.length := by
                    rw [hlvl_len]; exact Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hot_lt) hcv_le
                  have hpos_ot : 0 < (vs.level[ot.toNat / 2]?.getD 0#32).toNat := by
                    rw [List.getElem?_eq_getElem hot_v_lvl, Option.getD_some]
                    have hgt := ‹BitVec.toNat 0 < _›
                    have hl_div : (vs.arena[cref.toNat + i + 3]'(by omega) >>> 1).toNat =
                        ot.toNat / 2 := by
                      rw [hot_c'', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                    have hbd_lvl : (vs.arena[cref.toNat + i + 3]'(by omega) >>> 1).toNat <
                        vs.level.length := by rw [hl_div]; exact hot_v_lvl
                    exact Nat.lt_of_lt_of_eq hgt (congrArg BitVec.toNat
                      (otfsBin_list_idx_congr hbd_lvl hot_v_lvl hl_div))
                  have hot_ne_uip : ot ≠ uip := by
                    have hne := ‹¬ _ = uip›; exact fun he => hne (hot_c''.trans he)
                  rw [hot_c'']
                  exact ⟨rfl, Or.inr ⟨i, Nat.lt_succ_self i, hot_get, hot_ne_uip, hpos_ot⟩⟩
              · ftactic =>
                  have hot_c'' : vs.arena[cref.toNat + i + 3]'(by omega) = ot :=
                    otfsBin_list_idx_congr (by omega) (by omega) (by omega)
                  have hot_v_lvl : ot.toNat / 2 < vs.level.length := by
                    rw [hlvl_len]; exact Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hot_lt) hcv_le
                  have hpos_ot : 0 < (vs.level[ot.toNat / 2]?.getD 0#32).toNat := by
                    rw [List.getElem?_eq_getElem hot_v_lvl, Option.getD_some]
                    have hgt := ‹BitVec.toNat 0 < _›
                    have hl_div : (vs.arena[cref.toNat + i + 3]'(by omega) >>> 1).toNat =
                        ot.toNat / 2 := by
                      rw [hot_c'', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                    have hbd_lvl : (vs.arena[cref.toNat + i + 3]'(by omega) >>> 1).toNat <
                        vs.level.length := by rw [hl_div]; exact hot_v_lvl
                    exact Nat.lt_of_lt_of_eq hgt (congrArg BitVec.toNat
                      (otfsBin_list_idx_congr hbd_lvl hot_v_lvl hl_div))
                  have hot_ne_uip : ot ≠ uip := by
                    have hne := ‹¬ _ = uip›; exact fun he => hne (hot_c''.trans he)
                  rcases hf0 with rfl | ⟨j, hj, rfl, hju, hjl⟩
                  · exfalso; exact ‹¬ (0xFFFFFFFF#32 = 0xFFFFFFFF#32)› rfl
                  · have hj_get : vs.arena[cref.toNat + 3 + j]?.getD 0#32 =
                        vs.arena[cref.toNat + 3 + j]'(by omega) := by
                      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                    have hf_ne : vs.arena[cref.toNat + 3 + j]?.getD 0#32 ≠ ot := by
                      rw [hj_get]; exact hnodup_j j i (by omega) hilt (by omega)
                    have hj_info := hlits_info j (by omega); rw [← hj_get] at hj_info
                    have hot_mem' : P_lit (vs.arena[cref.toNat + 3 + i]?.getD 0#32) :=
                      hot_get ▸ hot_mem
                    rw [hot_c''] at *
                    rw [hot_get]
                    rw [hot_get] at hot_ne_uip hpos_ot hf_ne
                    exact hJ_found i j hj hilt hj_info.1 hot_mem' hju hot_ne_uip hf_ne hjl
                      hpos_ot
              · ftactic =>
                  exact ⟨rfl, hf0.imp_right fun ⟨j, hj, h⟩ => ⟨j, by omega, h⟩⟩
              · ftactic =>
                  exact ⟨rfl, hf0.imp_right fun ⟨j, hj, h⟩ => ⟨j, by omega, h⟩⟩
    · sym =>
        fsteps_nogrp
        ftactic => exact hJ_none _ _

end LeanQbe.T.Examples.Kissat.Proofs.Deduce
