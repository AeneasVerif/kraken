/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_connect_clauses
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.ConnectHelpers
public import LeanQbe.T.Examples.Kissat.Src.Factor
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_factor_connect_clauses`
(`Proofs.Factor.kissat_factor_connect_clauses`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch
open LeanQbe.T.Examples.Kissat.Src.Factor

private theorem conn_loop3_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {hp : BitVec 64}
    {R : Mem 64 → Prop} {h1 : FullHdr} {vs3 : ArrVals} {m2 : Mem 64}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hbd : FactorHdrBounds h)
    (hc3 : ConnInv F_cur h vs hp R h1 vs3 m2)
    (hcv_eq : h1.cur_vars = h.cur_vars) (hal_eq : h1.arena_len = h.arena_len)
    (hcap_eq : h1.arena_cap = h.arena_cap) (hmx_eq : h1.max_vars = h.max_vars)
    (har_ptr : h1.arena = h.arena) (hvl_ptr : h1.values = h.values)
    (hws1_ptr : h1.work_stk1 = h.work_stk1)
    (hm2_carve : (Eq (h1.At hp) ⋆ ArrSet h1 connCandsArrs vs3 ⋆
      (ArrSet h1 (factorConnectArrs.filter fun x => decide (x ∉ connCandsArrs)) vs3 ⋆ R)) m2)
    (cont : Tup Val [i64, i64] → Expr Val Cont [])
    (hCont : ∀ (cands p3 : BitVec 64) (ws1_c : List (BitVec 32)) (m3 : Mem 64),
      ws1_c.length = vs3.work_stk1.length → p3.toNat = h.arena_len.toNat →
      (Eq (h1.At hp) ⋆ ArrSet h1 connCandsArrs (vs3.set .work_stk1 ws1_c) ⋆
        (ArrSet h1 (factorConnectArrs.filter fun x => decide (x ∉ connCandsArrs)) vs3 ⋆ R)) m3 →
      wp Γ Q X (cont (cands, p3, ())) m3) :
    wp Γ Q X (connLoop3Ast hp h.arena h.values h.work_stk1 cont) m2 := by
  unfold connLoop3Ast
  let R3 := ArrSet h1 (factorConnectArrs.filter fun x => decide (x ∉ connCandsArrs)) vs3 ⋆ R
  have hc3_mem : (Eq (h1.At hp) ⋆ array (t := i32) h.arena vs3.arena ⋆
      array (t := i8) h.values vs3.values ⋆
      array (t := i32) h.work_stk1 vs3.work_stk1 ⋆ R3) m2 := by
    simpa only [connCandsArrs_eq, sep_assoc, har_ptr, hvl_ptr, hws1_ptr] using hm2_carve
  let Inv3 : BitVec 64 × BitVec 64 → Mem 64 → Prop := fun (_, p3) mx =>
    ∃ ws1_c, ws1_c.length = vs3.work_stk1.length ∧ p3.toNat ≤ h.arena_len.toNat ∧
      (p3.toNat = h.arena_len.toNat ∨ p3.toNat ∈ arenaClauseRefs vs3.arena h.arena_len.toNat) ∧
      (Eq (h1.At hp) ⋆ array (t := i32) h.arena vs3.arena ⋆
        array (t := i8) h.values vs3.values ⋆ array (t := i32) h.work_stk1 ws1_c ⋆ R3) mx
  have hNextCands := arenaNextArr_of_spec connCandsArrs hNext
  have har_v : vs3.arena.length = h.arena_cap.toNat := by
    rw [← hcap_eq]; exact hc3.hlen .arena (by decide)
  have hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat := hbd.arena_len_le
  have hvl3_v : vs3.values.length = 2 * h.max_vars.toNat := by
    rw [← hmx_eq]; exact hc3.hlen .values (by decide)
  have har_inv3 : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs3.arena := by
    rw [← hcv_eq, ← hal_eq]; exact hc3.har
  refine wp_while_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
    (fun (c, p) => (c, p, ())) (fun (_, p) => h.arena_len.toNat - p.toNat) Inv3 ?_ ?_
  · intro _ hL3; sym => fsteps; ftactic =>
      have hz3 := conn_arena_zero har_inv3
      first
      | exact hL3 (0#64, 0#64) m2 ⟨vs3.work_stk1, rfl, Nat.zero_le _, hz3, hc3_mem⟩
      | exact ⟨vs3.work_stk1, rfl, Nat.zero_le _, hz3, hc3_mem⟩
  · intro _ ⟨cands, p3⟩ m3 ⟨ws1_c, hws1c_len, hp3_le, hp3_ref, hm3⟩ ih3
    rw [Blocks.get_here]; dsimp only
    have hws1c_v : ws1_c.length = 2 * h.max_vars.toNat := by
      rw [hws1c_len, ← hmx_eq]; exact hc3.hlen .work_stk1 (by decide)
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp3_lt : p3.toNat < h.arena_len.toNat := by
            have : p3.toNat < h1.arena_len.toNat := by assumption
            rwa [← hal_eq]
          have hp3_mem := hp3_ref.resolve_left (by omega)
          have hwf := har_inv3.refs_wf p3.toNat hp3_mem
          obtain ⟨hp3_32, _, hp3_lt31⟩ := conn_arena_lt32 hbd hp3_lt
          have hp3_2 : (p3 + 2#64).toNat = p3.toNat + 2 :=
            conn_bv64_add2 (n := h.arena_len.toNat) (by have := hwf.1; omega)
              (by have := hbd.arena_len_le; have := hbd.arena_cap_lt
                  unfold dimacsBound at *; omega)
          have hp3_ar : p3.toNat < vs3.arena.length := by omega
          have hp3_2' : p3.toNat + 2 < vs3.arena.length := by
            have := hwf.1; have := hwf.2.2.2.1; omega
          have hp3_2_lt : (p3 + 2).toNat < vs3.arena.length := by
            rw [show (p3 + 2).toNat = p3.toNat + 2 from hp3_2]; exact hp3_2'
          have hnext_gt := conn_arenaNext_gt har_inv3 hp3_mem
          have hm3_pk : (Eq (h1.At hp) ⋆ ArrSet h1 connCandsArrs
              (vs3.set .work_stk1 ws1_c) ⋆ R3) m3 := by
            simpa only [connCandsArrs_eq, sep_assoc, har_ptr, hvl_ptr, hws1_ptr, ArrVals.set]
              using hm3
          sym => fsteps; ftactic =>
              fcall hNextCands
              · let np := BitVec.setWidth 64 (BitVec.ofNat 32
                    (arenaNextOff vs3.arena h.arena_len.toNat p3.toNat))
                have hnp_n : np.toNat = arenaNextOff vs3.arena h.arena_len.toNat p3.toNat :=
                  conn_bv64_next_toNat (by have := hbd.arena_cap_lt; unfold dimacsBound at *; omega)
                have hnp_ref : np.toNat = h.arena_len.toNat ∨
                    np.toNat ∈ arenaClauseRefs vs3.arena h.arena_len.toNat := by
                  rw [hnp_n]; exact conn_arena_step har_inv3 hp3_mem
                have har3_eq : (vs3.set .work_stk1 ws1_c).arena = vs3.arena := rfl
                simp only [hp3_32, har3_eq, hal_eq]
                let Inv3c : BitVec 64 → Mem 64 → Prop := fun _ mx =>
                  ∃ ws1_n, ws1_n.length = vs3.work_stk1.length ∧
                    (Eq (h1.At hp) ⋆ array (t := i32) h.arena vs3.arena ⋆
                      array (t := i8) h.values vs3.values ⋆
                      array (t := i32) h.work_stk1 ws1_n ⋆ R3) mx
                sym => fsteps_nogrp; ftactic =>
                  refine wp_join_state (ts := [i64]) (α := BitVec 64) (fun c => (c, ())) Inv3c ?_ ?_
                  · intro _ c mx ⟨ws1_n, hws1n_len, hm_n⟩
                    rw [Blocks.get_here]; sym => fsteps; ftactic =>
                      first
                      | exact ih3 (c, np) mx (by try dsimp only; rw [hnp_n]; omega)
                          ⟨ws1_n, hws1n_len, by rw [hnp_n]; omega, hnp_ref, hm_n⟩
                      | (dsimp only; change np.toNat = _; rw [hnp_n]; omega)
                  · intro _ hJs3
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hc_ng : vs3.arena[p3.toNat]?.getD 0#32 &&&
                              (524288#32 ||| 4194304#32) = 0#32 := by
                            rw [List.getElem?_eq_getElem hp3_ar, Option.getD_some]; assumption
                          let sz := vs3.arena[p3.toNat + 2]'hp3_2'
                          have hsz_bd : 3 ≤ sz.toNat ∧ sz.toNat ≤ 5 := by constructor <;> assumption
                          refine wp_join_state (ts := [.bool, i32]) (α := Bool × BitVec 32)
                            (fun (s, k) => (s, k, ())) (fun _ mx => mx = m3) ?_ ?_
                          · intro _ ⟨skip, ku⟩ mx hmx; subst mx; rw [Blocks.get_here]; dsimp only
                            refine wp_join_state (ts := [i64, i32]) (α := BitVec 64 × BitVec 32)
                              (fun (c, x) => (c, x, ())) (fun (c, _) mz => Inv3c c mz) ?_ ?_
                            · intro _ ⟨c', _⟩ mz hm_c
                              rw [Blocks.get_here]; sym => fsteps; ftactic => exact hm_c
                            · intro _ hJs3_inc
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    first
                                    | exact hJs3_inc (cands, ku) m3 ⟨ws1_c, hws1c_len, hm3⟩
                                    | exact ⟨ws1_c, hws1c_len, hm3⟩
                                · ftactic =>
                                    let Inv3_i : BitVec 32 → Mem 64 → Prop :=
                                      fun k mx => k.toNat ≤ sz.toNat ∧ Inv3c cands mx
                                    refine wp_while_state1 (t := i32) (α := BitVec 32)
                                      (fun k => k) (fun k => sz.toNat - k.toNat) Inv3_i ?_ ?_
                                    · intro _ hLi; sym => fsteps; ftactic =>
                                        first
                                        | exact hLi 0#32 m3 ⟨Nat.zero_le _, ws1_c, hws1c_len, hm3⟩
                                        | exact ⟨Nat.zero_le _, ws1_c, hws1c_len, hm3⟩
                                    · intro _ ki mi ⟨hki_le, ws1_k, hws1k_len, hmi⟩ ihi
                                      rw [Blocks.get_here]; dsimp only
                                      have hws1k_v : ws1_k.length = 2 * h.max_vars.toNat := by
                                        rw [hws1k_len, ← hmx_eq]
                                        exact hc3.hlen .work_stk1 (by decide)
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hki_lt : ki.toNat < sz.toNat := by assumption
                                            have hki_sz : ki.toNat <
                                                (vs3.arena[p3.toNat + 2]?.getD 0#32).toNat := by
                                              rw [List.getElem?_eq_getElem hp3_2', Option.getD_some]
                                              exact hki_lt
                                            obtain ⟨hidx_eq, hidx_lt, hlit_lt_f⟩ :=
                                              conn_loop3_lit_bounds hbd rfl rfl har_v har_inv3
                                                hp3_mem hc_ng hki_sz
                                            have hlit_lt' : (BitVec.setWidth 64
                                                (vs3.arena[p3.toNat + ki.toNat + 3]'(
                                                  by omega))).toNat < 2 * h.max_vars.toNat := by
                                              simpa only [Nat.add_right_comm]
                                                using hlit_lt_f hidx_lt
                                            have hki_1 : (ki + 1).toNat = ki.toNat + 1 :=
                                              conn_bv32_add1 (n := sz.toNat) (by omega)
                                                (by have := hsz_bd; omega)
                                            sym => fsteps_nogrp; ftactic =>
                                              refine wp_join_state (ts := []) (α := Unit)
                                                (fun _ => ()) (fun _ mx => Inv3c cands mx) ?_ ?_
                                              · intro _ _ mx ⟨ws1_n, hws1n_len, hmx⟩
                                                rw [Blocks.get_here]
                                                sym => fsteps; all_goals ftactic =>
                                                  first
                                                  | exact ihi (ki + 1#32) mx
                                                      (by rw [hki_1]; omega)
                                                      ⟨by rw [hki_1]; omega,
                                                        ws1_n, hws1n_len, hmx⟩
                                                  | exact ⟨by rw [hki_1]; omega,
                                                      ws1_n, hws1n_len, hmx⟩
                                                  | rw [hki_1]; omega
                                              · intro _ hKc
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      sym => fsteps; ftactic =>
                                                        rename_i _ pk_w hpk_w _ hm_w
                                                        refine hKc () _ ⟨pk_w, ?_, ?_⟩
                                                        · simp [hpk_w, hws1k_len]
                                                        · simpa only [sep_assoc] using hm_w
                                                  · ftactic =>
                                                      first
                                                      | exact hKc () mi ⟨ws1_k, hws1k_len, hmi⟩
                                                      | exact ⟨ws1_k, hws1k_len, hmi⟩
                                        · ftactic =>
                                            first
                                            | exact hJs3_inc (cands + 1#64, ki) mi
                                                ⟨ws1_k, hws1k_len, hmi⟩
                                            | exact ⟨ws1_k, hws1k_len, hmi⟩
                          · intro _ hChk
                            let Inv3_v : BitVec 32 → Mem 64 → Prop :=
                              fun kv mx => kv.toNat ≤ sz.toNat ∧ mx = m3
                            refine wp_while_state1 (t := i32) (α := BitVec 32)
                              (fun k => k) (fun k => sz.toNat - k.toNat) Inv3_v ?_ ?_
                            · intro _ hLv; sym => fsteps; ftactic =>
                                first
                                | exact hLv 0#32 m3 ⟨Nat.zero_le _, rfl⟩
                                | exact ⟨Nat.zero_le _, rfl⟩
                            · intro _ kv mv ⟨hkv_le, hmv⟩ ihv
                              subst hmv; rw [Blocks.get_here]; dsimp only
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hkv_lt : kv.toNat < sz.toNat := by assumption
                                    have hkv_sz : kv.toNat <
                                        (vs3.arena[p3.toNat + 2]?.getD 0#32).toNat := by
                                      rw [List.getElem?_eq_getElem hp3_2', Option.getD_some]
                                      exact hkv_lt
                                    obtain ⟨_, hidx_lt, hlit_lt_f⟩ :=
                                      conn_loop3_lit_bounds hbd rfl rfl har_v har_inv3
                                        hp3_mem hc_ng hkv_sz
                                    have hlit_lt := hlit_lt_f hidx_lt
                                    have hkv_1 : (kv + 1).toNat = kv.toNat + 1 :=
                                      conn_bv32_add1 (n := sz.toNat) (by omega)
                                        (by have := hsz_bd; omega)
                                    sym => (fsteps_nogrp <;> ftactic =>
                                      first
                                      | exact hChk (true, kv) _ rfl
                                      | exact ihv (kv + 1#32) _ (by rw [hkv_1]; omega)
                                          ⟨by rw [hkv_1]; omega, rfl⟩
                                      | exact ⟨by rw [hkv_1]; omega, rfl⟩
                                      | rw [hkv_1]; omega)
                                · ftactic => exact hChk (false, kv) _ rfl
                      all_goals ftactic =>
                        first
                        | exact hJs3 cands m3 ⟨ws1_c, hws1c_len, hm3⟩
                        | exact ⟨ws1_c, hws1c_len, hm3⟩
              · decide
              · exact connCandsArrs_nodup
              · exact hc3.hbd.arena_cap_lt
              · exact fun tag ht => conn_arrLensOk_set_same_len hc3.hlen (by decide)
                  hws1c_len tag (connCandsArrs_sub ht)
      · ftactic =>
          have hm3_pk : (Eq (h1.At hp) ⋆ ArrSet h1 connCandsArrs
              (vs3.set .work_stk1 ws1_c) ⋆ R3) m3 := by
            simpa only [connCandsArrs_eq, sep_assoc, har_ptr, hvl_ptr, hws1_ptr, ArrVals.set]
              using hm3
          have hp3_al : p3.toNat = h.arena_len.toNat := by
            have : ¬p3.toNat < h1.arena_len.toNat := by assumption
            rw [hal_eq] at this; omega
          exact hCont cands p3 ws1_c m3 hws1c_len hp3_al hm3_pk

private theorem conn_clause_elig_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h_cur : FullHdr} {vs_cur : ArrVals}
    {pAr pVal pTm pWs1 c : BitVec 64} {sz : BitVec 32}
    {R_k : Mem 64 → Prop} {m : Mem 64}
    (hbd : FactorHdrBounds h_cur)
    (har_len : vs_cur.arena.length = h_cur.arena_cap.toNat)
    (hvl_len : vs_cur.values.length = 2 * h_cur.max_vars.toNat)
    (htm_len : vs_cur.tarjan_mark.length = 2 * h_cur.max_vars.toNat)
    (hws1_len : vs_cur.work_stk1.length = 2 * h_cur.max_vars.toNat)
    (har_inv : ArenaClausesInv F_cur h_cur.cur_vars.toNat h_cur.arena_len.toNat vs_cur.arena)
    (hc_in : c.toNat ∈ arenaClauseRefs vs_cur.arena h_cur.arena_len.toNat)
    (hhdr_ok : vs_cur.arena[c.toNat]?.getD 0#32 &&& (524288#32 ||| 4194304#32) = 0#32)
    (hsz_eq : sz.toNat = (vs_cur.arena[c.toNat + 2]?.getD 0#32).toNat)
    (hsz_le : sz.toNat ≤ 5)
    (hm : (@array i32 pAr vs_cur.arena ⋆ @array i8 pVal vs_cur.values ⋆
      @array i32 pTm vs_cur.tarjan_mark ⋆ @array i32 pWs1 vs_cur.work_stk1 ⋆ R_k) m)
    (cont : Tup Val [Ty.bool, i32] → Expr Val Cont [])
    (hCont : ∀ (keep : Bool) (k : BitVec 32), wp Γ Q X (cont (keep, k, ())) m) :
    wp Γ Q X (connClauseEligAst pAr pVal pTm pWs1 c sz cont) m := by
  unfold connClauseEligAst
  refine wp_join_state (ts := [Ty.bool, i32]) (α := Bool × BitVec 32)
    (fun (a, b) => (a, b, ())) (fun _ mz => mz = m) ?_ ?_
  · intro _ ⟨keep, k⟩ mz hmz; subst mz; rw [Blocks.get_here]; exact hCont keep k
  · intro _ hJs
    refine wp_while_state (ts := [i32]) (α := BitVec 32) (fun k => (k, ()))
      (fun k => sz.toNat - k.toNat) (fun _ mz => mz = m) ?_ ?_
    · intro _ hLi; sym => fsteps; all_goals ftactic => first | exact rfl | exact hLi 0#32 m rfl
    · intro _ k mx hmx ih; subst mx; rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hk_lt : k.toNat < (vs_cur.arena[c.toNat + 2]?.getD 0#32).toNat := by omega
            obtain ⟨hc_idx, har_idx, hlit_lt⟩ := conn_loop3_lit_bounds hbd rfl rfl
              har_len har_inv hc_in hhdr_ok hk_lt
            have hlit_lt' := hlit_lt har_idx
            have h_ar_in : (c + 3#64 + BitVec.setWidth 64 k).toNat < vs_cur.arena.length := by
              rw [hc_idx]; exact har_idx
            have hk1 : (k + 1).toNat = k.toNat + 1 := by
              rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            sym => fsteps; all_goals ftactic =>
              first
              | exact rfl
              | exact (by rw [hk1]; omega)
              | exact hJs (false, k) m rfl
              | exact ih (k + 1) m (by rw [hk1]; omega) rfl
        · ftactic => exact hJs (true, k) m rfl

private theorem conn_prune_bump_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h1 : FullHdr}
    {pAr pWs2 p4 nc0 : BitVec 64} {sz : BitVec 32} {ar ws2_0 : List (BitVec 32)}
    {R_k : Mem 64 → Prop} {m : Mem 64}
    (hbd : FactorHdrBounds h1)
    (har_len : ar.length = h1.arena_cap.toNat)
    (hws2_len : ws2_0.length = 2 * h1.max_vars.toNat)
    (har : ArenaClausesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat ar)
    (hp4_ref : p4.toNat ∈ arenaClauseRefs ar h1.arena_len.toNat)
    (hhdr_ok : ar[p4.toNat]?.getD 0#32 &&& (524288#32 ||| 4194304#32) = 0#32)
    (hsz_eq : sz.toNat = (ar[p4.toNat + 2]?.getD 0#32).toNat)
    (hm : (array (t := i32) pAr ar ⋆ array (t := i32) pWs2 ws2_0 ⋆ R_k) m)
    (cont : Tup (Arg Val) [i64, i32] → Expr Val Cont [])
    (hCont : ∀ (ws2_n : List (BitVec 32)) (pk : BitVec 32) (mn : Mem 64),
      ws2_n.length = ws2_0.length →
      (array (t := i32) pAr ar ⋆ array (t := i32) pWs2 ws2_n ⋆ R_k) mn →
      wp Γ Q X (cont (Arg.var (nc0 + 1), Arg.var pk, ())) mn) :
    wp Γ Q X (connPruneBumpAst pAr pWs2 p4 sz nc0 cont) m := by
  unfold connPruneBumpAst
  let InvK : BitVec 32 → Mem 64 → Prop := fun pk mk =>
    ∃ ws2k : List (BitVec 32), ws2k.length = ws2_0.length ∧
      pk.toNat ≤ (ar[p4.toNat + 2]?.getD 0#32).toNat ∧
      (array (t := i32) pAr ar ⋆ array (t := i32) pWs2 ws2k ⋆ R_k) mk
  refine wp_while_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
    (fun pk => (ar[p4.toNat + 2]?.getD 0#32).toNat - pk.toNat) InvK ?_ ?_
  · intro _ hLi; sym => fsteps; all_goals ftactic =>
      first
      | exact rfl
      | exact ⟨ws2_0, rfl, Nat.zero_le _, hm⟩
      | exact hLi 0#32 m ⟨ws2_0, rfl, Nat.zero_le _, hm⟩
  · intro _ pk mk ⟨ws2k, hws2k_len, hpk_le, hmk⟩ ihk
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hpk_lt_s : pk.toNat < (ar[p4.toNat + 2]?.getD 0#32).toNat := by
            rw [← hsz_eq]; assumption
          obtain ⟨hc_idx, har_idx, hlit_lt⟩ :=
            conn_loop3_lit_bounds hbd rfl rfl har_len har hp4_ref hhdr_ok hpk_lt_s
          have hlit_lt' := hlit_lt har_idx
          have har_in : (p4 + 3 + BitVec.setWidth 64 pk).toNat < ar.length := by
            change (p4 + 3#64 + BitVec.setWidth 64 pk).toNat < ar.length
            rw [hc_idx]; exact har_idx
          have hpk1 : (pk + 1).toNat = pk.toNat + 1 := by
            rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          sym => fsteps_nogrp; ftactic =>
            let InvKn : Unit → Mem 64 → Prop := fun _ mn =>
              ∃ ws2n : List (BitVec 32), ws2n.length = ws2_0.length ∧
                (array (t := i32) pAr ar ⋆ array (t := i32) pWs2 ws2n ⋆ R_k) mn
            refine wp_join_state (ts := []) (α := Unit) (fun _ => PUnit.unit) InvKn ?_ ?_
            · intro _ _ mn ⟨ws2n, hws2n_len, hmn⟩
              rw [Blocks.get_here]
              sym => fsteps; all_goals ftactic =>
                first
                | exact rfl
                | exact (by rw [hpk1]; omega)
                | exact ⟨ws2n, hws2n_len, by rw [hpk1]; omega, hmn⟩
                | exact ihk (pk + 1) mn (by rw [hpk1]; omega)
                    ⟨ws2n, hws2n_len, by rw [hpk1]; omega, hmn⟩
            · intro _ hJs_kn
              have hws2_idx : (BitVec.setWidth 64
                  ar[(p4 + 3 + BitVec.setWidth 64 pk).toNat]).toNat < ws2k.length := by
                change (BitVec.setWidth 64
                  ar[(p4 + 3#64 + BitVec.setWidth 64 pk).toNat]).toNat < ws2k.length
                have har_eq_el : ar[(p4 + 3#64 + BitVec.setWidth 64 pk).toNat]'(by
                    rw [hc_idx]; exact har_idx) = ar[p4.toNat + 3 + pk.toNat] := by
                  simp only [hc_idx]
                rw [hws2k_len, hws2_len, har_eq_el]; exact hlit_lt'
              sym => fsteps; all_goals ftactic =>
                first
                | exact rfl
                | exact ⟨ws2k, hws2k_len, hmk⟩
                | exact hJs_kn PUnit.unit mk ⟨ws2k, hws2k_len, hmk⟩
                  | (rename_i m'' ws2' hws2' hlen' hm''
                     first
                     | exact ⟨ws2', by rw [hlen', hws2k_len], by simpa only [sep_assoc] using hm''⟩
                     | exact hJs_kn PUnit.unit m''
                         ⟨ws2', by rw [hlen', hws2k_len], by simpa only [sep_assoc] using hm''⟩)
      · ftactic => sym => fsteps_nogrp; ftactic => exact hCont ws2k pk mk hws2k_len hmk

private theorem conn_loop4_zero_ws2_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h h1 : FullHdr} {vs vs_cur : ArrVals} {hp : BitVec 64}
    {R : Mem 64 → Prop} {mx : Mem 64}
    (hcc : ConnInv F_cur h vs hp R h1 vs_cur mx)
    (hcv_eq : h1.cur_vars = h.cur_vars) (hmv_eq : h1.max_vars = h.max_vars)
    (har_ptr : h1.arena = h.arena) (hval_ptr : h1.values = h.values)
    (htm_ptr : h1.tarjan_mark = h.tarjan_mark)
    (hws1_ptr : h1.work_stk1 = h.work_stk1) (hws2_ptr : h1.work_stk2 = h.work_stk2)
    (hnl_eq : (h.cur_vars <<< 1#64).toNat = 2 * h.cur_vars.toNat)
    (hnl_lt : 2 * h.cur_vars.toNat < 2 ^ 31)
    (cont : Expr Val Cont [])
    (hCont : ∀ (vs_a : ArrVals) (ma : Mem 64),
      ConnInv F_cur h vs hp R h1 vs_a ma → wp Γ Q X cont ma) :
    wp Γ Q X (Expr.group (sig := [[i64]]) (fun Js_2 => Blocks.cons (fun p_3 =>
      ccCmp64 .ult (Arg.var p_3.fst) (Arg.var (h.cur_vars <<< 1#64)) fun p_4 =>
      Expr.jnz (Arg.var p_4)
        (ccArr4 h.work_stk2 p_3.fst fun pw => Expr.store (Arg.imm (t := i32) 0) (Arg.var pw)
          (ccE64 (OpCode.add i64) (Arg.var p_3.fst) (Arg.imm 1) fun pn =>
           Expr.jump Js_2.fst (Arg.var pn, ())))
        cont) Blocks.nil) fun Js_2 => Expr.jump Js_2.fst (Arg.imm 0, ())) mx := by
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := by
    simpa [hcv_eq, hmv_eq] using hcc.hbd.toDenseHdrBounds.cur_vars_le
  have hws2_len : vs_cur.work_stk2.length = 2 * h.max_vars.toNat := by
    rw [← hmv_eq]; exact hcc.hlen .work_stk2 (by decide)
  have hm_carve := hcc.carve connPruneArrs connPruneArrs_sub connPruneArrs_nodup
  let R4 := ArrSet h1
    (List.filter (fun x => decide ¬x ∈ connPruneArrs) factorConnectArrs) vs_cur ⋆ R
  have hm_unp : (Eq (h1.At hp) ⋆ array (t := i32) h.arena vs_cur.arena ⋆
      array (t := i8) h.values vs_cur.values ⋆ array (t := i32) h.tarjan_mark vs_cur.tarjan_mark ⋆
      array (t := i32) h.work_stk1 vs_cur.work_stk1 ⋆
      array (t := i32) h.work_stk2 vs_cur.work_stk2 ⋆ R4) mx := by
    simpa only [connPruneArrs_eq, sep_assoc, har_ptr, hval_ptr, htm_ptr, hws1_ptr, hws2_ptr]
      using hm_carve
  let Inv4a : BitVec 64 → Mem 64 → Prop := fun i ma =>
    ∃ ws2a : List (BitVec 32), ws2a.length = vs_cur.work_stk2.length ∧
      i.toNat ≤ 2 * h.cur_vars.toNat ∧
      (Eq (h1.At hp) ⋆ array (t := i32) h.arena vs_cur.arena ⋆
        array (t := i8) h.values vs_cur.values ⋆ array (t := i32) h.tarjan_mark vs_cur.tarjan_mark ⋆
        array (t := i32) h.work_stk1 vs_cur.work_stk1 ⋆ array (t := i32) h.work_stk2 ws2a ⋆ R4) ma
  refine wp_while_state (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => 2 * h.cur_vars.toNat - i.toNat) Inv4a ?_ ?_
  · intro _ hLi
    sym => fsteps; all_goals ftactic =>
      first
      | exact rfl
      | exact ⟨vs_cur.work_stk2, rfl, Nat.zero_le _, hm_unp⟩
      | exact hLi 0#64 mx ⟨vs_cur.work_stk2, rfl, Nat.zero_le _, hm_unp⟩
  · intro _ i ma ⟨ws2a, hws2a_len, hi_le, hma⟩ ih4a
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i.toNat < 2 * h.cur_vars.toNat := by assumption
          have hi1 : (i + 1).toNat = i.toNat + 1 :=
            conn_bv64_add1 (n := 2 * h.cur_vars.toNat) hi_lt (by omega)
          rw [hi1]; omega
      · ftactic =>
          have hi_lt : i.toNat < 2 * h.cur_vars.toNat := by assumption
          have hi1 : (i + 1).toNat = i.toNat + 1 :=
            conn_bv64_add1 (n := 2 * h.cur_vars.toNat) hi_lt (by omega)
          rename_i ma' pk_a pk_ha lpk_a hma'; rw [pk_ha] at hma'
          exact ⟨ws2a.set i.toNat 0#32, by simp [hws2a_len], by rw [hi1]; omega,
            by simpa only [sep_assoc] using hma'⟩
      · ftactic =>
          have hma_pk : (Eq (h1.At hp) ⋆ ArrSet h1 connPruneArrs
              (vs_cur.set .work_stk2 ws2a) ⋆ R4) ma := by
            simpa only [connPruneArrs_eq, sep_assoc, har_ptr, hval_ptr, htm_ptr,
              hws1_ptr, hws2_ptr, ArrVals.set] using hma
          exact hCont (vs_cur.set .work_stk2 ws2a) ma
            (hcc.after_ws2 connPruneArrs_sub connPruneArrs_nodup (by decide) hws2a_len hma_pk)

private theorem conn_loop4_copy_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h h1 : FullHdr} {vs vs_b : ArrVals} {hp : BitVec 64}
    {R : Mem 64 → Prop} {mb : Mem 64}
    (hcb : ConnInv F_cur h vs hp R h1 vs_b mb)
    (hcv_eq : h1.cur_vars = h.cur_vars) (hmv_eq : h1.max_vars = h.max_vars)
    (har_ptr : h1.arena = h.arena) (hval_ptr : h1.values = h.values)
    (htm_ptr : h1.tarjan_mark = h.tarjan_mark)
    (hws1_ptr : h1.work_stk1 = h.work_stk1) (hws2_ptr : h1.work_stk2 = h.work_stk2)
    (hnl_eq : (h.cur_vars <<< 1#64).toNat = 2 * h.cur_vars.toNat)
    (hnl_lt : 2 * h.cur_vars.toNat < 2 ^ 31)
    (cont : Val i64 → Expr Val Cont [])
    (hCont : ∀ (p8 : BitVec 64) (vs_c : ArrVals) (mc : Mem 64),
      p8.toNat = 2 * h.cur_vars.toNat →
      ConnInv F_cur h vs hp R h1 vs_c mc → wp Γ Q X (cont p8) mc) :
    wp Γ Q X (Expr.group (sig := [[i64]]) (fun Js_4 => Blocks.cons (fun p_8 =>
      ccCmp64 .ult (Arg.var p_8.fst) (Arg.var (h.cur_vars <<< 1#64)) fun p_9 =>
      Expr.jnz (Arg.var p_9)
        (ccArr4 h.work_stk1 p_8.fst fun pw1 => ccArr4 h.work_stk2 p_8.fst fun pw2 =>
         Expr.load i32 (Arg.var pw2) fun ld => Expr.store (Arg.var ld) (Arg.var pw1)
           (ccE64 (OpCode.add i64) (Arg.var p_8.fst) (Arg.imm 1) fun pn =>
            Expr.jump Js_4.fst (Arg.var pn, ())))
        (cont p_8.fst)) Blocks.nil) fun Js_4 => Expr.jump Js_4.fst (Arg.imm 0, ())) mb := by
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := by
    simpa [hcv_eq, hmv_eq] using hcb.hbd.toDenseHdrBounds.cur_vars_le
  have hws1_len : vs_b.work_stk1.length = 2 * h.max_vars.toNat := by
    rw [← hmv_eq]; exact hcb.hlen .work_stk1 (by decide)
  have hws2_len : vs_b.work_stk2.length = 2 * h.max_vars.toNat := by
    rw [← hmv_eq]; exact hcb.hlen .work_stk2 (by decide)
  have hm_carve := hcb.carve connPruneArrs connPruneArrs_sub connPruneArrs_nodup
  let R_b := ArrSet h1
    (List.filter (fun x => decide ¬x ∈ connPruneArrs) factorConnectArrs) vs_b ⋆ R
  have hmb_unp : (Eq (h1.At hp) ⋆ array (t := i32) h.arena vs_b.arena ⋆
      array (t := i8) h.values vs_b.values ⋆ array (t := i32) h.tarjan_mark vs_b.tarjan_mark ⋆
      array (t := i32) h.work_stk1 vs_b.work_stk1 ⋆
      array (t := i32) h.work_stk2 vs_b.work_stk2 ⋆ R_b) mb := by
    simpa only [connPruneArrs_eq, sep_assoc, har_ptr, hval_ptr, htm_ptr, hws1_ptr, hws2_ptr]
      using hm_carve
  let Inv4c : BitVec 64 → Mem 64 → Prop := fun p8 mc =>
    ∃ ws1c : List (BitVec 32), ws1c.length = vs_b.work_stk1.length ∧
      p8.toNat ≤ 2 * h.cur_vars.toNat ∧
      (Eq (h1.At hp) ⋆ array (t := i32) h.arena vs_b.arena ⋆
        array (t := i8) h.values vs_b.values ⋆ array (t := i32) h.tarjan_mark vs_b.tarjan_mark ⋆
        array (t := i32) h.work_stk1 ws1c ⋆ array (t := i32) h.work_stk2 vs_b.work_stk2 ⋆ R_b) mc
  refine wp_while_state (ts := [i64]) (α := BitVec 64)
    (fun x => (x, ())) (fun p8 => 2 * h.cur_vars.toNat - p8.toNat) Inv4c ?_ ?_
  · intro _ hLi
    sym => fsteps; all_goals ftactic =>
      first
      | exact rfl
      | exact ⟨vs_b.work_stk1, rfl, Nat.zero_le _, hmb_unp⟩
      | exact hLi 0#64 mb ⟨vs_b.work_stk1, rfl, Nat.zero_le _, hmb_unp⟩
  · intro _ p8 mc ⟨ws1c, hws1c_len, hp8_le, hmc⟩ ih4c
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp8_lt : p8.toNat < 2 * h.cur_vars.toNat := by assumption
          have hp8_1 : (p8 + 1).toNat = p8.toNat + 1 :=
            conn_bv64_add1 (n := 2 * h.cur_vars.toNat) hp8_lt (by omega)
          rw [hp8_1]; omega
      · ftactic =>
          have hp8_lt : p8.toNat < 2 * h.cur_vars.toNat := by assumption
          have hp8_1 : (p8 + 1).toNat = p8.toNat + 1 :=
            conn_bv64_add1 (n := 2 * h.cur_vars.toNat) hp8_lt (by omega)
          rename_i mc' pk_c pk_hc lpk_c hmc'
          exact ⟨pk_c, by rw [lpk_c, hws1c_len], by rw [hp8_1]; omega,
            by simpa only [sep_assoc] using hmc'⟩
      · ftactic =>
          have hp8_eq : p8.toNat = 2 * h.cur_vars.toNat := by omega
          have hmc_pk : (Eq (h1.At hp) ⋆ ArrSet h1 connPruneArrs
              (vs_b.set .work_stk1 ws1c) ⋆ R_b) mc := by
            simpa only [connPruneArrs_eq, sep_assoc, har_ptr, hval_ptr, htm_ptr,
              hws1_ptr, hws2_ptr, ArrVals.set] using hmc
          exact hCont p8 (vs_b.set .work_stk1 ws1c) mc hp8_eq
            (hcb.after_ws1 connPruneArrs_sub connPruneArrs_nodup (by decide) hws1c_len hmc_pk)

private theorem conn_loop4_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {hp : BitVec 64}
    {R : Mem 64 → Prop} {h1 : FullHdr} {vs4 : ArrVals} {m3 : Mem 64}
    {dl0 cands0 p3_0 : BitVec 64}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (_hbd : FactorHdrBounds h)
    (hc4 : ConnInv F_cur h vs hp R h1 vs4 m3)
    (hcv_eq : h1.cur_vars = h.cur_vars)
    (hmv_eq : h1.max_vars = h.max_vars)
    (hal_eq : h1.arena_len = h.arena_len)
    (_hcap_eq : h1.arena_cap = h.arena_cap)
    (har_ptr : h1.arena = h.arena)
    (hval_ptr : h1.values = h.values)
    (hws1_ptr : h1.work_stk1 = h.work_stk1)
    (hws2_ptr : h1.work_stk2 = h.work_stk2)
    (htm_ptr : h1.tarjan_mark = h.tarjan_mark)
    (hnl_eq : (h.cur_vars <<< 1#64).toNat = 2 * h.cur_vars.toNat)
    (hnl_lt : 2 * h.cur_vars.toNat < 2 ^ 31)
    (cont : Tup Val [i64, i64, i64, i32] → Expr Val Cont [])
    (hCont : ∀ (vs4' : ArrVals) (st' : Tup Val [i64, i64, i64, i32]) (m4 : Mem 64),
      ConnInv F_cur h vs hp R h1 vs4' m4 → wp Γ Q X (cont st') m4) :
    wp Γ Q X (connLoop4Ast hp (h.cur_vars <<< 1#64) h.arena h.values
      h.work_stk1 h.work_stk2 h.tarjan_mark dl0 cands0 p3_0 cont) m3 := by
  unfold connLoop4Ast
  have hNextP := arenaNextArr_of_spec connPruneArrs hNext
  let InvOut : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 → Mem 64 → Prop :=
    fun _ mx => ∃ vs_x : ArrVals, ConnInv F_cur h vs hp R h1 vs_x mx
  refine wp_join_state (ts := [i64, i64, i64, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32)
    (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2, ())) InvOut ?_ ?_
  · intro _ ⟨a, b, c, d⟩ mx ⟨vs_x, hcx⟩
    rw [Blocks.get_here]; exact hCont vs_x (a, b, c, d, ()) mx hcx
  · intro J_exit hJs
    refine wp_while_state (ts := [i64, i64, i64, i32])
      (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32)
      (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2, ()))
      (fun st => 2 - st.2.2.2.toNat) InvOut ?_ ?_
    · intro _ hLi; sym => fsteps; all_goals ftactic =>
        first | exact rfl | exact ⟨vs4, hc4⟩ | exact hLi (dl0, cands0, p3_0, 0#32) m3 ⟨vs4, hc4⟩
    · intro J_loop ⟨dl, cands, p_cur, rnd⟩ mx ⟨vs_cur, hcc⟩ ih
      rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hrnd_lt : rnd.toNat < 2 := by assumption
            have hcands_gt : 0 < cands.toNat := by assumption
            refine conn_loop4_zero_ws2_wp hcc hcv_eq hmv_eq har_ptr hval_ptr htm_ptr
              hws1_ptr hws2_ptr hnl_eq hnl_lt _ fun vs_a ma hc_a => ?_
            let Inv4b : BitVec 64 × BitVec 64 → Mem 64 → Prop := fun (p4, _) mb =>
              ∃ vs_b : ArrVals, ConnInv F_cur h vs hp R h1 vs_b mb ∧
                (p4.toNat = h.arena_len.toNat ∨
                 p4.toNat ∈ arenaClauseRefs vs_b.arena h.arena_len.toNat)
            refine wp_while_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
              (fun (p4, nc) => (p4, nc, ()))
              (fun (p4, _) => h.arena_len.toNat - p4.toNat) Inv4b ?_ ?_
            · intro _ hLi4b; sym => fsteps; all_goals ftactic =>
                first
                | exact rfl
                | exact ⟨vs_a, hc_a, by simpa [hal_eq] using conn_arena_zero hc_a.har⟩
                | exact hLi4b (0#64, 0#64) ma
                    ⟨vs_a, hc_a, by simpa [hal_eq] using conn_arena_zero hc_a.har⟩
            · intro _ ⟨p4, nc⟩ mb ⟨vs_b, hcb, hp4_in⟩ ih4b
              rw [Blocks.get_here]; dsimp only
              have hcb_bd := hcb.hbd; have hcb_len := hcb.hlen; have hcb_har := hcb.har
              have har_lenb : vs_b.arena.length = h1.arena_cap.toNat := hcb_len .arena (by decide)
              have hvl_lenb : vs_b.values.length = 2 * h1.max_vars.toNat :=
                hcb_len .values (by decide)
              have htm_lenb : vs_b.tarjan_mark.length = 2 * h1.max_vars.toNat :=
                hcb_len .tarjan_mark (by decide)
              have hws1_lenb : vs_b.work_stk1.length = 2 * h1.max_vars.toNat :=
                hcb_len .work_stk1 (by decide)
              have hws2_lenb : vs_b.work_stk2.length = 2 * h1.max_vars.toNat :=
                hcb_len .work_stk2 (by decide)
              have hmb_pk := hcb.carve connPruneArrs connPruneArrs_sub connPruneArrs_nodup
              let R_b := ArrSet h1
                (List.filter (fun x => decide ¬x ∈ connPruneArrs) factorConnectArrs) vs_b ⋆ R
              have hmb_unp : (Eq (h1.At hp) ⋆ array (t := i32) h.arena vs_b.arena ⋆
                  array (t := i8) h.values vs_b.values ⋆
                  array (t := i32) h.tarjan_mark vs_b.tarjan_mark ⋆
                  array (t := i32) h.work_stk1 vs_b.work_stk1 ⋆
                  array (t := i32) h.work_stk2 vs_b.work_stk2 ⋆ R_b) mb := by
                simpa only [connPruneArrs_eq, sep_assoc, har_ptr, hval_ptr, htm_ptr,
                  hws1_ptr, hws2_ptr] using hmb_pk
              clear hmb_pk
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hp4_lt : p4.toNat < h1.arena_len.toNat := by assumption
                    have hp4_ref :
                        p4.toNat ∈ arenaClauseRefs vs_b.arena h.arena_len.toNat := by
                      rcases hp4_in with heq | hin
                      · exact False.elim (by rw [← hal_eq] at heq; omega)
                      · exact hin
                    have hp4_ref1 :
                        p4.toNat ∈ arenaClauseRefs vs_b.arena h1.arena_len.toNat := by
                      simpa [hal_eq] using hp4_ref
                    have hal_le_ar : h1.arena_len.toNat ≤ vs_b.arena.length := by
                      rw [har_lenb]; exact hcb_bd.toDenseHdrBounds.arena_len_le
                    obtain ⟨hp4_p3_le, _, _, _, _⟩ := hcb_har.refs_wf p4.toNat hp4_ref1
                    obtain ⟨hp4_32, hp4_ne, hp4_u31⟩ := conn_arena_lt32 hcb_bd hp4_lt
                    have hp4_ar0 : p4.toNat < vs_b.arena.length := by omega
                    have hp4_2_eq : (p4 + 2).toNat = p4.toNat + 2 :=
                      conn_bv64_add2 (n := h1.arena_len.toNat) (by omega)
                        (by have := hcb_bd.toDenseHdrBounds.arena_len_le
                            have := hcb_bd.toDenseHdrBounds.arena_cap_lt
                            unfold Ref.dimacsBound at *; omega)
                    have hp4_ar2 : (p4 + 2).toNat < vs_b.arena.length := by omega
                    obtain ⟨hp4_lt_nxt, hnxt_le⟩ := conn_arenaNext_gt hcb_har hp4_ref1
                    have hnxt_u32 :
                        Arena.arenaNextOff vs_b.arena h1.arena_len.toNat p4.toNat < 2 ^ 32 := by
                      have hcap_lt := hcb_bd.toDenseHdrBounds.arena_cap_lt
                      have hlen_le := hcb_bd.toDenseHdrBounds.arena_len_le
                      dsimp [Ref.dimacsBound] at hcap_lt; omega
                    sym => fsteps_nogrp; ftactic =>
                      have hmb_pk2 :
                          (Eq (h1.At hp) ⋆ ArrSet h1 connPruneArrs vs_b ⋆ R_b) mb := by
                        simpa only [connPruneArrs_eq, sep_assoc, har_ptr, hval_ptr,
                          htm_ptr, hws1_ptr, hws2_ptr] using hmb_unp
                      clear hmb_unp
                      fcall hNextP
                      · have hp_next_eq : (BitVec.setWidth 64 (BitVec.ofNat 32
                            (Arena.arenaNextOff vs_b.arena h1.arena_len.toNat
                              (BitVec.setWidth 32 p4).toNat))).toNat =
                            Arena.arenaNextOff vs_b.arena h1.arena_len.toNat p4.toNat := by
                          rw [hp4_32]; exact conn_bv64_next_toNat hnxt_u32
                        have hmb_unp2 : (Eq (h1.At hp) ⋆ array (t := i32) h.arena vs_b.arena ⋆
                            array (t := i8) h.values vs_b.values ⋆
                            array (t := i32) h.tarjan_mark vs_b.tarjan_mark ⋆
                            array (t := i32) h.work_stk1 vs_b.work_stk1 ⋆
                            array (t := i32) h.work_stk2 vs_b.work_stk2 ⋆ R_b) mb := by
                          simpa only [connPruneArrs_eq, sep_assoc, har_ptr, hval_ptr,
                            htm_ptr, hws1_ptr, hws2_ptr] using hmb_pk2
                        clear hmb_pk2
                        sym => fsteps_nogrp; ftactic =>
                          let InvNext : BitVec 64 → Mem 64 → Prop := fun _ mn =>
                            ∃ vs_n : ArrVals, ConnInv F_cur h vs hp R h1 vs_n mn ∧
                              vs_n.arena = vs_b.arena
                          refine wp_join_state (ts := [i64]) (α := BitVec 64)
                            (fun x => (x, ())) InvNext ?_ ?_
                          · intro _ nc' mn ⟨vs_n, hcn, hvs_n_ar⟩
                            rw [Blocks.get_here]
                            have hnxt_in : Arena.arenaNextOff vs_b.arena h1.arena_len.toNat
                                p4.toNat = h.arena_len.toNat ∨
                                Arena.arenaNextOff vs_b.arena h1.arena_len.toNat p4.toNat ∈
                                  arenaClauseRefs vs_n.arena h.arena_len.toNat := by
                              rw [hvs_n_ar, ← hal_eq]
                              exact conn_arena_step hcb_har hp4_ref1
                            sym => fsteps; all_goals ftactic =>
                              first
                              | exact rfl
                              | exact (by dsimp only; rw [hp_next_eq, ← hal_eq]; omega)
                              | exact ⟨vs_n, hcn, by rw [hp_next_eq]; exact hnxt_in⟩
                              | (refine ih4b (_, _) mn ?_ ?_
                                 · dsimp only; rw [hp_next_eq, ← hal_eq]; omega
                                 · exact ⟨vs_n, hcn, by rw [hp_next_eq]; exact hnxt_in⟩)
                          · intro _ hJs_next
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hsz_eq : vs_b.arena[p4.toNat + 2].toNat =
                                      (vs_b.arena[p4.toNat + 2]?.getD 0#32).toNat := by
                                    rw [List.getElem?_eq_getElem (by omega)]; rfl
                                  have h_ld : vs_b.arena[p4.toNat] &&&
                                      (524288#32 ||| 4194304#32) = 0#32 := by assumption
                                  have hhdr_ok : vs_b.arena[p4.toNat]?.getD 0#32 &&&
                                      (524288#32 ||| 4194304#32) = 0#32 := by
                                    rw [List.getElem?_eq_getElem hp4_ar0]; exact h_ld
                                  have hsz_le : vs_b.arena[p4.toNat + 2].toNat ≤ 5 := by assumption
                                  have hm_elig := conn_elig_mem_of_prune hmb_unp2
                                  refine conn_clause_elig_wp hcb_bd har_lenb hvl_lenb htm_lenb
                                    hws1_lenb hcb_har hp4_ref1 hhdr_ok hsz_eq hsz_le hm_elig _ ?_
                                  · intro keep k
                                    let InvInc : BitVec 64 × BitVec 32 → Mem 64 → Prop :=
                                      fun _ mi => ∃ vs_i : ArrVals,
                                        ConnInv F_cur h vs hp R h1 vs_i mi ∧ vs_i.arena = vs_b.arena
                                    refine wp_join_state (ts := [i64, i32])
                                      (α := BitVec 64 × BitVec 32)
                                      (fun (a, b) => (a, b, ())) InvInc ?_ ?_
                                    · intro _ ⟨nc', _⟩ mi ⟨vs_i, hci, hvs_i_ar⟩
                                      rw [Blocks.get_here]
                                      sym => fsteps; all_goals ftactic =>
                                        first
                                        | exact rfl
                                        | exact ⟨vs_i, hci, hvs_i_ar⟩
                                        | exact hJs_next nc' mi ⟨vs_i, hci, hvs_i_ar⟩
                                    · intro _ hJs_inc
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hm_bump := conn_bump_mem_of_prune hmb_unp2
                                            refine conn_prune_bump_wp hcb_bd har_lenb hws2_lenb
                                              hcb_har hp4_ref1 hhdr_ok hsz_eq hm_bump _ ?_
                                            · intro ws2_n pk mn hws2n_len hmn
                                              have hmn' := conn_prune_of_bump_mem hmn
                                              have hmk_pk : (Eq (h1.At hp) ⋆ ArrSet h1 connPruneArrs
                                                  (vs_b.set .work_stk2 ws2_n) ⋆ R_b) mn := by
                                                simpa only [connPruneArrs_eq, sep_assoc, har_ptr,
                                                  hval_ptr, htm_ptr, hws1_ptr, hws2_ptr,
                                                  ArrVals.set] using hmn'
                                              have hc_k := hcb.after_ws2 connPruneArrs_sub
                                                connPruneArrs_nodup (by decide) hws2n_len hmk_pk
                                              sym => fsteps; all_goals ftactic =>
                                                first
                                                | exact rfl
                                                | exact ⟨_, hc_k, rfl⟩
                                                | exact hJs_inc (nc + 1, pk) mn ⟨_, hc_k, rfl⟩
                                        · ftactic =>
                                            first
                                            | exact ⟨vs_b, hcb, rfl⟩
                                            | exact hJs_inc (nc, k) mb ⟨vs_b, hcb, rfl⟩
                              all_goals ftactic =>
                                first
                                | exact ⟨vs_b, hcb, rfl⟩
                                | exact hJs_next nc mb ⟨vs_b, hcb, rfl⟩
                      · decide
                      · exact connPruneArrs_nodup
                      · exact hcb_bd.toDenseHdrBounds.arena_cap_lt
                      · exact fun a ha => hcb_len a (connPruneArrs_sub ha)
                · ftactic =>
                    have hp4_nlt : ¬p4.toNat < h1.arena_len.toNat := by assumption
                    refine conn_loop4_copy_wp hcb hcv_eq hmv_eq har_ptr hval_ptr htm_ptr hws1_ptr
                      hws2_ptr hnl_eq hnl_lt (fun p8 => ccCmp64 .eq (@Arg.var Val i64 nc)
                        (@Arg.var Val i64 cands) fun p_10 => Expr.jnz (Arg.var p_10)
                          (Expr.jump (ts := [i64, i64, i64, i32]) J_exit (Arg.var p8,
                            @Arg.var Val i64 cands, @Arg.var Val i64 p4,
                            @Arg.var Val i32 rnd, ()))
                          (ccE32 (OpCode.add i32) (@Arg.var Val i32 rnd) (Arg.imm 1) fun pr =>
                            Expr.jump (ts := [i64, i64, i64, i32]) J_loop (Arg.var p8,
                              @Arg.var Val i64 nc, @Arg.var Val i64 p4, Arg.var pr, ())))
                      fun p8 vs_c mc _ hc_c => ?_
                    sym =>
                      fsteps_nogrp
                      all_goals ftactic =>
                        have hrnd1 : (rnd + 1).toNat = rnd.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        first
                        | exact rfl
                        | exact (by dsimp only; rw [hrnd1]; omega)
                        | exact ⟨_, hc_c⟩
                        | exact hJs (p8, cands, p4, rnd) mc ⟨_, hc_c⟩
                        | exact ih (p8, nc, p4, rnd + 1) mc
                            (by dsimp only; rw [hrnd1]; omega) ⟨_, hc_c⟩
        · ftactic =>
            first | exact ⟨vs_cur, hcc⟩ | exact hJs (dl, cands, p_cur, rnd) mx ⟨vs_cur, hcc⟩
        · ftactic =>
            first | exact ⟨vs_cur, hcc⟩ | exact hJs (dl, cands, p_cur, rnd) mx ⟨vs_cur, hcc⟩

private theorem conn_loop6_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {hp : BitVec 64}
    {R : Mem 64 → Prop} {h_in : FullHdr} {vs_in : ArrVals} {m_in : Mem 64}
    (hDeg : Γ.Has "kissat_factor_count_literal_degree" factorCountLitDegSpec)
    (hc6 : ConnInv F_cur h vs hp R h_in vs_in m_in)
    (hcv_eq : h_in.cur_vars = h.cur_vars)
    (_hmv_eq : h_in.max_vars = h.max_vars)
    (hwv_ptr : h_in.watch_vec = h.watch_vec)
    (hrp_ptr : h_in.repr = h.repr)
    (hnl_eq : (h.cur_vars <<< 1#64).toNat = 2 * h.cur_vars.toNat)
    (hnl_lt : 2 * h.cur_vars.toNat < 2 ^ 31)
    (cont : Expr Val Cont [])
    (hCont : ∀ (vs6' : ArrVals) (m6 : Mem 64),
      ConnInv F_cur h vs hp R h_in vs6' m6 → wp Γ Q X cont m6) :
    wp Γ Q X (connLoop6Ast hp (h.cur_vars <<< 1#64) h.repr cont) m_in := by
  unfold connLoop6Ast
  have hc6_bd := hc6.hbd; have hc6_len := hc6.hlen
  have hrp_len0 : vs_in.repr.length = 2 * h_in.max_vars.toNat := hc6_len .repr (by decide)
  have hcv_le : h_in.cur_vars.toNat ≤ h_in.max_vars.toNat := hc6_bd.toDenseHdrBounds.cur_vars_le
  have hmv_lt : h_in.max_vars.toNat < 2 * Ref.dimacsBound := hc6_bd.toDenseHdrBounds.max_vars_lt
  have hc6_carve := hc6.carve connDegArrs (by decide) (by decide)
  let R6 := ArrSet h_in (factorConnectArrs.filter fun x => decide (x ∉ connDegArrs)) vs_in ⋆ R
  have hc6_mem : (Eq (h_in.At hp) ⋆ array (t := i32) h.watch_vec vs_in.watch_vec ⋆
      array (t := i32) h.repr vs_in.repr ⋆ R6) m_in := by
    rw [show ArrSet h_in connDegArrs vs_in =
        (array (t := i32) h.watch_vec vs_in.watch_vec ⋆ array (t := i32) h.repr vs_in.repr) by
      simp only [connDegArrs, ArrSet, List.map, ArrSet.sepL, arrAtom, hwv_ptr, hrp_ptr]; ac_rfl]
      at hc6_carve
    simpa only [sep_assoc] using hc6_carve
  clear hc6_carve
  let Inv6 : BitVec 64 → Mem 64 → Prop := fun i mx =>
    ∃ rp : List (BitVec 32), rp.length = vs_in.repr.length ∧ i.toNat ≤ 2 * h.cur_vars.toNat ∧
      (Eq (h_in.At hp) ⋆ array (t := i32) h.watch_vec vs_in.watch_vec ⋆
        array (t := i32) h.repr rp ⋆ R6) mx
  refine wp_while_state1 (t := i64) (α := BitVec 64)
    (fun i => i) (fun i => 2 * h.cur_vars.toNat - i.toNat) Inv6 ?_ ?_
  · intro _ hL; sym => fsteps; ftactic => exact ⟨vs_in.repr, rfl, Nat.zero_le _, hc6_mem⟩
  · intro _ i mx ⟨rp, hrp_len, hi_le, hmx⟩ ih
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hi_lt : i.toNat < 2 * h.cur_vars.toNat := by
            try change i.toNat < 2 * h.cur_vars.toNat % 2 ^ 64 at *
            omega
          have hi1 : (i + 1).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hi32 : (BitVec.setWidth 32 i).toNat = i.toNat := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
          let R_deg := array (t := i32) h.repr rp ⋆ R6
          have hmx_deg : (Eq (h_in.At hp) ⋆ ArrSet h_in factorCountDegArrs vs_in ⋆ R_deg) mx := by
            rw [show ArrSet h_in factorCountDegArrs vs_in =
                array (t := i32) h.watch_vec vs_in.watch_vec by
              simp only [factorCountDegArrs, ArrSet, List.map, ArrSet.sepL, arrAtom, hwv_ptr]
              ac_rfl]
            simpa only [sep_assoc, R_deg] using hmx
          clear hmx
          fcall hDeg
          · have hmx_s : (Eq (h_in.At hp) ⋆ array (t := i32) h.watch_vec vs_in.watch_vec ⋆
                array (t := i32) h.repr rp ⋆ R6) mx := by
              rw [show ArrSet h_in factorCountDegArrs vs_in =
                  array (t := i32) h.watch_vec vs_in.watch_vec by
                simp only [factorCountDegArrs, ArrSet, List.map, ArrSet.sepL, arrAtom, hwv_ptr]
                ac_rfl] at hmx_deg
              simpa only [sep_assoc, R_deg] using hmx_deg
            clear hmx_deg
            have hi_rp : i.toNat < rp.length := by
              have : i.toNat < 2 * h_in.cur_vars.toNat := by rw [hcv_eq]; exact hi_lt
              omega
            sym => fsteps; all_goals ftactic =>
              first
              | exact rfl
              | exact (by rw [hi1]; omega)
              | (rename_i mx' pk pk_h lpk hmx'
                 rw [pk_h] at hmx'
                 first
                 | exact ⟨rp.set i.toNat _, by simp [hrp_len], by rw [hi1]; omega,
                     by simpa only [sep_assoc] using hmx'⟩
                 | exact ih (i + 1) mx' (by rw [hi1]; omega)
                     ⟨rp.set i.toNat _, by simp [hrp_len], by rw [hi1]; omega,
                       by simpa only [sep_assoc] using hmx'⟩)
          · exact fun a ha => hc6_len a (by revert a ha; decide)
      · ftactic =>
          have hmx_pk : (Eq (h_in.At hp) ⋆ ArrSet h_in connDegArrs (vs_in.set .repr rp) ⋆ R6)
              mx := by
            rw [show ArrSet h_in connDegArrs (vs_in.set .repr rp) =
                (array (t := i32) h.watch_vec vs_in.watch_vec ⋆ array (t := i32) h.repr rp) by
              simp only [connDegArrs, ArrSet, List.map, ArrSet.sepL, arrAtom, hwv_ptr, hrp_ptr,
                ArrVals.set]
              ac_rfl]
            simpa only [sep_assoc] using hmx
          have hc6' := hc6.after_rp (by decide) (by decide) (by decide) hrp_len hmx_pk
          exact hCont (vs_in.set .repr rp) mx hc6'

private theorem conn_push_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {hp p5 : BitVec 64}
    {sz : BitVec 32} {R : Mem 64 → Prop} {h_in : FullHdr} {vs_in : ArrVals} {m_in : Mem 64}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hc : ConnInv F_cur h vs hp R h_in vs_in m_in)
    (hp5_ref : p5.toNat ∈ arenaClauseRefs vs_in.arena h_in.arena_len.toNat)
    (hhdr_ok : vs_in.arena[p5.toNat]?.getD 0#32 &&& (524288#32 ||| 4194304#32) = 0#32)
    (hsz_eq : sz.toNat = (vs_in.arena[p5.toNat + 2]?.getD 0#32).toNat)
    (cont : Tup (Arg Val) [i32] → Expr Val Cont [])
    (hCont : ∀ (h_out : FullHdr) (vs_out : ArrVals) (pk : BitVec 32) (m_out : Mem 64),
      ConnInv F_cur h vs hp R h_out vs_out m_out →
      wp Γ Q X (cont (Arg.var pk, ())) m_out) :
    wp Γ Q X (connPushLoopAst hp h.arena p5 sz cont) m_in := by
  unfold connPushLoopAst
  have hPushArr := pushWatchArr_of_spec connPushArrs hPush
  have h_in_al : h_in.arena_len = h.arena_len := by
    rcases hc.1 with ⟨_, _, _, h0⟩; rw [h0]; rfl
  let InvK : BitVec 32 → Mem 64 → Prop := fun pk mk =>
    ∃ (h_k : FullHdr) (vs_k : ArrVals),
      ConnInv F_cur h vs hp R h_k vs_k mk ∧
      pk.toNat ≤ (vs_in.arena[p5.toNat + 2]?.getD 0#32).toNat
  refine wp_while_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
    (fun pk => (vs_in.arena[p5.toNat + 2]?.getD 0#32).toNat - pk.toNat) InvK ?_ ?_
  · intro _ hLi
    sym => fsteps; all_goals ftactic =>
      first
      | exact rfl
      | exact ⟨h_in, vs_in, hc, Nat.zero_le _⟩
      | exact hLi 0#32 m_in ⟨h_in, vs_in, hc, Nat.zero_le _⟩
  · intro _ pk mk ⟨h_k, vs_k, hck, hpk_le⟩ ihk
    rw [Blocks.get_here]; dsimp only
    have hpk_bd := hck.hbd; have hpk_len := hck.hlen; have hpk_har := hck.har
    rcases hck.1 with ⟨wc, wuc, oc, h_keq⟩
    have hk_ar_ptr : h_k.arena = h.arena := by rw [h_keq]; rfl
    have hk_al_eq : h_k.arena_len = h.arena_len := by rw [h_keq]; rfl
    have har_lenk : vs_k.arena.length = h_k.arena_cap.toNat := hpk_len .arena (by decide)
    have har_eqk : vs_k.arena = vs_in.arena := by rw [hck.9, hc.9]
    have hm_carve := hck.carve connPushArrs (by decide) (by decide)
    let R_k := ArrSet h_k (factorConnectArrs.filter fun x => decide (x ∉ connPushArrs)) vs_k ⋆ R
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hpk_lt_s : pk.toNat < (vs_in.arena[p5.toNat + 2]?.getD 0#32).toNat := by
            rw [← hsz_eq]; assumption
          have hp5_refk : p5.toNat ∈ arenaClauseRefs vs_k.arena h_k.arena_len.toNat := by
            rw [har_eqk, hk_al_eq, ← h_in_al]; exact hp5_ref
          have hhdr_okk :
              vs_k.arena[p5.toNat]?.getD 0#32 &&& (524288#32 ||| 4194304#32) = 0#32 := by
            rw [har_eqk]; exact hhdr_ok
          have hpk_lt_k : pk.toNat < (vs_k.arena[p5.toNat + 2]?.getD 0#32).toNat := by
            rw [har_eqk]; exact hpk_lt_s
          obtain ⟨hc_idx, har_idx, _⟩ :=
            conn_loop3_lit_bounds hpk_bd rfl rfl har_lenk hpk_har hp5_refk hhdr_okk hpk_lt_k
          have har_in : (p5 + 3 + BitVec.setWidth 64 pk).toNat < vs_k.arena.length := by
            change (p5 + 3#64 + BitVec.setWidth 64 pk).toNat < vs_k.arena.length
            rw [hc_idx]; exact har_idx
          obtain ⟨hp5_p3, _, _, _, _⟩ := hpk_har.refs_wf p5.toNat hp5_refk
          have hp5_lt : p5.toNat < h_k.arena_len.toNat := by omega
          obtain ⟨hp5_32, hp5_ne, hp5_u31⟩ := conn_arena_lt32 hpk_bd hp5_lt
          have hmk_unp : (Eq (h_k.At hp) ⋆ array (t := i32) h.arena vs_k.arena ⋆
              (array (t := i8) h_k.values vs_k.values ⋆
               array (t := i32) h_k.tarjan_mark vs_k.tarjan_mark ⋆
               array (t := i32) h_k.work_stk1 vs_k.work_stk1 ⋆
               array (t := i32) h_k.watch_vec vs_k.watch_vec ⋆
               array (t := i32) h_k.watch_stk vs_k.watch_stk ⋆
               array (t := i32) h_k.wsort vs_k.wsort ⋆ R_k)) mk := by
            rw [connPushArrs_eq, hk_ar_ptr] at hm_carve; simpa only [sep_assoc] using hm_carve
          clear hm_carve
          sym =>
            fsteps_nogrp
            ftactic =>
              have hmk_pk : (Eq (h_k.At hp) ⋆ ArrSet h_k connPushArrs vs_k ⋆ R_k) mk := by
                rw [connPushArrs_eq, hk_ar_ptr]; simpa only [sep_assoc] using hmk_unp
              clear hmk_unp
              fcall hPushArr
              · rename_i ok wvec' wstk' wsort' wlen' wu' mk'
                  hwbd' hlen' hwl' hpres hok_t hok_f
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hpk1 : (pk + 1).toNat = pk.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      rw [hpk1]; omega
                  · ftactic =>
                      have hpk1 : (pk + 1).toNat = pk.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      obtain ⟨hlit_cv, _, hwsz, hpres_lit, hnew_w, _⟩ := hok_t (by assumption)
                      have hc_32_eq : (BitVec.setWidth 32 p5).toNat = p5.toNat := hp5_32
                      have hcr_ref : (BitVec.setWidth 32 p5).toNat ∈
                          arenaClauseRefs vs_k.arena h_k.arena_len.toNat := by
                        rw [hc_32_eq]; exact hp5_refk
                      have hfw' := conn_factorWatchesInv_of_push rfl
                        (hpk_len .watch_stk (by decide)) hpk_bd.wlen_le hck.hfw hwl'
                        hpres hlit_cv hwsz hpres_lit (by simpa only [Nat.add_zero] using hnew_w)
                        (by rw [hc_32_eq]; exact hp5_u31) hcr_ref
                      have hm_pk : (Eq ((factorFlushHdr h_k wlen' wu').At hp) ⋆
                          ArrSet (factorFlushHdr h_k wlen' wu') connPushArrs
                            (((vs_k.set .watch_vec wvec').set .watch_stk wstk').set .wsort
                              wsort') ⋆ R_k) mk' := by rw [← sep_assoc] at hm; exact hm
                      have hc' := hck.after_push hwbd' hlen' hfw' hm_pk
                      exact ⟨_, _, hc', by rw [hpk1]; omega⟩
                  · ftactic =>
                      rename_i mk'' hm_oom
                      obtain ⟨hpres_lit, _⟩ := hok_f (by assumption)
                      have hpres_all : ∀ l < 2 * h_k.cur_vars.toNat,
                          Dense.watchSize wvec' l = Dense.watchSize vs_k.watch_vec l ∧
                          ∀ k < Dense.watchSize vs_k.watch_vec l,
                            wstk'[Dense.watchOff wvec' l + k]? =
                              vs_k.watch_stk[Dense.watchOff vs_k.watch_vec l + k]? := by
                        intro l hl
                        by_cases heq : l = vs_k.arena[p5.toNat + pk.toNat + 3].toNat
                        · rw [heq]; exact hpres_lit (by rw [← heq]; exact hl)
                        · exact hpres l hl heq
                      have hfw' := factorWatchesInv_of_defrag hck.hfw hwl' hpres_all
                      have hm_pk : (Eq ((factorFlushHdr h_k wlen' wu').At hp) ⋆
                          ArrSet (factorFlushHdr h_k wlen' wu') connPushArrs
                            (((vs_k.set .watch_vec wvec').set .watch_stk wstk').set .wsort
                              wsort') ⋆ R_k) mk' := by rw [← sep_assoc] at hm; exact hm
                      have hc_pre := hck.after_push hwbd' hlen' hfw' hm_pk
                      have hRk_eq : ArrSet (factorFlushHdr h_k wlen' wu')
                          (factorConnectArrs.filter fun x => decide (x ∉ connPushArrs))
                          (((vs_k.set .watch_vec wvec').set .watch_stk wstk').set .wsort
                            wsort') ⋆ R = R_k := by
                        simp only [R_k, factorConnectArrs, connPushArrs, ArrSet, List.filter,
                          arrAtom, ArrVals.set]
                        rfl
                      have hm_oom' : (Eq (((factorFlushHdr h_k wlen' wu').set_oom 1#64).At hp) ⋆
                          ArrSet (factorFlushHdr h_k wlen' wu') connPushArrs
                            (((vs_k.set .watch_vec wvec').set .watch_stk wstk').set .wsort
                              wsort') ⋆
                          (ArrSet (factorFlushHdr h_k wlen' wu')
                            (factorConnectArrs.filter fun x => decide (x ∉ connPushArrs))
                            (((vs_k.set .watch_vec wvec').set .watch_stk wstk').set .wsort
                              wsort') ⋆ R)) mk'' := by
                        rw [hRk_eq]
                        rw [← sep_assoc] at hm_oom
                        exact hm_oom
                      have hc_oom := hc_pre.after_oom1 hm_oom'
                      exact hCont _ _ pk mk'' hc_oom
              · decide
              · decide
              · exact factorHdrBounds_toWatch hpk_bd
              · exact fun a ha => hpk_len a (by revert a ha; decide)
              · exact hck.hfw.layout
      · ftactic => sym => fsteps_nogrp; ftactic => exact hCont h_k vs_k pk mk hck

private theorem conn_loop5_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals} {hp : BitVec 64}
    {R : Mem 64 → Prop} {h_in : FullHdr} {vs_in : ArrVals} {m_in : Mem 64}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hc5 : ConnInv F_cur h vs hp R h_in vs_in m_in)
    (inner : Expr Val Cont [])
    (hInner : ∀ (h_out : FullHdr) (vs_out : ArrVals) (m_out : Mem 64),
      ConnInv F_cur h vs hp R h_out vs_out m_out → wp Γ Q X inner m_out) :
    wp Γ Q X (connLoop5Ast hp h.arena h.values h.work_stk1 h.tarjan_mark inner) m_in := by
  unfold connLoop5Ast
  have hNextP := arenaNextArr_of_spec connPruneArrs hNext
  let Inv5 : BitVec 64 → Mem 64 → Prop := fun p5 m5 =>
    ∃ (h5 : FullHdr) (vs5 : ArrVals), ConnInv F_cur h vs hp R h5 vs5 m5 ∧
      (p5.toNat = h.arena_len.toNat ∨ p5.toNat ∈ arenaClauseRefs vs5.arena h.arena_len.toNat)
  refine wp_while_state1 (t := i64) (α := BitVec 64)
    (fun p5 => p5) (fun p5 => h.arena_len.toNat - p5.toNat) Inv5 ?_ ?_
  · intro _ hL
    have h0_al : h_in.arena_len = h.arena_len := by rcases hc5.1 with ⟨_, _, _, h0⟩; rw [h0]; rfl
    have hz := conn_arena_zero hc5.har; rw [h0_al] at hz
    sym =>
      fsteps
      all_goals ftactic =>
        first
        | exact rfl
        | exact ⟨h_in, vs_in, hc5, hz⟩
        | exact hL 0#64 m_in ⟨h_in, vs_in, hc5, hz⟩
  · intro _ p5 m5 ⟨h5, vs5, hc5', hp5_in⟩ ih5
    rw [Blocks.get_here]; dsimp only
    rcases hc5'.1 with ⟨wc, wuc, oc, h5_eq⟩
    have h5_bd := hc5'.hbd; have h5_len := hc5'.hlen; have h5_har := hc5'.har
    have h5_al : h5.arena_len = h.arena_len := by rw [h5_eq]; rfl
    have h5_ar : h5.arena = h.arena := by rw [h5_eq]; rfl
    have h5_val : h5.values = h.values := by rw [h5_eq]; rfl
    have h5_tm : h5.tarjan_mark = h.tarjan_mark := by rw [h5_eq]; rfl
    have h5_ws1 : h5.work_stk1 = h.work_stk1 := by rw [h5_eq]; rfl
    have h5_ws2 : h5.work_stk2 = h.work_stk2 := by rw [h5_eq]; rfl
    have har_len : vs5.arena.length = h5.arena_cap.toNat := h5_len .arena (by decide)
    have hvl_len : vs5.values.length = 2 * h5.max_vars.toNat := h5_len .values (by decide)
    have htm_len : vs5.tarjan_mark.length = 2 * h5.max_vars.toNat := h5_len .tarjan_mark (by decide)
    have hws1_len : vs5.work_stk1.length = 2 * h5.max_vars.toNat := h5_len .work_stk1 (by decide)
    let InvOut5 : Unit → Mem 64 → Prop := fun _ mx => ∃ hx vsx, ConnInv F_cur h vs hp R hx vsx mx
    refine wp_join_state (ts := []) (α := Unit) (fun _ => PUnit.unit) InvOut5 ?_ ?_
    · intro _ _ mx ⟨hx, vsx, hcx⟩; rw [Blocks.get_here]; exact hInner hx vsx mx hcx
    · intro _ hJs1
      have hm5_pk := hc5'.carve connPruneArrs connPruneArrs_sub connPruneArrs_nodup
      let R5 := ArrSet h5
        (List.filter (fun x => decide ¬x ∈ connPruneArrs) factorConnectArrs) vs5 ⋆ R
      have hm5_unp : (Eq (h5.At hp) ⋆ array (t := i32) h.arena vs5.arena ⋆
          array (t := i8) h.values vs5.values ⋆ array (t := i32) h.tarjan_mark vs5.tarjan_mark ⋆
          array (t := i32) h.work_stk1 vs5.work_stk1 ⋆
          array (t := i32) h.work_stk2 vs5.work_stk2 ⋆ R5) m5 := by
        simpa only [connPruneArrs_eq, sep_assoc, h5_ar, h5_val, h5_tm, h5_ws1, h5_ws2] using hm5_pk
      clear hm5_pk
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hp5_lt : p5.toNat < h5.arena_len.toNat := by assumption
            have hp5_ref : p5.toNat ∈ arenaClauseRefs vs5.arena h5.arena_len.toNat := by
              rcases hp5_in with heq | hin
              · exact False.elim (by rw [← h5_al] at heq; omega)
              · rw [h5_al]; exact hin
            have hal_le_ar : h5.arena_len.toNat ≤ vs5.arena.length := by
              rw [har_len]; exact h5_bd.toDenseHdrBounds.arena_len_le
            obtain ⟨hp5_p3_le, _, _, _, _⟩ := h5_har.refs_wf p5.toNat hp5_ref
            obtain ⟨hp5_32, _, _⟩ := conn_arena_lt32 h5_bd hp5_lt
            have hp5_ar0 : p5.toNat < vs5.arena.length := by omega
            have hp5_2_eq : (p5 + 2).toNat = p5.toNat + 2 :=
              conn_bv64_add2 (n := h5.arena_len.toNat) (by omega)
                (by have := h5_bd.toDenseHdrBounds.arena_len_le
                    have := h5_bd.toDenseHdrBounds.arena_cap_lt
                    unfold Ref.dimacsBound at *; omega)
            have hp5_ar2 : (p5 + 2).toNat < vs5.arena.length := by omega
            obtain ⟨hp5_lt_nxt, hnxt_le⟩ := conn_arenaNext_gt h5_har hp5_ref
            have hnxt_u32 :
                Arena.arenaNextOff vs5.arena h5.arena_len.toNat p5.toNat < 2 ^ 32 := by
              have hcap_lt := h5_bd.toDenseHdrBounds.arena_cap_lt
              have hlen_le := h5_bd.toDenseHdrBounds.arena_len_le
              dsimp [Ref.dimacsBound] at hcap_lt; omega
            sym =>
              fsteps_nogrp; ftactic =>
                have hm5_pk2 : (Eq (h5.At hp) ⋆ ArrSet h5 connPruneArrs vs5 ⋆ R5) m5 := by
                  simpa only [connPruneArrs_eq, sep_assoc, h5_ar, h5_val, h5_tm,
                    h5_ws1, h5_ws2] using hm5_unp
                clear hm5_unp
                fcall hNextP
                · have hp_next_eq : (BitVec.setWidth 64 (BitVec.ofNat 32
                      (Arena.arenaNextOff vs5.arena h5.arena_len.toNat
                        (BitVec.setWidth 32 p5).toNat))).toNat =
                      Arena.arenaNextOff vs5.arena h5.arena_len.toNat p5.toNat := by
                    rw [hp5_32]; exact conn_bv64_next_toNat hnxt_u32
                  have hm5_unp2 : (Eq (h5.At hp) ⋆ array (t := i32) h.arena vs5.arena ⋆
                      array (t := i8) h.values vs5.values ⋆
                      array (t := i32) h.tarjan_mark vs5.tarjan_mark ⋆
                      array (t := i32) h.work_stk1 vs5.work_stk1 ⋆
                      array (t := i32) h.work_stk2 vs5.work_stk2 ⋆ R5) m5 := by
                    simpa only [connPruneArrs_eq, sep_assoc, h5_ar, h5_val, h5_tm,
                      h5_ws1, h5_ws2] using hm5_pk2
                  clear hm5_pk2
                  sym =>
                    fsteps_nogrp; ftactic =>
                      let InvNext5 : Unit → Mem 64 → Prop := fun _ mn =>
                        ∃ hn vsn, ConnInv F_cur h vs hp R hn vsn mn ∧ vsn.arena = vs5.arena
                      refine wp_join_state (ts := []) (α := Unit) (fun _ => PUnit.unit)
                        InvNext5 ?_ ?_
                      · intro _ _ mn ⟨hn, vsn, hcn, hvsn_ar⟩
                        rw [Blocks.get_here]
                        have hnxt_in : Arena.arenaNextOff vs5.arena h5.arena_len.toNat p5.toNat =
                            h.arena_len.toNat ∨ Arena.arenaNextOff vs5.arena h5.arena_len.toNat
                              p5.toNat ∈ arenaClauseRefs vsn.arena h.arena_len.toNat := by
                          rw [hvsn_ar, ← h5_al]; exact conn_arena_step h5_har hp5_ref
                        sym => fsteps; all_goals ftactic =>
                          first
                          | exact rfl
                          | exact (by rw [hp_next_eq, ← h5_al]; omega)
                          | exact ⟨hn, vsn, hcn, by rw [hp_next_eq]; exact hnxt_in⟩
                          | exact ih5 _ mn (by rw [hp_next_eq, ← h5_al]; omega)
                              ⟨hn, vsn, hcn, by rw [hp_next_eq]; exact hnxt_in⟩
                      · intro _ hJs2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hsz_eq : vs5.arena[p5.toNat + 2].toNat =
                                  (vs5.arena[p5.toNat + 2]?.getD 0#32).toNat := by
                                rw [List.getElem?_eq_getElem (by omega)]; rfl
                              have h_ld : vs5.arena[p5.toNat] &&&
                                  (524288#32 ||| 4194304#32) = 0#32 := by assumption
                              have hhdr_ok : vs5.arena[p5.toNat]?.getD 0#32 &&&
                                  (524288#32 ||| 4194304#32) = 0#32 := by
                                rw [List.getElem?_eq_getElem hp5_ar0]; exact h_ld
                              have hsz_le : vs5.arena[p5.toNat + 2].toNat ≤ 5 := by assumption
                              have hm_elig := conn_elig_mem_of_prune hm5_unp2
                              refine conn_clause_elig_wp h5_bd har_len hvl_len htm_len hws1_len
                                h5_har hp5_ref hhdr_ok hsz_eq hsz_le hm_elig _ ?_
                              · intro keep k
                                let Inv3 : BitVec 32 → Mem 64 → Prop := fun _ m3' =>
                                  ∃ h3 vs3, ConnInv F_cur h vs hp R h3 vs3 m3' ∧
                                    vs3.arena = vs5.arena
                                refine wp_join_state (ts := [i32]) (α := BitVec 32)
                                  (fun x => (x, ())) Inv3 ?_ ?_
                                · intro _ _ m3' ⟨h3, vs3, hc3', hvs3_ar⟩
                                  rw [Blocks.get_here]
                                  sym => fsteps; all_goals ftactic =>
                                    first
                                    | exact rfl
                                    | exact ⟨h3, vs3, hc3', hvs3_ar⟩
                                    | exact hJs2 PUnit.unit m3' ⟨h3, vs3, hc3', hvs3_ar⟩
                                · intro _ hJs3
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        refine wp_join_state (ts := [i32]) (α := BitVec 32)
                                          (fun x => (x, ())) Inv3 ?_ ?_
                                        · intro _ k4 m4 ⟨h4, vs4, hc4', hvs4_ar⟩
                                          rw [Blocks.get_here]
                                          sym => fsteps; all_goals ftactic =>
                                            first
                                            | exact rfl
                                            | exact ⟨h4, vs4, hc4', hvs4_ar⟩
                                            | exact hJs3 k4 m4 ⟨h4, vs4, hc4', hvs4_ar⟩
                                        · intro _ hJs4
                                          refine conn_push_loop_wp hPush hc5' hp5_ref
                                            hhdr_ok hsz_eq _ ?_
                                          · intro h_out vs_out pk m_out hc_out
                                            have hvs_o : vs_out.arena = vs5.arena := by
                                              rw [hc_out.9, hc5'.9]
                                            sym => fsteps; all_goals ftactic =>
                                              first
                                              | exact rfl
                                              | exact ⟨h_out, vs_out, hc_out, hvs_o⟩
                                              | exact hJs4 pk m_out
                                                  ⟨h_out, vs_out, hc_out, hvs_o⟩
                                    · ftactic =>
                                        first
                                        | exact ⟨h5, vs5, hc5', rfl⟩
                                        | exact hJs3 k m5 ⟨h5, vs5, hc5', rfl⟩
                          all_goals ftactic =>
                            first
                            | exact ⟨h5, vs5, hc5', rfl⟩
                            | exact hJs2 PUnit.unit m5 ⟨h5, vs5, hc5', rfl⟩
                · decide
                · exact connPruneArrs_nodup
                · exact h5_bd.toDenseHdrBounds.arena_cap_lt
                · exact fun a ha => h5_len a (connPruneArrs_sub ha)
        · ftactic => first | exact ⟨h5, vs5, hc5'⟩ | exact hJs1 PUnit.unit m5 ⟨h5, vs5, hc5'⟩
        · ftactic => first | exact ⟨h5, vs5, hc5'⟩ | exact hJs1 PUnit.unit m5 ⟨h5, vs5, hc5'⟩

public theorem kissat_factor_connect_clauses_wp (Γ : Env)
    (hFlush : Γ.Has "kissat_factor_flush_large" factorFlushLargeSpec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hDeg : Γ.Has "kissat_factor_count_literal_degree" factorCountLitDegSpec) :
    ∀ a m Q X, factorConnectClausesSpec a m Q X →
      Func.wp Γ kissat_factor_connect_clauses_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F_cur, h, vs, R, hbd, hlen, hlev, hdm, har_inv, hmw, hv0, hm0, hQ⟩
  have hdw : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by simpa [ModeWatchesInv, hdm] using hmw
  have hbf := denseWatchesInv_to_binFlush hdw
  have hFlushArr := factorFlushLargeArr_of_spec factorConnectArrs hFlush
  have hwbd := factorHdrBounds_toWatch hbd
  unfold Func.wp kissat_factor_connect_clauses_body
  fcall hFlushArr
  · rename_i wvec1 wstk1 ws1 wlen1 wu1 m1 hwbd1 hlen1 hinv1
    clear hm0 hmw hwbd hbf
    sym => fsteps_nogrp; ftactic =>
        have hc1 := ConnInv.of_flush hbd har_inv hv0 hwbd1 hlen1 hinv1
          (by simpa only [sep_assoc] using hm)
        clear hm hwbd1 hlen1 hinv1
        let h1 := factorFlushHdr h wlen1 wu1
        let vs1 := ((vs.set .watch_vec wvec1).set .watch_stk wstk1).set .wsort ws1
        change ConnInv F_cur h vs hp R h1 vs1 m1 at hc1
        obtain ⟨hnl_eq, hnl_lt⟩ := conn_cur_vars_shl1 hc1.hbd
        change 2 * h.cur_vars.toNat < 2 ^ 31 at hnl_lt
        have hc1_carve := hc1.carve connZeroArrs connZeroArrs_sub connZeroArrs_nodup
        let R0 := ArrSet h1 (factorConnectArrs.filter fun x => decide (x ∉ connZeroArrs)) vs1 ⋆ R
        have htm_ptr : h1.tarjan_mark = h.tarjan_mark := rfl
        have hws1_ptr : h1.work_stk1 = h.work_stk1 := rfl
        have hc1_mem : (Eq (h1.At hp) ⋆ array (t := i32) h.tarjan_mark vs1.tarjan_mark ⋆
            array (t := i32) h.work_stk1 vs1.work_stk1 ⋆ R0) m1 := by
          simpa only [connZeroArrs_eq, sep_assoc, htm_ptr, hws1_ptr] using hc1_carve
        let Inv1 : BitVec 64 → Mem 64 → Prop := fun i mx =>
          ∃ tm' ws1', tm'.length = vs1.tarjan_mark.length ∧ ws1'.length = vs1.work_stk1.length ∧
            i.toNat ≤ 2 * h.cur_vars.toNat ∧
            (Eq (h1.At hp) ⋆ array (t := i32) h.tarjan_mark tm' ⋆
              array (t := i32) h.work_stk1 ws1' ⋆ R0) mx
        refine wp_while_state1 (t := i64) (α := BitVec 64)
          (fun i => i) (fun i => 2 * h.cur_vars.toNat - i.toNat) Inv1 ?_ ?_
        · intro _ hL; sym => fsteps; ftactic =>
            exact ⟨vs1.tarjan_mark, vs1.work_stk1, rfl, rfl, Nat.zero_le _, hc1_mem⟩
        · intro _ i m1' ⟨tm', ws1', htm_len, hws1_len, hi_le, hm1'⟩ ih
          rw [Blocks.get_here]; dsimp only
          have htm_v : tm'.length = 2 * h.max_vars.toNat := by
            rw [htm_len]; exact hc1.hlen .tarjan_mark (by decide)
          have hws1_v : ws1'.length = 2 * h.max_vars.toNat := by
            rw [hws1_len]; exact hc1.hlen .work_stk1 (by decide)
          have hcv1 : h.cur_vars.toNat ≤ h.max_vars.toNat := hc1.hbd.cur_vars_le
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hi1 : (i + 1).toNat = i.toNat + 1 := conn_i_add1 hc1.hbd hc
                rw [hi1]; omega
            · ftactic =>
                rename_i pk1 hpk1 lpk1 hm1 m2 pk2 hpk2 lpk2 hm2
                have hi1 : (i + 1).toNat = i.toNat + 1 := conn_i_add1 hc1.hbd hc
                rw [hpk1, hpk2] at hm2
                exact ⟨tm'.set i.toNat 0#32, ws1'.set i.toNat 0#32, by simp [htm_len],
                  by simp [hws1_len], by rw [hi1]; omega, by simpa only [sep_assoc] using hm2⟩
            · ftactic =>
                let vs2 := (vs1.set .tarjan_mark tm').set .work_stk1 ws1'
                have hm1_pk : (Eq (h1.At hp) ⋆ ArrSet h1 connZeroArrs vs2 ⋆ R0) m1' := by
                  simpa only [connZeroArrs_eq, sep_assoc, htm_ptr, hws1_ptr, vs2, ArrVals.set]
                    using hm1'
                have hc2 : ConnInv F_cur h vs hp R h1 vs2 m1' :=
                  hc1.after_tm_ws1 htm_len hws1_len hm1_pk
                clear hm1' hm1_pk htm_len hws1_len htm_v hws1_v hc1_carve hc1_mem hc1
                  htm_ptr hws1_ptr ih Inv1 R0
                have hc2_carve := hc2.carve connBinArrs connBinArrs_sub connBinArrs_nodup
                let R2 := ArrSet h1
                  (factorConnectArrs.filter fun x => decide (x ∉ connBinArrs)) vs2 ⋆ R
                have hfl_ptr : h1.flags = h.flags := rfl
                have hvl_ptr : h1.values = h.values := rfl
                have hwv_ptr : h1.watch_vec = h.watch_vec := rfl
                have hws_ptr : h1.watch_stk = h.watch_stk := rfl
                have htm2_ptr : h1.tarjan_mark = h.tarjan_mark := rfl
                have hc2_mem : (Eq (h1.At hp) ⋆ array (t := i32) h.flags vs2.flags ⋆
                    array (t := i8) h.values vs2.values ⋆
                    array (t := i32) h.watch_vec vs2.watch_vec ⋆
                    array (t := i32) h.watch_stk vs2.watch_stk ⋆
                    array (t := i32) h.tarjan_mark vs2.tarjan_mark ⋆ R2) m1' := by
                  simpa only [connBinArrs_eq, sep_assoc, hfl_ptr, hvl_ptr, hwv_ptr,
                    hws_ptr, htm2_ptr] using hc2_carve
                let Inv2 : BitVec 64 → Mem 64 → Prop := fun i2 mx =>
                  ∃ tm2, tm2.length = vs2.tarjan_mark.length ∧ i2.toNat ≤ 2 * h.cur_vars.toNat ∧
                    (Eq (h1.At hp) ⋆ array (t := i32) h.flags vs2.flags ⋆
                      array (t := i8) h.values vs2.values ⋆
                      array (t := i32) h.watch_vec vs2.watch_vec ⋆
                      array (t := i32) h.watch_stk vs2.watch_stk ⋆
                      array (t := i32) h.tarjan_mark tm2 ⋆ R2) mx
                refine wp_while_state1 (t := i64) (α := BitVec 64)
                  (fun i2 => i2) (fun i2 => 2 * h.cur_vars.toNat - i2.toNat) Inv2 ?_ ?_
                · intro _ hL; sym => fsteps; ftactic =>
                    exact ⟨vs2.tarjan_mark, rfl, Nat.zero_le _, hc2_mem⟩
                · intro _ i2 m2 ⟨tm2, htm2_len, hi2_le, hm2⟩ ih2
                  rw [Blocks.get_here]; dsimp only
                  have htm2_v : tm2.length = 2 * h.max_vars.toNat := by
                    rw [htm2_len]; exact hc2.hlen .tarjan_mark (by decide)
                  have hcv2 : h.cur_vars.toNat ≤ h.max_vars.toNat := hc2.hbd.cur_vars_le
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hi2_lt : i2.toNat < 2 * h.cur_vars.toNat := by
                          try change i2.toNat < 2 * h.cur_vars.toNat % 2 ^ 64 at *
                          omega
                        have hi2_1 : (i2 + 1).toNat = i2.toNat + 1 :=
                          conn_i_add1 hc2.hbd hi2_lt
                        have hfl_lt := conn_i_div2_lt hc2.hbd hi2_lt
                        have hfl_v : vs2.flags.length = h.max_vars.toNat :=
                          hc2.hlen .flags (by decide)
                        have hvl_v : vs2.values.length = 2 * h.max_vars.toNat :=
                          hc2.hlen .values (by decide)
                        have hwv_v : vs2.watch_vec.length = 4 * h.max_vars.toNat :=
                          hc2.hlen .watch_vec (by decide)
                        have hws_v : vs2.watch_stk.length = h.wcap.toNat :=
                          hc2.hlen .watch_stk (by decide)
                        obtain ⟨hshl_eq, hshl1_eq, hshl1_lt⟩ := conn_i_shl1 hc2.hbd hi2_lt
                        refine wp_join_state (ts := []) (α := Unit) (fun _ => PUnit.unit)
                          (fun _ mx => Inv2 (i2 + 1) mx) ?_ ?_
                        · intro _ _ mx hinv; rw [Blocks.get_here]
                          sym => fsteps; ftactic => rw [hi2_1]; omega
                        · intro _ hJs1
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                let off := vs2.watch_vec[2 * i2.toNat]'(by omega)
                                let cnt := vs2.watch_vec[2 * i2.toNat + 1]'(by omega)
                                have h_obd := hc2.hfw.layout.bounds i2.toNat hi2_lt
                                unfold watchOff watchSize at h_obd
                                rw [List.getElem?_eq_getElem (by omega), Option.getD_some,
                                  List.getElem?_eq_getElem (by omega), Option.getD_some] at h_obd
                                change off.toNat + cnt.toNat ≤ h1.wlen.toNat at h_obd
                                have hwlen_le : h1.wlen.toNat ≤ h.wcap.toNat := hc2.hbd.wlen_le
                                have hslice := hc2.hfw.slices i2.toNat hi2_lt
                                unfold watchOff watchSize at hslice
                                rw [List.getElem?_eq_getElem (by omega), Option.getD_some,
                                  List.getElem?_eq_getElem (by omega), Option.getD_some] at hslice
                                change FactorWatchSliceOk F_cur h1.cur_vars.toNat h1.arena_len.toNat
                                  vs2.arena vs2.watch_stk i2.toNat off.toNat cnt.toNat at hslice
                                let off64 : BitVec 64 := BitVec.setWidth 64 off
                                let cnt64 : BitVec 64 := BitVec.setWidth 64 cnt
                                have hoff_n : off64.toNat = off.toNat := by
                                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                                have hcnt_n : cnt64.toNat = cnt.toNat := by
                                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                                have hoff_cnt : (off64 + cnt64).toNat = off.toNat + cnt.toNat := by
                                  rw [BitVec.toNat_add, hoff_n, hcnt_n, Nat.mod_eq_of_lt (by omega)]
                                let Inv2i : BitVec 64 → Mem 64 → Prop := fun j mx =>
                                  ∃ tm_c, tm_c.length = vs2.tarjan_mark.length ∧
                                    off.toNat ≤ j.toNat ∧ j.toNat ≤ off.toNat + cnt.toNat ∧
                                    (Eq (h1.At hp) ⋆ array (t := i32) h.flags vs2.flags ⋆
                                      array (t := i8) h.values vs2.values ⋆
                                      array (t := i32) h.watch_vec vs2.watch_vec ⋆
                                      array (t := i32) h.watch_stk vs2.watch_stk ⋆
                                      array (t := i32) h.tarjan_mark tm_c ⋆ R2) mx
                                refine wp_while_state1 (t := i64) (α := BitVec 64)
                                  (fun j => j)
                                  (fun j => off.toNat + cnt.toNat - j.toNat) Inv2i ?_ ?_
                                · intro _ hLi; sym => fsteps; ftactic =>
                                    first
                                    | exact hLi off64 m2 ⟨tm2, htm2_len, by rw [hoff_n]; omega,
                                        by rw [hoff_n]; omega, hm2⟩
                                    | exact ⟨tm2, htm2_len, by rw [hoff_n]; omega,
                                        by rw [hoff_n]; omega, hm2⟩
                                · intro _ j mx ⟨tm_c, htmc_len, hj_ge, hj_le, hm_c⟩ ihi
                                  rw [Blocks.get_here]; dsimp only
                                  have htmc_v : tm_c.length = 2 * h.max_vars.toNat := by
                                    rw [htmc_len]; exact hc2.hlen .tarjan_mark (by decide)
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hj_lt : j.toNat < off.toNat + cnt.toNat := by omega
                                        have hj_stk : j.toNat < vs2.watch_stk.length := by omega
                                        have hj1 : (j + 1).toNat = j.toNat + 1 :=
                                          conn_bv64_add1 (n := off.toNat + cnt.toNat)
                                            hj_lt (by omega)
                                        refine wp_join0 (fun mz => Inv2i (j + 1) mz) ?_ ?_
                                        · intro _ mz hm_z
                                          rw [Blocks.get_here]
                                          exact ihi (j + 1) mz (by rw [hj1]; omega) hm_z
                                        · intro _ hCont
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hi2_tm : i2.toNat < tm_c.length := by omega
                                                have hoth_cv : (vs2.watch_stk[j.toNat] &&&
                                                    0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat :=
                                                  conn_factorWatchSliceOk_bin_lt hslice
                                                    (j := j.toNat - off.toNat) (by omega)
                                                    (by rw [Nat.add_sub_cancel' hj_ge]
                                                        exact List.getElem?_eq_getElem hj_stk) hc
                                                have hoth_tm : (vs2.watch_stk[j.toNat] &&&
                                                    0x7FFFFFFF#32).toNat < tm_c.length := by omega
                                                refine wp_join0 (fun ma =>
                                                  ∃ tm_a, tm_a.length = vs2.tarjan_mark.length ∧
                                                    (Eq (h1.At hp) ⋆
                                                      array (t := i32) h.flags vs2.flags ⋆
                                                      array (t := i8) h.values vs2.values ⋆
                                                      array (t := i32) h.watch_vec vs2.watch_vec ⋆
                                                      array (t := i32) h.watch_stk vs2.watch_stk ⋆
                                                      array (t := i32) h.tarjan_mark tm_a ⋆ R2) ma)
                                                  ?_ ?_
                                                · intro _ ma ⟨tm_a, htma_len, hma⟩
                                                  rw [Blocks.get_here]
                                                  sym => fsteps_nogrp; ftactic =>
                                                    exact ⟨tm_a, htma_len, by rw [hj1]; omega,
                                                      by rw [hj1]; omega, hma⟩
                                                · intro _ hIa
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        refine wp_join0 (fun mb =>
                                                          ∃ tm_b, tm_b.length =
                                                              vs2.tarjan_mark.length ∧
                                                            (Eq (h1.At hp) ⋆
                                                              array (t := i32) h.flags vs2.flags ⋆
                                                              array (t := i8) h.values vs2.values ⋆
                                                              array (t := i32) h.watch_vec
                                                                vs2.watch_vec ⋆
                                                              array (t := i32) h.watch_stk
                                                                vs2.watch_stk ⋆
                                                              array (t := i32) h.tarjan_mark tm_b ⋆
                                                              R2) mb) ?_ ?_
                                                        · intro _ mb ⟨tm_b, htmb_len, hmb⟩
                                                          rw [Blocks.get_here]
                                                          have htmb_v :
                                                              tm_b.length = 2 * h.max_vars.toNat :=
                                                            by
                                                              rw [htmb_len]
                                                              exact hc2.hlen .tarjan_mark
                                                                (by decide)
                                                          have hoth_b : (vs2.watch_stk[j.toNat] &&&
                                                              0x7FFFFFFF#32).toNat < tm_b.length :=
                                                            by omega
                                                          refine wp_join0 (fun mc =>
                                                            ∃ tm_d, tm_d.length =
                                                                vs2.tarjan_mark.length ∧
                                                              (Eq (h1.At hp) ⋆
                                                                array (t := i32) h.flags vs2.flags ⋆
                                                                array (t := i8) h.values
                                                                  vs2.values ⋆
                                                                array (t := i32) h.watch_vec
                                                                  vs2.watch_vec ⋆
                                                                array (t := i32) h.watch_stk
                                                                  vs2.watch_stk ⋆
                                                                array (t := i32) h.tarjan_mark
                                                                  tm_d ⋆ R2) mc) ?_ ?_
                                                          · intro _ mc ⟨tm_d, htmd_len, hmd⟩
                                                            rw [Blocks.get_here]
                                                            sym => fsteps_nogrp; ftactic =>
                                                              exact ⟨tm_d, htmd_len, hmd⟩
                                                          · intro _ hIb
                                                            sym =>
                                                              fsteps_nogrp
                                                              · ftactic =>
                                                                  rename_i pk1 hpk1 lpk1 hm1
                                                                  rw [hpk1] at hm1
                                                                  exact ⟨tm_b.set _ _,
                                                                    by simp [htmb_len],
                                                                    by simpa only [sep_assoc] using
                                                                      hm1⟩
                                                              · ftactic =>
                                                                  exact ⟨tm_b, htmb_len, hmb⟩
                                                        · intro _ hIc
                                                          sym =>
                                                            fsteps_nogrp
                                                            · ftactic =>
                                                                rename_i pk1 hpk1 lpk1 hm1
                                                                rw [hpk1] at hm1
                                                                exact ⟨tm_c.set i2.toNat _,
                                                                  by simp [htmc_len],
                                                                  by simpa only [sep_assoc] using
                                                                    hm1⟩
                                                            · ftactic =>
                                                                exact ⟨tm_c, htmc_len, hm_c⟩
                                                    all_goals ftactic =>
                                                      exact ⟨tm_c, htmc_len, hm_c⟩
                                            all_goals ftactic =>
                                              exact ⟨tm_c, htmc_len, by rw [hj1]; omega,
                                                by rw [hj1]; omega, hm_c⟩
                                    · ftactic =>
                                        exact hJs1 () mx
                                          ⟨tm_c, htmc_len, by rw [hi2_1]; omega, hm_c⟩
                            all_goals ftactic =>
                              first
                              | exact hJs1 () m2 ⟨tm2, htm2_len, by rw [hi2_1]; omega, hm2⟩
                              | exact ⟨tm2, htm2_len, by rw [hi2_1]; omega, hm2⟩
                    · ftactic =>
                        let vs3 := vs2.set .tarjan_mark tm2
                        have hm2_pk : (Eq (h1.At hp) ⋆ ArrSet h1 connBinArrs vs3 ⋆ R2) m2 := by
                          simpa only [connBinArrs_eq, sep_assoc, hfl_ptr, hvl_ptr, hwv_ptr,
                            hws_ptr, htm2_ptr, vs3, ArrVals.set] using hm2
                        have hc3 := hc2.after_tm connBinArrs_sub connBinArrs_nodup
                          (by decide) htm2_len hm2_pk
                        clear hm2 hm2_pk htm2_len htm2_v hc2_carve hc2_mem hc2
                          hfl_ptr hvl_ptr hwv_ptr hws_ptr htm2_ptr ih2 Inv2 R2
                        have hc3_carve :=
                          hc3.carve connCandsArrs connCandsArrs_sub connCandsArrs_nodup
                        refine conn_loop3_wp hNext hbd hc3 rfl rfl rfl rfl rfl rfl rfl
                          hc3_carve _ ?_
                        · intro cands p3 ws1_c m3 hws1c_len hp3_al hm3_pk
                          have hc4 := hc3.after_ws1 connCandsArrs_sub connCandsArrs_nodup
                            (by decide) hws1c_len hm3_pk
                          clear hm3_pk hc3_carve hc3
                          refine conn_loop4_wp hNext hbd hc4 rfl rfl rfl rfl rfl rfl rfl rfl rfl
                            hnl_eq hnl_lt _ ?_
                          · intro vs4' st' m4 hc4'
                            refine conn_loop5_wp hNext hPush hc4' _ ?_
                            · intro h5' vs5' m5' hc5'
                              rcases hc5'.1 with ⟨_, _, _, h5eq⟩
                              refine conn_loop6_wp hDeg hc5'
                                (by rw [h5eq]; rfl) (by rw [h5eq]; rfl)
                                (by rw [h5eq]; rfl) (by rw [h5eq]; rfl) hnl_eq hnl_lt _ ?_
                              · intro vs6' m6' hc6'
                                sym => fsteps; all_goals ftactic =>
                                  first | exact rfl | exact hc6'.to_Q hQ
  · exact watchPushArrs_sub_connect
  · exact factorConnectArrs_nodup

end LeanQbe.T.Examples.Kissat.Proofs.Factor
