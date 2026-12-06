/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches_range
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_sweep_clause
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_clauses_to_end
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_clauses_range
public import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SweepClauseHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectPhases
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectPost
import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectPostCopy
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kissat_sparse_collect_impl`
(`Proofs.Collect.kissat_sparse_collect_impl`)

Verifies `Src.Collect.kissat_sparse_collect_impl_body` against
`Spec.Collect.sparseCollectImplSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.rankHyps true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Classical
open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Src.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Pre-Sweep `PH_RSN` Clearing (`preSweep_wp`) -/

private theorem sc_sep_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by framecalc using hm

private theorem sc_sep_reassoc4 {E A B C : Mem 64 → Prop} {m : Mem 64}
    (hm : (E ⋆ A ⋆ (B ⋆ C)) m) : (E ⋆ (A ⋆ B) ⋆ C) m := by framecalc using hm

private abbrev preSweepClrBody (hp arPtr : Val i64) (Js_clr : Cont [i64]) (p_16 : Val i64) :
    Expr Val Cont [i64] :=
  qIdx (Arg.var arPtr) (Arg.var p_16) fun p_19 => Expr.load i32 (Arg.var p_19.fst) fun ld_9 =>
  qTrunc p_16 fun p_20 =>
  Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
    (Arg.var hp, Arg.var p_20.fst, ()) fun p =>
  qZext p.fst fun p =>
  Expr.group
    (fun (_ : Tup Cont [[]]) =>
      Blocks.cons (fun _ => Expr.jump Js_clr (Arg.var p.fst, ())) Blocks.nil)
    fun Js =>
  qAnd32 (Arg.var ld_9) (Arg.imm 2097152) fun p =>
  qCmp32 .ne (Arg.var p.fst) (Arg.imm 0) fun p =>
  Expr.jnz (Arg.var p.fst)
    (qIdx (Arg.var arPtr) (Arg.var p_16) fun p =>
     qNot32 (Arg.imm 2097152) fun p_21 =>
     qAnd32 (Arg.var ld_9) (Arg.var p_21.fst) fun p_22 =>
     Expr.store (Arg.var p_22.fst) (Arg.var p.fst) (Expr.jump Js.fst ()))
    (Expr.jump Js.fst ())

private abbrev preSweepScanAst (hp arPtr fpVal : Val i64)
    (Js_outer : Cont [i64, i64, i64, Ty.bool]) (Js_loop : Cont [i64, i64, i64])
    (p_14 : Tup Val [i64, i64, i64]) : Expr Val Cont [i64] :=
  qCmp .ult (Arg.var p_14.fst) (Arg.var fpVal) fun p_15 =>
  Expr.jnz (Arg.var p_15.fst)
    (qAdd (Arg.var p_14.fst) (Arg.imm 3) fun p_16 =>
     qCmp .ugt (Arg.var p_16.fst) (Arg.var fpVal) fun p_17 =>
     Expr.jnz (Arg.var p_17.fst)
       (Expr.jump Js_outer (Arg.var p_14.fst, Arg.var p_14.snd.fst,
         Arg.var p_14.snd.snd.fst, Arg.imm false, ()))
       (qIdx (Arg.var arPtr) (Arg.var p_14.fst) fun p_19 =>
        Expr.load i32 (Arg.var p_19.fst) fun ld_9 =>
        qAdd (Arg.var p_14.fst) (Arg.imm 2) fun p_20 =>
        qIdx (Arg.var arPtr) (Arg.var p_20.fst) fun p_22 =>
        Expr.load i32 (Arg.var p_22.fst) fun ld =>
        qTrunc p_14.fst fun p_23 =>
        Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
          (Arg.var hp, Arg.var p_23.fst, ()) fun p =>
        qZext p.fst fun p =>
        qAnd32 (Arg.var ld_9) (Arg.imm 4194304) fun p_24 =>
        qCmp32 .ne (Arg.var p_24.fst) (Arg.imm 0) fun p_25 =>
        Expr.jnz (Arg.var p_25.fst)
          (Expr.jump Js_outer (Arg.var p_14.fst, Arg.var p_14.snd.fst,
            Arg.var p_14.snd.snd.fst, Arg.imm false, ()))
          (qCmp32 .ult (Arg.var ld) (Arg.imm 3) fun p_26 =>
           Expr.jnz (Arg.var p_26.fst)
             (Expr.jump Js_outer (Arg.var p_14.fst, Arg.var p_14.snd.fst,
               Arg.var p_14.snd.snd.fst, Arg.imm false, ()))
             (qCmp .ule (Arg.var p.fst) (Arg.var p_14.fst) fun p_27 =>
              Expr.jnz (Arg.var p_27.fst)
                (Expr.jump Js_outer (Arg.var p_14.fst, Arg.var p_14.snd.fst,
                  Arg.var p_14.snd.snd.fst, Arg.imm false, ()))
                (qCmp .ugt (Arg.var p.fst) (Arg.var fpVal) fun p_28 =>
                 Expr.jnz (Arg.var p_28.fst)
                   (Expr.jump Js_outer (Arg.var p_14.fst, Arg.var p_14.snd.fst,
                     Arg.var p_14.snd.snd.fst, Arg.imm false, ()))
                   (Expr.group
                     (fun (_ : Tup Cont [[i64, i64]]) =>
                       Blocks.cons
                         (fun p_29 =>
                           Expr.jump Js_loop (Arg.var p.fst, Arg.var p_29.fst,
                             Arg.var p_29.snd.fst, ()))
                         Blocks.nil)
                     fun Js =>
                     qAnd32 (Arg.var ld_9) (Arg.imm 524288) fun p =>
                     qCmp32 .ne (Arg.var p.fst) (Arg.imm 0) fun p =>
                     Expr.jnz (Arg.var p.fst)
                       (qAdd (Arg.var p_14.snd.snd.fst) (Arg.imm 3) fun p =>
                        qZext ld fun p_29 =>
                        qAdd (Arg.var p.fst) (Arg.var p_29.fst) fun p =>
                        Expr.jump Js.fst (Arg.var p_14.snd.fst, Arg.var p.fst, ()))
                       (qAdd (Arg.var p_14.snd.fst) (Arg.imm 1) fun p =>
                        Expr.jump Js.fst (Arg.var p.fst, Arg.var p_14.snd.snd.fst, ()))))))))
    (Expr.jump Js_outer (Arg.var p_14.fst, Arg.var p_14.snd.fst,
      Arg.var p_14.snd.snd.fst, Arg.imm true, ()))

private abbrev preSweepAst (hp arPtr fpVal : Val i64) (Js_post : Cont [i64, i64, i64]) :
    Expr Val Cont [i64] :=
  Expr.group
    (fun (_Js_2 : Tup Cont [[i64, i64, i64, Ty.bool]]) =>
      Blocks.cons
        (fun p_14 =>
          Expr.group
            (fun (_ : Tup Cont [[i64, i64, i64]]) =>
              Blocks.cons
                (fun p => Expr.jump Js_post (Arg.var p.fst, Arg.var p.snd.fst,
                  Arg.var p.snd.snd.fst, ())) Blocks.nil)
            fun Js =>
            Expr.jnz (Arg.var p_14.snd.snd.snd.fst)
              (qCmp .eq (Arg.var p_14.fst) (Arg.var fpVal) fun p_15 =>
               Expr.jnz (Arg.var p_15.fst)
                 (Expr.group
                   (fun (Js_3 : Tup Cont [[i64]]) =>
                     Blocks.cons
                       (fun p_16 => qCmp .ult (Arg.var p_16.fst) (Arg.var fpVal) fun p_17 =>
                         Expr.jnz (Arg.var p_17.fst)
                           (preSweepClrBody hp arPtr Js_3.fst p_16.fst)
                           (Expr.jump Js.fst (Arg.var fpVal, Arg.var p_14.snd.fst,
                             Arg.var p_14.snd.snd.fst, ())))
                       Blocks.nil)
                   fun Js => Expr.jump Js.fst (Arg.imm 0, ()))
                 (Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, Arg.imm 0, ())))
              (Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, Arg.imm 0, ())))
        Blocks.nil)
    fun Js =>
    Expr.group
      (fun (Js_2 : Tup Cont [[i64, i64, i64]]) =>
        Blocks.cons (fun p_14 => preSweepScanAst hp arPtr fpVal Js.fst Js_2.fst p_14) Blocks.nil)
      fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, Arg.imm 0, ())

private theorem preSweep_clr_step_wp (Γ : Env) (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hp : BitVec 64) (Q : Post [i64]) (X : XPost) (h : FullHdr) (F_cur : List (List Nat))
    (vs : ArrVals) (R : Mem 64 → Prop) (fp cp0 : Nat) (arL : List (BitVec 32)) (mC : Mem 64)
    (Js_clr : Cont [i64])
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h sparseCollectArrs vs)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hfp_lt : fp < h.arena_len.toNat) (hcp_lt : cp0 < fp)
    {gw1 gw2 : Nat}
    (hc_done : PreIrredChain vs.arena h.arena_len.toNat 0 cp0 gw1)
    (hc_rem : PreIrredChain vs.arena h.arena_len.toNat cp0 fp gw2)
    (hcp_in : cp0 ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (harL_l : arL.length = h.arena_cap.toNat)
    (htailL : ∀ i, cp0 ≤ i → i < h.arena_len.toNat → arL[i]? = vs.arena[i]?)
    (hmatchL : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r < cp0 →
      arL[r]? = some (vs.arena[r]?.getD 0#32 &&& ~~~0x00200000#32) ∧
      ∀ j, r < j → j < arenaNextOff vs.arena h.arena_len.toNat r → arL[j]? = vs.arena[j]?)
    (hsentL : ∀ t < h.arena_len.toNat, vs.arena[t]? = some 0xFFFFFFFF#32 →
      arL[t]? = some 0xFFFFFFFF#32)
    (hmL : (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs (vs.set .arena arL) ⋆ R) mC)
    (hLoop : ∀ cp0' mC', fp - cp0' < fp - cp0 →
      cp0' ≤ fp ∧ PreSweepClrInv hp h vs R fp (BitVec.ofNat 64 cp0') mC' →
      Js_clr (BitVec.ofNat 64 cp0', ()) mC') :
    wp Γ Q X (preSweepClrBody hp h.arena Js_clr (BitVec.ofNat 64 cp0)) mC := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt62 : h.arena_cap.toNat < 2 ^ 62 := by have := hb.arena_cap_lt; omega
  have hcp_lt29 : cp0 < 2 ^ 29 := by have := hb.arena_cap_lt; have := hb.arena_len_le; omega
  have hcp_tn : (BitVec.ofNat 64 cp0).toNat = cp0 := Nat.mod_eq_of_lt (by omega)
  have hcp0_lt : cp0 < arL.length := by rw [harL_l]; have := hb.arena_len_le; omega
  let hdr := arL[cp0]
  let arenaRest := sparseCollectArrs.filter (· ∉ ([.arena] : List ArrayFieldTag))
  have hsub_ar : ([.arena] : List ArrayFieldTag) ⊆ sparseCollectArrs := by decide
  have hnd_col : sparseCollectArrs.Nodup := by decide
  have hnd_ar1 : ([.arena] : List ArrayFieldTag).Nodup := by decide
  have pack_ar : ∀ (arC : List (BitVec 32)) (mA : Mem 64),
      (Eq (h.At hp) ⋆ array (t := i32) h.arena arC ⋆ ArrSet h arenaRest vs ⋆ R) mA →
      (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs (vs.set .arena arC) ⋆ R) mA := by
    intro arC mA hmA
    have hrest_eq : ArrSet h arenaRest vs = ArrSet h arenaRest (vs.set .arena arC) :=
      ArrSet.congr_vals fun a ha => Eq.symm (by
        have hne : a ≠ .arena := fun e => by have := (List.mem_filter.mp ha).2; simp [e] at this
        exact ArrVals.get_set_ne vs hne arC)
    rw [ArrSet.carve [.arena] hsub_ar hnd_col hnd_ar1, ← hrest_eq]
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, ArrVals.set]
    framecalc using hmA
  have hmL_carve :
      (Eq (h.At hp) ⋆ array (t := i32) h.arena arL ⋆ ArrSet h arenaRest vs ⋆ R) mC := by
    have hrest_eq : ArrSet h arenaRest vs = ArrSet h arenaRest (vs.set .arena arL) :=
      ArrSet.congr_vals fun a ha => Eq.symm (by
        have hne : a ≠ .arena := fun e => by have := (List.mem_filter.mp ha).2; simp [e] at this
        exact ArrVals.get_set_ne vs hne arL)
    rw [ArrSet.carve [.arena] hsub_ar hnd_col hnd_ar1, ← hrest_eq] at hmL
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get, ArrVals.set] at hmL
    framecalc using hmL
  have hlenL : ArrLensOk h sparseCollectArrs (vs.set .arena arL) :=
    col_arrLensOk_set hlen (a := .arena) harL_l
  have harL_0 :
      arL[cp0 % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [harL_l]; omega) = hdr := by
    dsimp [hdr]; congr 1; omega
  have hcp32 : (BitVec.setWidth 32 (BitVec.ofNat 64 cp0)).toNat = cp0 := by
    rw [BitVec.toNat_setWidth, hcp_tn]; rw [Nat.mod_eq_of_lt (by omega)]
  have hcp3 : cp0 + 3 ≤ h.arena_len.toNat := (ha.refs_wf cp0 hcp_in).1
  dsimp only [preSweepClrBody, qIdx, qMul, qAdd, qTrunc, qZext, qAnd32, qCmp32, qNot32]
  sym =>
    fsteps_nogrp
    fcall (arenaNextSparseSpec_of_spec hNext)
    · ftactic =>
        let np64 := (BitVec.ofNat 32 (arenaNextOff arL h.arena_len.toNat cp0)).setWidth 64
        have hnp_lt32 : arenaNextOff arL h.arena_len.toNat cp0 < 2 ^ 32 := by
          have hnb := arenaNextOff_bounds (ar := arL) (alen := h.arena_len.toNat) (cref := cp0)
            hcp3
          have := hb.arena_len_le; have := hb.arena_cap_lt; omega
        have hnp64_tn : np64.toNat = arenaNextOff arL h.arena_len.toNat cp0 := by
          dsimp [np64]; rw [Common.bv32_setWidth64_toNat, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt hnp_lt32]
        have hnp_rng : cp0 < np64.toNat ∧ np64.toNat ≤ fp := by
          cases hc_rem with
          | empty => omega
          | @step _ _ _ hcp3' _ _ hp_np hfit _ =>
            have hnb0 := arenaNextOff_bounds (ar := vs.arena) (alen := h.arena_len.toNat)
              (cref := cp0) hcp3
            have h0' := htailL cp0 (Nat.le_refl _) (by omega)
            have h2' := htailL (cp0 + 2) (by omega) (by omega)
            have hnx_e := arenaNextOff_congr_block h0' h2'
              (fun i hi1 hi2 => htailL i (by omega) (Nat.lt_of_lt_of_le hi2 hnb0.2))
            rw [hnp64_tn, hnx_e]; exact ⟨hp_np, hfit⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_state (fun _ : List (BitVec 32) => PUnit.unit)
              (fun ar' m' =>
                ar' = (if (hdr &&& 0x00200000#32) ≠ 0#32 then
                  arL.set cp0 (hdr &&& ~~~0x00200000#32) else arL) ∧
                (Eq (h.At hp) ⋆ array (t := i32) h.arena ar' ⋆
                  ArrSet h arenaRest vs ⋆ R) m') ?_ ?_
            · rintro _ ar' m' ⟨har'_eq, hm'⟩
              rw [Blocks.get_here]; dsimp only
              have hstep := preSweep_clr_step hb ha hfp_lt (cp := BitVec.ofNat 64 cp0) (np0 := np64)
                (by rwa [hcp_tn]) (by rwa [hcp_tn]) (by rwa [hcp_tn]) (by rwa [hcp_tn])
                harL_l (fun i hi1 hi2 => htailL i (by rw [hcp_tn] at hi1; exact hi1) hi2)
                (fun r hr hrc => hmatchL r hr (by rw [hcp_tn] at hrc; exact hrc)) hsentL
                (hdr := hdr) (by simp only [hcp_tn]; rfl) (by rw [hcp_tn]; exact hnp64_tn)
                ar' (by rw [har'_eq, hcp_tn]) (pack_ar ar' m' hm')
              have hnp_bv : BitVec.ofNat 64 np64.toNat = np64 := by simp
              sym =>
                fsteps_nogrp
                ftactic =>
                  rw [hcp32]
                  change Js_clr (np64, ()) m'
                  rw [← hnp_bv]
                  exact hLoop np64.toNat m' (by omega) ⟨hnp_rng.2, by simpa [hnp_bv] using hstep⟩
            · intro Jc hJc
              sym =>
                fsteps_nogrp
                · ftactic =>
                    try simp only [harL_0] at *
                    have hrsn_ne : (hdr &&& 0x00200000#32) ≠ 0#32 := by
                      have : (2097152#32) = 0x00200000#32 := rfl; bv_omega
                    refine hJc (arL.set cp0 (hdr &&& ~~~0x00200000#32)) _
                      ⟨by simp [hrsn_ne], by framecalc⟩
                · ftactic =>
                    try simp only [harL_0] at *
                    have hrsn_0 : (hdr &&& 0x00200000#32) = 0#32 := by
                      have : (2097152#32) = 0x00200000#32 := rfl; bv_omega
                    exact hJc arL mC ⟨by simp [hrsn_0], hmL_carve⟩
    · ftactic =>
        refine ⟨hb.arena_len_le, harL_l, hcap_lt62⟩

private theorem preSweep_wp (Γ : Env) (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hp : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop)
    (use_first_red : Bool)
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h sparseCollectArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hcond : use_first_red = true ∨ 0 < h.cur_level.toNat)
    (hdwl0 : DenseWatchLargeOk h vs) (hrmk0 : 0 < h.cur_level.toNat → CollectReasonsMarked h vs)
    (hfp_pos : 0 < h.first_reducible.toNat) (hfp_lt : h.first_reducible.toNat < h.arena_len.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m)
    (Js_post : Cont [i64, i64, i64])
    (hJp : ∀ p mP, PreSweepJoinInv hp F0 F_cur h vs R use_first_red p mP →
      Js_post (BitVec.ofNat 64 p.1, BitVec.ofNat 64 p.2.1, BitVec.ofNat 64 p.2.2, ()) mP) :
    wp Γ Q X (preSweepAst hp h.arena h.first_reducible Js_post) m := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  let fp := h.first_reducible.toNat
  have hfp_cap : fp ≤ h.arena_cap.toNat := Nat.le_trans (Nat.le_of_lt hfp_lt) hb.arena_len_le
  have hcap_lt29 : h.arena_cap.toNat < 2 ^ 29 := by have := hb.arena_cap_lt; omega
  have hcap_lt62 : h.arena_cap.toNat < 2 ^ 62 := by omega
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hvs_id : vs.set .arena vs.arena = vs := by
    apply ArrVals.ext; intro a; by_cases ha : a = .arena
    · subst ha; rfl
    · exact ArrVals.get_set_ne vs ha vs.arena
  have hfp_tn : (BitVec.ofNat 64 fp).toNat = fp := Nat.mod_eq_of_lt (by omega)
  have hfp64 : BitVec.ofNat 64 fp = h.first_reducible := by dsimp [fp]; bv_omega
  let arenaRest := sparseCollectArrs.filter (· ∉ ([.arena] : List ArrayFieldTag))
  have hm_ar : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      ArrSet h arenaRest vs ⋆ R) m := by
    rw [ArrSet.carve [.arena] (by decide) sparseCollectArrs_nodup (by decide)] at hm
    simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
      ArrayFieldTag.ptr, ArrVals.get] at hm
    framecalc using hm
  refine wp_while_break_state
    (fun ((p, cnt, gw, ok) : Nat × Nat × Nat × Bool) =>
      (BitVec.ofNat 64 p, BitVec.ofNat 64 cnt, BitVec.ofNat 64 gw, ok, PUnit.unit))
    (fun (p, _cnt, gw, ok) mB =>
      mB = m ∧ p ≤ fp ∧ (ok = true → PreIrredChain vs.arena h.arena_len.toNat 0 p gw))
    (fun ((p, cnt, gw) : Nat × Nat × Nat) =>
      (BitVec.ofNat 64 p, BitVec.ofNat 64 cnt, BitVec.ofNat 64 gw, PUnit.unit))
    (fun (p, _) => fp - p)
    (fun (p, cnt, gw) mL =>
      mL = m ∧ p ≤ fp ∧ cnt ≤ p ∧ PreIrredChain vs.arena h.arena_len.toNat 0 p gw ∧
      (p < fp → p ∈ arenaClauseRefs vs.arena h.arena_len.toNat))
    ?_ ?_ ?_
  · rintro B ⟨p, cnt, gw, ok⟩ mB ⟨hmB, hp_le, hok⟩
    subst mB
    refine wp_join_state
      (fun p : Nat × Nat × Nat =>
        (BitVec.ofNat 64 p.1, BitVec.ofNat 64 p.2.1, BitVec.ofNat 64 p.2.2, PUnit.unit))
      (PreSweepJoinInv hp F0 F_cur h vs R use_first_red) ?_ ?_
    · rintro _ st mP hP
      rw [Blocks.get_here]; dsimp only
      simp only [wp]
      exact hJp st mP hP
    · intro Js hJs
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hok_t : ok = true := by assumption
            have hp_eq : p = fp := by bv_omega
            have hcl_fp : PreIrredChain vs.arena h.arena_len.toNat 0 fp gw := hp_eq ▸ hok hok_t
            have hgw_fp : gw ≤ fp := by
              simpa [Nat.sub_zero] using hcl_fp.gw_le hfp_lt
            refine wp_while_state
              (fun cp0 : Nat => (BitVec.ofNat 64 cp0, PUnit.unit))
              (fun cp0 => fp - cp0)
              (fun cp0 mC => cp0 ≤ fp ∧ PreSweepClrInv hp h vs R fp (BitVec.ofNat 64 cp0) mC)
              ?_ ?_
            · intro JL hLoop
              have hcl0_in : 0 ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
                arenaClauseRefs_zero_mem hw.arena (by omega)
              exact hLoop 0 m ⟨Nat.zero_le _, Nat.zero_le _, ⟨0, .empty⟩, ⟨gw, hcl_fp⟩,
                fun _ => hcl0_in, vs.arena, har_len, fun _ _ _ => rfl,
                fun _ _ hr0 => absurd hr0 (Nat.not_lt_zero _), fun _ _ ht => ht,
                by rwa [hvs_id]⟩
            · intro JL cp0 mC ⟨hcp_le0, _, ⟨_, hc_done⟩, ⟨_, hc_rem⟩, hcp_in, arL, harL_l,
                htailL, hmatchL, hsentL, hmL⟩ hLoop
              have hcp_toNat : (BitVec.ofNat 64 cp0).toNat = cp0 := Nat.mod_eq_of_lt (by omega)
              rw [hcp_toNat] at hc_done hc_rem hcp_in htailL hmatchL
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hcp_lt : cp0 < fp := by bv_omega
                    exact preSweep_clr_step_wp Γ hNext hp Q X h F_cur vs R fp cp0 arL mC JL
                      hb hlen hw.arena hfp_lt hcp_lt hc_done hc_rem (hcp_in hcp_lt) harL_l
                      htailL hmatchL hsentL hmL fun cp0' mC' hdec hinv' =>
                        hLoop cp0' mC' hdec hinv'
                · ftactic =>
                    have hcp_eq : cp0 = fp := by bv_omega
                    subst hcp_eq
                    try rw [hfp_tn] at htailL hmatchL
                    obtain ⟨hfp_mem, _, hcmpP, hrmP, hwP, hndP, hrmkP, hdwlP⟩ :=
                      pre_irred_prefix_ok hb hlen hw hnd hfp_pos hfp_lt hcl_fp harL_l
                        htailL (fun r hr hrlt => hmatchL r hr hrlt) hsentL
                    dsimp only; rw [← hfp64]
                    exact hJs (fp, cnt, gw) mC ⟨Nat.le_of_lt hfp_lt, hgw_fp,
                      fun _ => ⟨hcond, hfp_lt⟩, arL, harL_l, fun _ => hfp_mem, hcmpP, hrmP,
                      hwP, hndP, fun _ => hdwlP hdwl0, hrmkP, hmL⟩
        · ftactic =>
            exact hJs (0, 0, 0) m (preSweep_zero_ok hb hlen hw hnd hrmk0 hm)
        · ftactic =>
            exact hJs (0, 0, 0) m (preSweep_zero_ok hb hlen hw hnd hrmk0 hm)
  · rintro B L ⟨p, cnt, gw⟩ mL hB hL ⟨hmL, hp_le, hcnt_le, hc_done, hp_mem⟩
    subst mL
    sym =>
      fsteps_nogrp
      · ftactic => exact hB (p, cnt, gw, false) m ⟨rfl, hp_le, fun h => absurd h (by decide)⟩
      · ftactic =>
          have hp_lt : p < fp := by bv_omega
          have hp3 : p + 3 ≤ fp := by bv_omega
          have hp_tn : (BitVec.ofNat 64 p).toNat = p := Nat.mod_eq_of_lt (by omega)
          have hp0_lt : p < vs.arena.length := by rw [har_len]; omega
          have hp2_lt : p + 2 < vs.arena.length := by rw [har_len]; omega
          let hdr := vs.arena[p]
          let sz := vs.arena[p + 2]
          have har_0 : vs.arena[p % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
              rw [har_len]; omega) = hdr := by dsimp [hdr]; congr 1; omega
          have har_2 : vs.arena[((BitVec.ofNat 64 p + 2#64) * 4#64).toNat / 4]'(by
              have : ((BitVec.ofNat 64 p + 2#64) * 4#64).toNat / 4 = p + 2 := by bv_omega
              rw [har_len]; omega) = sz := by dsimp [sz]; congr 1; bv_omega
          have hp32 : (BitVec.setWidth 32 (BitVec.ofNat 64 p)).toNat = p := by
            rw [BitVec.toNat_setWidth, hp_tn]; rw [Nat.mod_eq_of_lt (by omega)]
          dsimp only [qIdx, qMul, qAdd, qTrunc, qZext, qAnd32, qCmp32, qCmp]
          sym =>
            fsteps_nogrp
            fcall (arenaNextSparseSpec_of_spec hNext)
            · ftactic =>
                let np64 :=
                  (BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat p)).setWidth 64
                have hnp_lt32 : arenaNextOff vs.arena h.arena_len.toNat p < 2 ^ 32 := by
                  have hnb := arenaNextOff_bounds (ar := vs.arena) (alen := h.arena_len.toNat)
                    (cref := p) (by omega)
                  have := hb.arena_len_le; omega
                have hnp64_tn : np64.toNat = arenaNextOff vs.arena h.arena_len.toNat p := by
                  dsimp [np64]
                  rw [Common.bv32_setWidth64_toNat, BitVec.toNat_ofNat]
                  rw [Nat.mod_eq_of_lt hnp_lt32]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact hB (p, cnt, gw, false) m ⟨rfl, hp_le, fun h => absurd h (by decide)⟩
                  · ftactic =>
                      exact hB (p, cnt, gw, false) m ⟨rfl, hp_le, fun h => absurd h (by decide)⟩
                  · ftactic =>
                      exact hB (p, cnt, gw, false) m ⟨rfl, hp_le, fun h => absurd h (by decide)⟩
                  · ftactic =>
                      exact hB (p, cnt, gw, false) m ⟨rfl, hp_le, fun h => absurd h (by decide)⟩
                  · ftactic =>
                      simp only [har_0, har_2] at *
                      rw [show p % 2 ^ 64 % 2 ^ 32 = p by omega, show p % 2 ^ 64 = p by omega] at *
                      have hnp_mod32 : arenaNextOff vs.arena h.arena_len.toNat p % 2 ^ 32 % 2 ^ 64 =
                          arenaNextOff vs.arena h.arena_len.toNat p := by
                        rw [Nat.mod_eq_of_lt hnp_lt32, Nat.mod_eq_of_lt (by omega)]
                      have hred : (hdr &&& 0x00400000#32) = 0#32 := by
                        have : (4194304#32) = 0x00400000#32 := rfl; bv_omega
                      have hsz3 : 3 ≤ sz.toNat := by bv_omega
                      have hnp_gt : p < np64.toNat := by rw [hnp64_tn]; omega
                      have hnp_le : np64.toNat ≤ fp := by rw [hnp64_tn]; omega
                      have hnp_mem : np64.toNat < fp →
                          np64.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat := fun hlt => by
                        rw [hnp64_tn] at hlt ⊢
                        exact (arenaClauseRefs_next_mem hw.arena (hp_mem hp_lt)).resolve_left
                          (by omega)
                      have hnp_bv : BitVec.ofNat 64 np64.toNat = np64 := by simp
                      have hp3np : p + 3 ≤ np64.toNat := by
                        have := (pre_arenaNextOff_lt_props (ar := vs.arena) (p := p)
                          (hi := h.arena_len.toNat) (alen := h.arena_len.toNat) (by omega)
                          (Nat.le_refl _) (by rw [← hnp64_tn]; omega)).1
                        omega
                      refine wp_join_state
                        (fun ((c, g) : Nat × Nat) => (BitVec.ofNat 64 c, BitVec.ofNat 64 g, ()))
                        (fun (c', g') m' => m' = m ∧ c' ≤ np64.toNat ∧
                          PreIrredChain vs.arena h.arena_len.toNat 0 np64.toNat g') ?_ ?_
                      · rintro _ ⟨cnt', gw'⟩ m' ⟨hm', hcnt_le', hc'⟩
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rw [hp32]
                            change L (np64, BitVec.ofNat 64 cnt', BitVec.ofNat 64 gw', ()) m'
                            rw [← hnp_bv]
                            exact hL (np64.toNat, cnt', gw') m' (by dsimp only; omega)
                              ⟨hm', hnp_le, hcnt_le', by simpa [hnp_bv] using hc', hnp_mem⟩
                      · intro Jt hJt
                        have hhdr_e : vs.arena[p]?.getD 0#32 = hdr := by
                          rw [List.getElem?_eq_getElem hp0_lt, Option.getD_some]
                        have hsz_e : (vs.arena[p + 2]?.getD 0#32).toNat = sz.toNat := by
                          rw [List.getElem?_eq_getElem hp2_lt, Option.getD_some]
                        have hgw_le := hc_done.gw_le (by omega)
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hgb : (hdr &&& 0x00080000#32) ≠ 0#32 := by
                                have : (524288#32) = 0x00080000#32 := rfl; bv_omega
                              have hg_bv : BitVec.ofNat 64 gw + 3 + sz.setWidth 64 =
                                  BitVec.ofNat 64 (gw + (3 + sz.toNat)) := by
                                have := sz.isLt; bv_omega
                              rw [hg_bv]
                              refine hJt (cnt, gw + (3 + sz.toNat)) m
                                ⟨rfl, Nat.le_trans hcnt_le (Nat.le_of_lt hnp_gt), ?_⟩
                              refine hc_done.snoc_gw hp3np (by rw [hhdr_e]; exact hred)
                                (by rw [hsz_e]; exact hsz3) hnp_gt hnp64_tn.symm ?_
                              rw [hhdr_e, ite_eq_left hgb, hsz_e]
                          · ftactic =>
                              have hngb : (hdr &&& 0x00080000#32) = 0#32 := by
                                have : (524288#32) = 0x00080000#32 := rfl; bv_omega
                              have hc_bv : BitVec.ofNat 64 cnt + 1 = BitVec.ofNat 64 (cnt + 1) := by
                                bv_omega
                              rw [hc_bv]
                              refine hJt (cnt + 1, gw) m
                                ⟨rfl, Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hcnt_le hnp_gt), ?_⟩
                              refine hc_done.snoc_gw hp3np (by rw [hhdr_e]; exact hred)
                                (by rw [hsz_e]; exact hsz3) hnp_gt hnp64_tn.symm ?_
                              rw [hhdr_e, ite_eq_right (not_not.mpr hngb), Nat.add_zero]
            · ftactic => exact ⟨hb.arena_len_le, har_len, hcap_lt62⟩
      · ftactic => exact hB (p, cnt, gw, true) m ⟨rfl, hp_le, fun _ => hc_done⟩
  · intro B L hB hL
    exact hL (0, 0, 0) m ⟨rfl, Nat.zero_le _, Nat.le_refl _, .empty,
      fun _ => arenaClauseRefs_zero_mem hw.arena (by omega)⟩

/-! ## 2. Sweep Loop Pure Helpers & AST (`sweepLoopAst`) -/

private theorem fullHdr_eq_of_sep {hp : BitVec 64} {h1 h2 : FullHdr}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hm1 : (Eq (h1.At hp) ⋆ R1) m) (hm2 : (Eq (h2.At hp) ⋆ R2) m) :
    h1 = h2 := by
  have hb1 := loadBytes_sep_At (by rw [FullHdr.toBytes_length]; decide) hm1
  have hb2 := loadBytes_sep_At (by rw [FullHdr.toBytes_length]; decide) hm2
  rw [FullHdr.toBytes_length] at hb1 hb2
  exact FullHdr.toBytes_inj (Option.some.inj (hb1.symm.trans hb2))

private theorem arenaSkipShrk_eq_of_ge {ar₁ ar₂ : List (BitVec 32)} {alen lo q fuel : Nat}
    (hlo : lo ≤ q) (heq : ∀ i, lo ≤ i → i < alen → ar₁[i]? = ar₂[i]?) :
    arenaSkipShrk ar₁ alen q fuel = arenaSkipShrk ar₂ alen q fuel := by
  induction fuel generalizing q with
  | zero => rfl
  | succ fuel ih =>
    unfold arenaSkipShrk; split
    · rename_i hlt; rw [heq q hlo hlt]; split
      · exact ih (by omega)
      · rfl
    · rfl

private abbrev sweepLoopClauseRestAst (hp arPtr valsPtr rsnsPtr cv : Val i64)
    (at_root : Val Ty.bool) (src dst first_red irred redd nsrc : Val i64) (hdr0 : Val i32)
    (has_iar new_unit : Val Ty.bool)
    (Js_1 : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool])
    (st : Val i64) : Expr Val Cont [i64] :=
  qCmp .eq (Arg.var st) (Arg.imm 1) fun p_32 =>
  Expr.jnz (Arg.var p_32.fst)
    (qAdd (Arg.var hp) (Arg.imm 160) fun p => Expr.load i64 (Arg.var p.fst) fun ld =>
     qCmp .eq (Arg.var ld) (Arg.imm 0) fun p =>
     Expr.jump Js_1 (Arg.var p.fst, Arg.var nsrc, Arg.var dst, Arg.var first_red,
       Arg.var irred, Arg.var redd, Arg.var has_iar, Arg.imm true, ()))
    (qCmp .eq (Arg.var st) (Arg.imm 4294967295) fun p_33 =>
     Expr.jnz (Arg.var p_33.fst)
       (qAdd (Arg.var hp) (Arg.imm 160) fun p => Expr.load i64 (Arg.var p.fst) fun ld =>
        qCmp .eq (Arg.var ld) (Arg.imm 0) fun p =>
        Expr.jump Js_1 (Arg.var p.fst, Arg.var nsrc, Arg.var dst, Arg.var first_red,
          Arg.var irred, Arg.var redd, Arg.var has_iar, Arg.var new_unit, ()))
       (postCopyAst arPtr valsPtr rsnsPtr cv src dst first_red irred redd st nsrc hdr0
         has_iar at_root new_unit Js_1))

private abbrev sweepLoopClauseAst (hp arPtr valsPtr rsnsPtr cv : Val i64)
    (at_root : Val Ty.bool) (src dst first_red irred redd nsrc : Val i64) (hdr0 : Val i32)
    (has_iar new_unit : Val Ty.bool)
    (Js : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool, Ty.bool])
    (Js_1 : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool])
    (st : Val i64) : Expr Val Cont [i64] :=
  qCmp .eq (Arg.var st) (Arg.imm 4294967294) fun p_30 =>
  Expr.jnz (Arg.var p_30.fst)
    (Expr.jump Js (Arg.var at_root, Arg.var src, Arg.var dst, Arg.var first_red, Arg.var irred,
      Arg.var redd, Arg.var has_iar, Arg.imm true, Arg.var new_unit, ()))
    (qCmp .eq (Arg.var st) (Arg.imm 4294967293) fun p_31 =>
     Expr.jnz (Arg.var p_31.fst)
       (Expr.jump Js (Arg.var at_root, Arg.var src, Arg.var dst, Arg.var first_red, Arg.var irred,
         Arg.var redd, Arg.var has_iar, Arg.imm false, Arg.var new_unit, ()))
       (sweepLoopClauseRestAst hp arPtr valsPtr rsnsPtr cv at_root src dst first_red irred redd
         nsrc hdr0 has_iar new_unit Js_1 st))

private abbrev sweepLoopPostNextAst (hp arPtr valsPtr rsnsPtr cv alen : Val i64)
    (at_root : Val Ty.bool) (src dst first_red irred redd nsrc : Val i64)
    (hdr0 old_sz : Val i32) (has_iar new_unit : Val Ty.bool)
    (Js : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool, Ty.bool])
    (Js_1 : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool]) : Expr Val Cont [i64] :=
  qAnd32 (Arg.var hdr0) (Arg.imm 524288) fun p_22 =>
  qCmp32 .ne (Arg.var p_22.fst) (Arg.imm 0) fun p_23 =>
  Expr.jnz (Arg.var p_23.fst)
    (Expr.jump Js_1 (Arg.var at_root, Arg.var nsrc, Arg.var dst, Arg.var first_red, Arg.var irred,
      Arg.var redd, Arg.var has_iar, Arg.var new_unit, ()))
    (qCmp32 .ult (Arg.var old_sz) (Arg.imm 3) fun p_24 =>
     Expr.jnz (Arg.var p_24.fst)
       (Expr.jump Js_1 (Arg.var at_root, Arg.var nsrc, Arg.var dst, Arg.var first_red,
         Arg.var irred, Arg.var redd, Arg.var has_iar, Arg.var new_unit, ()))
       (qAdd (Arg.var src) (Arg.imm 3) fun p_25 =>
        qZext old_sz fun p_26 =>
        qAdd (Arg.var p_25.fst) (Arg.var p_26.fst) fun p_27 =>
        qCmp .ugt (Arg.var p_27.fst) (Arg.var alen) fun p_28 =>
        Expr.jnz (Arg.var p_28.fst)
          (Expr.jump Js_1 (Arg.var at_root, Arg.var nsrc, Arg.var dst, Arg.var first_red,
            Arg.var irred, Arg.var redd, Arg.var has_iar, Arg.var new_unit, ()))
          (Expr.call (as := [i64, i64, i64, i32, .bool]) (bs := [i64])
            "kissat_sparse_sweep_clause"
            (Arg.var hp, Arg.var src, Arg.var dst, Arg.var old_sz, Arg.var at_root, ()) fun p_29 =>
            sweepLoopClauseAst hp arPtr valsPtr rsnsPtr cv at_root src dst first_red irred redd
              nsrc hdr0 has_iar new_unit Js Js_1 p_29.fst)))

private abbrev sweepLoopAst (hp arPtr valsPtr rsnsPtr cv alen : Val i64)
    (Js : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool, Ty.bool])
    (arInit : Arg Val Ty.bool) (srcInit dstInit frInit irredInit reddInit : Arg Val i64)
    (iarInit nuInit : Arg Val Ty.bool) : Expr Val Cont [i64] :=
  Expr.group
    (fun (Js_1 : Tup Cont [[Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool]]) =>
      Blocks.cons
        (fun p_10 =>
          qCmp .ult (Arg.var p_10.snd.fst) (Arg.var alen) fun p_11 =>
          Expr.jnz (Arg.var p_11.fst)
            (qAdd (Arg.var p_10.snd.fst) (Arg.imm 3) fun p_12 =>
             qCmp .ugt (Arg.var p_12.fst) (Arg.var alen) fun p_13 =>
             Expr.jnz (Arg.var p_13.fst)
               (Expr.jump Js (Arg.var p_10.fst, Arg.var p_10.snd.fst, Arg.var p_10.snd.snd.fst,
                 Arg.var p_10.snd.snd.snd.fst, Arg.var p_10.snd.snd.snd.snd.fst,
                 Arg.var p_10.snd.snd.snd.snd.snd.fst, Arg.var p_10.snd.snd.snd.snd.snd.snd.fst,
                 Arg.imm false, Arg.var p_10.snd.snd.snd.snd.snd.snd.snd.fst, ()))
               (qIdx (Arg.var arPtr) (Arg.var p_10.snd.fst) fun p_15 =>
                Expr.load i32 (Arg.var p_15.fst) fun ld_6 =>
                qAdd (Arg.var p_10.snd.fst) (Arg.imm 2) fun p_16 =>
                qIdx (Arg.var arPtr) (Arg.var p_16.fst) fun p_18 =>
                Expr.load i32 (Arg.var p_18.fst) fun ld_7 =>
                qTrunc p_10.snd.fst fun p_19 =>
                Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
                  (Arg.var hp, Arg.var p_19.fst, ()) fun p_20 =>
                qZext p_20.fst fun p_21 =>
                sweepLoopPostNextAst hp arPtr valsPtr rsnsPtr cv alen p_10.fst p_10.snd.fst
                  p_10.snd.snd.fst p_10.snd.snd.snd.fst p_10.snd.snd.snd.snd.fst
                  p_10.snd.snd.snd.snd.snd.fst p_21.fst ld_6 ld_7
                  p_10.snd.snd.snd.snd.snd.snd.fst p_10.snd.snd.snd.snd.snd.snd.snd.fst Js
                  Js_1.fst))
            (Expr.jump Js (Arg.var p_10.fst, Arg.var p_10.snd.fst, Arg.var p_10.snd.snd.fst,
              Arg.var p_10.snd.snd.snd.fst, Arg.var p_10.snd.snd.snd.snd.fst,
              Arg.var p_10.snd.snd.snd.snd.snd.fst, Arg.var p_10.snd.snd.snd.snd.snd.snd.fst,
              Arg.imm false, Arg.var p_10.snd.snd.snd.snd.snd.snd.snd.fst, ())))
        Blocks.nil)
    fun Js_1 =>
    Expr.jump Js_1.fst (arInit, srcInit, dstInit, frInit, irredInit, reddInit, iarInit, nuInit, ())

/-! ## 3. Sweep Loop Post-Clause WP (`sweepLoop_clause_wp`) -/

private theorem call_sweepClause_sparse (Γ : Env)
    (hSweep : Γ.Has "kissat_sparse_sweep_clause" sparseSweepClauseSpec)
    (hp src dst : BitVec 64) (old_sz : BitVec 32) (at_root : Bool) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (K : Val i64 → Expr Val Cont [i64])
    (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat))
    (vs : ArrVals) (R : Mem 64 → Prop)
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h sparseCollectArrs vs)
    (hds : dst.toNat ≤ src.toNat) (hsz : 3 ≤ old_sz.toNat)
    (hfit : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat) (hdm : h.dense_mode = 0#64)
    (hlits : ∀ j < old_sz.toNat,
      (vs.arena[src.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hinv : SweepClauseCoreInv F0 F_cur dst.toNat h vs)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat)))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sparseCollectArrs vs ⋆ R) m)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CollectSweepHdrFrame h h' → DenseHdrBounds h' → ArrLensOk h' sparseCollectArrs vs' →
      (∀ a, a ∉ collectSweepClauseArrs → vs' a = vs a) →
      (∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i → vs'.arena[i]? = vs.arena[i]?) →
      SweepClauseCoreInv F0 F_cur dst.toNat h' vs' → h'.cur_level.toNat ≤ h.cur_level.toNat →
      (0 < h'.cur_level.toNat →
        h'.cur_level = h.cur_level ∧ vs'.values = vs.values ∧ vs'.level = vs.level ∧
        vs'.trail = vs.trail ∧ vs'.trail_pos = vs.trail_pos ∧
        vs'.frame_trail = vs.frame_trail ∧ h'.trail_end = h.trail_end ∧
        h'.unflushed = h.unflushed ∧ r ≠ 1#64 ∧ r ≠ 0xFFFFFFFE#64 ∧ r ≠ 0xFFFFFFFD#64 ∧
        (r = 0xFFFFFFFF#64 →
          (vs'.reason = vs.reason ∧
            ((vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∨
              ∃ j < old_sz.toNat,
                let lit := vs.arena[src.toNat + 3 + j]?.getD 0#32
                lit.toNat / 2 < h.cur_vars.toNat ∧
                (vs.level[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧
                vs.values[lit.toNat]?.getD 0#8 = 1#8)) ∨
          (let l0 := vs'.arena[dst.toNat + 3]?.getD 0#32
           let l1 := vs'.arena[dst.toNat + 4]?.getD 0#32
           let lits0 := ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat
           l0.toNat < 2 * h.cur_vars.toNat ∧ l1.toNat < 2 * h.cur_vars.toNat ∧
           List.Sublist [l0.toNat, l1.toNat] lits0 ∧ l0.toNat ∈ lits0 ∧ l1.toNat ∈ lits0 ∧
           (∀ l ∈ lits0, l = l0.toNat ∨ l = l1.toNat ∨
             (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
               vs.values[l]?.getD 0#8 = 0xFF#8)) ∧
           (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]) ∧
           vs'.reason =
             (if (vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 then vs.reason
              else if l0.toNat / 2 < h.cur_vars.toNat ∧
                  (vs.reason[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
                vs.reason.set (l0.toNat / 2) ((l1 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
              else if l1.toNat / 2 < h.cur_vars.toNat ∧
                  (vs.reason[l1.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
                vs.reason.set (l1.toNat / 2) ((l0 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
              else vs.reason)))) →
      (h.cur_level = 0#64 → h.trail_end.toNat ≤ h'.trail_end.toNat) →
      (r = 0xFFFFFFFE#64 ∨ r = 0xFFFFFFFD#64 ∨ r = 1#64 ∨ r = 0xFFFFFFFF#64 ∨
        (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat)) →
      (r = 0xFFFFFFFE#64 → h'.cur_level = 0#64 ∧ F0.Unsat) →
      (r = 0xFFFFFFFD#64 → h'.cur_level = 0#64 ∧ h'.oom = 1#64) →
      (r ≠ 0xFFFFFFFD#64 → h'.oom = h.oom) →
      (r = 1#64 → h'.cur_level = 0#64 ∧
        (h.cur_level = 0#64 → h.trail_end.toNat < h'.trail_end.toNat)) →
      (h.cur_level = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
        vs.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs.values[l]?) →
      (r = 1#64 → ∃ l < 2 * h'.cur_vars.toNat,
        vs'.values[l]?.getD 0#8 = 1#8 ∧
        (h.cur_level = 0#64 → vs.values[l]?.getD 0#8 = 0#8)) →
      (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat →
        h' = h ∧ (∀ a, a ≠ .arena → vs' a = vs a) ∧
        (∀ j < r.toNat, (vs'.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
        List.Sublist (((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat)
          (((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat) ∧
        (∀ l ∈ ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
          l ∈ ((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat ∨
          (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
            vs.values[l]?.getD 0#8 = 0xFF#8)) ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause (((vs'.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat))) →
      (∀ l < 2 * h'.cur_vars.toNat,
        Arena.arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
          (watchSize vs'.watch_vec l) =
        Arena.arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
          (watchSize vs.watch_vec l)) →
      (Eq (h'.At hp) ⋆ ArrSet h' sparseCollectArrs vs' ⋆ R) m' → wp Γ Q X (K r) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i32, .bool]) (bs := [i64])
      "kissat_sparse_sweep_clause" (Arg.var hp, Arg.var src, Arg.var dst, Arg.var old_sz,
        Arg.var at_root, ()) (fun p => K p.fst)) m := by
  have hm_carve : (Eq (h.At hp) ⋆ ArrSet h collectSweepClauseArrs vs ⋆
      (ArrSet h (sparseCollectArrs.filter (· ∉ collectSweepClauseArrs)) vs ⋆ R)) m := by
    rw [ArrSet.carve collectSweepClauseArrs collectSweepClauseArrs_sub_sparse
      sparseCollectArrs_nodup collectSweepClauseArrs_nodup] at hm
    framecalc using hm
  refine wp_call_of_spec _ _ (hSweep (hp, src, dst, old_sz, at_root, ()) m _ X
    ⟨h, F0, F_cur, vs, ArrSet h (sparseCollectArrs.filter (· ∉ collectSweepClauseArrs)) vs ⋆ R,
      hb, col_arrLensOk_mono collectSweepClauseArrs_sub_sparse hlen, hds, hsz, hfit, hdm, hlits,
      hinv, hent, hm_carve,
      fun r h' vs' m' hfr hb' hlen' hunw hout hc' hclle hpos hte0 hrc h2 hd hnd h1 hvm h1v hsub
        hwlp hm' => ?_⟩)
  let vsM := colMergeArrVals collectSweepClauseArrs vs' vs
  have hc : h.CfgEq h' := hfr.cfg
  have hlen_full := col_arrLensOk_merge hc hlen' hlen
  have hmem_eq : ∀ a ∈ collectSweepClauseArrs, vsM a = vs' a := fun _ ha => colMergeArrVals_mem ha
  have hunwM : ∀ a, a ∉ collectSweepClauseArrs → vsM a = vs a := fun _ ha =>
    colMergeArrVals_not_mem ha
  have har_eq : vsM.arena = vs'.arena := colMergeArrVals_mem (a := .arena) (by decide)
  have hva : vsM.values = vs'.values := colMergeArrVals_mem (a := .values) (by decide)
  have hlv : vsM.level = vs'.level := colMergeArrVals_mem (a := .level) (by decide)
  have hrs : vsM.reason = vs'.reason := colMergeArrVals_mem (a := .reason) (by decide)
  have htl : vsM.trail = vs'.trail := colMergeArrVals_mem (a := .trail) (by decide)
  have htp : vsM.trail_pos = vs'.trail_pos := colMergeArrVals_mem (a := .trail_pos) (by decide)
  have hft : vsM.frame_trail = vs'.frame_trail :=
    colMergeArrVals_mem (a := .frame_trail) (by decide)
  have hwv_eq : vsM.watch_vec = vs'.watch_vec := colMergeArrVals_mem (a := .watch_vec) (by decide)
  have hws_eq : vsM.watch_stk = vs'.watch_stk := colMergeArrVals_mem (a := .watch_stk) (by decide)
  have hti : Spec.Backtrack.BacktrackTrailInv h' vsM.values vsM.level vsM.trail vsM.trail_pos
      vsM.frame_trail := by
    rw [hva, hlv, htl, htp, hft]; exact hc'.trail_inv
  have hcM : SweepClauseCoreInv F0 F_cur dst.toNat h' vsM :=
    { ext_sound := hc'.ext_sound
      inconsistent_sound := hc'.inconsistent_sound
      trail_inv := hti
      cur_level_le := hc'.cur_level_le
      dec_earliest := by simpa only [hlv, hrs, htl] using hc'.dec_earliest
      levels_inhabited := by simpa only [hlv, htl] using hc'.levels_inhabited
      vals_level0_sound := by simpa only [hva, hlv] using hc'.vals_level0_sound
      vals_level0_rsn_none := by simpa only [hva, hlv, hrs] using hc'.vals_level0_rsn_none
      arena := by simpa only [har_eq] using hc'.arena
      srch_ok := by simpa only [har_eq] using hc'.srch_ok
      watch_layout := by simpa only [hwv_eq, hws_eq] using hc'.watch_layout
      watch_slices := by simpa only [har_eq, hwv_eq, hws_eq] using hc'.watch_slices }
  have hposM : 0 < h'.cur_level.toNat →
      h'.cur_level = h.cur_level ∧ vsM.values = vs.values ∧ vsM.level = vs.level ∧
      vsM.trail = vs.trail ∧ vsM.trail_pos = vs.trail_pos ∧
      vsM.frame_trail = vs.frame_trail ∧ h'.trail_end = h.trail_end ∧
      h'.unflushed = h.unflushed ∧ r ≠ 1#64 ∧ r ≠ 0xFFFFFFFE#64 ∧ r ≠ 0xFFFFFFFD#64 ∧
      (r = 0xFFFFFFFF#64 →
        (vsM.reason = vs.reason ∧
          ((vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∨
            ∃ j < old_sz.toNat,
              let lit := vs.arena[src.toNat + 3 + j]?.getD 0#32
              lit.toNat / 2 < h.cur_vars.toNat ∧
              (vs.level[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧
              vs.values[lit.toNat]?.getD 0#8 = 1#8)) ∨
        (let l0 := vsM.arena[dst.toNat + 3]?.getD 0#32
         let l1 := vsM.arena[dst.toNat + 4]?.getD 0#32
         let lits0 := ((vs.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat
         l0.toNat < 2 * h.cur_vars.toNat ∧ l1.toNat < 2 * h.cur_vars.toNat ∧
         List.Sublist [l0.toNat, l1.toNat] lits0 ∧
         l0.toNat ∈ lits0 ∧ l1.toNat ∈ lits0 ∧
         (∀ l ∈ lits0, l = l0.toNat ∨ l = l1.toNat ∨
           (l < 2 * h.cur_vars.toNat ∧ (vs.level[l / 2]?.getD 0#32).toNat = 0 ∧
             vs.values[l]?.getD 0#8 = 0xFF#8)) ∧
         (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]) ∧
         vsM.reason =
           (if (vs.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 then vs.reason
            else if l0.toNat / 2 < h.cur_vars.toNat ∧
                (vs.reason[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
              vs.reason.set (l0.toNat / 2) ((l1 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
            else if l1.toNat / 2 < h.cur_vars.toNat ∧
                (vs.reason[l1.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
              vs.reason.set (l1.toNat / 2) ((l0 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
            else vs.reason))) := by
    intro hpl
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hpos hpl
    exact ⟨a1, hva.trans a2, hlv.trans a3, htl.trans a4, htp.trans a5, hft.trans a6, a7, a8, a9,
      a10, a11, fun hr => by simpa only [hrs, har_eq] using a12 hr⟩
  refine hQ r h' vsM m' hfr hb' hlen_full hunwM
    (fun i hi => by rw [har_eq]; exact hout i hi) hcM hclle hposM hte0 hrc h2 hd hnd h1
    (by simpa only [hva] using hvm) (by simpa only [hva] using h1v)
    (fun h3 => let ⟨h1a, h1b, h1c⟩ := hsub h3; ⟨h1a, fun a ha => by
      by_cases hm : a ∈ collectSweepClauseArrs
      · exact (colMergeArrVals_mem hm).trans (h1b a ha)
      · exact colMergeArrVals_not_mem hm,
      by simpa only [har_eq] using h1c⟩)
    (by simpa only [hwv_eq, hws_eq] using hwlp) ?_
  have hL_set : ArrSet h' collectSweepClauseArrs vs' = ArrSet h' collectSweepClauseArrs vsM :=
    ArrSet.congr_vals fun a ha => (hmem_eq a ha).symm
  have hR_set : ArrSet h (sparseCollectArrs.filter (· ∉ collectSweepClauseArrs)) vs =
      ArrSet h' (sparseCollectArrs.filter (· ∉ collectSweepClauseArrs)) vsM := by
    rw [ArrSet.congr_hdr hc]
    exact ArrSet.congr_vals fun a ha => (colMergeArrVals_not_mem (by
      simpa only [List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp ha).2)).symm
  rw [ArrSet.carve collectSweepClauseArrs collectSweepClauseArrs_sub_sparse
    sparseCollectArrs_nodup collectSweepClauseArrs_nodup, ← hL_set, ← hR_set]
  exact sc_sep_reassoc4 hm'

private theorem sweepLoop_clause_rest_wp (Γ : Env) (hp arPtr valsPtr rsnsPtr cv : BitVec 64)
    (mC : Mem 64) (Q : Post [i64]) (X : XPost) (h0 hPre hL hC : FullHdr) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (vs0 vsPre vsL vsC : ArrVals) (R : Mem 64 → Prop)
    (start rwL pre_garb : Nat) (src dst first_red irred redd nsrc st : BitVec 64)
    (hdr0 old_sz : BitVec 32) (use_first_red at_root has_iar new_unit : Bool)
    (Js : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool, Ty.bool])
    (Js_1 : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool])
    (hb0 : DenseHdrBounds h0) (_hpg_le : pre_garb ≤ start)
    (_hpg_0 : use_first_red = false → h0.cur_level = 0#64 → pre_garb = 0)
    (hdm0 : h0.dense_mode = 0#64)
    (harPtr : arPtr = h0.arena) (hvalsPtr : valsPtr = h0.values)
    (hrsnsPtr : rsnsPtr = h0.reason) (hcvPtr : cv = h0.cur_vars)
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre)
    (hpre_cv : hPre.cur_vars = h0.cur_vars) (hpre_al : hPre.arena_len = h0.arena_len)
    (hpre_cl : hPre.cur_level = h0.cur_level)
    (_hpre_inc : hPre.inconsistent = h0.inconsistent)
    (_hpre_ft : vsPre.frame_trail = vs0.frame_trail)
    (hpre_pos : 0 < h0.cur_level.toNat → vsPre.values = vs0.values ∧ vsPre.level = vs0.level ∧
      vsPre.trail = vs0.trail ∧ vsPre.trail_pos = vs0.trail_pos ∧ hPre.trail_end = h0.trail_end)
    (hpre_nd : ArenaVarsNodup h0.arena_len.toNat vsPre.arena)
    (harPre_len : vsPre.arena.length = h0.arena_cap.toNat)
    (hpre_vs : ∀ a, a ≠ .arena → vsPre a = vs0 a)
    (hpre_rsn_mk : 0 < hPre.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      let v := (vsPre.trail[idx]?.getD 0#32).toNat / 2
      let rsn := vsPre.reason[v]?.getD 0xFFFFFFFF#32
      0 < (vsPre.level[v]?.getD 0#32).toNat → (rsn &&& 0x80000000#32) = 0#32 →
      start ≤ rsn.toNat → (arenaHdr vsPre.arena rsn.toNat &&& 0x00200000#32) ≠ 0#32)
    (hst_dst : start ≤ dst.toNat) (hdst_src : dst.toNat ≤ src.toNat)
    (hsrc_fit : src.toNat + 3 + old_sz.toNat ≤ h0.arena_len.toNat)
    (hsrc_mem : src.toNat ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat)
    (hng_src : arenaClauseGarb vsPre.arena src.toNat = false)
    (hhdr_orig : hdr0 = arenaHdr vsPre.arena src.toNat)
    (hnsrc_eq : nsrc.toNat = arenaNextOff vsPre.arena h0.arena_len.toNat src.toNat)
    (_hnsrc_le : nsrc.toNat ≤ h0.arena_len.toNat) (hsz3 : 3 ≤ old_sz.toNat)
    (hsz_eq : old_sz.toNat = arenaClauseSize vsPre.arena src.toNat)
    (_hlits_lt : ∀ j < old_sz.toNat,
      (vsL.arena[src.toNat + 3 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hsrc_lits : ((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat =
      arenaClauseLits vsPre.arena src.toNat)
    (hhas_iar : has_iar = true → first_red ≠ 0xFFFFFFFF#64)
    (hbL : DenseHdrBounds hL) (hlenL : ArrLensOk hL sparseCollectArrs vsL)
    (hrelL : SweepHdrRel h0 hL vs0 vsL)
    (hat_eq : at_root = decide (hL.cur_level = 0#64))
    (hcmpD : CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsL.arena)
    (hcmpS : CompactRangeOk F_cur h0.cur_vars.toNat start start vsL.arena)
    (hlayL : WatchStackLayout hL.cur_vars.toNat hL.wlen.toNat vsL.watch_vec vsL.watch_stk)
    (hltL : ∀ l < 2 * hL.cur_vars.toNat, WatchSliceLtOk start F_cur hL.cur_vars.toNat
      hL.arena_len.toNat vsL.arena vsL.watch_stk l (watchOff vsL.watch_vec l)
      (watchSize vsL.watch_vec l))
    (hwokL : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsL.arena start) vsL.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
          (watchSize vsL.watch_vec l)))
    (hst_inL : start < dst.toNat → start ∈ arenaClauseRefs vsL.arena dst.toNat)
    (htailL : ∀ i, src.toNat ≤ i → i < h0.arena_len.toNat → vsL.arena[i]? = vsPre.arena[i]?)
    (hfrL : SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL hPre.trail_end.toNat
      vsPre.trail vsL.reason vsL.arena vsL.values hL.cur_level.toNat first_red)
    (hrootL : hL.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsL ∧
      (new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hL.trail_end.toNat) ∧
        ∃ l < 2 * hL.cur_vars.toNat, vsL.values[l]?.getD 0#8 = 1#8 ∧
          (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)))
    (hnu_root : new_unit = true → hL.cur_level = 0#64)
    (hposL : 0 < hL.cur_level.toNat → new_unit = false ∧ hL.cur_level = h0.cur_level ∧
      vsL.values = vs0.values ∧ vsL.level = vs0.level ∧ vsL.trail = vs0.trail ∧
      vsL.trail_pos = vs0.trail_pos ∧ hL.trail_end = h0.trail_end ∧ hL.unflushed = h0.unflushed ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsL.reason vsL.arena vsPre.level vsPre.values)
    (hfrC_cf : CollectSweepHdrFrame hL hC)
    (hbC : DenseHdrBounds hC) (hlenC : ArrLensOk hC sparseCollectArrs vsC)
    (hunwC : ∀ a, a ∉ collectSweepClauseArrs → vsC a = vsL a)
    (hpreC : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vsC.arena[i]? = vsL.arena[i]?)
    (hcC : SweepClauseCoreInv F0 F_cur dst.toNat hC vsC)
    (hclC_le : hC.cur_level.toNat ≤ hL.cur_level.toNat)
    (hposC_spec : 0 < hC.cur_level.toNat →
      hC.cur_level = hL.cur_level ∧ vsC.values = vsL.values ∧ vsC.level = vsL.level ∧
      vsC.trail = vsL.trail ∧ vsC.trail_pos = vsL.trail_pos ∧
      vsC.frame_trail = vsL.frame_trail ∧ hC.trail_end = hL.trail_end ∧
      hC.unflushed = hL.unflushed ∧ st ≠ 1#64 ∧ st ≠ 0xFFFFFFFE#64 ∧ st ≠ 0xFFFFFFFD#64 ∧
      (st = 0xFFFFFFFF#64 →
        (vsC.reason = vsL.reason ∧
          ((vsL.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∨
            ∃ j < old_sz.toNat,
              let lit := vsL.arena[src.toNat + 3 + j]?.getD 0#32
              lit.toNat / 2 < hL.cur_vars.toNat ∧
              (vsL.level[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧
              vsL.values[lit.toNat]?.getD 0#8 = 1#8)) ∨
        (let l0 := vsC.arena[dst.toNat + 3]?.getD 0#32
         let l1 := vsC.arena[dst.toNat + 4]?.getD 0#32
         let lits0 := ((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat
         l0.toNat < 2 * hL.cur_vars.toNat ∧ l1.toNat < 2 * hL.cur_vars.toNat ∧
         List.Sublist [l0.toNat, l1.toNat] lits0 ∧ l0.toNat ∈ lits0 ∧ l1.toNat ∈ lits0 ∧
         (∀ l ∈ lits0, l = l0.toNat ∨ l = l1.toNat ∨
           (l < 2 * hL.cur_vars.toNat ∧ (vsL.level[l / 2]?.getD 0#32).toNat = 0 ∧
             vsL.values[l]?.getD 0#8 = 0xFF#8)) ∧
         (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]) ∧
         vsC.reason =
           (if (vsL.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 then vsL.reason
            else if l0.toNat / 2 < hL.cur_vars.toNat ∧
                (vsL.reason[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
              vsL.reason.set (l0.toNat / 2) ((l1 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
            else if l1.toNat / 2 < hL.cur_vars.toNat ∧
                (vsL.reason[l1.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
              vsL.reason.set (l1.toNat / 2) ((l0 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
            else vsL.reason))))
    (hte0C : hL.cur_level = 0#64 → hL.trail_end.toNat ≤ hC.trail_end.toNat)
    (hrc : st = 0xFFFFFFFE#64 ∨ st = 0xFFFFFFFD#64 ∨ st = 1#64 ∨ st = 0xFFFFFFFF#64 ∨
      (3 ≤ st.toNat ∧ st.toNat ≤ old_sz.toNat))
    (_hunsatC : st = 0xFFFFFFFE#64 → hC.cur_level = 0#64 ∧ F0.Unsat)
    (_hoomC_d : st = 0xFFFFFFFD#64 → hC.cur_level = 0#64 ∧ hC.oom = 1#64)
    (hoomC_ne : st ≠ 0xFFFFFFFD#64 → hC.oom = hL.oom)
    (hst1C : st = 1#64 → hC.cur_level = 0#64 ∧
      (hL.cur_level = 0#64 → hL.trail_end.toNat < hC.trail_end.toNat))
    (hvalC : hL.cur_level = 0#64 → ∀ l < 2 * hL.cur_vars.toNat,
      vsL.values[l]?.getD 0#8 ≠ 0#8 → vsC.values[l]? = vsL.values[l]?)
    (hst1Cv : st = 1#64 → ∃ l < 2 * hC.cur_vars.toNat,
      vsC.values[l]?.getD 0#8 = 1#8 ∧
      (hL.cur_level = 0#64 → vsL.values[l]?.getD 0#8 = 0#8))
    (hcopyC : 3 ≤ st.toNat ∧ st.toNat ≤ old_sz.toNat →
      hC = hL ∧ (∀ a, a ≠ .arena → vsC a = vsL a) ∧
      (∀ j < st.toNat, (vsC.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * hL.cur_vars.toNat) ∧
      List.Sublist (((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat)
        (((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat) ∧
      (∀ l ∈ ((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
        l ∈ ((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat ∨
        (l < 2 * hL.cur_vars.toNat ∧ (vsL.level[l / 2]?.getD 0#32).toNat = 0 ∧
          vsL.values[l]?.getD 0#8 = 0xFF#8)) ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause (((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat)))
    (hwlp_eq : ∀ l < 2 * hC.cur_vars.toNat,
      Arena.arenaWatchLargePairs vsC.watch_stk (watchOff vsC.watch_vec l)
          (watchSize vsC.watch_vec l) =
        Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
          (watchSize vsL.watch_vec l))
    (hmC : (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs vsC ⋆ R) mC)
    (_hJs : ∀ (at_root' : Bool) (dst' first_red' irred' redd' : BitVec 64)
        (has_iar' unsat' new_unit' : Bool) mE,
      SweepExitInv hp F0 F_cur h0 hPre vs0 vsPre R start dst' first_red' irred' redd' pre_garb
        use_first_red at_root' has_iar' unsat' new_unit' mE →
      Js (at_root', src, dst', first_red', irred', redd', has_iar', unsat', new_unit', ()) mE)
    (hLoop : ∀ (at_root' : Bool) (dst' first_red' irred' redd' : BitVec 64)
        (has_iar' new_unit' : Bool) m',
      (∃ (hR : FullHdr) (QR : Mem 64 → Prop), (Eq (hR.At hp) ⋆ QR) m' ∧
        at_root' = decide (hR.cur_level = 0#64)) →
      SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start nsrc dst' first_red' has_iar' false
        new_unit' m' →
      Js_1 (at_root', nsrc, dst', first_red', irred', redd', has_iar', new_unit', ()) m')
    (hne_e : ¬st = 0xFFFFFFFE#64) (hne_d : ¬st = 0xFFFFFFFD#64) :
    wp Γ Q X
      (sweepLoopClauseRestAst hp arPtr valsPtr rsnsPtr cv at_root src dst first_red irred redd
        nsrc hdr0 has_iar new_unit Js_1 st) mC := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hdst_al : dst.toNat ≤ h0.arena_len.toNat := Nat.le_trans hdst_src (by omega)
  have harL_l : vsL.arena.length = h0.arena_cap.toNat := by
    have hc : h0.arena_cap = hL.arena_cap := congrArg FullHdrCfg.arena_cap hrelL.cf.cfg.symm
    rw [hc]; exact hlenL .arena (by decide)
  have harC_l : vsC.arena.length = h0.arena_cap.toNat := by
    have hc : h0.arena_cap = hC.arena_cap :=
      congrArg FullHdrCfg.arena_cap (collectSweepHdrFrame_trans hrelL.cf hfrC_cf).cfg.symm
    rw [hc]; exact hlenC .arena (by decide)
  have hrsL_l : vsL.reason.length = h0.max_vars.toNat := by
    have hc : h0.max_vars = hL.max_vars := congrArg FullHdrCfg.max_vars hrelL.cf.cfg.symm
    rw [hc]; exact hlenL .reason (by decide)
  have hllC : vsC.last_learned = vsL.last_learned := hunwC .last_learned (by decide)
  have hunwC' : ∀ a, a ∉ sparseCollectArrs → vsC a = vsL a := fun a ha =>
    hunwC a (fun hc => ha (collectSweepClauseArrs_sub_sparse hc))
  have hpre_rsn_impl : 0 < hC.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      let rsn := vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
      (rsn &&& 0x80000000#32) = 0#32 → rsn ≠ 0xFFFFFFFF#32 → start ≤ rsn.toNat →
      (vsPre.arena[rsn.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 :=
    fun hpC idx hidx hlg hne hge => by
      have hp0 : 0 < hPre.cur_level.toNat := by
        rw [hpre_cl]; exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpC hclC_le) hrelL.cl_le
      have hlv : 0 < (vsPre.level[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat :=
        Classical.byContradiction fun hz0 => by
          have hz : (vsPre.level[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 :=
            by omega
          exact hne (hwPre.level0_rsn_none idx hidx hz)
      exact hpre_rsn_mk hp0 idx hidx hlv hlg hge
  dsimp only [sweepLoopClauseRestAst]
  generalize hPC : postCopyAst arPtr valsPtr rsnsPtr cv src dst first_red irred redd st nsrc hdr0
    has_iar at_root new_unit Js_1 = PC
  dsimp only [qCmp]
  c0_hstep
  apply wp_jnz_decide (st = 1#64) rfl
  · intro hst_1
    clear hPC
    have ho : hC.oom = hL.oom := hoomC_ne (by rw [hst_1]; decide)
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨hC, _, sc_sep_assoc_r hmC, Bool.eq_iff_iff.mpr (by simp)⟩
      · ftactic =>
          have hstep := sweep_unit_or_sat_step (start := start) (rwL := rwL)
            (old_sz := old_sz) hwPre hpre_cv hpre_al hpre_cl harPre_len hst_dst hdst_src
            hsrc_fit hsrc_mem hng_src hsz_eq.symm hnsrc_eq hhas_iar hdm0 hpre_nd
            (Nat.le_trans hst_dst hdst_src) hpre_rsn_mk hbC hlenC hrelL hfrC_cf hunwC' hllC
            hclC_le hte0C ho hcC hcmpD hcmpS hltL hwokL hst_inL htailL hfrL hnu_root
            (fun hc0 => (hrootL hc0).2) hposL hpre_pos harL_l hrsL_l harC_l
            hpreC hwlp_eq (Or.inl hst_1) hst1C hvalC hst1Cv
            (fun hp => let p := hposC_spec hp
              ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1,
                p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2⟩) hmC
          rw [ite_eq_left hst_1] at hstep
          exact hstep
  · intro hne_1
    c0_hstep
    apply wp_jnz_decide (st = 0xFFFFFFFF#64) rfl
    · intro hst_f
      clear hPC
      have ho : hC.oom = hL.oom := hoomC_ne (by rw [hst_f]; decide)
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨hC, _, sc_sep_assoc_r hmC, Bool.eq_iff_iff.mpr (by simp)⟩
        · ftactic =>
            have hstep := sweep_unit_or_sat_step (start := start) (rwL := rwL)
              (old_sz := old_sz) hwPre hpre_cv hpre_al hpre_cl harPre_len hst_dst hdst_src
              hsrc_fit hsrc_mem hng_src hsz_eq.symm hnsrc_eq hhas_iar hdm0 hpre_nd
              (Nat.le_trans hst_dst hdst_src) hpre_rsn_mk hbC hlenC hrelL hfrC_cf hunwC' hllC
              hclC_le hte0C ho hcC hcmpD hcmpS hltL hwokL hst_inL htailL hfrL hnu_root
              (fun hc0 => (hrootL hc0).2) hposL hpre_pos harL_l hrsL_l harC_l
              hpreC hwlp_eq (Or.inr hst_f) hst1C hvalC hst1Cv
              (fun hp => let p := hposC_spec hp
                ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1,
                  p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2⟩) hmC
            rw [ite_eq_right hne_1] at hstep
            exact hstep
    · intro hne_f
      have hst_rng : 3 ≤ st.toNat ∧ st.toNat ≤ old_sz.toNat := by
        rcases hrc with h | h | h | h | h
        · exact absurd h hne_e
        · exact absurd h hne_d
        · exact absurd h hne_1
        · exact absurd h hne_f
        · exact h
      obtain ⟨hCL, hna, hnew_lt, hsub, hdrop, hent⟩ := hcopyC hst_rng
      have hat_C : at_root = decide (hC.cur_level = 0#64) := hat_eq.trans (by rw [hCL])
      subst hPC
      subst at_root
      subst hcvPtr
      have key := postCopy_wp Γ hp arPtr valsPtr rsnsPtr mC Q X h0 hPre hL hC F0 F_cur vs0 vsPre
        vsL vsC R start rwL src dst first_red irred redd st nsrc hdr0 old_sz has_iar new_unit
        Js_1 hb0 hdm0 harPtr hvalsPtr hrsnsPtr hwPre hpre_cv hpre_al hpre_nd hpre_vs
        hpre_rsn_impl hst_dst hdst_src hsrc_fit hsrc_mem hng_src hhdr_orig hnsrc_eq hsz3
        hsrc_lits hhas_iar hbL hlenL hrelL hcmpD hcmpS hlayL hltL hwokL hst_inL htailL hfrL
        hrootL hnu_root
        (fun hp0 => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hposL hp0
          have hp0' : 0 < h0.cur_level.toNat := Nat.lt_of_lt_of_le hp0 hrelL.cl_le
          obtain ⟨hpv, hpl, _⟩ := hpre_pos hp0'
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hpv, hpl, h9⟩)
        hpreC hCL hna (hlenC .arena (by decide)) hst_rng.1 hst_rng.2 hnew_lt hsub hdrop hent hmC
        (fun dst' fr' ir' rd' iar' nu' m' ⟨hinv', QR, hmQ⟩ =>
          hLoop (decide (hC.cur_level = 0#64)) dst' fr' ir' rd' iar' nu' m' ⟨hC, QR, hmQ, rfl⟩
            hinv')
      rw [hCL] at key
      exact key

private theorem sweepLoop_clause_wp (Γ : Env) (hp arPtr valsPtr rsnsPtr cv : BitVec 64)
    (mC : Mem 64) (Q : Post [i64]) (X : XPost) (h0 hPre hL hC : FullHdr) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (vs0 vsPre vsL vsC : ArrVals) (R : Mem 64 → Prop)
    (start rwL pre_garb : Nat) (src dst first_red irred redd nsrc st : BitVec 64)
    (hdr0 old_sz : BitVec 32) (use_first_red at_root has_iar new_unit : Bool)
    (Js : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool, Ty.bool])
    (Js_1 : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool])
    (hb0 : DenseHdrBounds h0) (hpg_le : pre_garb ≤ start)
    (hpg_0 : use_first_red = false → h0.cur_level = 0#64 → pre_garb = 0)
    (hdm0 : h0.dense_mode = 0#64)
    (harPtr : arPtr = h0.arena) (hvalsPtr : valsPtr = h0.values)
    (hrsnsPtr : rsnsPtr = h0.reason) (hcvPtr : cv = h0.cur_vars)
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre)
    (hpre_cv : hPre.cur_vars = h0.cur_vars) (hpre_al : hPre.arena_len = h0.arena_len)
    (hpre_cl : hPre.cur_level = h0.cur_level)
    (hpre_inc : hPre.inconsistent = h0.inconsistent) (hpre_ft : vsPre.frame_trail = vs0.frame_trail)
    (hpre_pos : 0 < h0.cur_level.toNat → vsPre.values = vs0.values ∧ vsPre.level = vs0.level ∧
      vsPre.trail = vs0.trail ∧ vsPre.trail_pos = vs0.trail_pos ∧ hPre.trail_end = h0.trail_end)
    (hpre_nd : ArenaVarsNodup h0.arena_len.toNat vsPre.arena)
    (harPre_len : vsPre.arena.length = h0.arena_cap.toNat)
    (hpre_vs : ∀ a, a ≠ .arena → vsPre a = vs0 a)
    (hpre_rsn_mk : 0 < hPre.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      let v := (vsPre.trail[idx]?.getD 0#32).toNat / 2
      let rsn := vsPre.reason[v]?.getD 0xFFFFFFFF#32
      0 < (vsPre.level[v]?.getD 0#32).toNat → (rsn &&& 0x80000000#32) = 0#32 →
      start ≤ rsn.toNat → (arenaHdr vsPre.arena rsn.toNat &&& 0x00200000#32) ≠ 0#32)
    (hst_dst : start ≤ dst.toNat) (hdst_src : dst.toNat ≤ src.toNat)
    (hsrc_fit : src.toNat + 3 + old_sz.toNat ≤ h0.arena_len.toNat)
    (hsrc_mem : src.toNat ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat)
    (hng_src : arenaClauseGarb vsPre.arena src.toNat = false)
    (hhdr_orig : hdr0 = arenaHdr vsPre.arena src.toNat)
    (hnsrc_eq : nsrc.toNat = arenaNextOff vsPre.arena h0.arena_len.toNat src.toNat)
    (hnsrc_le : nsrc.toNat ≤ h0.arena_len.toNat) (hsz3 : 3 ≤ old_sz.toNat)
    (hsz_eq : old_sz.toNat = arenaClauseSize vsPre.arena src.toNat)
    (hlits_lt : ∀ j < old_sz.toNat,
      (vsL.arena[src.toNat + 3 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hsrc_lits : ((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat =
      arenaClauseLits vsPre.arena src.toNat)
    (hhas_iar : has_iar = true → first_red ≠ 0xFFFFFFFF#64)
    (hbL : DenseHdrBounds hL) (hlenL : ArrLensOk hL sparseCollectArrs vsL)
    (hrelL : SweepHdrRel h0 hL vs0 vsL)
    (hat_eq : at_root = decide (hL.cur_level = 0#64))
    (hcmpD : CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsL.arena)
    (hcmpS : CompactRangeOk F_cur h0.cur_vars.toNat start start vsL.arena)
    (hlayL : WatchStackLayout hL.cur_vars.toNat hL.wlen.toNat vsL.watch_vec vsL.watch_stk)
    (hltL : ∀ l < 2 * hL.cur_vars.toNat, WatchSliceLtOk start F_cur hL.cur_vars.toNat
      hL.arena_len.toNat vsL.arena vsL.watch_stk l (watchOff vsL.watch_vec l)
      (watchSize vsL.watch_vec l))
    (hwokL : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsL.arena start) vsL.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
          (watchSize vsL.watch_vec l)))
    (hst_inL : start < dst.toNat → start ∈ arenaClauseRefs vsL.arena dst.toNat)
    (htailL : ∀ i, src.toNat ≤ i → i < h0.arena_len.toNat → vsL.arena[i]? = vsPre.arena[i]?)
    (hfrL : SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL hPre.trail_end.toNat
      vsPre.trail vsL.reason vsL.arena vsL.values hL.cur_level.toNat first_red)
    (hrootL : hL.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsL ∧
      (new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hL.trail_end.toNat) ∧
        ∃ l < 2 * hL.cur_vars.toNat, vsL.values[l]?.getD 0#8 = 1#8 ∧
          (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)))
    (hnu_root : new_unit = true → hL.cur_level = 0#64)
    (hposL : 0 < hL.cur_level.toNat → new_unit = false ∧ hL.cur_level = h0.cur_level ∧
      vsL.values = vs0.values ∧ vsL.level = vs0.level ∧ vsL.trail = vs0.trail ∧
      vsL.trail_pos = vs0.trail_pos ∧ hL.trail_end = h0.trail_end ∧ hL.unflushed = h0.unflushed ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsL.reason vsL.arena vsPre.level vsPre.values)
    (hfrC_cf : CollectSweepHdrFrame hL hC)
    (hbC : DenseHdrBounds hC) (hlenC : ArrLensOk hC sparseCollectArrs vsC)
    (hunwC : ∀ a, a ∉ collectSweepClauseArrs → vsC a = vsL a)
    (hpreC : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vsC.arena[i]? = vsL.arena[i]?)
    (hcC : SweepClauseCoreInv F0 F_cur dst.toNat hC vsC)
    (hclC_le : hC.cur_level.toNat ≤ hL.cur_level.toNat)
    (hposC_spec : 0 < hC.cur_level.toNat →
      hC.cur_level = hL.cur_level ∧ vsC.values = vsL.values ∧ vsC.level = vsL.level ∧
      vsC.trail = vsL.trail ∧ vsC.trail_pos = vsL.trail_pos ∧
      vsC.frame_trail = vsL.frame_trail ∧ hC.trail_end = hL.trail_end ∧
      hC.unflushed = hL.unflushed ∧ st ≠ 1#64 ∧ st ≠ 0xFFFFFFFE#64 ∧ st ≠ 0xFFFFFFFD#64 ∧
      (st = 0xFFFFFFFF#64 →
        (vsC.reason = vsL.reason ∧
          ((vsL.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∨
            ∃ j < old_sz.toNat,
              let lit := vsL.arena[src.toNat + 3 + j]?.getD 0#32
              lit.toNat / 2 < hL.cur_vars.toNat ∧
              (vsL.level[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧
              vsL.values[lit.toNat]?.getD 0#8 = 1#8)) ∨
        (let l0 := vsC.arena[dst.toNat + 3]?.getD 0#32
         let l1 := vsC.arena[dst.toNat + 4]?.getD 0#32
         let lits0 := ((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat
         l0.toNat < 2 * hL.cur_vars.toNat ∧ l1.toNat < 2 * hL.cur_vars.toNat ∧
         List.Sublist [l0.toNat, l1.toNat] lits0 ∧ l0.toNat ∈ lits0 ∧ l1.toNat ∈ lits0 ∧
         (∀ l ∈ lits0, l = l0.toNat ∨ l = l1.toNat ∨
           (l < 2 * hL.cur_vars.toNat ∧ (vsL.level[l / 2]?.getD 0#32).toNat = 0 ∧
             vsL.values[l]?.getD 0#8 = 0xFF#8)) ∧
         (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]) ∧
         vsC.reason =
           (if (vsL.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 then vsL.reason
            else if l0.toNat / 2 < hL.cur_vars.toNat ∧
                (vsL.reason[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
              vsL.reason.set (l0.toNat / 2) ((l1 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
            else if l1.toNat / 2 < hL.cur_vars.toNat ∧
                (vsL.reason[l1.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
              vsL.reason.set (l1.toNat / 2) ((l0 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
            else vsL.reason))))
    (hte0C : hL.cur_level = 0#64 → hL.trail_end.toNat ≤ hC.trail_end.toNat)
    (hrc : st = 0xFFFFFFFE#64 ∨ st = 0xFFFFFFFD#64 ∨ st = 1#64 ∨ st = 0xFFFFFFFF#64 ∨
      (3 ≤ st.toNat ∧ st.toNat ≤ old_sz.toNat))
    (hunsatC : st = 0xFFFFFFFE#64 → hC.cur_level = 0#64 ∧ F0.Unsat)
    (hoomC_d : st = 0xFFFFFFFD#64 → hC.cur_level = 0#64 ∧ hC.oom = 1#64)
    (hoomC_ne : st ≠ 0xFFFFFFFD#64 → hC.oom = hL.oom)
    (hst1C : st = 1#64 → hC.cur_level = 0#64 ∧
      (hL.cur_level = 0#64 → hL.trail_end.toNat < hC.trail_end.toNat))
    (hvalC : hL.cur_level = 0#64 → ∀ l < 2 * hL.cur_vars.toNat,
      vsL.values[l]?.getD 0#8 ≠ 0#8 → vsC.values[l]? = vsL.values[l]?)
    (hst1Cv : st = 1#64 → ∃ l < 2 * hC.cur_vars.toNat,
      vsC.values[l]?.getD 0#8 = 1#8 ∧
      (hL.cur_level = 0#64 → vsL.values[l]?.getD 0#8 = 0#8))
    (hcopyC : 3 ≤ st.toNat ∧ st.toNat ≤ old_sz.toNat →
      hC = hL ∧ (∀ a, a ≠ .arena → vsC a = vsL a) ∧
      (∀ j < st.toNat, (vsC.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * hL.cur_vars.toNat) ∧
      List.Sublist (((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat)
        (((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat) ∧
      (∀ l ∈ ((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat,
        l ∈ ((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat ∨
        (l < 2 * hL.cur_vars.toNat ∧ (vsL.level[l / 2]?.getD 0#32).toNat = 0 ∧
          vsL.values[l]?.getD 0#8 = 0xFF#8)) ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause (((vsC.arena.drop (dst.toNat + 3)).take st.toNat).map BitVec.toNat)))
    (hwlp_eq : ∀ l < 2 * hC.cur_vars.toNat,
      Arena.arenaWatchLargePairs vsC.watch_stk (watchOff vsC.watch_vec l)
          (watchSize vsC.watch_vec l) =
        Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
          (watchSize vsL.watch_vec l))
    (hmC : (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs vsC ⋆ R) mC)
    (hJs : ∀ (at_root' : Bool) (dst' first_red' irred' redd' : BitVec 64)
        (has_iar' unsat' new_unit' : Bool) mE,
      SweepExitInv hp F0 F_cur h0 hPre vs0 vsPre R start dst' first_red' irred' redd' pre_garb
        use_first_red at_root' has_iar' unsat' new_unit' mE →
      Js (at_root', src, dst', first_red', irred', redd', has_iar', unsat', new_unit', ()) mE)
    (hLoop : ∀ (at_root' : Bool) (dst' first_red' irred' redd' : BitVec 64)
        (has_iar' new_unit' : Bool) m',
      (∃ (hR : FullHdr) (QR : Mem 64 → Prop), (Eq (hR.At hp) ⋆ QR) m' ∧
        at_root' = decide (hR.cur_level = 0#64)) →
      SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start nsrc dst' first_red' has_iar' false
        new_unit' m' →
      Js_1 (at_root', nsrc, dst', first_red', irred', redd', has_iar', new_unit', ()) m') :
    wp Γ Q X
      (sweepLoopClauseAst hp arPtr valsPtr rsnsPtr cv at_root src dst first_red irred redd nsrc
        hdr0 has_iar new_unit Js Js_1 st) mC := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hdst_al : dst.toNat ≤ h0.arena_len.toNat := Nat.le_trans hdst_src (by omega)
  have harL_l : vsL.arena.length = h0.arena_cap.toNat := by
    have hc : h0.arena_cap = hL.arena_cap := congrArg FullHdrCfg.arena_cap hrelL.cf.cfg.symm
    rw [hc]; exact hlenL .arena (by decide)
  have harC_l : vsC.arena.length = h0.arena_cap.toNat := by
    have hc : h0.arena_cap = hC.arena_cap :=
      congrArg FullHdrCfg.arena_cap (collectSweepHdrFrame_trans hrelL.cf hfrC_cf).cfg.symm
    rw [hc]; exact hlenC .arena (by decide)
  have hrsL_l : vsL.reason.length = h0.max_vars.toNat := by
    have hc : h0.max_vars = hL.max_vars := congrArg FullHdrCfg.max_vars hrelL.cf.cfg.symm
    rw [hc]; exact hlenL .reason (by decide)
  have hllC : vsC.last_learned = vsL.last_learned := hunwC .last_learned (by decide)
  have hunwC' : ∀ a, a ∉ sparseCollectArrs → vsC a = vsL a := fun a ha =>
    hunwC a (fun hc => ha (collectSweepClauseArrs_sub_sparse hc))
  have hpre_rsn_impl : 0 < hC.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      let rsn := vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
      (rsn &&& 0x80000000#32) = 0#32 → rsn ≠ 0xFFFFFFFF#32 → start ≤ rsn.toNat →
      (vsPre.arena[rsn.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 :=
    fun hpC idx hidx hlg hne hge => by
      have hp0 : 0 < hPre.cur_level.toNat := by
        rw [hpre_cl]; exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpC hclC_le) hrelL.cl_le
      have hlv : 0 < (vsPre.level[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat :=
        Classical.byContradiction fun hz0 => by
          have hz : (vsPre.level[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 :=
            by omega
          exact hne (hwPre.level0_rsn_none idx hidx hz)
      exact hpre_rsn_mk hp0 idx hidx hlv hlg hge
  dsimp only [sweepLoopClauseAst, qCmp]
  c0_hstep
  apply wp_jnz_decide (st = 0xFFFFFFFE#64) rfl
  · intro hst_e
    c0_hstep
    obtain ⟨hcl0, hunsat⟩ := hunsatC hst_e
    have ho : hC.oom = hL.oom := hoomC_ne (by rw [hst_e]; decide)
    obtain ⟨hrelC_oom, hcmpD_C, hcmpS_C, hltC, hwokC, hst_inC, hfrC, hw0⟩ :=
      sweep_early_unsat_oom_facts hst_dst hdst_al hdm0 hbC hlenC hrelL hfrC_cf hunwC' hllC
        hclC_le hte0C hvalC hcC hcmpD hcmpS hltL hwokL hst_inL hfrL harL_l harC_l hpreC hwlp_eq hcl0
    exact hJs at_root dst first_red irred redd has_iar true new_unit mC
      ⟨hst_dst, hdst_al, hpg_le, hpg_0, hhas_iar, fun _ => hunsat, hC, vsC, rwL, hbC, hlenC,
        hrelC_oom, Or.inl (ho.trans hrelL.oom_eq), hcmpD_C, hcmpS_C, hcC.watch_layout, hltC, hwokC,
        hst_inC, hfrC, fun _ => hcl0, fun _ => hcl0,
        fun hc0 => ⟨hw0, fun hnu => by
          have hLc := hnu_root hnu
          obtain ⟨hteL, l, hl_lt, hv1, hv0⟩ := (hrootL hLc).2 hnu
          refine ⟨fun h0c => Nat.lt_of_lt_of_le (hteL h0c) (hte0C hLc), l,
            by rw [hfrC_cf.cur_vars]; exact hl_lt, ?_, hv0⟩
          have hveq := hvalC hLc l hl_lt (by rw [hv1]; decide)
          rw [hveq]; exact hv1⟩,
        fun hnu => by
          have hLc := hnu_root hnu
          have hle := hclC_le; rw [hLc] at hle; exact BitVec.eq_of_toNat_eq (by simpa using hle),
        fun hp0 => by rw [hcl0] at hp0; exact absurd hp0 (Nat.lt_irrefl _), hmC⟩
  · intro hne_e
    c0_hstep
    apply wp_jnz_decide (st = 0xFFFFFFFD#64) rfl
    · intro hst_d
      c0_hstep
      obtain ⟨hcl0, hoom1⟩ := hoomC_d hst_d
      obtain ⟨hrelC_oom, hcmpD_C, hcmpS_C, hltC, hwokC, hst_inC, hfrC, hw0⟩ :=
        sweep_early_unsat_oom_facts hst_dst hdst_al hdm0 hbC hlenC hrelL hfrC_cf hunwC' hllC
          hclC_le hte0C hvalC hcC hcmpD hcmpS hltL hwokL hst_inL hfrL harL_l harC_l hpreC hwlp_eq
          hcl0
      exact hJs at_root dst first_red irred redd has_iar false new_unit mC
        ⟨hst_dst, hdst_al, hpg_le, hpg_0, hhas_iar, fun hf => absurd hf (by decide), hC, vsC, rwL,
          hbC, hlenC, hrelC_oom, Or.inr ⟨hcl0, hoom1⟩, hcmpD_C, hcmpS_C, hcC.watch_layout, hltC,
          hwokC, hst_inC, hfrC, fun _ => hcl0, fun _ => hcl0,
          fun hc0 => ⟨hw0, fun hnu => by
            have hLc := hnu_root hnu
            obtain ⟨hteL, l, hl_lt, hv1, hv0⟩ := (hrootL hLc).2 hnu
            refine ⟨fun h0c => Nat.lt_of_lt_of_le (hteL h0c) (hte0C hLc), l,
              by rw [hfrC_cf.cur_vars]; exact hl_lt, ?_, hv0⟩
            have hveq := hvalC hLc l hl_lt (by rw [hv1]; decide)
            rw [hveq]; exact hv1⟩,
          fun hnu => by
            have hLc := hnu_root hnu
            have hle := hclC_le; rw [hLc] at hle; exact BitVec.eq_of_toNat_eq (by simpa using hle),
          fun hp0 => by rw [hcl0] at hp0; exact absurd hp0 (Nat.lt_irrefl _), hmC⟩
    · intro hne_d
      exact sweepLoop_clause_rest_wp
        Γ hp arPtr valsPtr rsnsPtr cv mC Q X h0 hPre hL hC F0 F_cur vs0 vsPre vsL vsC R start rwL
        pre_garb src dst first_red irred redd nsrc st hdr0 old_sz use_first_red at_root has_iar
        new_unit Js Js_1 hb0 hpg_le hpg_0 hdm0 harPtr hvalsPtr hrsnsPtr hcvPtr hwPre hpre_cv
        hpre_al hpre_cl hpre_inc hpre_ft hpre_pos hpre_nd harPre_len hpre_vs hpre_rsn_mk hst_dst
        hdst_src hsrc_fit hsrc_mem hng_src hhdr_orig hnsrc_eq hnsrc_le hsz3 hsz_eq hlits_lt
        hsrc_lits hhas_iar hbL hlenL hrelL hat_eq hcmpD hcmpS hlayL hltL hwokL hst_inL htailL hfrL
        hrootL hnu_root hposL hfrC_cf hbC hlenC hunwC hpreC hcC hclC_le hposC_spec hte0C hrc
        hunsatC hoomC_d hoomC_ne hst1C hvalC hst1Cv hcopyC hwlp_eq hmC hJs hLoop hne_e hne_d

/-! ## 4. Sweep Loop Continuation (`sweepLoop_wp`) -/

private theorem sweepLoop_postNext_wp (Γ : Env) (hp arPtr valsPtr rsnsPtr cv alen : BitVec 64)
    (mL : Mem 64) (Q : Post [i64]) (X : XPost) (h0 hPre hL : FullHdr) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (vs0 vsPre vsL : ArrVals) (R : Mem 64 → Prop)
    (start rwL pre_garb srcN : Nat) (dst first_red irred redd nsrc : BitVec 64)
    (hdr0 old_sz : BitVec 32) (use_first_red at_root has_iar new_unit : Bool)
    (Js : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool, Ty.bool])
    (Js_1 : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool])
    (hSweep : Γ.Has "kissat_sparse_sweep_clause" sparseSweepClauseSpec)
    (hb0 : DenseHdrBounds h0) (hpg_le : pre_garb ≤ start)
    (hpg_0 : use_first_red = false → h0.cur_level = 0#64 → pre_garb = 0)
    (hdm0 : h0.dense_mode = 0#64)
    (harPtr : arPtr = h0.arena) (hvalsPtr : valsPtr = h0.values)
    (hrsnsPtr : rsnsPtr = h0.reason) (hcvPtr : cv = h0.cur_vars) (halenPtr : alen = h0.arena_len)
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (hpre_cv : hPre.cur_vars = h0.cur_vars)
    (hpre_al : hPre.arena_len = h0.arena_len) (hpre_cl : hPre.cur_level = h0.cur_level)
    (hpre_inc : hPre.inconsistent = h0.inconsistent) (hpre_ft : vsPre.frame_trail = vs0.frame_trail)
    (hpre_pos : 0 < h0.cur_level.toNat → vsPre.values = vs0.values ∧ vsPre.level = vs0.level ∧
      vsPre.trail = vs0.trail ∧ vsPre.trail_pos = vs0.trail_pos ∧ hPre.trail_end = h0.trail_end)
    (hpre_trl : hPre.trail_end.toNat ≤ vsPre.trail.length)
    (hpre_ar : vsPre.arena.length = h0.arena_cap.toNat)
    (hpre_nd : ArenaVarsNodup h0.arena_len.toNat vsPre.arena)
    (hpre_vs : ∀ a, a ≠ .arena → vsPre a = vs0 a)
    (hpre_rsn_mk : 0 < hPre.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      let v := (vsPre.trail[idx]?.getD 0#32).toNat / 2
      let rsn := vsPre.reason[v]?.getD 0xFFFFFFFF#32
      0 < (vsPre.level[v]?.getD 0#32).toNat → (rsn &&& 0x80000000#32) = 0#32 →
      start ≤ rsn.toNat → (arenaHdr vsPre.arena rsn.toNat &&& 0x00200000#32) ≠ 0#32)
    (hst_dst : start ≤ dst.toNat) (hdst_src : dst.toNat ≤ srcN)
    (hsrc_lt : srcN < h0.arena_len.toNat) (hsrc3 : srcN + 3 ≤ h0.arena_len.toNat)
    (hsrc_mem : srcN ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat)
    (hhdr_orig : hdr0 = arenaHdr vsPre.arena srcN)
    (hsz_orig : old_sz.toNat = arenaClauseSize vsPre.arena srcN)
    (hnsrc_pre : nsrc.toNat = arenaNextOff vsPre.arena h0.arena_len.toNat srcN)
    (hnsrc_le : nsrc.toNat ≤ h0.arena_len.toNat)
    (hhas_iar : has_iar = true → first_red ≠ 0xFFFFFFFF#64)
    (hbL : DenseHdrBounds hL) (hlenL : ArrLensOk hL sparseCollectArrs vsL)
    (hrelL : SweepHdrRel h0 hL vs0 vsL) (hat_eq : at_root = decide (hL.cur_level = 0#64))
    (hcmpD : CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsL.arena)
    (hcmpS : CompactRangeOk F_cur h0.cur_vars.toNat start start vsL.arena)
    (hlayL : WatchStackLayout hL.cur_vars.toNat hL.wlen.toNat vsL.watch_vec vsL.watch_stk)
    (hltL : ∀ l < 2 * hL.cur_vars.toNat, WatchSliceLtOk start F_cur hL.cur_vars.toNat
      hL.arena_len.toNat vsL.arena vsL.watch_stk l (watchOff vsL.watch_vec l)
      (watchSize vsL.watch_vec l))
    (hwokL : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsL.arena start) vsL.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
          (watchSize vsL.watch_vec l)))
    (hst_inL : start < dst.toNat → start ∈ arenaClauseRefs vsL.arena dst.toNat)
    (htailL : ∀ i, srcN ≤ i → i < h0.arena_len.toNat → vsL.arena[i]? = vsPre.arena[i]?)
    (hfrL : SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL hPre.trail_end.toNat
      vsPre.trail vsL.reason vsL.arena vsL.values hL.cur_level.toNat first_red)
    (hrootL : hL.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsL ∧
      (new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hL.trail_end.toNat) ∧
        ∃ l < 2 * hL.cur_vars.toNat, vsL.values[l]?.getD 0#8 = 1#8 ∧
          (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)))
    (hnu_root : new_unit = true → hL.cur_level = 0#64)
    (hposL : 0 < hL.cur_level.toNat → new_unit = false ∧ hL.cur_level = h0.cur_level ∧
      vsL.values = vs0.values ∧ vsL.level = vs0.level ∧ vsL.trail = vs0.trail ∧
      vsL.trail_pos = vs0.trail_pos ∧ hL.trail_end = h0.trail_end ∧ hL.unflushed = h0.unflushed ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat srcN dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsL.reason vsL.arena vsPre.level vsPre.values)
    (hmL : (Eq (hL.At hp) ⋆ ArrSet hL sparseCollectArrs vsL ⋆ R) mL)
    (hJs : ∀ (at_root' : Bool) (dst' first_red' irred' redd' : BitVec 64)
        (has_iar' unsat' new_unit' : Bool) mE,
      SweepExitInv hp F0 F_cur h0 hPre vs0 vsPre R start dst' first_red' irred' redd' pre_garb
        use_first_red at_root' has_iar' unsat' new_unit' mE →
      Js (at_root', BitVec.ofNat 64 srcN, dst', first_red', irred', redd', has_iar', unsat',
        new_unit', ()) mE)
    (hLoop : ∀ (at_root' : Bool) (dst' first_red' irred' redd' : BitVec 64)
        (has_iar' new_unit' : Bool) m',
      (∃ (hR : FullHdr) (QR : Mem 64 → Prop), (Eq (hR.At hp) ⋆ QR) m' ∧
        at_root' = decide (hR.cur_level = 0#64)) →
      SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start nsrc dst' first_red' has_iar' false
        new_unit' m' →
      Js_1 (at_root', nsrc, dst', first_red', irred', redd', has_iar', new_unit', ()) m') :
    wp Γ Q X
      (sweepLoopPostNextAst hp arPtr valsPtr rsnsPtr cv alen at_root (BitVec.ofNat 64 srcN) dst
        first_red irred redd nsrc hdr0 old_sz has_iar new_unit Js Js_1)
      mL := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt : h0.arena_cap.toNat < 2 ^ 29 := by have := hb0.arena_cap_lt; omega
  have hal_lt0 : h0.arena_len.toNat < 2 ^ 29 := by have := hb0.arena_len_le; omega
  have hsrc_tn : (BitVec.ofNat 64 srcN).toNat = srcN := Nat.mod_eq_of_lt (by omega)
  have harL_0 : vsL.arena.length = h0.arena_cap.toNat := by
    have hc : h0.arena_cap = hL.arena_cap := congrArg FullHdrCfg.arena_cap hrelL.cf.cfg.symm
    rw [hc]; exact hlenL .arena (by decide)
  have hpre_ar_le : h0.arena_len.toNat ≤ vsPre.arena.length := by
    rw [hpre_ar]; exact hb0.arena_len_le
  have hnsrc_L : nsrc.toNat = arenaNextOff vsL.arena hL.arena_len.toNat srcN := by
    have h0_al : hL.arena_len.toNat = h0.arena_len.toNat :=
      congrArg BitVec.toNat hrelL.cf.arena_len
    have hnb_L := arenaNextOff_bounds (ar := vsL.arena) (alen := h0.arena_len.toNat)
      (cref := srcN) hsrc3
    rw [hnsrc_pre, h0_al]
    have h0' := (htailL srcN (Nat.le_refl _) hsrc_lt).symm
    have h2' := (htailL (srcN + 2) (by omega) hsrc3).symm
    exact arenaNextOff_congr_block h0' h2' fun i hi1 hi2 =>
      (htailL i (by omega) (Nat.lt_of_lt_of_le hi2 hnb_L.2)).symm
  have skip_ok : ∀ hsk : arenaClauseGarb vsPre.arena srcN = true ∨
      arenaClauseSize vsPre.arena srcN < 3 ∨
      h0.arena_len.toNat < srcN + 3 + arenaClauseSize vsPre.arena srcN,
      SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start nsrc dst first_red has_iar
        false new_unit mL := fun hsk =>
    sweep_skip_step (src := BitVec.ofNat 64 srcN) hwPre hpre_cv hpre_al hst_dst (by rwa [hsrc_tn])
      (by rwa [hsrc_tn]) (by rwa [hsrc_tn]) hhas_iar (by rwa [hsrc_tn]) hbL hlenL hrelL hcmpD hcmpS
      hlayL hltL hwokL hst_inL (fun i hi1 hi2 => htailL i (by rwa [hsrc_tn] at hi1) hi2) hfrL
      hrootL hnu_root (fun hp0 => by rw [hsrc_tn]; exact hposL hp0) hmL
      (by rw [hsrc_tn]; exact hnsrc_L) (by rw [hsrc_tn]; exact hsk)
  have hsum_tn : (BitVec.ofNat 64 srcN + 3#64 + old_sz.setWidth 64).toNat =
      srcN + 3 + old_sz.toNat := by
    have hsz_lt32 : old_sz.toNat < 2 ^ 32 := old_sz.isLt
    rw [BitVec.toNat_add, BitVec.toNat_add, Common.bv32_setWidth64_toNat, hsrc_tn,
      show (3#64 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [halenPtr]
  dsimp only [sweepLoopPostNextAst, qAnd32, qCmp32, qAdd, qZext, qCmp]
  c0_hstep; c0_hstep; c0_hstep_np
  · c0_hstep
    have hgarb_t : (hdr0 &&& 0x00080000#32) ≠ 0#32 := by bv_omega
    exact hLoop _ _ _ _ _ _ _ mL ⟨hL, _, sc_sep_assoc_r hmL, hat_eq⟩
      (skip_ok (Or.inl (by
        unfold arenaClauseGarb; rw [← hhdr_orig]; simpa [bne_iff_ne] using hgarb_t)))
  · c0_hstep; c0_hstep_np
    · c0_hstep
      have hsz_lt3 : old_sz.toNat < 3 := by bv_omega
      exact hLoop _ _ _ _ _ _ _ mL ⟨hL, _, sc_sep_assoc_r hmL, hat_eq⟩
        (skip_ok (Or.inr (Or.inl (by omega))))
    · c0_hstep; c0_hstep; c0_hstep; c0_hstep; c0_hstep_np
      · c0_hstep
        have hgt_bv : h0.arena_len < BitVec.ofNat 64 srcN + 3#64 + old_sz.setWidth 64 := by bv_omega
        have hfit_not : h0.arena_len.toNat < srcN + 3 + old_sz.toNat := by
          rw [BitVec.lt_def, hsum_tn] at hgt_bv; exact hgt_bv
        exact hLoop _ _ _ _ _ _ _ mL ⟨hL, _, sc_sep_assoc_r hmL, hat_eq⟩
          (skip_ok (Or.inr (Or.inr (by omega))))
      · have hgarb_0 : (hdr0 &&& 0x00080000#32) = 0#32 := by bv_omega
        have hng : arenaClauseGarb vsPre.arena srcN = false := by
          unfold arenaClauseGarb; rw [← hhdr_orig]; simp [hgarb_0]
        have hsz3 : 3 ≤ old_sz.toNat := by bv_omega
        have hng_bv : ¬ (h0.arena_len < BitVec.ofNat 64 srcN + 3#64 + old_sz.setWidth 64) := by
          bv_omega
        have hfit : srcN + 3 + old_sz.toNat ≤ h0.arena_len.toNat := by
          rw [BitVec.lt_def, hsum_tn] at hng_bv; omega
        have hlits_lt : ∀ j < old_sz.toNat,
            (vsL.arena[srcN + 3 + j]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat := by
          intro j hj
          have hmem_l : (vsPre.arena[srcN + 3 + j]?.getD 0#32).toNat ∈
              arenaClauseLits vsPre.arena srcN := by
            unfold arenaClauseLits; rw [← hsz_orig, List.mem_map]
            refine ⟨vsPre.arena[srcN + 3 + j]'(by omega), ?_, ?_⟩
            · rw [List.mem_take_iff_getElem]
              refine ⟨j, ?_, by simp [List.getElem_drop]⟩
              simp only [List.length_drop]; omega
            · rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          have h1 := hwPre.arena.lits_lt srcN (hpre_al ▸ hsrc_mem) hng _ hmem_l
          rw [hpre_cv] at h1; rw [htailL (srcN + 3 + j) (by omega) (by omega)]; exact h1
        have hsrc_lits : ((vsL.arena.drop (srcN + 3)).take old_sz.toNat).map BitVec.toNat =
            arenaClauseLits vsPre.arena srcN := by
          unfold arenaClauseLits; rw [← hsz_orig]; congr 1
          refine List.ext_getElem (by
            simp only [List.length_take, List.length_drop, harL_0, hpre_ar]) fun j hj1 _ => by
            have hj : j < old_sz.toNat := by
              simp only [List.length_take, List.length_drop] at hj1
              exact Nat.lt_of_lt_of_le hj1 (Nat.min_le_left _ _)
            simp only [List.getElem_take, List.getElem_drop]
            have heq := htailL (srcN + 3 + j) (by omega) (by omega)
            rw [List.getElem?_eq_getElem (by rw [harL_0]; have := hb0.arena_len_le; omega),
              List.getElem?_eq_getElem (by rw [hpre_ar]; have := hb0.arena_len_le; omega)] at heq
            exact Option.some.inj heq
        have hcCore : SweepClauseCoreInv F0 F_cur dst.toNat hL vsL := by
          refine sweepLoop_to_sweepClauseCoreInv (src := BitVec.ofNat 64 srcN) hwPre hpre_cv
            hpre_cl hpre_ft hpre_inc hpre_pos hpre_trl hrelL (fun hc0 => by
              have h1 := hbL.trail_end_le; have h2 := hbL.cur_vars_le
              change hL.trail_end.toNat ≤ (vsL.get .trail).length
              rw [hlenL .trail (by decide),
                show expectedArrLen hL .trail = hL.max_vars.toNat from rfl]
              omega) hst_dst (Nat.le_trans hst_dst (Nat.le_trans hdst_src (by omega)))
            hcmpD hcmpS hlayL hltL (fun hc0 => (hrootL hc0).1)
            (fun hpL => by
              obtain ⟨_, hcl, hv, hl, ht, htp, hte, _, hrm⟩ := hposL hpL
              exact ⟨hcl, hv, hl, ht, htp, hte, by simpa [hsrc_tn] using hrm⟩)
        have hdmL : hL.dense_mode = 0#64 := hrelL.cf.dense_mode.trans hdm0
        have hent : (cnfOfClauses F_cur).EntailsClause (cnfClause
            (((vsL.arena.drop (srcN + 3)).take old_sz.toNat).map BitVec.toNat)) := by
          rw [hsrc_lits]; exact hwPre.arena.entails srcN (hpre_al ▸ hsrc_mem) hng
        exact call_sweepClause_sparse Γ hSweep hp (BitVec.ofNat 64 srcN) dst old_sz at_root mL Q X _
          hL F0 F_cur vsL R hbL hlenL (by rwa [hsrc_tn]) hsz3
          (by rw [hrelL.cf.arena_len, hsrc_tn]; exact hfit) hdmL
          (fun j hj => by rw [hrelL.cf.cur_vars, hsrc_tn]; exact hlits_lt j hj)
          hcCore (by simpa [hsrc_tn] using hent) hmL
          fun r hC vsC mC hfrC hbC hlenC hunwC hpreC hcC hclC_le hposC hte0C hrc hunsatC
            hoomC_d hoomC_ne hst1C hvalC hst1Cv hcopyC hwlp_eq hmC =>
            have hdst_le_s : dst.toNat ≤ (BitVec.ofNat 64 srcN).toNat := by rwa [hsrc_tn]
            sweepLoop_clause_wp Γ hp arPtr valsPtr rsnsPtr cv mC Q X h0 hPre hL hC F0 F_cur
              vs0 vsPre vsL vsC R start rwL pre_garb (BitVec.ofNat 64 srcN) dst first_red irred redd
              nsrc r hdr0 old_sz use_first_red at_root has_iar new_unit Js Js_1 hb0 hpg_le hpg_0
              hdm0 harPtr hvalsPtr hrsnsPtr hcvPtr hwPre hpre_cv hpre_al hpre_cl hpre_inc hpre_ft
              hpre_pos hpre_nd hpre_ar hpre_vs hpre_rsn_mk hst_dst hdst_le_s
              (by rwa [hsrc_tn]) (by rwa [hsrc_tn]) (by rwa [hsrc_tn]) (by rwa [hsrc_tn])
              (by rwa [hsrc_tn]) hnsrc_le hsz3 (by rwa [hsrc_tn])
              (by simpa [hsrc_tn] using hlits_lt) (by simpa [hsrc_tn] using hsrc_lits)
              hhas_iar hbL hlenL hrelL hat_eq hcmpD hcmpS hlayL hltL hwokL hst_inL
              (by simpa [hsrc_tn] using htailL) hfrL hrootL hnu_root
              (by simpa [hsrc_tn] using hposL) hfrC hbC hlenC hunwC hpreC hcC hclC_le
              (by simpa [hsrc_tn] using hposC) hte0C hrc hunsatC hoomC_d hoomC_ne hst1C hvalC
              hst1Cv (by simpa [hsrc_tn] using hcopyC) hwlp_eq hmC hJs
              hLoop

private theorem sweepLoop_loads_wp (Γ : Env) (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hp arPtr : BitVec 64) (srcN : Nat) (hL : FullHdr) (vsL : ArrVals) (R : Mem 64 → Prop)
    (mL : Mem 64) (Q : Post [i64]) (X : XPost) (hbL : DenseHdrBounds hL)
    (hlenL : ArrLensOk hL sparseCollectArrs vsL) (hL_ar : hL.arena = arPtr)
    (hs0 : srcN < vsL.arena.length) (hs2 : srcN + 2 < vsL.arena.length)
    (_hsrc_tn : (BitVec.ofNat 64 srcN).toNat = srcN) (_hsrc3 : srcN + 3 ≤ hL.arena_len.toNat)
    (hmL : (Eq (hL.At hp) ⋆ ArrSet hL sparseCollectArrs vsL ⋆ R) mL)
    (K : Val i32 → Val i32 → Val i64 → Expr Val Cont [i64])
    (hK : ∀ hdr0 old_sz nsrc, hdr0 = vsL.arena[srcN] → old_sz = vsL.arena[srcN + 2] →
      nsrc = (BitVec.ofNat 32 (arenaNextOff vsL.arena hL.arena_len.toNat
        (BitVec.setWidth 32 (BitVec.ofNat 64 srcN)).toNat)).setWidth 64 →
      wp Γ Q X (K hdr0 old_sz nsrc) mL) :
    wp Γ Q X
      (qIdx (Arg.var arPtr) (Arg.var (BitVec.ofNat 64 srcN)) fun p_15 =>
       Expr.load i32 (Arg.var p_15.fst) fun ld_6 =>
       qAdd (Arg.var (BitVec.ofNat 64 srcN)) (Arg.imm 2) fun p_16 =>
       qIdx (Arg.var arPtr) (Arg.var p_16.fst) fun p_18 =>
       Expr.load i32 (Arg.var p_18.fst) fun ld_7 =>
       qTrunc (BitVec.ofNat 64 srcN) fun p_19 =>
       Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
         (Arg.var hp, Arg.var p_19.fst, ()) fun p_20 =>
       qZext p_20.fst fun p_21 => K ld_6 ld_7 p_21.fst) mL := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt : hL.arena_cap.toNat < 2 ^ 62 := by have := hbL.arena_cap_lt; omega
  have harL_l : vsL.arena.length = hL.arena_cap.toNat := hlenL .arena (by decide)
  have hmL_carve := hmL
  rw [ArrSet.carve [.arena] (by decide) sparseCollectArrs_nodup (by decide)] at hmL_carve
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.elemTy,
    ArrayFieldTag.ptr, ArrVals.get] at hmL_carve
  rw [← hL_ar]
  sym =>
    fsteps_nogrp
    fcall (arenaNextSparseSpec_of_spec hNext)
    · ftactic =>
        sym =>
          fsteps_nogrp
          ftactic => exact hK _ _ _ rfl rfl rfl
    · ftactic => exact ⟨hbL.arena_len_le, harL_l, hcap_lt⟩

private theorem sweep_exit_inv {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hPre hL : FullHdr} {vs0 vsPre vsL : ArrVals} {R : Mem 64 → Prop}
    {start rwL pre_garb srcN : Nat} {dst first_red irred redd : BitVec 64}
    {use_first_red at_root has_iar new_unit : Bool} {mE : Mem 64}
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (_hpre_cv : hPre.cur_vars = h0.cur_vars)
    (hpre_al : hPre.arena_len = h0.arena_len) (hpg_le : pre_garb ≤ start)
    (hpg_0 : use_first_red = false → h0.cur_level = 0#64 → pre_garb = 0)
    (hst_dst : start ≤ dst.toNat) (hdst_src : dst.toNat ≤ srcN)
    (hsrcN_le : srcN ≤ h0.arena_len.toNat)
    (hhas_iar : has_iar = true → first_red ≠ 0xFFFFFFFF#64)
    (hsrc_ref : srcN = h0.arena_len.toNat ∨ srcN ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat)
    (hbL : DenseHdrBounds hL) (hlenL : ArrLensOk hL sparseCollectArrs vsL)
    (hrelL : SweepHdrRel h0 hL vs0 vsL) (hat_eq : at_root = decide (hL.cur_level = 0#64))
    (hcmpD : CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsL.arena)
    (hcmpS : CompactRangeOk F_cur h0.cur_vars.toNat start start vsL.arena)
    (hlayL : WatchStackLayout hL.cur_vars.toNat hL.wlen.toNat vsL.watch_vec vsL.watch_stk)
    (hltL : ∀ l < 2 * hL.cur_vars.toNat, WatchSliceLtOk start F_cur hL.cur_vars.toNat
      hL.arena_len.toNat vsL.arena vsL.watch_stk l (watchOff vsL.watch_vec l)
      (watchSize vsL.watch_vec l))
    (hwokL : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsL.arena start) vsL.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
          (watchSize vsL.watch_vec l)))
    (hst_inL : start < dst.toNat → start ∈ arenaClauseRefs vsL.arena dst.toNat)
    (hfrL : SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL hPre.trail_end.toNat
      vsPre.trail vsL.reason vsL.arena vsL.values hL.cur_level.toNat first_red)
    (hrootL : hL.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsL ∧
      (new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hL.trail_end.toNat) ∧
        ∃ l < 2 * hL.cur_vars.toNat, vsL.values[l]?.getD 0#8 = 1#8 ∧
          (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)))
    (hnu_root : new_unit = true → hL.cur_level = 0#64)
    (hposL : 0 < hL.cur_level.toNat → new_unit = false ∧ hL.cur_level = h0.cur_level ∧
      vsL.values = vs0.values ∧ vsL.level = vs0.level ∧ vsL.trail = vs0.trail ∧
      vsL.trail_pos = vs0.trail_pos ∧ hL.trail_end = h0.trail_end ∧ hL.unflushed = h0.unflushed ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat srcN dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsL.reason vsL.arena vsPre.level vsPre.values)
    (hmE : (Eq (hL.At hp) ⋆ ArrSet hL sparseCollectArrs vsL ⋆ R) mE)
    (hsrc_end : h0.arena_len.toNat < srcN + 3) :
    SweepExitInv hp F0 F_cur h0 hPre vs0 vsPre R start dst first_red irred redd pre_garb
      use_first_red at_root has_iar false new_unit mE :=
  have hL_oom : hL.set_oom h0.oom = hL := by
    cases hL; dsimp [FullHdr.set_oom]; congr 1; exact hrelL.oom_eq.symm
  ⟨hst_dst, Nat.le_trans hdst_src hsrcN_le, hpg_le, hpg_0, hhas_iar,
    fun hf => absurd hf (by decide), hL, vsL, rwL, hbL, hlenL, hL_oom ▸ hrelL,
    Or.inl hrelL.oom_eq, hcmpD, hcmpS, hlayL, hltL, hwokL, hst_inL, hfrL,
    fun hf => absurd hf (by decide),
    fun hat => by rw [hat_eq] at hat; exact decide_eq_true_eq.mp hat,
    hrootL, hnu_root, fun hp0 => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hrm⟩ := hposL hp0
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
      rcases hsrc_ref with heq | hmem
      · rw [heq] at hrm; rwa [hpre_al]
      · have hb := hwPre.arena.refs_wf srcN (hpre_al ▸ hmem)
        rw [hpre_al] at hb; have := hb.1; omega, hmE⟩

private theorem sweepLoop_wp (Γ : Env) (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hSweep : Γ.Has "kissat_sparse_sweep_clause" sparseSweepClauseSpec)
    (hp arPtr valsPtr rsnsPtr cv alen : BitVec 64) (m0 : Mem 64) (Q : Post [i64]) (X : XPost)
    (h0 hPre : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs0 vsPre : ArrVals)
    (R : Mem 64 → Prop) (start pre_garb : Nat) (arInit : Bool)
    (srcInit dstInit frInit irInit rdInit : BitVec 64) (iarInit nuInit : Bool)
    (use_first_red : Bool)
    (hb0 : DenseHdrBounds h0) (hpg_le : pre_garb ≤ start)
    (hpg_0 : use_first_red = false → h0.cur_level = 0#64 → pre_garb = 0)
    (hdm0 : h0.dense_mode = 0#64)
    (harPtr : arPtr = h0.arena) (hvalsPtr : valsPtr = h0.values) (hrsnsPtr : rsnsPtr = h0.reason)
    (hcvPtr : cv = h0.cur_vars) (halenPtr : alen = h0.arena_len)
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre) (hpre_cv : hPre.cur_vars = h0.cur_vars)
    (hpre_al : hPre.arena_len = h0.arena_len) (hpre_cl : hPre.cur_level = h0.cur_level)
    (hpre_inc : hPre.inconsistent = h0.inconsistent) (hpre_ft : vsPre.frame_trail = vs0.frame_trail)
    (hpre_pos : 0 < h0.cur_level.toNat → vsPre.values = vs0.values ∧ vsPre.level = vs0.level ∧
      vsPre.trail = vs0.trail ∧ vsPre.trail_pos = vs0.trail_pos ∧ hPre.trail_end = h0.trail_end)
    (hpre_trl : hPre.trail_end.toNat ≤ vsPre.trail.length)
    (hpre_ar : vsPre.arena.length = h0.arena_cap.toNat)
    (hpre_nd : ArenaVarsNodup h0.arena_len.toNat vsPre.arena)
    (hpre_vs : ∀ a, a ≠ .arena → vsPre a = vs0 a)
    (hpre_rsn_mk : 0 < hPre.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      let v := (vsPre.trail[idx]?.getD 0#32).toNat / 2
      let rsn := vsPre.reason[v]?.getD 0xFFFFFFFF#32
      0 < (vsPre.level[v]?.getD 0#32).toNat → (rsn &&& 0x80000000#32) = 0#32 →
      start ≤ rsn.toNat → (arenaHdr vsPre.arena rsn.toNat &&& 0x00200000#32) ≠ 0#32)
    (hat_init : ∃ (hR : FullHdr) (QR : Mem 64 → Prop), (Eq (hR.At hp) ⋆ QR) m0 ∧
      arInit = decide (hR.cur_level = 0#64))
    (hinit : SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start srcInit dstInit frInit
      iarInit false nuInit m0)
    (Js : Cont [Ty.bool, i64, i64, i64, i64, i64, Ty.bool, Ty.bool, Ty.bool])
    (hJs : ∀ (at_root' : Bool) (src' dst' first_red' irred' redd' : BitVec 64)
        (has_iar' unsat' new_unit' : Bool) mE,
      SweepExitInv hp F0 F_cur h0 hPre vs0 vsPre R start dst' first_red' irred' redd' pre_garb
        use_first_red at_root' has_iar' unsat' new_unit' mE →
      Js (at_root', src', dst', first_red', irred', redd', has_iar', unsat', new_unit', ()) mE) :
    wp Γ Q X
      (sweepLoopAst hp arPtr valsPtr rsnsPtr cv alen Js (Arg.var arInit) (Arg.var srcInit)
        (Arg.var dstInit) (Arg.var frInit) (Arg.var irInit) (Arg.var rdInit)
        (Arg.var iarInit) (Arg.var nuInit)) m0 := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hcap_lt : h0.arena_cap.toNat < 2 ^ 29 := by have := hb0.arena_cap_lt; omega
  have hal_lt0 : h0.arena_len.toNat < 2 ^ 29 := by have := hb0.arena_len_le; omega
  refine wp_while_state
    (fun s : Bool × Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Bool × Bool =>
      (s.1, BitVec.ofNat 64 s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1,
        s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2, PUnit.unit))
    (fun s => h0.arena_len.toNat - s.2.1)
    (fun s mL => s.2.1 ≤ h0.arena_len.toNat ∧
      (∃ (hR : FullHdr) (QR : Mem 64 → Prop), (Eq (hR.At hp) ⋆ QR) mL ∧
        s.1 = decide (hR.cur_level = 0#64)) ∧
      SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start (BitVec.ofNat 64 s.2.1)
        s.2.2.1 s.2.2.2.1 s.2.2.2.2.2.2.1 false s.2.2.2.2.2.2.2 mL) ?_ ?_
  · intro J_loop hL_entry
    have hsrc0 : BitVec.ofNat 64 srcInit.toNat = srcInit := by simp
    exact hsrc0 ▸ hL_entry (arInit, srcInit.toNat, dstInit, frInit, irInit, rdInit, iarInit, nuInit)
      m0 ⟨hinit.2.2.1, hat_init, by simpa [hsrc0] using hinit⟩
  · rintro J_loop ⟨at_root, srcN, dst, first_red, irred, redd, has_iar, new_unit⟩ mL
      ⟨hsrcN_le, ⟨hR, QR, hmR, hatR⟩, hinv⟩ hLoop
    obtain ⟨hst_dst, hdst_src, hsrc_le, hhas_iar, _, hsrc_ref, hL, vsL, rwL, hbL, hlenL,
      hrelL, hcmpD, hcmpS, hlayL, hltL, hwokL, hst_inL, htailL, hfrL, _, hrootL, hnu_root,
      hposL, hmL⟩ := hinv
    have hLR : hL = hR := fullHdr_eq_of_sep (sc_sep_assoc_r hmL) hmR
    have hat_eq : at_root = decide (hL.cur_level = 0#64) := hatR.trans (by rw [hLR])
    dsimp only at hsrcN_le
    have hsrc_tn : (BitVec.ofNat 64 srcN).toNat = srcN := Nat.mod_eq_of_lt (by omega)
    dsimp only at hst_dst hdst_src hhas_iar hsrc_ref hcmpD hst_inL htailL hfrL hrootL hposL
    rw [hsrc_tn] at hdst_src hsrc_ref htailL hposL
    have hL_ar : hL.arena = arPtr :=
      (cfgEq_fields hrelL.cf.cfg).2.1.symm.trans harPtr.symm
    have harL_0 : vsL.arena.length = h0.arena_cap.toNat := by
      have hc := (cfgEq_fields hrelL.cf.cfg).1.symm
      have hlen_eq : vsL.arena.length = hL.arena_cap.toNat := hlenL .arena (by decide)
      rw [hlen_eq]; exact congrArg BitVec.toNat hc
    simp only [Blocks.get]; rw [halenPtr]
    dsimp only [qCmp, qAdd]; c0_hstep; c0_hstep_np
    · have hsrc_lt : srcN < h0.arena_len.toNat := by bv_omega
      c0_hstep; c0_hstep; c0_hstep_np
      · have hsrc3_not : h0.arena_len.toNat < srcN + 3 := by bv_omega
        c0_hstep
        exact hJs _ _ _ _ _ _ _ _ _ _ (sweep_exit_inv hwPre hpre_cv hpre_al hpg_le hpg_0
          hst_dst hdst_src hsrcN_le hhas_iar (hsrc_ref rfl) hbL hlenL hrelL hat_eq hcmpD hcmpS
          hlayL hltL hwokL hst_inL hfrL hrootL hnu_root hposL hmL hsrc3_not)
      · have hsrc3 : srcN + 3 ≤ h0.arena_len.toNat := by bv_omega
        have hsrc_mem : srcN ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat :=
          (hsrc_ref rfl).resolve_left (by omega)
        have hs0_lt : srcN < vsL.arena.length := by rw [harL_0]; have := hb0.arena_len_le; omega
        have hs2_lt : srcN + 2 < vsL.arena.length := by rw [harL_0]; have := hb0.arena_len_le; omega
        refine sweepLoop_loads_wp Γ hNext hp arPtr srcN hL vsL R mL Q X hbL hlenL hL_ar hs0_lt
          hs2_lt hsrc_tn (by rw [hrelL.cf.arena_len]; exact hsrc3) hmL
          (fun hdr0 old_sz nsrc => sweepLoopPostNextAst hp arPtr valsPtr rsnsPtr cv h0.arena_len
            at_root (BitVec.ofNat 64 srcN) dst first_red irred redd nsrc hdr0 old_sz has_iar
            new_unit Js J_loop)
          fun hdr0 old_sz nsrc hhdr_l hsz_l hnsrc_l => ?_
        have hs32 : (BitVec.setWidth 32 (BitVec.ofNat 64 srcN)).toNat = srcN := by
          rw [BitVec.toNat_setWidth, hsrc_tn, Nat.mod_eq_of_lt (by omega)]
        have hnx_b := arenaNextOff_bounds (ar := vsL.arena)
          (alen := hL.arena_len.toNat) (cref := srcN) (by rw [hrelL.cf.arena_len]; exact hsrc3)
        have hnx_lt : arenaNextOff vsL.arena hL.arena_len.toNat srcN < 2 ^ 32 := by
          rw [hrelL.cf.arena_len] at hnx_b ⊢; omega
        have hnsrc_eq : nsrc.toNat = arenaNextOff vsL.arena hL.arena_len.toNat srcN := by
          rw [hnsrc_l, hs32, Common.bv32_setWidth64_toNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hnx_lt]
        have hhdr_orig : hdr0 = arenaHdr vsPre.arena srcN := by
          rw [hhdr_l]; unfold arenaHdr; rw [← htailL srcN (Nat.le_refl _) hsrc_lt,
            List.getElem?_eq_getElem hs0_lt, Option.getD_some]
        have hsz_orig : old_sz.toNat = arenaClauseSize vsPre.arena srcN := by
          rw [hsz_l]; unfold arenaClauseSize; rw [← htailL (srcN + 2) (by omega) hsrc3,
            List.getElem?_eq_getElem hs2_lt, Option.getD_some]
        have hnx_pre : nsrc.toNat = arenaNextOff vsPre.arena h0.arena_len.toNat srcN := by
          rw [hnsrc_eq, hrelL.cf.arena_len]
          have h0' := htailL srcN (Nat.le_refl _) hsrc_lt
          have h2' := htailL (srcN + 2) (by omega) hsrc3
          exact arenaNextOff_congr_block h0' h2' (fun i hi1 hi2 => htailL i (by omega)
            (Nat.lt_of_lt_of_le hi2 (arenaNextOff_bounds (ar := vsPre.arena)
              (alen := h0.arena_len.toNat) (cref := srcN) hsrc3).2))
        have hnx_b0 := arenaNextOff_bounds (ar := vsPre.arena) (alen := h0.arena_len.toNat)
          (cref := srcN) hsrc3
        have hnx_lt0 : nsrc.toNat ≤ h0.arena_len.toNat := by rw [hnx_pre]; exact hnx_b0.2
        have hnx_step : h0.arena_len.toNat - nsrc.toNat < h0.arena_len.toNat - srcN := by
          rw [hnx_pre]; omega
        have hnsrc_64 : BitVec.ofNat 64 nsrc.toNat = nsrc := by simp
        rw [← halenPtr]
        exact sweepLoop_postNext_wp Γ hp arPtr valsPtr rsnsPtr cv alen mL Q X h0 hPre hL
          F0 F_cur vs0 vsPre vsL R start rwL pre_garb srcN dst first_red irred redd nsrc hdr0
          old_sz use_first_red at_root has_iar new_unit Js J_loop hSweep hb0 hpg_le hpg_0 hdm0
          harPtr hvalsPtr hrsnsPtr hcvPtr halenPtr hwPre hpre_cv hpre_al hpre_cl hpre_inc
          hpre_ft hpre_pos hpre_trl hpre_ar hpre_nd hpre_vs hpre_rsn_mk hst_dst hdst_src
          hsrc_lt hsrc3 hsrc_mem hhdr_orig hsz_orig hnx_pre hnx_lt0 hhas_iar hbL hlenL hrelL
          hat_eq hcmpD hcmpS hlayL hltL hwokL hst_inL (by simpa [hsrc_tn] using htailL) hfrL
          hrootL hnu_root (by simpa [hsrc_tn] using hposL) hmL
          (fun at' dst' fr' ir' rd' iar' uns' nu' mE he =>
            hJs at' (BitVec.ofNat 64 srcN) dst' fr' ir' rd' iar' uns' nu' mE he)
          (fun at' dst' fr' ir' rd' iar' nu' m' hat' hinv' =>
            hnsrc_64 ▸ hLoop (at', nsrc.toNat, dst', fr', ir', rd', iar', nu') m'
              hnx_step ⟨hnx_lt0, hat', by rw [hnsrc_64]; exact hinv'⟩)
    · have hsrc_ge : h0.arena_len.toNat ≤ srcN := by bv_omega
      c0_hstep
      exact hJs _ _ _ _ _ _ _ _ _ _ (sweep_exit_inv hwPre hpre_cv hpre_al hpg_le hpg_0
        hst_dst hdst_src hsrcN_le hhas_iar (hsrc_ref rfl) hbL hlenL hrelL hat_eq hcmpD hcmpS
        hlayL hltL hwokL hst_inL hfrL hrootL hnu_root hposL hmL (by omega))

/-! ## 5. Top-Level Entry Proof (`kissat_sparse_collect_impl_wp`) -/

public theorem kissat_sparse_collect_impl_wp (Γ : Env)
    (hFlush : Γ.Has "kissat_flush_binary_watches_range" flushBinaryWatchesRangeSpec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hSweep : Γ.Has "kissat_sparse_sweep_clause" sparseSweepClauseSpec)
    (hMoveRed : Γ.Has "kissat_move_redundant_clauses_to_end" moveEndSpec)
    (hRewatch : Γ.Has "kissat_rewatch_clauses_range" rewatchClausesRangeSpec) :
    ∀ xs m Q X, sparseCollectImplSpec xs m Q X →
      Func.wp Γ kissat_sparse_collect_impl_body xs m Q X := by
  rintro ⟨hp, use_first_red, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hb, hcap_b, hlen, ⟨dm0, oom0, hdm0_pos, hw_dm⟩, hdwl0, hnd, hdm0, hrmk0,
      hm, hQ⟩
  have hw : CoreWitnessInv F0 F_cur h vs := sc_coreWitnessInv_of_dm_oom hdm0 hw_dm
  have hpre_trl : h.trail_end.toNat ≤ vs.trail.length := by
    have h1 := hb.trail_end_le; have h2 := hb.cur_vars_le
    change h.trail_end.toNat ≤ (vs.get .trail).length
    rw [hlen .trail (by decide), show expectedArrLen h .trail = h.max_vars.toNat from rfl]
    omega
  have hpre_ar : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state
        (fun p : Nat × Nat × Nat =>
          (BitVec.ofNat 64 p.1, BitVec.ofNat 64 p.2.1, BitVec.ofNat 64 p.2.2, ()))
        (PreSweepJoinInv hp F0 F_cur h vs R use_first_red) ?_ ?_
      · rintro _ ⟨st, pi, pg⟩ mP
          ⟨hst_le, hpg_le, hst_pos, arPre, harPre, hst_mem, hcmpP, hrmP, hwP, hndP, hdwlP,
            hrmkP, hmP⟩
        rw [Blocks.get_here]; dsimp only
        dsimp only at hst_le hpg_le hst_pos hst_mem hcmpP hrmP hdwlP hrmkP hmP
        let vsPre := vs.set .arena arPre
        have hdm_imp : 0 < (BitVec.ofNat 64 st).toNat → h.dense_mode = 0#64 := fun _ => hdm0
        have hst_tn : (BitVec.ofNat 64 st).toNat = st := Nat.mod_eq_of_lt (by
          have := hb.arena_cap_lt; have := hb.arena_len_le; have : dimacsBound = 2 ^ 28 := rfl
          omega)
        have hdwlF : 0 < (BitVec.ofNat 64 st).toNat → ∀ l < 2 * h.cur_vars.toNat,
            Arena.arenaWatchLargePairsOk (arenaClauseRefs vsPre.arena h.arena_len.toNat)
              vsPre.arena h.oom h.cur_vars.toNat l
              (Arena.arenaWatchLargePairs vsPre.watch_stk
                (watchOff vsPre.watch_vec l) (watchSize vsPre.watch_vec l)) := fun hpos => by
          have hdw := hdwlP (by rwa [hst_tn] at hpos)
          exact hdw (by rw [hdm0])
        have hpg_0 : use_first_red = false → h.cur_level = 0#64 → pg = 0 := fun hf h0c => by
          by_cases hst0 : st = 0
          · rw [hst0] at hpg_le; omega
          · obtain ⟨hcond, _⟩ := hst_pos (Nat.pos_of_ne_zero hst0)
            rcases hcond with htr | hp0
            · exact absurd htr (by simp [hf])
            · rw [h0c] at hp0; exact absurd hp0 (Nat.lt_irrefl _)
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_call_of_spec _ _ (flushBinRangeSparseSpec_of_spec hFlush _ mP _ X
              ⟨h, F_cur, vsPre, R, denseHdrBounds_to_watch hb,
                col_arrLensOk_set hlen (a := .arena) harPre, hdm_imp, hwP.watches, hdwlF, hmP,
                fun wvec' wstk' wsort' wlen' wu' nb' mF hbF hlenF hlayF _ hltF hwokF hmF => ?_⟩)
            have hst_init := flush_post_ok hb hlen hdm0 hst_le hst_mem hcmpP hrmP hwP hbF hlenF
              hlayF hltF (fun _ => hwokF (by
                rw [show (collectFlushHdr h wlen' wu' nb').dense_mode = h.dense_mode by
                  cases h; rfl]
                exact hdm0)) hmF
            have hpre_vs : ∀ a, a ≠ .arena → vsPre a = vs a := fun a ha =>
              ArrVals.get_set_ne vs ha arPre
            have hpre_rsn : 0 < h.cur_level.toNat → ∀ idx < h.trail_end.toNat,
                let v := (vsPre.trail[idx]?.getD 0#32).toNat / 2
                let rsn := vsPre.reason[v]?.getD 0xFFFFFFFF#32
                0 < (vsPre.level[v]?.getD 0#32).toNat → (rsn &&& 0x80000000#32) = 0#32 →
                st ≤ rsn.toNat → (arenaHdr vsPre.arena rsn.toNat &&& 0x00200000#32) ≠ 0#32 :=
              fun hp0 idx hidx hlv hlg hge =>
                hrmkP hp0 (hrmk0 hp0) idx hidx hlv hlg hge
            have hclF_eq : (collectFlushHdr h wlen' wu' nb').cur_level = h.cur_level := by
              cases h; rfl
            refine wp_join_state
              (fun s : Bool × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
                  Bool × Bool × Bool =>
                (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
                  s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2, ()))
              (fun s mE => SweepExitInv hp F0 F_cur h h vs vsPre R st s.2.2.1 s.2.2.2.1
                s.2.2.2.2.1 s.2.2.2.2.2.1 pg use_first_red s.1 s.2.2.2.2.2.2.1
                s.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2 mE) ?_ ?_
            · rintro _ ⟨at_root', _, dst, fr, ir, rd, iar, uns, nu⟩ mE hexit
              rw [Blocks.get_here]; dsimp only
              exact postSweep_wp Γ hMoveRed hRewatch hp h.arena mE Q X h h F0 F_cur vs vsPre R st
                dst fr ir rd pg use_first_red at_root' iar uns nu rfl hb hcap_b hwP rfl rfl rfl
                rfl rfl hdm0 (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) hexit hQ
            · intro Js hJs
              exact sweepLoop_wp Γ hNext hSweep hp h.arena h.values h.reason h.cur_vars
                h.arena_len mF Q X h h F0 F_cur vs vsPre R st pg (decide (h.cur_level = 0#64))
                (BitVec.ofNat 64 st) (BitVec.ofNat 64 st) 0xFFFFFFFF#64 (BitVec.ofNat 64 pi) 0#64
                false false use_first_red hb hpg_le hpg_0 hdm0 rfl rfl rfl rfl rfl hwP rfl rfl
                rfl rfl rfl (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) hpre_trl harPre hndP hpre_vs
                hpre_rsn ⟨_, _, sc_sep_assoc_r hmF, by rw [hclF_eq]⟩ hst_init Js
                (fun at' src' dst' fr' ir' rd' iar' uns' nu' mE he =>
                  hJs (at', src', dst', fr', ir', rd', iar', uns', nu') mE he)
      · intro Jp hJp
        have preSweep_enter : ∀ (hcond : use_first_red = true ∨ 0 < h.cur_level.toNat),
            wp Γ Q X
              (qAdd (Arg.var hp) (Arg.imm 480) fun p_9 =>
               Expr.load i64 (Arg.var p_9.fst) fun ld_6 =>
               qCmp .ugt (Arg.var ld_6) (Arg.imm 0) fun p_10 =>
               Expr.jnz (Arg.var p_10.fst)
                 (qAdd (Arg.var hp) (Arg.imm 480) fun p_11 =>
                  Expr.load i64 (Arg.var p_11.fst) fun ld_7 =>
                  qCmp .ult (Arg.var ld_7) (Arg.var h.arena_len) fun p_12 =>
                  Expr.jnz (Arg.var p_12.fst)
                    (qAdd (Arg.var hp) (Arg.imm 480) fun p_13 =>
                     Expr.load i64 (Arg.var p_13.fst) fun ld_8 =>
                     preSweepAst hp h.arena ld_8 Jp)
                    (Expr.jump Jp (Arg.imm 0, Arg.imm 0, Arg.imm 0, ())) )
                 (Expr.jump Jp (Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))) m := fun hcond => by
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hdwl_e : DenseWatchLargeOk h vs := hdwl0 (by
                  rcases hcond with rfl | hp0
                  · trivial
                  · simp [hp0])
                have hfp_pos : 0 < h.first_reducible.toNat := by bv_omega
                have hfp_lt : h.first_reducible.toNat < h.arena_len.toNat := by bv_omega
                exact preSweep_wp Γ hNext hp m Q X h F0 F_cur vs R use_first_red hb hlen hw hnd
                  hcond hdwl_e hrmk0 hfp_pos hfp_lt hm Jp hJp
            · ftactic =>
                exact hJp (0, 0, 0) m (preSweep_zero_ok hb hlen hw hnd hrmk0 hm)
            · ftactic =>
                exact hJp (0, 0, 0) m (preSweep_zero_ok hb hlen hw hnd hrmk0 hm)
        refine wp_join0 (fun m' => m' = m ∧ (use_first_red = true ∨ 0 < h.cur_level.toNat)) ?_ ?_
        · rintro _ m' ⟨rfl, hcond⟩
          rw [Blocks.get_here]; dsimp only
          exact preSweep_enter hcond
        · intro Js hJs
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hufr : use_first_red = true := by assumption
                exact ⟨rfl, Or.inl hufr⟩
            · ftactic =>
                exact hJp (0, 0, 0) m (preSweep_zero_ok hb hlen hw hnd hrmk0 hm)
            · ftactic =>
                have hne : ¬h.cur_level = 0#64 := by assumption
                have hcl_pos : 0 < h.cur_level.toNat :=
                  Nat.pos_of_ne_zero fun hz => hne (BitVec.eq_of_toNat_eq hz)
                exact ⟨rfl, Or.inr hcl_pos⟩
            · ftactic =>
                exact hJp (0, 0, 0) m (preSweep_zero_ok hb hlen hw hnd hrmk0 hm)

end LeanQbe.T.Examples.Kissat.Proofs.Collect
