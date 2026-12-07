/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Linarith.OrderProgram
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `GrindCheckers.Linarith.OrderProofs`: WP Proofs for Direct C0 Bellman-Ford Solver

Proves `order_zero_wp`, `order_relax_pass_wp`, `order_check_words_wp`, `order_check_unsat_bytes_wp`,
and `orderModule_ok : ModuleOk orderEnv ordC0_module` (`<= std3`, zero `sorry`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Linarith

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

/-! ## 1. Pure Arithmetic & `decodeEdges` Helpers -/

private theorem toInt_add_of_no_ov (a b : BitVec 64)
    (h : (((a ^^^ (a + b)) &&& (b ^^^ (a + b))) >>> (63 : BitVec 64)) = 0#64) :
    (a + b).toInt = a.toInt + b.toInt := by
  have hbit : (((a ^^^ (a + b)) &&& (b ^^^ (a + b))).getLsbD 63) = false := by
    have h0 := congrArg (fun x : BitVec 64 => x.getLsbD 0) h
    simpa [BitVec.getLsbD_ushiftRight] using h0
  have hmsb : ((a.msb ^^ (a + b).msb) && (b.msb ^^ (a + b).msb)) = false := by
    simpa [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_and, BitVec.getLsbD_xor] using hbit
  have ha := BitVec.toInt_eq_msb_cond a
  have hb := BitVec.toInt_eq_msb_cond b
  have hs := BitVec.toInt_eq_msb_cond (a + b)
  have hadd : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := BitVec.toNat_add a b
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  have hs_lt := (a + b).isLt
  have ha_msb : a.msb = decide (2 ^ 63 ≤ a.toNat) := BitVec.msb_eq_decide a
  have hb_msb : b.msb = decide (2 ^ 63 ≤ b.toNat) := BitVec.msb_eq_decide b
  have hs_msb : (a + b).msb = decide (2 ^ 63 ≤ (a + b).toNat) := BitVec.msb_eq_decide (a + b)
  cases h1 : a.msb <;> cases h2 : b.msb <;> cases h3 : (a + b).msb <;>
    simp_all [Bool.xor] <;> omega

private theorem decodeEdges_length (ws : List (BitVec 64)) :
    ∀ (off n : Nat), (decodeEdges ws off n).length = n
  | _, 0 => rfl
  | off, n + 1 => by simp [decodeEdges, decodeEdges_length ws (off + 2) n]

private theorem decodeEdges_getElem (ws : List (BitVec 64)) :
    ∀ (off n i : Nat) (hi : i < n),
      (decodeEdges ws off n)[i]'(by rw [decodeEdges_length]; exact hi) =
        ⟨(ws.getD (off + 2 * i) 0#64).toNat % 2 ^ 32,
         (ws.getD (off + 2 * i) 0#64).toNat / 2 ^ 32,
         (ws.getD (off + 2 * i + 1) 0#64).toInt⟩
  | _, 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | off, n + 1, 0, _ => by simp [decodeEdges]
  | off, n + 1, i + 1, hi => by
    simp only [decodeEdges, List.getElem_cons_succ]
    rw [decodeEdges_getElem ws (off + 2) n i (Nat.lt_of_succ_lt_succ hi)]
    have h1 : off + 2 + 2 * i = off + 2 * (i + 1) := by omega
    rw [h1]

private theorem decodeEdges_drop (ws : List (BitVec 64)) (d : Nat) :
    ∀ (off n : Nat), decodeEdges (ws.drop d) off n = decodeEdges ws (d + off) n
  | _, 0 => rfl
  | off, n + 1 => by
    simp only [decodeEdges, List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [decodeEdges_drop ws d (off + 2) n]
    have h1 : d + (off + 1) = d + off + 1 := by omega
    have h2 : d + (off + 2) = d + off + 2 := by omega
    rw [h1, h2]

private theorem mem_take_succ_iff {α : Type} (l : List α) {i : Nat} (hi : i < l.length) (x : α) :
    x ∈ l.take (i + 1) ↔ x ∈ l.take i ∨ x = l[i]'hi := by
  rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton]

private theorem idx_even (j : Nat) (h : j < 2 ^ 60) :
    2 % 2 ^ 64 * j % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = 2 * j := by omega

private theorem idx_odd (j : Nat) (h : j < 2 ^ 60) :
    (2 % 2 ^ 64 * j + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = 2 * j + 1 := by omega

private theorem idx_single (j : Nat) (h : j < 2 ^ 60) :
    j * (8 % 2 ^ 64) % 2 ^ 64 / 8 = j := by omega

private theorem getElem_getD0 (ws : List (BitVec 64)) (i : Nat) (h : i < ws.length) :
    ws[i] = ws.getD i 0#64 := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem distI_set_eq (ds : List (BitVec 64)) {u : Nat} (hu : u < ds.length)
    (v : BitVec 64) : distI (ds.set u v) u = v.toInt := by
  simp [distI, List.getD_eq_getElem?_getD, hu]

private theorem distI_set_ne (ds : List (BitVec 64)) {u w : Nat} (hne : w ≠ u)
    (v : BitVec 64) : distI (ds.set u v) w = distI ds w := by
  simp [distI, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

private theorem toNat_shr3 (x : BitVec 64) : (x >>> (3 : BitVec 64)).toNat = x.toNat / 8 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem toNat_mod8_of_and7 (x : BitVec 64) (h : x &&& 7#64 = 0#64) :
    x.toNat % 8 = 0 := by
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h1
  have h2 : x.toNat &&& 7 = x.toNat % 8 := Nat.and_two_pow_sub_one_eq_mod x.toNat 3
  omega

private theorem bytes_split_at_ord (a : BitVec 64) (bs : List UInt8) (i : Nat)
    (hi : i ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    bytes a bs = (bytes a (bs.take i) ⋆ bytes (a + BitVec.ofNat 64 i) (bs.drop i)) := by
  conv => lhs; rw [← List.take_append_drop i bs]
  rw [show bytes a (bs.take i ++ bs.drop i) = _ from
    eq_append_At a (bs.take i) (bs.drop i) (by simp; omega), List.length_take_of_le hi]
  rfl

private theorem bv_and_mask32 (w : BitVec 64) :
    (w &&& 4294967295#64).toNat = w.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and, show (4294967295#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide]
  exact Nat.and_two_pow_sub_one_eq_mod _ 32

private theorem bv_shr32 (w : BitVec 64) :
    (w >>> (32 : BitVec 64)).toNat = w.toNat / 2 ^ 32 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-! ## 2. WP Proofs (`order_zero`, `order_relax_pass`, `order_check_words`, `order_check_unsat`) -/

/-- `order_zero` satisfies `orderZeroSpec`. -/
public theorem order_zero_wp (Γ : Env) :
    ∀ xs m Q X, orderZeroSpec xs m Q X → Func.wp Γ order_zero_body xs m Q X := by
  rintro ⟨dist, n, ⟨⟩⟩ mem Q X ⟨ds, R, hm, hlen, hfit, hQ⟩
  unfold Func.wp order_zero_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml => ∃ ds' : List (BitVec 64),
          ds'.length = ds.length ∧ i.toNat ≤ n.toNat ∧
          (∀ j < i.toNat, ds'.getD j 0#64 = 0#64) ∧
          (array64 dist ds' ⋆ R) ml)
        (fun (i, ()) _ => n.toNat - i.toNat) (fun J hJ => ?_) (fun J (i, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨ds, rfl, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _), hm⟩
      · rcases hi with ⟨ds', hdl, hil, hzero, hml⟩
        sym =>
          fsteps
          · tactic => bv_omega
          · tactic =>
              have hi60 : i.toNat < 2 ^ 60 := by omega
              have hidx : i.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = i.toNat := idx_single _ hi60
              have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
              refine ⟨ds'.set (i.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8) 0#64, by simp [hdl],
                by omega, ?_, by framecalc⟩
              intro j hj
              rw [hidx]
              rw [hi1] at hj
              by_cases heq : j = i.toNat
              · subst heq
                have hlt : i.toNat < ds'.length := by omega
                simp [List.getD_eq_getElem?_getD, hlt]
              · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm heq)]
                exact hzero j (by omega)
          · tactic =>
              have hge : n.toNat ≤ i.toNat := by bv_omega
              exact hQ ds' ml hdl (fun j hj => hzero j (by omega)) hml

/-- `order_relax_pass` satisfies `orderRelaxPassSpec`. -/
public theorem order_relax_pass_wp (Γ : Env) :
    ∀ xs m Q X, orderRelaxPassSpec xs m Q X → Func.wp Γ order_relax_pass_body xs m Q X := by
  rintro ⟨edgesPtr, nVars, nEdges, distPtr, ⟨⟩⟩ mem Q X
    ⟨es, ds, R, hm, hesl, hnv, hefit, hdfit, hnv32, hall, hQ⟩
  let edges := decodeEdges es 0 nEdges.toNat
  have hedLen : edges.length = nEdges.toNat := decodeEdges_length es 0 nEdges.toNat
  unfold Func.wp order_relax_pass_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (changed, e, ()) ml => ∃ ds' : List (BitVec 64),
          ds'.length = ds.length ∧ e.toNat ≤ nEdges.toNat ∧
          (array64 edgesPtr es ⋆ array64 distPtr ds' ⋆ R) ml ∧
          (∀ ed ∈ edges.take e.toNat, ed.u < nVars.toNat ∧ ed.v < nVars.toNat) ∧
          AllWalks edges nVars.toNat ds' ∧
          (∀ u < nVars.toNat, distI ds' u ≤ distI ds u) ∧
          (∀ ed ∈ edges.take e.toNat, distI ds' ed.u ≤ distI ds ed.v + ed.k) ∧
          (changed = 0#64 ∨ changed = 1#64) ∧
          (changed = 1#64 → ∃ ed ∈ edges.take e.toNat, ∃ t len dv du,
            Nonempty (Walk edges ed.v t len dv) ∧ du ≤ distI ds ed.u ∧ dv + ed.k < du))
        (fun (_, e, ()) _ => nEdges.toNat - e.toNat) (fun J hJ => ?_)
        (fun J (changed, e, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨ds, rfl, Nat.zero_le _, hm, fun _ h => by simp at h, hall,
              fun _ _ => Int.le_refl _, fun _ h => by simp at h, Or.inl rfl,
              fun h => absurd h (by decide)⟩
      · rcases hi with ⟨ds', hdl, hel, hml, hval, hall', hmono, hrel, hch, hch1⟩
        sym =>
          fsteps
          · tactic => exact hQ 2#64 ds' ml hdl hml (fun h => absurd h (by decide))
          · tactic => exact hQ 2#64 ds' ml hdl hml (fun h => absurd h (by decide))
          · tactic => exact hQ 2#64 ds' ml hdl hml (fun h => absurd h (by decide))
          · tactic => bv_omega
          · tactic =>
              have hlt_e : e.toNat < nEdges.toNat := by assumption
              have he60 : e.toNat < 2 ^ 60 := by omega
              have he_lt : e.toNat < edges.length := by rw [hedLen]; exact hlt_e
              let uvW := es.getD (2 * e.toNat) 0#64
              let kW := es.getD (2 * e.toNat + 1) 0#64
              let u := uvW.toNat % 2 ^ 32
              let v := uvW.toNat / 2 ^ 32
              have hu_lt : u < nVars.toNat := by
                have h1 : ¬ nVars.toNat ≤
                    (es[2 % 2 ^ 64 * e.toNat % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) &&&
                      4294967295#64).toNat := by assumption
                simp only [idx_even _ he60, getElem_getD0, bv_and_mask32] at h1
                change ¬ nVars.toNat ≤ u at h1; omega
              have hv_lt : v < nVars.toNat := by
                have h1 : ¬ nVars.toNat ≤
                    (es[2 % 2 ^ 64 * e.toNat % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) >>>
                      (32 : BitVec 64)).toNat := by assumption
                simp only [idx_even _ he60, getElem_getD0, bv_shr32] at h1
                change ¬ nVars.toNat ≤ v at h1; omega
              have hu60 : u < 2 ^ 60 := by omega
              have hv60 : v < 2 ^ 60 := by omega
              have hv_idx_eq :
                  (es[2 % 2 ^ 64 * e.toNat % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) >>>
                    (32 : BitVec 64)).toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = v := by
                simp only [idx_even _ he60, getElem_getD0, bv_shr32]; exact idx_single v hv60
              have hu_idx_eq :
                  (es[2 % 2 ^ 64 * e.toNat % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) &&&
                    4294967295#64).toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = u := by
                simp only [idx_even _ he60, getElem_getD0, bv_and_mask32]; exact idx_single u hu60
              have hed_eq : edges[e.toNat]'he_lt = ⟨u, v, kW.toInt⟩ := by
                simpa [edges, uvW, kW, u, v] using
                  decodeEdges_getElem es 0 nEdges.toNat e.toNat hlt_e
              have hed_mem : edges[e.toNat]'he_lt ∈ edges := List.getElem_mem he_lt
              let s := ds'.getD v 0#64 + kW
              have hs_toInt : s.toInt = distI ds' v + kW.toInt := by
                apply toInt_add_of_no_ov
                let iEv := 2 % 2 ^ 64 * e.toNat % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8
                let iOd := (2 % 2 ^ 64 * e.toNat + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8
                let iV := (es[iEv]'(by omega) >>> (32 : BitVec 64)).toNat *
                  (8 % 2 ^ 64) % 2 ^ 64 / 8
                have hov : ((ds'[iV]'(by dsimp only [iV, iEv]; rw [hv_idx_eq]; omega) ^^^
                    (ds'[iV]'(by dsimp only [iV, iEv]; rw [hv_idx_eq]; omega) +
                      es[iOd]'(by omega))) &&&
                  (es[iOd]'(by omega) ^^^
                    (ds'[iV]'(by dsimp only [iV, iEv]; rw [hv_idx_eq]; omega) +
                      es[iOd]'(by omega)))) >>>
                  (63 : BitVec 64) = 0#64 := by assumption
                dsimp only [iV, iEv, iOd] at hov
                simp only [getElem_getD0] at hov
                simp only [idx_even _ he60, idx_odd _ he60, bv_shr32] at hov
                rw [idx_single _ hv60] at hov
                exact hov
              have hs_lt : s.toInt < distI ds' u := by
                let iEv := 2 % 2 ^ 64 * e.toNat % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8
                let iOd := (2 % 2 ^ 64 * e.toNat + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8
                let iV := (es[iEv]'(by omega) >>> (32 : BitVec 64)).toNat *
                  (8 % 2 ^ 64) % 2 ^ 64 / 8
                let iU := (es[iEv]'(by omega) &&& 4294967295#64).toNat *
                  (8 % 2 ^ 64) % 2 ^ 64 / 8
                have hcmp : (ds'[iV]'(by dsimp only [iV, iEv]; rw [hv_idx_eq]; omega) +
                    es[iOd]'(by omega)).slt
                    (ds'[iU]'(by dsimp only [iU, iEv]; rw [hu_idx_eq]; omega)) = true := by
                  assumption
                dsimp only [iV, iU, iEv, iOd] at hcmp
                simp only [getElem_getD0] at hcmp
                simp only [idx_even _ he60, idx_odd _ he60, bv_shr32, bv_and_mask32] at hcmp
                rw [idx_single _ hv60, idx_single _ hu60] at hcmp
                simp only [BitVec.slt, decide_eq_true_eq] at hcmp
                exact hcmp
              let ds'' := ds'.set u s
              have he1 : (e + 1).toNat = e.toNat + 1 := by bv_omega
              refine ⟨ds'', by simp [ds'', hdl], by omega, ?_, ?_, ?_, ?_, ?_, Or.inr rfl, ?_⟩
              · let iEv := 2 % 2 ^ 64 * e.toNat % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8
                let iOd := (2 % 2 ^ 64 * e.toNat + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8
                let iV := (es[iEv]'(by omega) >>> (32 : BitVec 64)).toNat *
                  (8 % 2 ^ 64) % 2 ^ 64 / 8
                let iU := (es[iEv]'(by omega) &&& 4294967295#64).toNat *
                  (8 % 2 ^ 64) % 2 ^ 64 / 8
                have hset_eq : ds'.set iU
                    (ds'[iV]'(by dsimp only [iV, iEv]; rw [hv_idx_eq]; omega) +
                      es[iOd]'(by omega)) = ds'' := by
                  dsimp only [iV, iU, iEv, iOd]
                  simp only [getElem_getD0]
                  simp only [idx_even _ he60, idx_odd _ he60, bv_shr32, bv_and_mask32]
                  rw [idx_single _ hv60, idx_single _ hu60]
                rw [← hset_eq]; framecalc
              · intro ed hed
                rw [he1, mem_take_succ_iff edges he_lt] at hed
                rcases hed with hprev | rfl
                · exact hval ed hprev
                · rw [hed_eq]; exact ⟨hu_lt, hv_lt⟩
              · intro w hw
                by_cases hwu : w = u
                · subst hwu
                  obtain ⟨t, len, ⟨pw⟩⟩ := hall' v hv_lt
                  have he' : ⟨u, v, kW.toInt⟩ ∈ edges := by rw [← hed_eq]; exact hed_mem
                  have pw' : Walk edges u t (len + 1) (kW.toInt + distI ds' v) := .cons he' pw
                  rw [distI_set_eq ds' (by omega), hs_toInt, Int.add_comm]
                  exact ⟨t, len + 1, ⟨pw'⟩⟩
                · rw [distI_set_ne ds' hwu]; exact hall' w hw
              · intro w hw
                by_cases hwu : w = u
                · subst hwu; rw [distI_set_eq ds' (by omega)]
                  have hm := hmono u hu_lt; omega
                · rw [distI_set_ne ds' hwu]; exact hmono w hw
              · intro ed hed
                rw [he1, mem_take_succ_iff edges he_lt] at hed
                rcases hed with hprev | rfl
                · have hpr := hrel ed hprev
                  by_cases hwu : ed.u = u
                  · rw [hwu, distI_set_eq ds' (by omega)]
                    rw [hwu] at hpr; omega
                  · rw [distI_set_ne ds' hwu]; exact hpr
                · rw [hed_eq]
                  show distI ds'' u ≤ distI ds v + kW.toInt
                  rw [distI_set_eq ds' (by omega), hs_toInt]
                  have hm := hmono v hv_lt; omega
              · intro _
                obtain ⟨t, len, ⟨pw⟩⟩ := hall' v hv_lt
                refine ⟨edges[e.toNat]'he_lt, ?_, t, len, distI ds' v, distI ds' u, ?_, ?_, ?_⟩
                · rw [he1, mem_take_succ_iff edges he_lt]; exact Or.inr rfl
                · rw [hed_eq]; exact ⟨pw⟩
                · rw [hed_eq]; exact hmono u hu_lt
                · rw [hed_eq]; show distI ds' v + kW.toInt < distI ds' u; omega
          · tactic => bv_omega
          · tactic =>
              have hlt_e : e.toNat < nEdges.toNat := by assumption
              have he60 : e.toNat < 2 ^ 60 := by omega
              have he_lt : e.toNat < edges.length := by rw [hedLen]; exact hlt_e
              let uvW := es.getD (2 * e.toNat) 0#64
              let kW := es.getD (2 * e.toNat + 1) 0#64
              let u := uvW.toNat % 2 ^ 32
              let v := uvW.toNat / 2 ^ 32
              have hu_lt : u < nVars.toNat := by
                have h1 : ¬ nVars.toNat ≤
                    (es[2 % 2 ^ 64 * e.toNat % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) &&&
                      4294967295#64).toNat := by assumption
                simp only [idx_even _ he60, getElem_getD0, bv_and_mask32] at h1
                change ¬ nVars.toNat ≤ u at h1; omega
              have hv_lt : v < nVars.toNat := by
                have h1 : ¬ nVars.toNat ≤
                    (es[2 % 2 ^ 64 * e.toNat % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) >>>
                      (32 : BitVec 64)).toNat := by assumption
                simp only [idx_even _ he60, getElem_getD0, bv_shr32] at h1
                change ¬ nVars.toNat ≤ v at h1; omega
              have hu60 : u < 2 ^ 60 := by omega
              have hv60 : v < 2 ^ 60 := by omega
              have hv_idx_eq :
                  (es[2 % 2 ^ 64 * e.toNat % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) >>>
                    (32 : BitVec 64)).toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = v := by
                simp only [idx_even _ he60, getElem_getD0, bv_shr32]; exact idx_single v hv60
              have hu_idx_eq :
                  (es[2 % 2 ^ 64 * e.toNat % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by omega) &&&
                    4294967295#64).toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = u := by
                simp only [idx_even _ he60, getElem_getD0, bv_and_mask32]; exact idx_single u hu60
              have hed_eq : edges[e.toNat]'he_lt = ⟨u, v, kW.toInt⟩ := by
                simpa [edges, uvW, kW, u, v] using
                  decodeEdges_getElem es 0 nEdges.toNat e.toNat hlt_e
              let s := ds'.getD v 0#64 + kW
              have hs_toInt : s.toInt = distI ds' v + kW.toInt := by
                apply toInt_add_of_no_ov
                let iEv := 2 % 2 ^ 64 * e.toNat % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8
                let iOd := (2 % 2 ^ 64 * e.toNat + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8
                let iV := (es[iEv]'(by omega) >>> (32 : BitVec 64)).toNat *
                  (8 % 2 ^ 64) % 2 ^ 64 / 8
                have hov : ((ds'[iV]'(by dsimp only [iV, iEv]; rw [hv_idx_eq]; omega) ^^^
                    (ds'[iV]'(by dsimp only [iV, iEv]; rw [hv_idx_eq]; omega) +
                      es[iOd]'(by omega))) &&&
                  (es[iOd]'(by omega) ^^^
                    (ds'[iV]'(by dsimp only [iV, iEv]; rw [hv_idx_eq]; omega) +
                      es[iOd]'(by omega)))) >>>
                  (63 : BitVec 64) = 0#64 := by assumption
                dsimp only [iV, iEv, iOd] at hov
                simp only [getElem_getD0] at hov
                simp only [idx_even _ he60, idx_odd _ he60, bv_shr32] at hov
                rw [idx_single _ hv60] at hov
                exact hov
              have hs_ge : distI ds' u ≤ s.toInt := by
                let iEv := 2 % 2 ^ 64 * e.toNat % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8
                let iOd := (2 % 2 ^ 64 * e.toNat + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8
                let iV := (es[iEv]'(by omega) >>> (32 : BitVec 64)).toNat *
                  (8 % 2 ^ 64) % 2 ^ 64 / 8
                let iU := (es[iEv]'(by omega) &&& 4294967295#64).toNat *
                  (8 % 2 ^ 64) % 2 ^ 64 / 8
                have hcmp : (ds'[iV]'(by dsimp only [iV, iEv]; rw [hv_idx_eq]; omega) +
                    es[iOd]'(by omega)).slt
                    (ds'[iU]'(by dsimp only [iU, iEv]; rw [hu_idx_eq]; omega)) = false := by
                  assumption
                dsimp only [iV, iU, iEv, iOd] at hcmp
                simp only [getElem_getD0] at hcmp
                simp only [idx_even _ he60, idx_odd _ he60, bv_shr32, bv_and_mask32] at hcmp
                rw [idx_single _ hv60, idx_single _ hu60] at hcmp
                simp only [BitVec.slt, decide_eq_false_iff_not] at hcmp
                change ¬ s.toInt < distI ds' u at hcmp; omega
              have he1 : (e + 1).toNat = e.toNat + 1 := by bv_omega
              refine ⟨ds', hdl, by omega, hml, ?_, hall', hmono, ?_, hch, ?_⟩
              · intro ed hed
                rw [he1, mem_take_succ_iff edges he_lt] at hed
                rcases hed with hprev | rfl
                · exact hval ed hprev
                · rw [hed_eq]; exact ⟨hu_lt, hv_lt⟩
              · intro ed hed
                rw [he1, mem_take_succ_iff edges he_lt] at hed
                rcases hed with hprev | rfl
                · exact hrel ed hprev
                · rw [hed_eq]
                  show distI ds' u ≤ distI ds v + kW.toInt
                  have hm := hmono v hv_lt; omega
              · intro h1
                obtain ⟨ed, hed, t, len, dv, du, hw, hdu, hlt⟩ := hch1 h1
                refine ⟨ed, ?_, t, len, dv, du, hw, hdu, hlt⟩
                rw [he1, mem_take_succ_iff edges he_lt]; exact Or.inl hed
          · tactic =>
              have he_eq : e.toNat = nEdges.toNat := by bv_omega
              have htake : edges.take e.toNat = edges := by
                rw [he_eq, ← hedLen, List.take_length]
              rw [htake] at hval hrel hch1
              exact hQ changed ds' ml hdl hml fun h1 =>
                ⟨hval, hall', hmono, hrel, hch1 h1⟩

private theorem walk_bound_step {edges : List OrdEdge} {nVars r : Nat}
    {ds ds' : List (BitVec 64)}
    (hvalid : ∀ e ∈ edges, e.u < nVars ∧ e.v < nVars)
    (hmono : ∀ u < nVars, distI ds' u ≤ distI ds u)
    (hrel : ∀ e ∈ edges, distI ds' e.u ≤ distI ds e.v + e.k)
    (hprev : ∀ u < nVars, ∀ t len w, len ≤ r → Nonempty (Walk edges u t len w) →
      distI ds u ≤ w) :
    ∀ u < nVars, ∀ t len w, len ≤ r + 1 → Nonempty (Walk edges u t len w) →
      distI ds' u ≤ w := by
  intro u hu t len w hlen ⟨p⟩
  cases p with
  | nil _ =>
    have h0 := hprev u hu u 0 0 (Nat.zero_le r) ⟨.nil u⟩
    have hm := hmono u hu
    omega
  | @cons _ v _ len' k w' he rest =>
    have hv : v < nVars := (hvalid ⟨u, v, k⟩ he).2
    have h1 := hprev v hv t len' w' (by omega) ⟨rest⟩
    have h2 := hrel ⟨u, v, k⟩ he
    dsimp only at h2
    omega

/-- `order_check_words` satisfies `orderCheckWordsSpec`. -/
public theorem order_check_words_wp (Γ : Env)
    (hZero : Γ.Has "order_zero" orderZeroSpec)
    (hRelax : Γ.Has "order_relax_pass" orderRelaxPassSpec) :
    ∀ xs m Q X, orderCheckWordsSpec xs m Q X → Func.wp Γ order_check_words_body xs m Q X := by
  rintro ⟨probPtr, plenW, workPtr, wlenW, ⟨⟩⟩ mem Q X
    ⟨pws, wws, R, hm, hpl, hwl, hpfit, hwfit, hQ⟩
  unfold Func.wp order_check_words_body
  sym =>
    fsteps
    · tactic => exact hQ 0#64 wws mem rfl hm (fun h => absurd h (by decide))
    · tactic => exact hQ 0#64 wws mem rfl hm (fun h => absurd h (by decide))
    · tactic => exact hQ 0#64 wws mem rfl hm (fun h => absurd h (by decide))
    · tactic => exact hQ 0#64 wws mem rfl hm (fun h => absurd h (by decide))
    · tactic => exact hQ 0#64 wws mem rfl hm (fun h => absurd h (by decide))
    · tactic => exact hQ 0#64 wws mem rfl hm (fun h => absurd h (by decide))
    · tactic => exact hQ 0#64 wws mem rfl hm (fun h => absurd h (by decide))
    · ftactic =>
        have hlen2 : 2 ≤ pws.length := by bv_omega
        let nVarsBv : BitVec 64 := pws[0 / 8]'(by omega) >>> (32 : BitVec 64)
        let nEdgesBv : BitVec 64 := pws[8 / 8]'(by omega)
        have h1eq : nEdgesBv = pws.getD 1 0#64 := getElem_getD0 pws 1 (by omega)
        have hnv_pos : 0 < nVarsBv.toNat := by
          have hne0 : ¬ nVarsBv = 0 := by assumption
          have : nVarsBv.toNat ≠ 0 := fun hz => hne0 (BitVec.eq_of_toNat_eq hz)
          omega
        have hnv_le : nVarsBv.toNat ≤ 0x100000 := by
          have hle : ¬ (1048576 : BitVec 64).toNat < nVarsBv.toNat := by assumption
          have : (1048576 : BitVec 64).toNat = 0x100000 := by decide
          omega
        have hne_le : nEdgesBv.toNat ≤ 0x1000000 := by
          have hle : ¬ (16777216 : BitVec 64).toNat < nEdgesBv.toNat := by assumption
          have : (16777216 : BitVec 64).toNat = 0x1000000 := by decide
          omega
        have hpl_eq : pws.length = 2 + 2 * nEdgesBv.toNat := by
          have heq : plenW = 2 + 2 * nEdgesBv := by assumption
          have := congrArg BitVec.toNat heq
          bv_omega
        have hwl_ge : nVarsBv.toNat ≤ wws.length := by
          have hge : ¬ wlenW.toNat < nVarsBv.toNat := by assumption
          omega
        have hsplit := array64_split probPtr pws 2 hlen2 (by omega)
        have hptr2 : probPtr + 2#64 * 8#64 = probPtr + BitVec.ofNat 64 (8 * 2) := by bv_omega
        let edges := decodeEdges pws 2 nEdgesBv.toNat
        have hed_drop : decodeEdges (pws.drop 2) 0 nEdgesBv.toNat = edges := by
          simpa [edges] using decodeEdges_drop pws 2 0 nEdgesBv.toNat
      fcall hZero
      rename_i wws0 m0 hwl0 hzero0
      fsteps_nogrp
      ftactic =>
        have hm0_split : (array64 probPtr (pws.take 2) ⋆
            array64 (probPtr + 2#64 * 8#64) (pws.drop 2) ⋆ array64 workPtr wws0 ⋆ R) m0 := by
          rw [hptr2, ← hsplit]; framecalc
        have hall0 : AllWalks edges nVarsBv.toNat wws0 := by
          intro u hu
          have hz := hzero0 u hu
          refine ⟨u, 0, ?_⟩
          rw [distI, hz]; exact ⟨.nil u⟩
        have hbound0 : ∀ u < nVarsBv.toNat, ∀ t len w, len ≤ 0 →
            Nonempty (Walk edges u t len w) → distI wws0 u ≤ w := by
          intro u hu t len w hlen ⟨p⟩
          cases p with
          | nil _ => rw [distI, hzero0 u hu]; exact Int.le_refl 0
          | cons _ _ => omega
        let rounds := nVarsBv - 1#64
        have hrounds : rounds.toNat = nVarsBv.toNat - 1 := by simp [rounds]; bv_omega
        refine wp_loop_inv (ts := [i64])
          (fun (r, ()) ml => ∃ wws' : List (BitVec 64),
            wws'.length = wws.length ∧ r.toNat ≤ rounds.toNat ∧
            (array64 probPtr (pws.take 2) ⋆
              array64 (probPtr + 2#64 * 8#64) (pws.drop 2) ⋆ array64 workPtr wws' ⋆ R) ml ∧
            AllWalks edges nVarsBv.toNat wws' ∧
            (∀ u < nVarsBv.toNat, ∀ t len w, len ≤ r.toNat →
              Nonempty (Walk edges u t len w) → distI wws' u ≤ w))
          (fun (r, ()) _ => rounds.toNat - r.toNat) (fun J hJ => ?_) (fun J (r, ()) ml hi ih => ?_)
        · sym =>
            fsteps
            tactic =>
              exact ⟨wws0, hwl0, Nat.zero_le _, hm0_split, hall0, hbound0⟩
        · rcases hi with ⟨wws', hwl', hrl, hml, hall', hbound'⟩
          sym =>
            fsteps_nogrp
            · fcall hRelax using ‹(array64 probPtr _ ⋆ array64 (probPtr + 2#64 * 8#64) _ ⋆
                array64 workPtr wws' ⋆ R) ml›
              rename_i st wws1 m1 hwl1 hst
              fsteps
              · tactic =>
                  have hm1' : ((array64 probPtr (pws.take 2) ⋆
                      array64 (probPtr + 2#64 * 8#64) (pws.drop 2)) ⋆
                      (array64 workPtr wws1 ⋆ R)) m1 := by framecalc
                  rw [hptr2, ← hsplit] at hm1'
                  exact hQ 0#64 wws1 m1 (hwl1.trans hwl') (by framecalc)
                    (fun h => absurd h (by decide))
              · tactic =>
                  have hlt :
                      r.toNat < (2 ^ 64 - (1 : BitVec 64).toNat + nVarsBv.toNat) % 2 ^ 64 := by
                    assumption
                  have h1 : (1 : BitVec 64).toNat = 1 := rfl
                  have hr1 : (r + 1).toNat = r.toNat + 1 := by bv_omega
                  omega
              · tactic =>
                  have hlt :
                      r.toNat < (2 ^ 64 - (1 : BitVec 64).toNat + nVarsBv.toNat) % 2 ^ 64 := by
                    assumption
                  have h1 : (1 : BitVec 64).toNat = 1 := rfl
                  obtain ⟨hval, hall1, hmono1, hrel1, _⟩ := hst (by assumption)
                  rw [hed_drop] at hval hall1 hrel1
                  have hr1 : (r + 1).toNat = r.toNat + 1 := by bv_omega
                  refine ⟨wws1, hwl1.trans hwl', by omega, by framecalc, hall1, ?_⟩
                  rw [hr1]
                  exact walk_bound_step hval hmono1 hrel1 hbound'
            · fcall hRelax using ‹(array64 probPtr _ ⋆ array64 (probPtr + 2#64 * 8#64) _ ⋆
                array64 workPtr wws' ⋆ R) ml›
              rename_i fin wws2 m2 hwl2 hfin
              fsteps
              · tactic =>
                  have hm2' : ((array64 probPtr (pws.take 2) ⋆
                      array64 (probPtr + 2#64 * 8#64) (pws.drop 2)) ⋆
                      (array64 workPtr wws2 ⋆ R)) m2 := by framecalc
                  rw [hptr2, ← hsplit] at hm2'
                  refine hQ 1#64 wws2 m2 (hwl2.trans hwl') (by framecalc) fun _ => ?_
                  obtain ⟨hval, _, _, _, hneg⟩ := hfin (by assumption)
                  rw [hed_drop] at hval hneg
                  have hge :
                      ¬ r.toNat < (2 ^ 64 - (1 : BitVec 64).toNat + nVarsBv.toNat) % 2 ^ 64 := by
                    assumption
                  have h1 : (1 : BitVec 64).toNat = 1 := rfl
                  have hr_eq : r.toNat = nVarsBv.toNat - 1 := by omega
                  refine ⟨nVarsBv.toNat, nEdgesBv.toNat, wws'.map BitVec.toInt,
                    by omega, by rw [← h1eq], hval, ?_, ?_⟩
                  · intro u hu t len w hlen pw
                    have hgd : (wws'.map BitVec.toInt).getD u 0 = distI wws' u := by
                      simp [distI, List.getD_eq_getElem?_getD, show u < wws'.length by omega]
                    rw [hgd]
                    exact hbound' u hu t len w (by omega) pw
                  · obtain ⟨e, he, t, len, dv, du, hw, hdu, hlt⟩ := hneg
                    have hu : e.u < nVarsBv.toNat := (hval e he).1
                    have hgd : (wws'.map BitVec.toInt).getD e.u 0 = distI wws' e.u := by
                      simp [distI, List.getD_eq_getElem?_getD, show e.u < wws'.length by omega]
                    exact ⟨e, he, t, len, dv, du, hw, by rw [hgd]; exact hdu, hlt⟩
              · tactic =>
                  have hm2' : ((array64 probPtr (pws.take 2) ⋆
                      array64 (probPtr + 2#64 * 8#64) (pws.drop 2)) ⋆
                      (array64 workPtr wws2 ⋆ R)) m2 := by framecalc
                  rw [hptr2, ← hsplit] at hm2'
                  exact hQ 0#64 wws2 m2 (hwl2.trans hwl') (by framecalc)
                    (fun h => absurd h (by decide))

/-- `order_check_unsat_bytes` satisfies `orderCheckBytesSpec`. -/
public theorem order_check_unsat_bytes_wp (Γ : Env)
    (hWords : Γ.Has "order_check_words" orderCheckWordsSpec) :
    ∀ xs m Q X, orderCheckBytesSpec xs m Q X →
      Func.wp Γ order_check_unsat_bytes_body xs m Q X := by
  rintro ⟨probPtr, probLen, auxPtr, auxLen, workPtr, workLen, ⟨⟩⟩ mem Q X
    ⟨pb, ab, wb, R, hm, hpl, hal, hwl, hpb, hab, hwb, hQ⟩
  let wn := wb.length / 8
  rw [bytes_split_at_ord workPtr wb (8 * wn) (by omega) (by omega)] at hm
  unfold Func.wp order_check_unsat_bytes_body
  sym =>
    fsteps
    · tactic =>
        have hm0 : (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb ⋆ R) mem := by
          rw [bytes_split_at_ord workPtr wb (8 * wn) (by omega) (by omega)]; exact hm
        exact hQ 0#64 wb mem rfl hm0 (fun h => absurd h (by decide))
    · ftactic =>
        have hp8 := toNat_mod8_of_and7 probLen hc
        obtain ⟨pws, hpws, hpbEq⟩ := exists_words (pb.length / 8) pb (by omega)
        obtain ⟨wws, hwws, hwbEq⟩ := exists_words wn (wb.take (8 * wn))
          (by rw [List.length_take]; omega)
        have hm' : (array64 probPtr pws ⋆ array64 workPtr wws ⋆
            (bytes auxPtr ab ⋆ bytes (workPtr + BitVec.ofNat 64 (8 * wn))
              (wb.drop (8 * wn)) ⋆ R)) mem := by
          rw [array64_eq_bytes probPtr pws (by omega), array64_eq_bytes workPtr wws (by omega),
            hpbEq, hwbEq]
          framecalc
      fcall hWords using ‹(array64 probPtr pws ⋆ array64 workPtr wws ⋆ _) mem›
      rename_i rc wws' m' hwl' hrc
      fsteps
      tactic =>
        let wb' := bytes64 wws' ++ wb.drop (8 * wn)
        have hlen_w : (bytes64 wws').length = 8 * wn := by
          rw [bytes64_length_eq, hwl', hwws]
        have hwb'len : wb'.length = wb.length := by
          simp [wb', hlen_w]; omega
        have hm_out : (bytes probPtr pb ⋆ bytes auxPtr ab ⋆ bytes workPtr wb' ⋆ R) m' := by
          have hsp := bytes_split_at_ord workPtr wb' (8 * wn) (by omega) (by omega)
          have htk : wb'.take (8 * wn) = bytes64 wws' := by
            dsimp only [wb']
            rw [← hlen_w, List.take_left]
          have hdr : wb'.drop (8 * wn) = wb.drop (8 * wn) := by
            dsimp only [wb']
            rw [← hlen_w, List.drop_left]
          rw [hsp, htk, hdr]
          have hm_call : (array64 probPtr pws ⋆ array64 workPtr wws' ⋆
              (bytes auxPtr ab ⋆ bytes (workPtr + BitVec.ofNat 64 (8 * wn))
                (wb.drop (8 * wn)) ⋆ R)) m' := by framecalc
          rw [array64_eq_bytes probPtr pws (by omega),
            array64_eq_bytes workPtr wws' (by omega), hpbEq] at hm_call
          framecalc
        refine hQ rc wb' m' hwb'len hm_out fun h1 => ⟨pws, hpbEq, hrc h1⟩

/-! ## 3. Verified Module (`orderModule_ok`) -/

private theorem ordC0_module_acyclic : ordC0_module.checkAcyclic = true := by t_kernel_rfl

/-- Every function in `ordC0_module` is well-formed and satisfies its contract in `orderEnv`. -/
public theorem orderModule_ok : ModuleOk orderEnv ordC0_module := by
  refine Module.moduleOk_of_checkAcyclic ordC0_module_acyclic (fun fn hfn => ?_)
    (fun fn hfn => ?_)
  · simp only [ordC0_module, ordC0_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl
    · exact order_zero_wf
    · exact order_relax_pass_wf
    · exact order_check_words_wf
    · exact order_check_unsat_bytes_wf
  · simp only [ordC0_module, ordC0_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl
    · exact order_zero_wp orderEnv
    · exact order_relax_pass_wp orderEnv
    · exact order_check_words_wp orderEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact order_check_unsat_bytes_wp orderEnv (fun _ _ _ _ h => h)

end LeanQbe.T.Examples.GrindCheckers.Linarith
