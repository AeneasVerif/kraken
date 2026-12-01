/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Definition.M7bHelpers
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof for `kissat_find_gates_fallback`
(`Proofs.Definition.kissat_find_gates_fallback`)

Zero `Src.*` (except `Src.Definition`), zero `Proof.*`, zero `FullMem`, zero `public section`,
`set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

private theorem fg_and_1_eq {v : BitVec 32} :
    ((v <<< 1) &&& 1#32) = 0#32 ∧ (((v <<< 1) ||| 1#32) &&& 1#32) = 1#32 := by
  have hz : (v <<< 1).toNat % 2 = 0 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      ← Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 32)]
    simp [Nat.mul_mod_right]
  have h1bit : ∀ j : Nat, Nat.testBit 1 (j + 1) = false := fun j => by
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
      (by have : 2 ≤ 2 ^ (j + 1) := Nat.le_self_pow (by omega) 2; omega : 1 < 2 ^ (j + 1))]
    decide
  have h0 : ((v <<< 1) &&& 1#32).toNat = 0 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod, hz]
  have h1 : (((v <<< 1) ||| 1#32) &&& 1#32) = 1#32 := by
    have h0' : ((v <<< 1) &&& 1#32) = 0#32 := BitVec.eq_of_toNat_eq h0
    rw [BitVec.and_or_distrib_right, h0', BitVec.zero_or]
    decide
  exact ⟨BitVec.eq_of_toNat_eq h0, h1⟩

private theorem fg_v_shl1_toNat {cv : Nat} {v : BitVec 32}
    (hcv : cv < 2 * dimacsBound) (hv : v.toNat < cv) :
    (v <<< 1).toNat = 2 * v.toNat ∧
      ((v <<< 1) ||| 1#32).toNat = 2 * v.toNat + 1 := by
  have hd : dimacsBound = 2 ^ 28 := rfl
  have hlt : 2 * v.toNat + 1 < 2 ^ 32 := by omega
  have h0 : (v <<< 1).toNat = 2 * v.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨h0, ?_⟩
  rw [BitVec.toNat_or, h0, show (1#32 : BitVec 32).toNat = 1 from rfl]
  apply Nat.eq_of_testBit_eq; intro i; cases i with
  | zero => simp [show (2 * v.toNat + 1) % 2 = 1 by omega]
  | succ j =>
    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
      Nat.mul_add_div (by omega : 0 < 2), Nat.mul_div_right _ (by omega)]
    simp

private theorem fg_entry_to_bin
    {Entry : List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop}
    (hE : DefEntryOps Entry) {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {lit : Nat} {w : BitVec 32} (he : Entry F_cur h vs lit w) :
    GateBinEntryOk h.cur_vars.toNat w := by
  intro hbin
  have hdef := (hE.to_def he).1
  unfold GateEntryOk at hdef
  rwa [ite_eq_left hbin] at hdef

private theorem fg_xor_two_mul (n : Nat) : (2 * n) ^^^ 1 = 2 * n + 1 := by
  apply Nat.eq_of_testBit_eq; intro k
  cases k with
  | zero => simp [Nat.testBit_zero, Nat.mul_mod_right, show (2 * n + 1) % 2 = 1 by omega]
  | succ j =>
    rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    simp [Nat.mul_div_right _ (by omega : 0 < 2), Nat.mul_add_div (by omega : 0 < 2)]

private theorem fg_xor_two_mul_add1 (n : Nat) : (2 * n + 1) ^^^ 1 = 2 * n := by
  rw [← fg_xor_two_mul n, Nat.xor_assoc, show (1 ^^^ 1 : Nat) = 0 from rfl, Nat.xor_zero]

private theorem fg_def_arrs_carve_scr (h : FullHdr) (vs : ArrVals) :
    ArrSet h defGatesArrs vs =
      (arrAtom h .scratch_buf vs ⋆ ArrSet h (defGatesArrs.filter (· ≠ .scratch_buf)) vs) :=
  ArrSet.extract_filter (by decide) defGatesArrs_nodup

private theorem fg_def_arrs_insert_scr (h : FullHdr) (vs : ArrVals) (scr' : List (BitVec 32)) :
    (arrAtom h .scratch_buf { vs with scratch_buf := scr' } ⋆
      ArrSet h (defGatesArrs.filter (· ≠ .scratch_buf)) vs) =
      ArrSet h defGatesArrs { vs with scratch_buf := scr' } := by
  have heq : ∀ a ∈ defGatesArrs.filter (· ≠ .scratch_buf),
      ({ vs with scratch_buf := scr' } : ArrVals) a = vs a := by
    intro a ha
    have hna : a ≠ .scratch_buf := by
      simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
    cases a <;> first | exact absurd rfl hna | rfl
  rw [← ArrSet.congr_vals (h := h) heq, ← fg_def_arrs_carve_scr]

private theorem fg_def_arrs_carve_lm (h : FullHdr) (vs : ArrVals) :
    ArrSet h defGatesArrs vs = (arrAtom h .lit_mark vs ⋆ ArrSet h defUnitArrs vs) := rfl

private theorem fg_gatesCall_repack
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop} {hp : BitVec 64} {h : FullHdr}
    {vs vs' : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (heq : ∀ a ∈ defGatesArrs.filter (· ∉ defGateCallArrs), vs' a = vs a)
    (hm : (Eq (h.At hp) ⋆ ArrSet h defGateCallArrs vs' ⋆ m7bGatesCallFrame F hp h vs' ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h defGatesArrs vs' ⋆ F hp h vs' ⋆ R) m := by
  unfold m7bGatesCallFrame at hm
  rw [ArrSet.congr_vals heq] at hm
  have hm1 : (Eq (h.At hp) ⋆
      (ArrSet h defGateCallArrs vs' ⋆ ArrSet h (defGatesArrs.filter (· ∉ defGateCallArrs)) vs) ⋆
      F hp h vs' ⋆ R) m := by
    framecalc
  rw [← ArrSet.congr_vals (h := h) heq,
    ArrSet.merge defGateCallArrs defGateCallArrs_sub_gates defGatesArrs_nodup
      defGateCallArrs_nodup] at hm1
  exact hm1

private theorem fg_pres_entries
    {Entry : List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop}
    (hE : DefEntryOps Entry) {F_cur : List (List Nat)} {h : FullHdr} {vs0 vs : ArrVals}
    {v np nn : BitVec 32} (hnp : np.toNat ≤ m7NegOff) (hnn : nn.toNat ≤ m7NegOff)
    (har : vs.arena = vs0.arena)
    (hpres : ∀ i < 1024, vs.scratch_buf[i]? = vs0.scratch_buf[i]?)
    (hpos0 : ∀ i < np.toNat, Entry F_cur h vs0 (2 * v.toNat) (vs0.scratch_buf[i]?.getD 0#32))
    (hneg0 : ∀ j < nn.toNat, Entry F_cur h vs0 (2 * v.toNat + 1)
      (vs0.scratch_buf[m7NegOff + j]?.getD 0#32)) :
    (∀ i < np.toNat, Entry F_cur h vs (2 * v.toNat) (vs.scratch_buf[i]?.getD 0#32)) ∧
    (∀ j < nn.toNat, Entry F_cur h vs (2 * v.toNat + 1)
      (vs.scratch_buf[m7NegOff + j]?.getD 0#32)) := by
  have h512 : m7NegOff = 512 := rfl
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · have h1 := hE.pres_core (h' := h) (vs' := vs) rfl rfl har (hpos0 i hi)
    rwa [hpres i (by omega)]
  · have h1 := hE.pres_core (h' := h) (vs' := vs) rfl rfl har (hneg0 j hj)
    rwa [hpres (m7NegOff + j) (by omega)]

private theorem fg_frame_step {A B F F' R : Mem 64 → Prop} (hF : ∀ m, F m → F' m)
    {m : Mem 64} (hm : (A ⋆ B ⋆ F ⋆ R) m) : (A ⋆ B ⋆ F' ⋆ R) m := by
  rw [sep_iff] at hm ⊢
  rcases hm with ⟨m1, m2, hu1, hd1, hABF, hR⟩
  rw [sep_iff] at hABF
  rcases hABF with ⟨m3, m4, hu2, hd2, hAB, hF0⟩
  refine ⟨m1, m2, hu1, hd1, ?_, hR⟩
  rw [sep_iff]
  exact ⟨m3, m4, hu2, hd2, hAB, hF _ hF0⟩

/-- Framed WP soundness proof for `kissat_find_gates_fallback`. -/
public theorem kissat_find_gates_fallback_wp_framed (Γ : Env)
    (Entry : List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop)
    (hE : DefEntryOps Entry)
    (Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop)
    (hPost : DefGatesPostOps Post)
    (F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop)
    (hF : DefUnitFrameOps F)
    (h_eq : Γ.Has "kissat_find_equivalence_gate_fallback"
      (findEquivGateM7SpecWith (m7bGatesCallFrame F)))
    (h_and : Γ.Has "kissat_find_and_gate_fallback"
      (findAndGateM7CallSpecWith Entry (m7bGatesCallFrame F)))
    (h_ite : Γ.Has "kissat_find_if_then_else_gate_fallback"
      (findIteGateM7CallSpecWith Entry (m7bGatesCallFrame F)))
    (h_xor : Γ.Has "kissat_find_xor_gate"
      (findXorGateM7CallSpecWith Entry (m7bGatesCallFrame F)))
    (h_k6 : Γ.Has "kissat_find_definition_fallback"
      (findDefinitionFallbackSpecWith Entry Post (defFromGatesFrame F))) :
    ∀ a m Q X, findGatesFallbackSpecWith Entry Post F a m Q X →
      Func.wp Γ kissat_find_gates_fallback_body a m Q X := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m0 Q X
    ⟨h, F_cur, vs0, R, hb0, hlen0, hv0, hlm0, htmk0, hcap0, hv_lt, hnp, hnn,
      hpos0, hneg0, hm0, hQ⟩
  have hscr_len0 : vs0.scratch_buf.length = h.scratch_cap.toNat :=
    hlen0 .scratch_buf (by decide)
  have hscr_lt : h.scratch_cap.toNat < dimacsBound := hb0.scratch_cap_lt
  have hd : dimacsBound = 2 ^ 28 := rfl
  have hm7cap : m7MinCap = 1088 := rfl
  have hm7neg : m7NegOff = 512 := rfl
  have hm7win : gatesM7.winLo = 1024 := rfl
  have hm7iteWin : gatesM7Ite.winLo = 1024 := rfl
  have hcv_lt : h.cur_vars.toNat < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt hb0.cur_vars_le hb0.max_vars_lt
  let LoopSt := BitVec 32 × List (BitVec 32)
  let Inv : LoopSt → Mem 64 → Prop := fun (k, scr) m =>
    let vs := { vs0 with scratch_buf := scr }
    k.toNat ≤ 34 ∧ scr.length = h.scratch_cap.toNat ∧
    Post F_cur (h, vs0) (h, vs) ∧
    (∀ i < 1024, scr[i]? = vs0.scratch_buf[i]?) ∧
    (Eq (h.At hp) ⋆ ArrSet h defGatesArrs vs ⋆ F hp h vs ⋆ R) m
  unfold Func.wp kissat_find_gates_fallback_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (α := LoopSt) (fun st => (st.1, ()))
        (fun st => 34 - st.1.toNat) Inv ?_ ?_
      · intro J hJ
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hJ (0#32, vs0.scratch_buf) m0 ⟨Nat.zero_le _, hscr_len0,
              hPost.to_unit.refl F_cur (h, vs0), fun _ _ => rfl, hm0⟩
      · rintro J ⟨k, scr⟩ m ⟨hk_le, hscr_len, hpost_k, hpres_k, hm_k⟩ hLoop
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hk_lt : k.toNat < 34 := by bv_omega
              have h_addr_eq : BitVec.ofNat 64 (4 * (1024 + k.toNat)) =
                  BitVec.setWidth 64 (1024#32 + k) * 4#64 := by bv_omega
              have h_next_eq : BitVec.ofNat 64 (4 * (1024 + k.toNat) + 4) =
                  BitVec.ofNat 64 (4 * (1024 + k.toNat) + 4) := rfl
              rw [fg_def_arrs_carve_scr] at hm_k
              simp only [arrAtom_eq_array, ArrayFieldTag.ptr, ArrayFieldTag.elemTy,
                ArrVals.get] at hm_k
              rw [(FC.array_isArray i32 4 rfl).split_mul h.scratch_buf scr (1024 + k.toNat)
                (by omega), h_addr_eq, cell_i32_eq_bytes] at hm_k
              sym =>
                fsteps_nogrp
                ftactic =>
                  let scr' := scr.set (1024 + k.toNat) 0#32
                  have hscr' : scr'.length = h.scratch_cap.toNat := by
                    rw [List.length_set, hscr_len]
                  have hF1 : ∀ m, F hp h { vs0 with scratch_buf := scr } m →
                      F hp h { vs0 with scratch_buf := scr' } m := fun m => by
                    have h1 := hF.pres_workScr (hp := hp) (h := h)
                      (vs := { vs0 with scratch_buf := scr })
                      (fuel' := h.fuel) (tmp' := vs0.tmp_lits) (wsort' := vs0.wsort)
                      (tmk' := vs0.tarjan_mark) (gu' := vs0.glue_used) (scr' := scr')
                      (Nat.le_refl _) (hlen0 .tmp_lits (by decide)) (hlen0 .wsort (by decide))
                      (hlen0 .tarjan_mark (by decide)) (hlen0 .glue_used (by decide)) hscr' (m := m)
                    have hhdr_eq : h.set_fuel h.fuel = h := by cases h; rfl
                    rw [hhdr_eq] at h1
                    exact h1
                  apply hLoop (k + 1#32, scr') _ (by bv_omega)
                  refine ⟨by bv_omega, hscr',
                     hPost.of_scr hlen0 hscr',
                     fun i hi => by
                       rw [List.getElem?_set_ne (by omega)]; exact hpres_k i hi, ?_⟩
                  apply fg_frame_step hF1
                  rw [← fg_def_arrs_insert_scr h vs0 scr']
                  simp only [arrAtom_eq_array, ArrayFieldTag.ptr, ArrayFieldTag.elemTy, ArrVals.get,
                    ne_eq]
                  rw [(FC.array_isArray i32 4 rfl).split_replace_mul h.scratch_buf scr 0#32
                    (1024 + k.toNat) (by omega), h_addr_eq, cell_i32_eq_bytes]
                  have hcs :
                      ArrSet h (defGatesArrs.filter (fun x => decide (¬x = .scratch_buf))) vs0 =
                      ArrSet h (defGatesArrs.filter (fun x => decide (¬x = .scratch_buf)))
                        { vs0 with scratch_buf := scr } :=
                    ArrSet.congr_vals (fun a ha => by cases a <;> simp at ha ⊢ <;> rfl)
                  rw [hcs]
                  framecalc
          · ftactic =>
              exact hQ h { vs0 with scratch_buf := scr } m hpost_k htmk0
                (fun i hi => hpres_k i (by omega))
                (fun j hj => hpres_k (m7NegOff + j) (by omega)) hm_k
          · ftactic =>
              exact hQ h { vs0 with scratch_buf := scr } m hpost_k htmk0
                (fun i hi => hpres_k i (by omega))
                (fun j hj => hpres_k (m7NegOff + j) (by omega)) hm_k
          · ftactic =>
              let vs1 : ArrVals := { vs0 with scratch_buf := scr }
              have hlen1 : DefArrLensOk h defGatesArrs vs1 := fun a ha => by
                cases a <;> first | exact hlen0 _ ha | exact hscr_len
              obtain ⟨hpos1, hneg1⟩ :=
                fg_pres_entries hE (vs0 := vs0) (vs := vs1) hnp hnn rfl hpres_k hpos0 hneg0
              rw [defGatesArrs_carve_gateCall] at hm_k
              refine wp_call_of_spec _ _ (h_eq (hp, np, nn, ()) _ _ X ?_)
              refine ⟨h, vs1, R, hb0, defArrLensOk_sub defGateCallArrs_sub_gates hlen1,
                hlm0, hcap0, hnp, hnn,
                fun i hi => fg_entry_to_bin hE (hpos1 i hi),
                fun j hj => fg_entry_to_bin hE (hneg1 j hj), ?_, ?_⟩
              · dsimp only [Arg.val, FullHdr.At, vs1]; rw [m7bGatesCallFrame]; framecalc
              · intro ok1 lm1 scr1 m1
                dsimp only
                intro hlm1_len hlm1_clr hscr1 hm1
                let vs_e : ArrVals := { vs1 with lit_mark := lm1, scratch_buf := scr1 }
                have hpost_e := hPost.to_unit.trans hpost_k
                  (hPost.of_litMarkScr hlm1_len hlm1_clr (hscr1.1.trans hscr_len))
                have hpres_e : ∀ i < 1024, scr1[i]? = vs0.scratch_buf[i]? := fun i hi =>
                  (hscr1.2 i (by dsimp only [vs1]; omega) (Or.inl hi)).trans (hpres_k i hi)
                have hlen_e : DefArrLensOk h defGatesArrs vs_e := fun a ha => by
                  cases a <;> first | exact hlen1 _ ha | exact hlm1_len |
                    exact hscr1.1.trans hscr_len
                obtain ⟨hpos_e, hneg_e⟩ :=
                  fg_pres_entries hE (vs0 := vs0) (vs := vs_e) hnp hnn rfl hpres_e hpos0 hneg0
                have hm_e := fg_gatesCall_repack (fun a ha => by
                  have hna : a ∉ defGateCallArrs := by
                    simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
                  cases a <;> first | exact absurd (by decide) hna | rfl) hm1
                dsimp only [Arg.val, FullHdr.At] at hm_e
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact hQ h vs_e m1 hpost_e htmk0
                        (fun i hi => hpres_e i (by omega))
                        (fun j hj => hpres_e (m7NegOff + j) (by omega)) hm_e
                  · ftactic =>
                      have hl_eq := fg_v_shl1_toNat hcv_lt hv_lt
                      have h0_and : ((v <<< 1) &&& 1#32) = 0#32 := fg_and_1_eq.1
                      have h1_and : (((v <<< 1) ||| 1#32) &&& 1#32) = 1#32 := fg_and_1_eq.2
                      rw [defGatesArrs_carve_gateCall] at hm_e
                      refine wp_call_of_spec _ _ (h_and (hp, v <<< 1, np, nn, ()) _ _ X ?_)
                      refine ⟨h, F_cur, vs_e, R, hb0,
                        defArrLensOk_sub defGateCallArrs_sub_gates hlen_e, hlm1_clr,
                        hcap0, by rw [hl_eq.1]; omega, hnp, hnn,
                        fun i hi => by
                          rw [ite_eq_right (by rw [h0_and]; simp), Nat.zero_add, hl_eq.1]
                          exact hpos_e i hi,
                        fun j hj => by
                          rw [ite_eq_right (by rw [h0_and]; simp), hl_eq.1, fg_xor_two_mul]
                          exact hneg_e j hj, ?_, ?_⟩
                      · dsimp only [Arg.val, FullHdr.At, vs_e]; rw [m7bGatesCallFrame]; framecalc
                      · intro ok2 lm2 scr2 m2
                        dsimp only
                        intro hlm2_len hlm2_clr hscr2 hm2
                        let vs_a1 : ArrVals :=
                          { vs_e with lit_mark := lm2, scratch_buf := scr2 }
                        have hpost_a1 := hPost.to_unit.trans hpost_e
                          (hPost.of_litMarkScr hlm2_len hlm2_clr
                            (hscr2.1.trans (hscr1.1.trans hscr_len)))
                        have hpres_a1 : ∀ i < 1024, scr2[i]? = vs0.scratch_buf[i]? :=
                          fun i hi =>
                            (hscr2.2 i (by
                              rw [show vs_e.scratch_buf.length = h.scratch_cap.toNat from
                                hlen_e .scratch_buf (by decide)]
                              omega) (Or.inl hi)).trans (hpres_e i hi)
                        have hlen_a1 : DefArrLensOk h defGatesArrs vs_a1 := fun a ha => by
                          cases a <;> first | exact hlen_e _ ha | exact hlm2_len |
                            exact hscr2.1.trans (hscr1.1.trans hscr_len)
                        obtain ⟨hpos_a1, hneg_a1⟩ :=
                          fg_pres_entries hE (vs0 := vs0) (vs := vs_a1) hnp hnn rfl
                            hpres_a1 hpos0 hneg0
                        have hm_a1 := fg_gatesCall_repack (fun a ha => by
                          have hna : a ∉ defGateCallArrs := by
                            simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
                          cases a <;> first | exact absurd (by decide) hna | rfl) hm2
                        dsimp only [Arg.val, FullHdr.At] at hm_a1
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              exact hQ h vs_a1 m2 hpost_a1 htmk0
                                (fun i hi => hpres_a1 i (by omega))
                                (fun j hj => hpres_a1 (m7NegOff + j) (by omega)) hm_a1
                          · ftactic =>
                              rw [defGatesArrs_carve_gateCall] at hm_a1
                              refine wp_call_of_spec _ _
                                (h_and (hp, (v <<< 1) ||| 1#32, nn, np, ()) _ _ X ?_)
                              refine ⟨h, F_cur, vs_a1, R, hb0,
                                defArrLensOk_sub defGateCallArrs_sub_gates hlen_a1,
                                hlm2_clr, hcap0, by rw [hl_eq.2]; omega, hnn, hnp,
                                fun i hi => by
                                  rw [ite_eq_left (by rw [h1_and]; simp), hl_eq.2]
                                  exact hneg_a1 i hi,
                                fun j hj => by
                                  rw [ite_eq_left (by rw [h1_and]; simp), Nat.zero_add, hl_eq.2,
                                    fg_xor_two_mul_add1]
                                  exact hpos_a1 j hj, ?_, ?_⟩
                              · dsimp only [Arg.val, FullHdr.At, vs_a1]; rw [m7bGatesCallFrame]
                                framecalc
                              · intro ok3 lm3 scr3 m3
                                dsimp only
                                intro hlm3_len hlm3_clr hscr3 hm3
                                let vs_a2 : ArrVals :=
                                  { vs_a1 with lit_mark := lm3, scratch_buf := scr3 }
                                have hpost_a2 := hPost.to_unit.trans hpost_a1
                                  (hPost.of_litMarkScr hlm3_len hlm3_clr
                                    (hscr3.1.trans (hscr2.1.trans (hscr1.1.trans hscr_len))))
                                have hpres_a2 : ∀ i < 1024, scr3[i]? = vs0.scratch_buf[i]? :=
                                  fun i hi =>
                                    (hscr3.2 i (by
                                      rw [show vs_a1.scratch_buf.length = h.scratch_cap.toNat from
                                        hlen_a1 .scratch_buf (by decide)]
                                      omega) (Or.inl hi)).trans (hpres_a1 i hi)
                                have hlen_a2 : DefArrLensOk h defGatesArrs vs_a2 :=
                                  fun a ha => by
                                    cases a <;> first | exact hlen_a1 _ ha | exact hlm3_len |
                                      exact hscr3.1.trans
                                        (hscr2.1.trans (hscr1.1.trans hscr_len))
                                obtain ⟨hpos_a2, hneg_a2⟩ :=
                                  fg_pres_entries hE (vs0 := vs0) (vs := vs_a2) hnp hnn rfl
                                    hpres_a2 hpos0 hneg0
                                have hm_a2 := fg_gatesCall_repack (fun a ha => by
                                  have hna : a ∉ defGateCallArrs := by
                                    simp only [List.mem_filter, decide_eq_true_eq] at ha
                                    exact ha.2
                                  cases a <;> first | exact absurd (by decide) hna | rfl) hm3
                                dsimp only [Arg.val, FullHdr.At] at hm_a2
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact hQ h vs_a2 m3 hpost_a2 htmk0
                                        (fun i hi => hpres_a2 i (by omega))
                                        (fun j hj => hpres_a2 (m7NegOff + j) (by omega))
                                        hm_a2
                                  · ftactic =>
                                      rw [defGatesArrs_carve_gateCall] at hm_a2
                                      refine wp_call_of_spec _ _
                                        (h_ite (hp, v, np, nn, ()) _ _ X ?_)
                                      refine ⟨h, F_cur, vs_a2, R, hb0,
                                        defArrLensOk_sub defGateCallArrs_sub_gates hlen_a2,
                                        hlm3_clr, by change 1066 ≤ _; omega, hv_lt, hnp, hnn,
                                        hpos_a2, hneg_a2, ?_, ?_⟩
                                      · dsimp only [Arg.val, FullHdr.At, vs_a2]
                                        rw [m7bGatesCallFrame]
                                        framecalc
                                      · intro ok4 scr4 m4
                                        dsimp only
                                        intro hscr4 hm4
                                        let vs_i : ArrVals := { vs_a2 with scratch_buf := scr4 }
                                        have hpost_i := hPost.to_unit.trans hpost_a2
                                          (hPost.of_scr hlen_a2
                                            (hscr4.1.trans (hlen_a2 .scratch_buf (by decide))))
                                        have hpres_i : ∀ i < 1024,
                                            scr4[i]? = vs0.scratch_buf[i]? :=
                                          fun i hi =>
                                            (hscr4.2 i (by
                                              rw [show vs_a2.scratch_buf.length =
                                                  h.scratch_cap.toNat from
                                                hlen_a2 .scratch_buf (by decide)]
                                              omega) (Or.inl hi)).trans (hpres_a2 i hi)
                                        have hlen_i : DefArrLensOk h defGatesArrs vs_i :=
                                          fun a ha => by
                                            cases a <;> first | exact hlen_a2 _ ha |
                                              exact hscr4.1.trans
                                                (hlen_a2 .scratch_buf (by decide))
                                        obtain ⟨hpos_i, hneg_i⟩ :=
                                          fg_pres_entries hE (vs0 := vs0) (vs := vs_i) hnp hnn rfl
                                            hpres_i hpos0 hneg0
                                        have hm_i := fg_gatesCall_repack (fun a ha => by
                                          have hna : a ∉ defGateCallArrs := by
                                            simp only [List.mem_filter,
                                              decide_eq_true_eq] at ha
                                            exact ha.2
                                          cases a <;>
                                            first | exact absurd (by decide) hna | rfl) hm4
                                        dsimp only [Arg.val, FullHdr.At] at hm_i
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              exact hQ h vs_i m4 hpost_i htmk0
                                                (fun i hi => hpres_i i (by omega))
                                                (fun j hj => hpres_i (m7NegOff + j)
                                                  (by omega))
                                                hm_i
                                          · ftactic =>
                                              rw [defGatesArrs_carve_gateCall] at hm_i
                                              refine wp_call_of_spec _ _
                                                (h_xor (hp, v, np, nn, ()) _ _ X ?_)
                                              refine ⟨h, F_cur, vs_i, R, hb0,
                                                defArrLensOk_sub defGateCallArrs_sub_gates
                                                  hlen_i,
                                                hlm3_clr, hcap0, hv_lt, hnp, hnn,
                                                hpos_i, hneg_i, ?_, ?_⟩
                                              · dsimp only [Arg.val, FullHdr.At, vs_i]
                                                rw [m7bGatesCallFrame]; framecalc
                                              · intro ok5 lm5 scr5 m5
                                                dsimp only
                                                intro hlm5_len hlm5_clr hscr5 hm5
                                                let vs_x : ArrVals :=
                                                  { vs_i with lit_mark := lm5,
                                                              scratch_buf := scr5 }
                                                have hpost_x := hPost.to_unit.trans hpost_i
                                                  (hPost.of_litMarkScr hlm5_len hlm5_clr
                                                    (hscr5.1.trans
                                                      (hlen_i .scratch_buf (by decide))))
                                                have hpres_x : ∀ i < 1024,
                                                    scr5[i]? = vs0.scratch_buf[i]? :=
                                                  fun i hi =>
                                                    (hscr5.2 i (by
                                                      rw [show vs_i.scratch_buf.length =
                                                          h.scratch_cap.toNat from
                                                        hlen_i .scratch_buf (by decide)]
                                                      omega) (Or.inl hi)).trans (hpres_i i hi)
                                                have hlen_x : DefArrLensOk h defGatesArrs vs_x :=
                                                  fun a ha => by
                                                    cases a <;> first
                                                      | exact hlen_i _ ha
                                                      | exact hlm5_len
                                                      | exact hscr5.1.trans
                                                          (hlen_i .scratch_buf (by decide))
                                                obtain ⟨hpos_x, hneg_x⟩ :=
                                                  fg_pres_entries hE (vs0 := vs0) (vs := vs_x)
                                                    hnp hnn rfl hpres_x hpos0 hneg0
                                                have hm_x := fg_gatesCall_repack (fun a ha => by
                                                  have hna : a ∉ defGateCallArrs := by
                                                    simp only [List.mem_filter,
                                                      decide_eq_true_eq] at ha
                                                    exact ha.2
                                                  cases a <;>
                                                    first | exact absurd (by decide) hna | rfl)
                                                    hm5
                                                dsimp only [Arg.val, FullHdr.At] at hm_x
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      exact hQ h vs_x m5 hpost_x htmk0
                                                        (fun i hi => hpres_x i (by omega))
                                                        (fun j hj => hpres_x (m7NegOff + j)
                                                          (by omega))
                                                        hm_x
                                                  · ftactic =>
                                                      refine wp_call_of_spec _ _
                                                        (h_k6 (hp, v, np, nn, ()) _ _ X ?_)
                                                      refine ⟨h, F_cur, vs_x, R, hb0,
                                                        defArrLensOk_sub defUnitArrs_sub_gates
                                                          hlen_x,
                                                        hv0, htmk0, hcap0, hv_lt, hnp, hnn,
                                                        hpos_x, hneg_x, ?_, ?_⟩
                                                      · dsimp only [Arg.val, FullHdr.At, vs_x]
                                                        rw [fg_def_arrs_carve_lm] at hm_x
                                                        rw [defFromGatesFrame]; framecalc
                                                      · intro h' vs' m' hpost' htmk' hsp hsn
                                                          hm'
                                                        dsimp only [Arg.val, FullHdr.At] at hm' ⊢
                                                        rw [defFromGatesFrame] at hm'
                                                        have hm'' : (Eq (h'.toBytes.At hp) ⋆
                                                            ArrSet h' defGatesArrs vs' ⋆
                                                            F hp h' vs' ⋆ R) m' := by
                                                          rw [fg_def_arrs_carve_lm]; framecalc
                                                        exact hQ h' vs' m'
                                                          (hPost.to_unit.trans hpost_x hpost')
                                                          htmk'
                                                          (fun i hi =>
                                                            (hsp i hi).trans
                                                              (hpres_x i (by omega)))
                                                          (fun j hj =>
                                                            (hsn j hj).trans
                                                              (hpres_x (m7NegOff + j)
                                                                (by omega)))
                                                          hm''

/-- Unframed small-footprint WP soundness proof for `kissat_find_gates_fallback`. -/
public theorem kissat_find_gates_fallback_wp (Γ : Env)
    (h_eq : Γ.Has "kissat_find_equivalence_gate_fallback"
      (findEquivGateM7SpecWith defGatesEmpFrame))
    (h_and : Γ.Has "kissat_find_and_gate_fallback"
      (findAndGateM7SpecWith defGatesEmpFrame))
    (h_ite : Γ.Has "kissat_find_if_then_else_gate_fallback"
      (findIteGateM7SpecWith defGatesEmpFrame))
    (h_xor : Γ.Has "kissat_find_xor_gate"
      (findXorGateM7SpecWith defGatesEmpFrame))
    (h_k6 : Γ.Has "kissat_find_definition_fallback" findDefinitionFallbackSpec) :
    ∀ a m Q X, findGatesFallbackSpec a m Q X →
      Func.wp Γ kissat_find_gates_fallback_body a m Q X :=
  fun a m Q X hs =>
    kissat_find_gates_fallback_wp_framed Γ
      (fun F h vs lit w => DefEntryOk F vs.arena h.cur_vars.toNat lit w) defEntryOk_ops
      (fun F st1 st2 => DefUnitExt F true st1 st2) defGatesExt_postOps
      defGatesEmpFrame defUnitEmpFrame_ops
      (fun a' m' Q' X' hs' => h_eq a' m' Q' X' (findEquivGateM7SpecWith_le_emp a' m' Q' X' hs'))
      (adapt_and_m7_canon defEntryOk_ops h_and)
      (adapt_ite_m7_canon defEntryOk_ops h_ite)
      (adapt_xor_m7_canon defEntryOk_ops h_xor)
      (fun a' m' Q' X' hs' => h_k6 a' m' Q' X' (findDefFromGates_le_spec a' m' Q' X' hs'))
      a m Q X (findGatesFallbackSpec_le_framed a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
