/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import Kraken.Separation

/-!
# WP Soundness Proof for `c0_mheap_find_region` (`Growable/Proofs/c0_mheap_find_region.lean`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Index64
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open scoped LeanQbe.T.FC

/-- WP soundness proof for `c0_mheap_find_region` against `c0MheapFindRegionSpec`. -/
public theorem c0_mheap_find_region_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_mheap_find_region.as) (m : Mem 64) (Q : Post c0_mheap_find_region.rs)
      (X : XPost),
    c0MheapFindRegionSpec xs m Q X → Func.wp Γ c0_mheap_find_region.body xs m Q X := by
  dsimp [c0_mheap_find_region]
  rintro ⟨mh, p, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  unfold mheapMem at hm
  have hn_le : st.regs.length ≤ 64 := hwf.1
  have hn_toNat : (BitVec.ofNat 64 st.regs.length).toNat = st.regs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold Func.wp c0_mheap_find_region_body
  by_cases hp0 : p = 0#64
  · subst hp0
    sym =>
      fsteps_nogrp
      tactic => right; exact ⟨rfl, Or.inl rfl⟩
  · by_cases hn0 : st.regs.length = 0
    · have hnbv : BitVec.ofNat 64 st.regs.length = 0#64 := by rw [hn0]
      rw [hnbv] at hm
      sym =>
        fsteps_nogrp
        tactic =>
          right
          refine ⟨rfl, Or.inr fun r hr => ?_⟩
          exact absurd (List.length_pos_of_mem hr) (by omega)
    · have hn_pos : 0 < st.regs.length := Nat.pos_of_ne_zero hn0
      have hnbv_ne : BitVec.ofNat 64 st.regs.length ≠ 0#64 := fun hz => by
        have h1 := congrArg BitVec.toNat hz; rw [hn_toNat] at h1; exact hn0 h1
      have hact_lt : st.active < st.regs.length := hwf.2.2.2.2.2.1 hn_pos
      have hact_toNat : (BitVec.ofNat 64 st.active).toNat = st.active := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hact_ult : (BitVec.ofNat 64 st.active).ult (BitVec.ofNat 64 st.regs.length) = true := by
        simp [BitVec.ult, hact_toNat, hn_toNat, hact_lt]
      obtain ⟨hba, hea, hb_act_get, he_act_get, he_act_toNat⟩ :=
        mheap_bases_ends_get hwf (idx := BitVec.ofNat 64 st.active) (by rwa [hact_toNat])
      simp only [hact_toNat] at hb_act_get he_act_get he_act_toNat
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_state0 (α := Unit) (fun _ m' => m' = m) ?_ ?_
          · intro _J _ m1 hm1_eq
            subst m1
            refine wp_while_record (ts := [i64]) (α := BitVec 64)
              (fun i => (i, ()))
              (fun i => st.regs.length - i.toNat)
              (fun i => i.toNat ≤ st.regs.length ∧
                ∀ k (hk : k < st.regs.length), k < i.toNat → ¬ (st.regs[k]'hk).contains p)
              (fun _ => emp) (fun m' => m' = m) ?_ ?_
            · intro _L hL
              dsimp only [wp, vals, Arg.val]
              exact hL 0#64 m ⟨Nat.zero_le _, fun _ _ hk => by simp at hk⟩ (by rw [emp_sep])
            · intro _L i m2 ⟨hi_le, hprev⟩ hm2 ih
              rw [emp_sep] at hm2; subst m2
              dsimp only [Blocks.get]
              by_cases hilt : i.toNat < st.regs.length
              · have hult : i.ult (BitVec.ofNat 64 st.regs.length) = true := by
                  simp [BitVec.ult, hn_toNat, hilt]
                obtain ⟨hbi, hei, hbi_get, hei_get, hei_toNat⟩ := mheap_bases_ends_get hwf hilt
                have hi1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 :=
                  bv64_add1_of_lt64 i (by omega)
                by_cases hhit : (st.regs[i.toNat]'hilt).contains p
                · have h2 : p.ult (st.bases[(i * 8#64).toNat / 8]'hbi) = false := by
                    rw [hbi_get]; unfold RegionEntry.contains at hhit
                    unfold BitVec.ult; simp; omega
                  have h3 : p.ult (st.ends[(i * 8#64).toNat / 8]'hei) = true := by
                    rw [hei_get]; unfold RegionEntry.contains at hhit
                    unfold BitVec.ult; rw [hei_toNat]; simp [hhit.2]
                  sym =>
                    fsteps
                    tactic => left; exact ⟨hilt, hp0, hilt, hhit⟩
                · by_cases hge_i : (st.regs[i.toNat]'hilt).base.toNat ≤ p.toNat
                  · have h2 : p.ult (st.bases[(i * 8#64).toNat / 8]'hbi) = false := by
                      rw [hbi_get]; unfold BitVec.ult; simp; omega
                    have h3 : p.ult (st.ends[(i * 8#64).toNat / 8]'hei) = false := by
                      rw [hei_get]; unfold RegionEntry.contains at hhit
                      unfold BitVec.ult; rw [hei_toNat]; simp; omega
                    sym =>
                      fsteps
                      · tactic => omega
                      · tactic =>
                          refine ⟨by omega, fun k hk hki_lt => ?_⟩
                          rw [hi1] at hki_lt
                          by_cases hki : k = i.toNat
                          · subst hki; exact hhit
                          · exact hprev k hk (by omega)
                      · tactic => rw [emp_sep]
                  · have h2 : p.ult (st.bases[(i * 8#64).toNat / 8]'hbi) = true := by
                      rw [hbi_get]; unfold BitVec.ult; simp; omega
                    sym =>
                      fsteps
                      · tactic => omega
                      · tactic =>
                          refine ⟨by omega, fun k hk hki_lt => ?_⟩
                          rw [hi1] at hki_lt
                          by_cases hki : k = i.toNat
                          · subst hki; exact hhit
                          · exact hprev k hk (by omega)
                      · tactic => rw [emp_sep]
              · have hi_eq : i.toNat = st.regs.length := by omega
                have hult : i.ult (BitVec.ofNat 64 st.regs.length) = false := by
                  simp [BitVec.ult, hn_toNat, hi_eq]
                sym =>
                  fsteps_nogrp
                  tactic =>
                    right
                    refine ⟨rfl, Or.inr fun r hr => ?_⟩
                    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
                    exact hprev k hk (by omega)
          · intro J hJ
            by_cases hhit_act : (st.regs[st.active]'hact_lt).contains p
            · have hge_b :
                  p.ult (st.bases[(BitVec.ofNat 64 st.active * 8#64).toNat / 8]'hba) = false := by
                rw [hb_act_get]; unfold RegionEntry.contains at hhit_act
                unfold BitVec.ult; simp; omega
              have hlt_e :
                  p.ult (st.ends[(BitVec.ofNat 64 st.active * 8#64).toNat / 8]'hea) = true := by
                rw [he_act_get]; unfold RegionEntry.contains at hhit_act
                unfold BitVec.ult; rw [he_act_toNat]; simp [hhit_act.2]
              sym =>
                fsteps_nogrp
                tactic =>
                  left
                  refine ⟨by rw [hact_toNat]; exact hact_lt, hp0,
                    by rw [hact_toNat]; exact hact_lt, ?_⟩
                  simpa [hact_toNat] using hhit_act
            · by_cases hge_b_nat : (st.regs[st.active]'hact_lt).base.toNat ≤ p.toNat
              · have hge_b :
                    p.ult (st.bases[(BitVec.ofNat 64 st.active * 8#64).toNat / 8]'hba) = false := by
                  rw [hb_act_get]; unfold BitVec.ult; simp; omega
                have hlt_e :
                    p.ult (st.ends[(BitVec.ofNat 64 st.active * 8#64).toNat / 8]'hea) = false := by
                  rw [he_act_get]; unfold RegionEntry.contains at hhit_act
                  unfold BitVec.ult; rw [he_act_toNat]; simp; omega
                sym => fsteps_nogrp; tactic => exact hJ () m rfl
              · have hge_b :
                    p.ult (st.bases[(BitVec.ofNat 64 st.active * 8#64).toNat / 8]'hba) = true := by
                  rw [hb_act_get]; unfold BitVec.ult; simp; omega
                sym => fsteps_nogrp; tactic => exact hJ () m rfl

end LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
