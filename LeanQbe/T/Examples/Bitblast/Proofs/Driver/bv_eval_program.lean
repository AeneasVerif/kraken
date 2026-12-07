/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Driver.bv_eval_program
public import LeanQbe.T.Examples.Bitblast.Spec.Driver.bv_eval_node
public import LeanQbe.T.Examples.Bitblast.Src.Driver
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `bv_eval_program` (`Proofs.Driver.bv_eval_program`)

Proves `Γ`-parametric `Func.wp` soundness for `bv_eval_program` against `bvEvalProgramSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.Driver

open Std Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Driver
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

/-- Header-move-polymorphic WP soundness proof for `bv_eval_program`. -/
public theorem bv_eval_program_gen_wp (pin : Bool) (Γ : Env)
    (hNode : Γ.Has "bv_eval_node" (bvEvalNodeSpecGen pin)) :
    (bvEvalProgramSpecGen pin).Le (Func.wp Γ bv_eval_program_body) := by
  rintro ⟨h, ⟨⟩⟩ m Q X
    ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr, g, atomBases, sliceOffs,
      aigWords, htSlots, litsPool, R, hh_eq, hoom0, hinv0, hm0, hQ⟩
  have hok0 := hinv0.ws_ok
  have hm0_hdr := hm0
  rw [bvBlastMemAt_hdr_left] at hm0_hdr
  refine FC.Head.head_wp_load rfl (load_hdr_n_nodes (h := h) (by framecalc using hm0_hdr)) ?_
  c0_hstraight
  clear hm0_hdr
  let State := Nat × BVHdrState × Aig × List (BitVec 32) × List (BitVec 64) ×
    List (BitVec 32) × List (BitVec 32)
  refine wp_while_state (α := State)
    (fun st => (BitVec.ofNat 32 st.1, ()))
    (fun st => cfg.n_nodes - st.1)
    (fun st ml =>
      let i := st.1
      let hdr' := st.2.1
      let g' := st.2.2.1
      let so' := st.2.2.2.1
      let aw' := st.2.2.2.2.1
      let hts' := st.2.2.2.2.2.1
      let lp' := st.2.2.2.2.2.2
      i ≤ cfg.n_nodes ∧
      hdr'.oom = 0#32 ∧
      hdr'.prog_ptr = progPtr ∧
      hdr'.n_cwords = hdr.n_cwords ∧
      hdr'.root_node = hdr.root_node ∧
      g ≤ g' ∧
      BlastEvalInvGen pin cfg progPtr progBytes vars cwords nodes prog hdr' g'
        atomBases so' aw' hts' lp' i ∧
      ((∀ k < cfg.n_nodes,
          u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * k) = opBConst) →
        g' = g ∧
        ∀ k < i,
          (so'.getD k 0#32).toNat =
            u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * k + 2) % 2) ∧
      (bytes progPtr progBytes ⋆
        bvBlastMemAt h cfg hdr' atomBases so' aw' hts' lp' ⋆ R) ml)
    ?_ ?_
  · intro J hJ
    c0_hstraight
    exact hJ (0, hdr, g, sliceOffs, aigWords, htSlots, litsPool) m
      ⟨Nat.zero_le _, hoom0, hinv0.prog_ptr_eq, rfl, rfl, Aig.extends_rfl g, hinv0,
        fun _ => ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩, hm0⟩
  · rintro J ⟨i, hdr1, g1, so1, aw1, hts1, lp1⟩ ml
      ⟨hi_le, hoom1, hpp1, hnc1, hrt1, hext1, hinv1, hconst1, hml1⟩ ih
    have hi32 : i < 2 ^ 32 := Nat.lt_of_le_of_lt hi_le hok0.nn_lt
    have hml1_hdr := hml1
    rw [bvBlastMemAt_hdr_left] at hml1_hdr
    c0_hstraight
    clear hml1_hdr
    c0_hsplit
    · have hi_lt : i < cfg.n_nodes := by
        rw [hok0.hdr_nn, BitVec.toNat_ofNat] at hc
        have hc' : i % 2 ^ 32 < cfg.n_nodes % 2 ^ 32 := hc
        rw [Nat.mod_eq_of_lt hi32, Nat.mod_eq_of_lt hok0.nn_lt] at hc'
        exact hc'
      clear hc
      have hwb1 : (if pin then h = cfg.work_base else True) := hh_eq
      have hni32 : (BitVec.ofNat 32 i).toNat < cfg.n_nodes := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi32]; exact hi_lt
      c0_hcall hNode
      refine ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr1, g1, atomBases, so1,
        aw1, hts1, lp1, R, hwb1, hni32, hoom1, ?_, hml1, ?_⟩
      · simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi32] using hinv1
      · intro ret hdr2 g2 so2 aw2 hts2 lp2 m2 hok2 haig2 hext2 hpp2 hnc2 hrt2 hret hbc2 hm2
        c0_hstraight
        c0_hsplit
        · have hret_true : ret = true := hc
          clear hc
          obtain ⟨hoom2, hinv2⟩ := hret hret_true
          have hi1_32 : i + 1 < 2 ^ 32 := Nat.lt_of_le_of_lt hi_lt hok0.nn_lt
          have hi_eq32 : BitVec.ofNat 32 i + 1 = BitVec.ofNat 32 (i + 1) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
              show (1 : BitVec 32).toNat = 1 from rfl,
              Nat.mod_eq_of_lt hi32, Nat.mod_eq_of_lt hi1_32]
          c0_hstraight
          rw [hi_eq32]
          refine ih (i + 1, hdr2, g2, so2, aw2, hts2, lp2) m2 (by omega)
            ⟨hi_lt, hoom2, hpp2, hnc2.trans hnc1, hrt2.trans hrt1,
              Aig.extends_trans hext1 hext2, ?_, fun hall => ?_, hm2⟩
          · simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi32] using hinv2
          · obtain ⟨hg1, hprev1⟩ := hconst1 hall
            have hbc_i := hbc2 (by
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi32,
                congrArg BitVec.toNat hnc1]
              exact hall i hi_lt)
            obtain ⟨_, hg2_eq, hso2_eq⟩ := hbc_i
            refine ⟨hg2_eq.trans hg1, fun k hk => ?_⟩
            rw [hso2_eq]
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi32,
              congrArg BitVec.toNat hnc1]
            by_cases hki : k = i
            · subst hki
              rw [list_getD_set_self _ _ _ (by rw [hinv1.ws_ok.so_len]; exact hi_lt),
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega :
                  u32At progBytes (nodesOff cfg.n_vars hdr.n_cwords.toNat + 5 * k + 2) % 2 <
                    2 ^ 32)]
            · rw [list_getD_set_ne (Ne.symm hki)]
              exact hprev1 k (by omega)
        · have hret_false : ret = false := by
            cases ret with
            | true => exact absurd hc (by decide)
            | false => rfl
          exact hQ false hdr2 g2 so2 aw2 hts2 lp2 m2 hok2 haig2 (Aig.extends_trans hext1 hext2)
            (hrt2.trans hrt1) (fun hf => absurd hf Bool.false_ne_true)
            (fun hall =>
              have htrue := hbc2 (by
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi32,
                  congrArg BitVec.toNat hnc1]
                exact hall i hi_lt)
              absurd htrue.1 (by rw [hret_false]; decide))
            hm2
    · have hi_eq : i = cfg.n_nodes := by
        rw [hok0.hdr_nn, BitVec.toNat_ofNat] at hc
        have hc' : ¬ (i % 2 ^ 32 < cfg.n_nodes % 2 ^ 32) := hc
        rw [Nat.mod_eq_of_lt hi32, Nat.mod_eq_of_lt hok0.nn_lt] at hc'
        exact Nat.le_antisymm hi_le (Nat.le_of_not_lt hc')
      clear hc
      subst hi_eq
      c0_hstraight
      exact hQ true hdr1 g1 so1 aw1 hts1 lp1 ml hinv1.ws_ok hinv1.aig_inv hext1 hrt1
        (fun _ => ⟨hoom1, hinv1⟩) (fun hall => ⟨rfl, hconst1 hall⟩) hml1

/-- Unpinned WP soundness proof for `bv_eval_program` against `bvEvalProgramAtSpec`. -/
public theorem bv_eval_program_at_wp (Γ : Env)
    (hNode : Γ.Has "bv_eval_node" bvEvalNodeAtSpec) :
    bvEvalProgramAtSpec.Le (Func.wp Γ bv_eval_program_body) :=
  bv_eval_program_gen_wp false Γ hNode

/-- WP soundness proof for `bv_eval_program` against `bvEvalProgramSpec`. -/
public theorem bv_eval_program_wp (Γ : Env)
    (hNode : Γ.Has "bv_eval_node" bvEvalNodeSpec) :
    bvEvalProgramSpec.Le (Func.wp Γ bv_eval_program_body) :=
  fun xs m Q X h =>
    bv_eval_program_gen_wp true Γ
      (fun xs' m' Q' X' h' => hNode xs' m' Q' X' (bvEvalNodeSpecGenTrue_le_spec xs' m' Q' X' h'))
      xs m Q X (bvEvalProgramSpec_le_genTrue xs m Q X h)

end LeanQbe.T.Examples.Bitblast.Proofs.Driver
