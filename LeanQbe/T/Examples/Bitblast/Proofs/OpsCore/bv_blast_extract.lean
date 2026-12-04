/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_extract
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_slice_ok
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Examples.Bitblast.Src.OpsCore
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsCoreHelpers
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `bv_blast_extract` (`Proofs.OpsCore.bv_blast_extract`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsCore

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsCore
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src.OpsCore

@[local c0_store] private theorem oc0_store_lits_add {R : Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {off k : BitVec 32} {xs : List (BitVec 32)} (v : BitVec 32)
    (h : (array (t := i32) a xs ⋆ R) m)
    (hwrap : off.toNat + k.toNat < 2 ^ 32) (hi : off.toNat + k.toNat < xs.length) :
    storeOk m i32 (a + BitVec.setWidth 64 (off + k) * 4) ∧
      (array (t := i32) a (xs.set (off.toNat + k.toNat) v) ⋆ R)
        (storeMem m i32 (a + BitVec.setWidth 64 (off + k) * 4) v) :=
  ops_store_array32_u32_add_mul4 v h hwrap hi

@[local c0_load] private theorem oc0_load_lits_ext {R : Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {off : BitVec 32} {pos : BitVec 64} {xs : List (BitVec 32)}
    (h : (array (t := i32) a xs ⋆ R) m)
    (hpos : pos.toNat < 2 ^ 32) (hwrap : off.toNat + pos.toNat < 2 ^ 32)
    (hi : off.toNat + pos.toNat < xs.length) :
    loadVal m i32 (a + BitVec.setWidth 64 (off + BitVec.setWidth 32 pos) * 4) =
      some (xs[off.toNat + pos.toNat]'hi) :=
  ops_load_array32_u32_ext_mul4 h hpos hwrap hi

private def extractLoopInv (a_off aw start len : BitVec 32) (hdr0 : BVHdrState)
    (litsPool0 : List (BitVec 32)) : (BitVec 32 × List (BitVec 32)) → Prop :=
  fun (j, xs) =>
    j.toNat ≤ len.toNat ∧
    xs.length = litsPool0.length ∧
    (∀ i < hdr0.lits_len.toNat, xs.getD i 0#32 = litsPool0.getD i 0#32) ∧
    (∀ i < j.toNat, xs.getD (hdr0.lits_len.toNat + i) 0#32 =
      if start.toNat + i < aw.toNat then
        litsPool0.getD (a_off.toNat + (start.toNat + i)) 0#32
      else 0#32)

private theorem extractLoopInv_step {a_off aw start len j : BitVec 32} {hdr0 : BVHdrState}
    {litsPool0 xs : List (BitVec 32)}
    (hinv : extractLoopInv a_off aw start len hdr0 litsPool0 (j, xs)) (hj : j.toNat < len.toNat)
    (hi_out : hdr0.lits_len.toNat + j.toNat < xs.length) :
    let v := if start.toNat + j.toNat < aw.toNat then
        litsPool0.getD (a_off.toNat + (start.toNat + j.toNat)) 0#32 else 0#32
    (j + 1#32).toNat = j.toNat + 1 ∧
      extractLoopInv a_off aw start len hdr0 litsPool0
        (j + 1#32, xs.set (hdr0.lits_len.toNat + j.toNat) v) := by
  have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
    have := len.isLt
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hj1, by omega, by simp [hinv.2.1], ?_, ?_⟩
  · intro i hi; rw [list_getD_set_ne (by omega)]; exact hinv.2.2.1 i hi
  · intro i hi
    by_cases hie : i = j.toNat
    · subst hie; rw [list_getD_set_self xs 0#32 _ hi_out]
    · rw [list_getD_set_ne (by omega)]
      exact hinv.2.2.2 i (by rw [hj1] at hi; omega)

/-- WP soundness proof for `bv_blast_extract` against `bvBlastExtractSpec`. -/
public theorem bv_blast_extract_wp (Γ : Env)
    (hSliceOk : Γ.Has "bv_slice_ok" bvSliceOkSpec)
    (hLitsAlloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec) :
    ∀ xs m Q X, bvBlastExtractSpec xs m Q X →
      Func.wp Γ bv_blast_extract_body xs m Q X := by
  rintro ⟨h, a_off, aw, start, len, ⟨⟩⟩ m Q X ⟨hdr, litsPool, R, hm, hcap, hQ⟩
  refine wp_join_group
    (fun _ ml => ml = m ∧ ¬ (hdr.oom = 0#32 ∧ sliceBoundsOk hdr a_off aw = true))
    (fun _ ⟨⟩ ml ⟨hml, hfail⟩ => by
      subst hml
      dsimp only [Blocks.get_here]
      c0_hstraight
      let hdr' : BVHdrState := { hdr with oom := 1#32 }
      have hfr : hdr.BlastFrame hdr' := Modifies.set_oom _ hdr 1#32
      exact hQ 0xFFFFFFFF#32 hdr' litsPool _ hfr rfl rfl (fun _ _ => rfl)
        (fun _ => by simp [hdr'])
        (fun h0 hex _ => False.elim (hfail ⟨h0, (Bool.and_eq_true _ _ ▸ hex).1⟩))
        (fun h0 => False.elim (by simp [hdr'] at h0)) (fun _ => ⟨rfl, rfl, rfl⟩) (ops_sep_emp3 hm))
    (fun J hJ => by
      c0_hstraight
      c0_hsplit
      · exact hJ () m ⟨rfl, fun ⟨h0, _⟩ => hc h0⟩
      · have h0 : hdr.oom = 0#32 := by bv_omega
        clear hc
        c0_hcall hSliceOk
        · refine ⟨hdr, array (t := i32) hdr.lits_ptr litsPool ⋆ R, ops_sep_assoc_r hm, ?_⟩
          dsimp only [Arg.val]
          c0_hsplit
          · have hsok : sliceBoundsOk hdr a_off aw = true := hc
            obtain ⟨hs_cap, _, hs_sum⟩ := sliceBoundsOk_sum hsok
            clear hc
            refine wp_join_group
              (fun _ ml => ml = m ∧ extractValidOk hdr a_off aw len = true)
              (fun _ ⟨⟩ ml ⟨hml, hext⟩ => by
                subst hml
                dsimp only [Blocks.get_here]
                c0_hcall hLitsAlloc
                · refine ⟨hdr, array (t := i32) hdr.lits_ptr litsPool ⋆ R,
                      ops_sep_assoc_r hm, ?_⟩
                  dsimp only [Arg.val]
                  split
                  · next hroom =>
                    intro m1 hm1
                    obtain ⟨_, _, hroom'⟩ := hroom
                    let hdr1 : BVHdrState := { hdr with lits_len := hdr.lits_len + len }
                    have hm1' : (bvHdrMem h hdr1 ⋆
                        array (t := i32) hdr1.lits_ptr litsPool ⋆ R) m1 := ops_sep_assoc_l hm1
                    c0_hstraight
                    c0_hsplit
                    · exfalso; exact hc h0
                    · c0_hstraight
                      have hfr : hdr.BlastFrame hdr1 := Modifies.set_lits_len _ hdr _
                      refine wp_while_record
                        (proj := fun st : BitVec 32 × List (BitVec 32) => (st.1, ⟨⟩))
                        (μ := fun st => len.toNat - st.1.toNat)
                        (Inv := extractLoopInv a_off aw start len hdr litsPool)
                        (MemPred := fun st =>
                          bvHdrMem h hdr1 ⋆ array (t := i32) hdr1.lits_ptr st.2)
                        (R := R)
                        (fun Jw hJw => by
                          c0_hstraight
                          have hz : (0#32 : BitVec 32).toNat = 0 := rfl
                          exact hJw (0#32, litsPool) m1
                            ⟨by omega, rfl, fun _ _ => rfl, fun i hi => by omega⟩ hm1')
                        (fun Jw ⟨j, xs⟩ ml2 hinv hml hrec => by
                          dsimp only [Blocks.get_here] at *
                          c0_hstraight
                          c0_hsplit
                          · have hlt : j.toNat < len.toNat := hc
                            clear hc
                            have hwrap_o : hdr.lits_len.toNat + j.toNat < 2 ^ 32 := by
                              have := hdr.lits_cap.isLt; omega
                            have hi_o : hdr.lits_len.toNat + j.toNat < xs.length := by
                              have := hinv.2.1; omega
                            have hpos_v :
                                (BitVec.setWidth 64 start + BitVec.setWidth 64 j).toNat =
                                start.toNat + j.toNat := by
                              have h1 := start.isLt; have h2 := j.isLt
                              simp only [BitVec.toNat_add, BitVec.toNat_setWidth,
                                Nat.mod_eq_of_lt (by omega : start.toNat < 2 ^ 64),
                                Nat.mod_eq_of_lt (by omega : j.toNat < 2 ^ 64),
                                Nat.mod_eq_of_lt (by omega : start.toNat + j.toNat < 2 ^ 64)]
                            c0_hstraight
                            let vj : BitVec 32 := if start.toNat + j.toNat < aw.toNat then
                                litsPool.getD (a_off.toNat + (start.toNat + j.toNat)) 0#32
                              else 0#32
                            let xs' := xs.set (hdr.lits_len.toNat + j.toNat) vj
                            refine wp_join_group (fun _ ml' =>
                                (bvHdrMem h hdr1 ⋆ array (t := i32) hdr1.lits_ptr xs' ⋆ R) ml')
                              (fun _ ⟨⟩ ml' hm' => by
                                dsimp only [Blocks.get_here]
                                c0_hstraight
                                obtain ⟨hj1, hinv'⟩ := extractLoopInv_step hinv hlt hi_o
                                exact hrec (j + 1#32, xs') ml' (by rw [hj1]; omega) hinv' hm')
                              (fun Js1 hJs1 => by
                                c0_hstraight
                                c0_hsplit
                                · have hlt_aw : start.toNat + j.toNat < aw.toNat := by
                                    rw [← hpos_v]; exact hc
                                  have hpos32 : (BitVec.setWidth 64 start +
                                      BitVec.setWidth 64 j).toNat < 2 ^ 32 := by
                                    have := aw.isLt; omega
                                  have hwa : a_off.toNat + (BitVec.setWidth 64 start +
                                      BitVec.setWidth 64 j).toNat < 2 ^ 32 := by
                                    have := hdr.lits_len.isLt; omega
                                  have hia : a_off.toNat + (BitVec.setWidth 64 start +
                                      BitVec.setWidth 64 j).toNat < xs.length := by
                                    have := hinv.2.1; omega
                                  have hml' : (array (t := i32) hdr1.lits_ptr xs ⋆
                                      (bvHdrMem h hdr1 ⋆ R)) ml2 := ops_sep_swap12_r hml
                                  c0_hstraight
                                  rw [ops_setWidth64_add_u32 hwrap_o,
                                    ops_list_getElem_eq_getD xs 0#32 _
                                      (by rw [ops_setWidth64_ext_u32 hpos32 hwa, hpos_v])] at hm
                                  have hget_vj : xs.getD (a_off.toNat +
                                      (start.toNat + j.toNat)) 0#32 = vj := by
                                    have hidx_lt : a_off.toNat + (start.toNat + j.toNat) <
                                        hdr.lits_len.toNat := by omega
                                    rw [hinv.2.2.1 _ hidx_lt]
                                    simp [vj, hlt_aw]
                                  rw [hget_vj] at hm
                                  exact hJs1 () _ (ops_sep_swap12_l hm)
                                · have hge_aw : ¬ start.toNat + j.toNat < aw.toNat := by
                                    rw [← hpos_v]; exact hc
                                  have hml' : (array (t := i32) hdr1.lits_ptr xs ⋆
                                      (bvHdrMem h hdr1 ⋆ R)) ml2 := ops_sep_swap12_r hml
                                  c0_hstraight
                                  have hveq : (0 : BitVec 32) = vj := by simp [vj, hge_aw]
                                  rw [ops_setWidth64_add_u32 hwrap_o, hveq] at hm
                                  exact hJs1 () _ (ops_sep_swap12_l hm))
                          · have hge : len.toNat ≤ j.toNat := by bv_omega
                            have heq : j.toNat = len.toNat := by have := hinv.1; omega
                            c0_hstraight
                            refine hQ hdr.lits_len hdr1 xs ml2 hfr rfl hinv.2.1 hinv.2.2.1
                              (fun hne => absurd h0 hne) (fun _ _ _ => h0) ?_
                              (fun hne => absurd h0 hne) hml
                            intro _
                            refine ⟨h0, hext, hroom', rfl, rfl, fun k hk => ?_⟩
                            exact hinv.2.2.2 k (heq ▸ hk))
                  · next hnroom =>
                    intro m1 hm1
                    let hdr1 : BVHdrState :=
                      { hdr with oom := if hdr.oom ≠ 0#32 then hdr.oom else 1#32 }
                    have hoom1 : hdr1.oom = 1#32 := by simp [hdr1, h0]
                    have hfr1 : hdr.BlastFrame hdr1 := Modifies.set_oom _ hdr _
                    c0_hstraight
                    c0_hsplit
                    · c0_hstraight
                      exact hQ 0xFFFFFFFF#32 hdr1 litsPool m1 hfr1 rfl rfl (fun _ _ => rfl)
                        (fun hne => absurd h0 hne)
                        (fun _ _ hr => False.elim (hnroom ⟨h0, hs_cap, hr⟩))
                        (fun h0' => absurd h0' (by rw [hoom1]; decide))
                        (fun _ => ⟨rfl, rfl, rfl⟩) (ops_sep_assoc_l hm1)
                    · exfalso; simp [h0] at hc)
              (fun J2 hJ2 => by
                c0_hstraight
                c0_hsplit
                · have hlen_pos : 0 < len.toNat := by bv_omega
                  clear hc
                  c0_hstraight
                  c0_hsplit
                  · c0_hstraight
                    let hdr' : BVHdrState := { hdr with oom := 1#32 }
                    have hfr : hdr.BlastFrame hdr' := Modifies.set_oom _ hdr 1#32
                    have hne_ex : extractValidOk hdr a_off aw len = false := by
                      simp only [extractValidOk, hsok, Bool.true_and, decide_eq_false_iff_not]
                      intro hcon; exact hcon hlen_pos hc
                    exact hQ 0xFFFFFFFF#32 hdr' litsPool _ hfr rfl rfl (fun _ _ => rfl)
                      (fun hne => absurd h0 hne) (fun _ hex _ => by rw [hne_ex] at hex; cases hex)
                      (fun h0' => False.elim (by simp [hdr'] at h0'))
                      (fun _ => ⟨rfl, rfl, rfl⟩) (ops_sep_emp3 hm)
                  · c0_hstraight
                    have hext : extractValidOk hdr a_off aw len = true := by
                      simp only [extractValidOk, hsok, Bool.true_and, decide_eq_true_eq]
                      exact fun _ => hc
                    exact hJ2 () m ⟨rfl, hext⟩
                · c0_hstraight
                  have hext : extractValidOk hdr a_off aw len = true := by
                    simp only [extractValidOk, hsok, Bool.true_and, decide_eq_true_eq]
                    intro hpos; exfalso; exact hc (by bv_omega)
                  exact hJ2 () m ⟨rfl, hext⟩)
          · exact hJ () m ⟨rfl, fun ⟨_, hs⟩ => by simp [hs] at hc⟩)

end LeanQbe.T.Examples.Bitblast.Proofs.OpsCore
