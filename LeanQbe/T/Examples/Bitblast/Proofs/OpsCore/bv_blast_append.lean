/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_append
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
# WP Soundness Proof for `bv_blast_append` (`Proofs.OpsCore.bv_blast_append`)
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

@[local c0_load] private theorem oc0_load_lits_add {R : Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {off k : BitVec 32} {xs : List (BitVec 32)}
    (h : (array (t := i32) a xs ⋆ R) m)
    (hwrap : off.toNat + k.toNat < 2 ^ 32) (hi : off.toNat + k.toNat < xs.length) :
    loadVal m i32 (a + BitVec.setWidth 64 (off + k) * 4) =
      some (xs[off.toNat + k.toNat]'hi) :=
  ops_load_array32_u32_add_mul4 h hwrap hi

@[local c0_store] private theorem oc0_store_lits_add {R : Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {off k : BitVec 32} {xs : List (BitVec 32)} (v : BitVec 32)
    (h : (array (t := i32) a xs ⋆ R) m)
    (hwrap : off.toNat + k.toNat < 2 ^ 32) (hi : off.toNat + k.toNat < xs.length) :
    storeOk m i32 (a + BitVec.setWidth 64 (off + k) * 4) ∧
      (array (t := i32) a (xs.set (off.toNat + k.toNat) v) ⋆ R)
        (storeMem m i32 (a + BitVec.setWidth 64 (off + k) * 4) v) :=
  ops_store_array32_u32_add_mul4 v h hwrap hi

@[local c0_store] private theorem oc0_store_lits_add2 {R : Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {out rw j : BitVec 32} {xs : List (BitVec 32)} (v : BitVec 32)
    (h : (array (t := i32) a xs ⋆ R) m)
    (hwrap1 : out.toNat + rw.toNat < 2 ^ 32)
    (hwrap2 : out.toNat + rw.toNat + j.toNat < 2 ^ 32)
    (hi : out.toNat + rw.toNat + j.toNat < xs.length) :
    storeOk m i32 (a + BitVec.setWidth 64 (out + rw + j) * 4) ∧
      (array (t := i32) a (xs.set (out.toNat + rw.toNat + j.toNat) v) ⋆ R)
        (storeMem m i32 (a + BitVec.setWidth 64 (out + rw + j) * 4) v) :=
  ops_store_array32_u32_add_add_mul4 v h hwrap1 hwrap2 hi

private def appendLoopRInv (rhs_off rw : BitVec 32) (hdr0 : BVHdrState)
    (litsPool0 : List (BitVec 32)) : (BitVec 32 × List (BitVec 32)) → Prop :=
  fun (j, xs) =>
    j.toNat ≤ rw.toNat ∧
    xs.length = litsPool0.length ∧
    (∀ i < hdr0.lits_len.toNat, xs.getD i 0#32 = litsPool0.getD i 0#32) ∧
    (∀ i < j.toNat,
      xs.getD (hdr0.lits_len.toNat + i) 0#32 = litsPool0.getD (rhs_off.toNat + i) 0#32)

private theorem appendLoopRInv_step {rhs_off rw j : BitVec 32} {hdr0 : BVHdrState}
    {litsPool0 xs : List (BitVec 32)}
    (hsR : rhs_off.toNat + rw.toNat ≤ hdr0.lits_len.toNat)
    (hinv : appendLoopRInv rhs_off rw hdr0 litsPool0 (j, xs)) (hj : j.toNat < rw.toNat)
    (hi_out : hdr0.lits_len.toNat + j.toNat < xs.length) :
    (j + 1#32).toNat = j.toNat + 1 ∧
      appendLoopRInv rhs_off rw hdr0 litsPool0
        (j + 1#32, xs.set (hdr0.lits_len.toNat + j.toNat)
          (xs.getD (rhs_off.toNat + j.toNat) 0#32)) := by
  have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
    have := rw.isLt
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hj1, by omega, by simp [hinv.2.1], ?_, ?_⟩
  · intro i hi; rw [list_getD_set_ne (by omega)]; exact hinv.2.2.1 i hi
  · intro i hi
    by_cases hie : i = j.toNat
    · subst hie
      rw [list_getD_set_self xs 0#32 _ hi_out, hinv.2.2.1 (rhs_off.toNat + j.toNat) (by omega)]
    · rw [list_getD_set_ne (by omega)]
      exact hinv.2.2.2 i (by rw [hj1] at hi; omega)

private def appendLoopLInv (lhs_off rhs_off lw rw : BitVec 32) (hdr0 : BVHdrState)
    (litsPool0 : List (BitVec 32)) : (BitVec 32 × List (BitVec 32)) → Prop :=
  fun (j, xs) =>
    j.toNat ≤ lw.toNat ∧
    xs.length = litsPool0.length ∧
    (∀ i < hdr0.lits_len.toNat, xs.getD i 0#32 = litsPool0.getD i 0#32) ∧
    (∀ i < rw.toNat, xs.getD (hdr0.lits_len.toNat + i) 0#32 =
      litsPool0.getD (rhs_off.toNat + i) 0#32) ∧
    (∀ i < j.toNat, xs.getD (hdr0.lits_len.toNat + rw.toNat + i) 0#32 =
      litsPool0.getD (lhs_off.toNat + i) 0#32)

private theorem appendLoopLInv_step {lhs_off rhs_off lw rw j : BitVec 32} {hdr0 : BVHdrState}
    {litsPool0 xs : List (BitVec 32)}
    (hsL : lhs_off.toNat + lw.toNat ≤ hdr0.lits_len.toNat)
    (hinv : appendLoopLInv lhs_off rhs_off lw rw hdr0 litsPool0 (j, xs)) (hj : j.toNat < lw.toNat)
    (hi_out : hdr0.lits_len.toNat + rw.toNat + j.toNat < xs.length) :
    (j + 1#32).toNat = j.toNat + 1 ∧
      appendLoopLInv lhs_off rhs_off lw rw hdr0 litsPool0
        (j + 1#32, xs.set (hdr0.lits_len.toNat + rw.toNat + j.toNat)
          (xs.getD (lhs_off.toNat + j.toNat) 0#32)) := by
  have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
    have := lw.isLt
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hj1, by omega, by simp [hinv.2.1], ?_, ?_, ?_⟩
  · intro i hi; rw [list_getD_set_ne (by omega)]; exact hinv.2.2.1 i hi
  · intro i hi; rw [list_getD_set_ne (by omega)]; exact hinv.2.2.2.1 i hi
  · intro i hi
    by_cases hie : i = j.toNat
    · subst hie
      rw [list_getD_set_self xs 0#32 _ hi_out, hinv.2.2.1 (lhs_off.toNat + j.toNat) (by omega)]
    · rw [list_getD_set_ne (by omega)]
      exact hinv.2.2.2.2 i (by rw [hj1] at hi; omega)

/-- WP soundness proof for `bv_blast_append` against `bvBlastAppendSpec`. -/
public theorem bv_blast_append_wp (Γ : Env)
    (hSliceOk : Γ.Has "bv_slice_ok" bvSliceOkSpec)
    (hLitsAlloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec) :
    ∀ xs m Q X, bvBlastAppendSpec xs m Q X →
      Func.wp Γ bv_blast_append_body xs m Q X := by
  rintro ⟨h, lhs_off, lw, rhs_off, rw, ⟨⟩⟩ m Q X ⟨hdr, litsPool, R, hm, hcap, hQ⟩
  refine wp_join_group
    (fun _ ml => ml = m ∧ ¬ (hdr.oom = 0#32 ∧
      sliceBoundsOk hdr lhs_off lw = true ∧ sliceBoundsOk hdr rhs_off rw = true))
    (fun _ ⟨⟩ ml ⟨hml, hfail⟩ => by
      subst hml
      dsimp only [Blocks.get_here]
      c0_hstraight
      let hdr' : BVHdrState := { hdr with oom := 1#32 }
      have hfr : hdr.BlastFrame hdr' := Modifies.set_oom _ hdr 1#32
      exact hQ 0xFFFFFFFF#32 hdr' litsPool _ hfr rfl rfl (fun _ _ => rfl)
        (fun _ => by simp [hdr']) (fun h0 h1 h2 _ => False.elim (hfail ⟨h0, h1, h2⟩))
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
          · have hsL : sliceBoundsOk hdr lhs_off lw = true := hc
            obtain ⟨hsL_cap, _, hsL_sum⟩ := sliceBoundsOk_sum hsL
            clear hc
            c0_hcall hSliceOk
            · refine ⟨hdr, array (t := i32) hdr.lits_ptr litsPool ⋆ R, ops_sep_assoc_r hm, ?_⟩
              dsimp only [Arg.val]
              c0_hsplit
              · have hsR : sliceBoundsOk hdr rhs_off rw = true := hc
                obtain ⟨_, _, hsR_sum⟩ := sliceBoundsOk_sum hsR
                clear hc
                c0_hstraight
                have htot64 : (BitVec.setWidth 64 lw + BitVec.setWidth 64 rw).toNat =
                    lw.toNat + rw.toNat := by
                  have h1 := lw.isLt; have h2 := rw.isLt
                  simp only [BitVec.toNat_add, BitVec.toNat_setWidth,
                    Nat.mod_eq_of_lt (by omega : lw.toNat < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : rw.toNat < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : lw.toNat + rw.toNat < 2 ^ 64)]
                c0_hsplit
                · have hov : 4294967295 < lw.toNat + rw.toNat := by
                    simpa [BitVec.ult, htot64] using hc
                  c0_hstraight
                  let hdr' : BVHdrState := { hdr with oom := 1#32 }
                  have hfr : hdr.BlastFrame hdr' := Modifies.set_oom _ hdr 1#32
                  exact hQ 0xFFFFFFFF#32 hdr' litsPool _ hfr rfl rfl (fun _ _ => rfl)
                    (fun hne => absurd h0 hne)
                    (fun _ _ _ hroom => False.elim (by have := hdr.lits_cap.isLt; omega))
                    (fun h0' => False.elim (by simp [hdr'] at h0'))
                    (fun _ => ⟨rfl, rfl, rfl⟩) (ops_sep_emp3 hm)
                · have hfit : lw.toNat + rw.toNat < 2 ^ 32 := by
                    have h1 := lw.isLt; have h2 := rw.isLt
                    have hle := hc
                    rw [Nat.mod_eq_of_lt (by omega : lw.toNat + rw.toNat < 2 ^ 64)] at hle
                    have hmax : BitVec.toNat (4294967295 : BitVec 64) = 4294967295 := rfl
                    omega
                  clear hc
                  have htr : BitVec.setWidth 32 (BitVec.setWidth 64 lw + BitVec.setWidth 64 rw) =
                      lw + rw := by
                    apply BitVec.eq_of_toNat_eq
                    simp only [BitVec.toNat_setWidth, htot64, BitVec.toNat_add,
                      Nat.mod_eq_of_lt hfit]
                  c0_hstraight
                  rw [htr]
                  c0_hcall hLitsAlloc
                  · refine ⟨hdr, array (t := i32) hdr.lits_ptr litsPool ⋆ R,
                        ops_sep_assoc_r hm, ?_⟩
                    dsimp only [Arg.val]
                    have hsum32 : (lw + rw).toNat = lw.toNat + rw.toNat := by
                      rw [BitVec.toNat_add, Nat.mod_eq_of_lt hfit]
                    split
                    · next hroom =>
                      intro m1 hm1
                      obtain ⟨_, _, hroom_le⟩ := hroom
                      let hdr1 : BVHdrState := { hdr with lits_len := hdr.lits_len + (lw + rw) }
                      have hroom' : lw.toNat + rw.toNat ≤
                          hdr.lits_cap.toNat - hdr.lits_len.toNat := by
                        simpa [hsum32] using hroom_le
                      have hm1' : (bvHdrMem h hdr1 ⋆
                          array (t := i32) hdr1.lits_ptr litsPool ⋆ R) m1 := ops_sep_assoc_l hm1
                      c0_hstraight
                      c0_hsplit
                      · exfalso; exact hc h0
                      · c0_hstraight
                        have hfr : hdr.BlastFrame hdr1 := Modifies.set_lits_len _ hdr _
                        refine wp_while_record
                          (proj := fun st : BitVec 32 × List (BitVec 32) => (st.1, ⟨⟩))
                          (μ := fun st => rw.toNat - st.1.toNat)
                          (Inv := appendLoopRInv rhs_off rw hdr litsPool)
                          (MemPred := fun st =>
                            bvHdrMem h hdr1 ⋆ array (t := i32) hdr1.lits_ptr st.2)
                          (R := R)
                          (fun J1 hJ1 => by
                            c0_hstraight
                            have hz : (0#32 : BitVec 32).toNat = 0 := rfl
                            exact hJ1 (0#32, litsPool) m1
                              ⟨by omega, rfl, fun _ _ => rfl, fun i hi => by omega⟩ hm1')
                          (fun J1 ⟨j, xs⟩ ml hinv1 hml1 hrec1 => by
                            dsimp only [Blocks.get_here] at *
                            c0_hstraight
                            c0_hsplit
                            · have hlt : j.toNat < rw.toNat := hc
                              have hwr : rhs_off.toNat + j.toNat < 2 ^ 32 := by
                                have := hdr.lits_len.isLt; omega
                              have hir : rhs_off.toNat + j.toNat < xs.length := by
                                have := hinv1.2.1; omega
                              have hwo : hdr.lits_len.toNat + j.toNat < 2 ^ 32 := by
                                have := hdr.lits_cap.isLt; omega
                              have hio : hdr.lits_len.toNat + j.toNat < xs.length := by
                                have := hinv1.2.1; omega
                              have hml1' : (array (t := i32) hdr1.lits_ptr xs ⋆
                                  (bvHdrMem h hdr1 ⋆ R)) ml := ops_sep_swap12_r hml1
                              c0_hstraight
                              rw [ops_setWidth64_add_u32 hwo, ops_list_getElem_eq_getD xs 0#32 _
                                (ops_setWidth64_add_u32 hwr)] at hm
                              obtain ⟨hj1, hinv1'⟩ :=
                                appendLoopRInv_step hsR_sum hinv1 hlt hio
                              exact hrec1 (j + 1#32, _) _ (by rw [hj1]; omega) hinv1'
                                (ops_sep_swap12_l hm)
                            · have hge : rw.toNat ≤ j.toNat := by bv_omega
                              have heq : j.toNat = rw.toNat := by have := hinv1.1; omega
                              clear hc
                              refine wp_while_record
                                (proj := fun st : BitVec 32 × List (BitVec 32) => (st.1, ⟨⟩))
                                (μ := fun st => lw.toNat - st.1.toNat)
                                (Inv := appendLoopLInv lhs_off rhs_off lw rw hdr litsPool)
                                (MemPred := fun st =>
                                  bvHdrMem h hdr1 ⋆ array (t := i32) hdr1.lits_ptr st.2)
                                (R := R)
                                (fun J2 hJ2 => by
                                  c0_hstraight
                                  have hz : (0#32 : BitVec 32).toNat = 0 := rfl
                                  refine hJ2 (0#32, xs) ml
                                    ⟨by omega, hinv1.2.1, hinv1.2.2.1, ?_, fun i hi => by omega⟩
                                    hml1
                                  intro i hi; exact hinv1.2.2.2 i (heq ▸ hi))
                                (fun J2 ⟨k, xs2⟩ ml2 hinv2 hml2 hrec2 => by
                                  dsimp only [Blocks.get_here] at *
                                  c0_hstraight
                                  c0_hsplit
                                  · have hlt2 : k.toNat < lw.toNat := hc
                                    have hwl : lhs_off.toNat + k.toNat < 2 ^ 32 := by
                                      have := hdr.lits_len.isLt; omega
                                    have hil : lhs_off.toNat + k.toNat < xs2.length := by
                                      have := hinv2.2.1; omega
                                    have hwrw : hdr.lits_len.toNat + rw.toNat < 2 ^ 32 := by
                                      have := hdr.lits_cap.isLt; omega
                                    have hwo2 :
                                        hdr.lits_len.toNat + rw.toNat + k.toNat < 2 ^ 32 := by
                                      have := hdr.lits_cap.isLt; omega
                                    have hio2 :
                                        hdr.lits_len.toNat + rw.toNat + k.toNat < xs2.length := by
                                      have := hinv2.2.1; omega
                                    have hml2' : (array (t := i32) hdr1.lits_ptr xs2 ⋆
                                        (bvHdrMem h hdr1 ⋆ R)) ml2 :=
                                      ops_sep_swap12_r hml2
                                    c0_hstraight
                                    rw [ops_setWidth64_add3_u32 hwrw hwo2,
                                      ops_list_getElem_eq_getD xs2 0#32 _
                                        (ops_setWidth64_add_u32 hwl)] at hm
                                    obtain ⟨hk1, hinv2'⟩ :=
                                      appendLoopLInv_step hsL_sum hinv2 hlt2 hio2
                                    exact hrec2 (k + 1#32, _) _ (by rw [hk1]; omega) hinv2'
                                      (ops_sep_swap12_l hm)
                                  · have hge2 : lw.toNat ≤ k.toNat := by bv_omega
                                    have heq2 : k.toNat = lw.toNat := by have := hinv2.1; omega
                                    c0_hstraight
                                    refine hQ hdr.lits_len hdr1 xs2 ml2 hfr rfl hinv2.2.1
                                      hinv2.2.2.1 (fun hne => absurd h0 hne) (fun _ _ _ _ => h0) ?_
                                      (fun hne => absurd h0 hne) hml2
                                    intro _
                                    refine ⟨h0, hsL, hsR, hroom', rfl, rfl, hsum32,
                                      hinv2.2.2.2.1, fun i hi => ?_⟩
                                    exact hinv2.2.2.2.2 i (heq2 ▸ hi)))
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
                          (fun _ _ _ hr => False.elim (hnroom ⟨h0, hsL_cap, by omega⟩))
                          (fun h0' => absurd h0' (by rw [hoom1]; decide))
                          (fun _ => ⟨rfl, rfl, rfl⟩) (ops_sep_assoc_l hm1)
                      · exfalso; simp [h0] at hc
              · exact hJ () m ⟨rfl, fun ⟨_, _, hs⟩ => by simp [hs] at hc⟩
          · exact hJ () m ⟨rfl, fun ⟨_, hs, _⟩ => by simp [hs] at hc⟩)

end LeanQbe.T.Examples.Bitblast.Proofs.OpsCore
