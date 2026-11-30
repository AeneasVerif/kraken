/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_arenas
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_ptrs
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_init_arenas` (`Proofs.Internal.kissat_init_arenas`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal
open scoped LeanQbe.T.FC

/-- WP soundness proof for `kissat_init_arenas`. -/
public theorem kissat_init_arenas_wp (Γ : Env)
    (hPtrs : Γ.Has "kissat_init_ptrs" kissatInitPtrsSpec) :
    ∀ a m Q X, kissatInitArenasSpec a m Q X → Func.wp Γ kissat_init_arenas_body a m Q X := by
  rintro ⟨hp, hdr_addr, max_v, adyn, ⟨⟩⟩ m Q X ⟨hd, R, hmx, hdel, hext, hm, hQ⟩
  have hmx' := hmx; have hdel' := hdel; have hext' := hext
  unfold dimacsBound at hmx' hdel' hext'
  let ap := fullInitAp adyn.toNat; let rp := fullInitRp adyn.toNat
  let wp_c := fullInitWp adyn.toNat
  have hap_lt : ap ≤ 134217727 := by dsimp [ap]; unfold fullInitAp; omega
  have hrp_lt : rp ≤ 22369622 := by dsimp [rp]; unfold fullInitRp; omega
  have hwp_lt : wp_c ≤ 134217727 := by dsimp [wp_c]; unfold fullInitWp; omega
  have hap_rp := fullInitAp_add_rp_le adyn.toNat
  have hus3 : (adyn >>> OfNat.ofNat 3 : BitVec 64) = BitVec.ofNat 64 (adyn.toNat / 8) :=
    bv64_ushr_eq 3 adyn
  have hap3 : BitVec.ofNat 64 (adyn.toNat / 8) * 3 = BitVec.ofNat 64 ((adyn.toNat / 8) * 3) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]
  have hap_div : BitVec.ofNat 64 ((adyn.toNat / 8) * 3) / 5 =
      BitVec.ofNat 64 (((adyn.toNat / 8) * 3) / 5) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_udiv, Nat.mod_eq_of_lt (by omega : (adyn.toNat / 8) * 3 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ((adyn.toNat / 8) * 3) / 5 < 2 ^ 64)]
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [hus3, hap3, hap_div]
      refine wp_join_group (ts := [i64])
        (fun (ap_v, ()) ma => ap_v = BitVec.ofNat 64 ap ∧ ma = m) ?_ ?_
      · rintro _ ⟨ap_v, ⟨⟩⟩ ma ⟨rfl, rfl⟩
        have hrp_div : (BitVec.ofNat 64 ap + 5) / 6 = BitVec.ofNat 64 rp := by
          apply BitVec.eq_of_toNat_eq
          simp [rp, fullInitRp, ap, BitVec.toNat_udiv, BitVec.toNat_add,
            Nat.mod_eq_of_lt (by omega : ap + 5 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : (ap + 5) / 6 < 2 ^ 64)]
        have hsub_wp : BitVec.ofNat 64 (adyn.toNat / 8) - BitVec.ofNat 64 ap - BitVec.ofNat 64 rp =
            BitVec.ofNat 64 (adyn.toNat / 8 - ap - rp) := by apply BitVec.eq_of_toNat_eq; bv_omega
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          ftactic =>
            rw [hrp_div, hsub_wp]
            refine wp_join_group (ts := [i64])
              (fun (wp_v, ()) mw => wp_v = BitVec.ofNat 64 wp_c ∧ mw = ma) ?_ ?_
            · rintro _ ⟨wp_v, ⟨⟩⟩ mw ⟨rfl, rfl⟩
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                ftactic =>
                  c0_hcall hPtrs
                  refine ⟨hd, R, hmx, hm, fun m0 hm0 => ?_⟩
                  let hd1 := initPtrsUpd hd hdr_addr max_v.toNat
                  have hshl (k n : Nat) (hn : 2 ^ k * n < 2 ^ 64) (hn0 : n < 2 ^ 64) :
                      (BitVec.ofNat 64 n <<< k : BitVec 64) = BitVec.ofNat 64 (2 ^ k * n) := by
                    rw [bv64_shl_eq k (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn0]; exact hn),
                      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn0]
                  have hs3a := hshl 3 ap (by omega) (by omega)
                  have hs3w := hshl 3 wp_c (by omega) (by omega)
                  have hs3r := hshl 3 rp (by omega) (by omega)
                  have hs1a := hshl 1 ap (by omega) (by omega)
                  have hs1w := hshl 1 wp_c (by omega) (by omega)
                  have hs1r := hshl 1 rp (by omega) (by omega)
                  set_option maxRecDepth 4096 in
                  have hmul12 : hd1.delayed_cap * 12#64 = hd.delayed_cap * 12#64 := rfl
                  set_option maxRecDepth 4096 in
                  have hext2 : hd1.extend_cap <<< (2 : Nat) = hd.extend_cap <<< (2 : Nat) := rfl
                  set_option maxRecDepth 4096 in
                  sym =>
                    fsteps
                    ftactic =>
                      simp only [hs3a, hs3w, hs3r, hs1a, hs1w, hs1r, hmul12, hext2] at *
                      first | exact ‹_› | framecalc
            · intro _ hJw
              sym =>
                fsteps
                · ftactic =>
                    exact ⟨bv64_min_cap_gt (by decide) (by omega)
                      ‹(134217727#64 : BitVec 64).toNat < _›, rfl⟩
                · ftactic =>
                    exact ⟨bv64_min_cap_le (by decide) (by omega)
                      ‹¬ (134217727#64 : BitVec 64).toNat < _›, rfl⟩
      · intro _ hJa
        sym =>
          fsteps
          · ftactic =>
              exact ⟨bv64_min_cap_gt (by decide) (by omega)
                ‹(134217727#64 : BitVec 64).toNat < _›, rfl⟩
          · ftactic =>
              exact ⟨bv64_min_cap_le (by decide) (by omega)
                ‹¬ (134217727#64 : BitVec 64).toNat < _›, rfl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Internal