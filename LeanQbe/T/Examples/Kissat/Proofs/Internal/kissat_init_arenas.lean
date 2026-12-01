/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_arenas
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_ptrs
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_init_arenas` (`Proofs.Internal.kissat_init_arenas`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Internal

/-- Post-`kissat_init_ptrs` header field update performed by `kissat_init_arenas`. -/
@[expose] public def arenasTailUpd (hd1 : FullHdr) (avail_dyn : Nat) : FullHdr :=
  let ap := fullInitAp avail_dyn; let rp := fullInitRp avail_dyn; let wp_c := fullInitWp avail_dyn
  let p_wstk := hd1.arena + BitVec.ofNat 64 (8 * ap)
  let p_del := p_wstk + BitVec.ofNat 64 (8 * wp_c)
  let p_red := p_del + hd1.delayed_cap * 12#64
  let p_ext := p_red + BitVec.ofNat 64 (8 * rp)
  let p_scr := p_ext + (hd1.extend_cap <<< (2 : Nat))
  { hd1 with
    watch_stk := p_wstk, delayed := p_del, red_refs := p_red, extend_stk := p_ext,
    scratch_buf := p_scr, arena_cap := BitVec.ofNat 64 (2 * ap),
    wcap := BitVec.ofNat 64 (2 * wp_c), red_cap := BitVec.ofNat 64 (2 * rp) }

/-- Tail-array WP soundness proof for `kissat_init_arenas` (owns only `hp + 32 .. hp + 1152`). -/
public theorem kissat_init_arenas_wp_gen (Γ : Env) (hd0 : FullHdr)
    (P1 : FullHdr → Prop) (hp hdr_addr max_v avail_dyn : BitVec 64)
    (m : Mem 64) (R : Mem 64 → Prop) (Q : Post []) (X : XPost)
    (hPtrsCall : ∀ m0 Q0 X0,
      (array64 (hp + 32) (hdrWords140 hd0) ⋆ R) m0 →
      (∀ (hd1 : FullHdr) m1,
        P1 hd1 → hd1.delayed_cap = hd0.delayed_cap → hd1.extend_cap = hd0.extend_cap →
        (array64 (hp + 32) (hdrWords140 hd1) ⋆ R) m1 → Q0 () m1) →
      Γ "kissat_init_ptrs" [i64, i64, i64] [] (hp, hdr_addr, max_v, ()) m0 Q0 X0)
    (hmx : max_v.toNat < 2 * dimacsBound)
    (hdel : hd0.delayed_cap.toNat < dimacsBound)
    (hext : hd0.extend_cap.toNat < dimacsBound)
    (hm : (array64 (hp + 32) (hdrWords140 hd0) ⋆ R) m)
    (hQ : ∀ (hd1 : FullHdr) m',
      P1 hd1 → hd1.delayed_cap = hd0.delayed_cap → hd1.extend_cap = hd0.extend_cap →
      (array64 (hp + 32) (hdrWords140 (arenasTailUpd hd1 avail_dyn.toNat)) ⋆ R) m' → Q () m') :
    Func.wp Γ kissat_init_arenas_body (hp, hdr_addr, max_v, avail_dyn, ()) m Q X := by
  have hmx' := hmx; have hdel' := hdel; have hext' := hext
  unfold dimacsBound at hmx' hdel' hext'
  obtain ⟨ws0, hws0⟩ : ∃ ws0, ws0 = hdrWords140 hd0 := ⟨_, rfl⟩
  have hws0_len : ws0.length = 140 := by rw [hws0, hdrWords140_len]
  rw [← hws0] at hm
  let ap := fullInitAp avail_dyn.toNat; let rp := fullInitRp avail_dyn.toNat
  let wp_c := fullInitWp avail_dyn.toNat
  have hap_lt : ap ≤ 134217727 := by dsimp [ap]; unfold fullInitAp; omega
  have hrp_lt : rp ≤ 22369622 := by dsimp [rp]; unfold fullInitRp; omega
  have hwp_lt : wp_c ≤ 134217727 := by dsimp [wp_c]; unfold fullInitWp; omega
  have hap_rp := fullInitAp_add_rp_le avail_dyn.toNat
  have hus3 : (avail_dyn >>> OfNat.ofNat 3 : BitVec 64) = BitVec.ofNat 64 (avail_dyn.toNat / 8) :=
    bv64_ushr_eq 3 avail_dyn
  have hap3 : BitVec.ofNat 64 (avail_dyn.toNat / 8) * 3 =
      BitVec.ofNat 64 ((avail_dyn.toNat / 8) * 3) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]
  have hap_div : BitVec.ofNat 64 ((avail_dyn.toNat / 8) * 3) / 5 =
      BitVec.ofNat 64 (((avail_dyn.toNat / 8) * 3) / 5) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_udiv, Nat.mod_eq_of_lt (by omega : (avail_dyn.toNat / 8) * 3 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ((avail_dyn.toNat / 8) * 3) / 5 < 2 ^ 64)]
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
        have hsub_wp :
            BitVec.ofNat 64 (avail_dyn.toNat / 8) - BitVec.ofNat 64 ap - BitVec.ofNat 64 rp =
            BitVec.ofNat 64 (avail_dyn.toNat / 8 - ap - rp) := by
          apply BitVec.eq_of_toNat_eq; bv_omega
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
                  c0_hcall (fun Q0 => hPtrsCall mw Q0 X (hws0 ▸ hm))
                  intro hd1 m0 hp1 hdel1 hext1 hm0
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
                  obtain ⟨ws1, hws1⟩ : ∃ ws1, ws1 = hdrWords140 hd1 := ⟨_, rfl⟩
                  have hws1_len : ws1.length = 140 := by rw [hws1, hdrWords140_len]
                  rw [← hws1] at hm0
                  have hws0_52 : ws0[52] = hd1.delayed_cap := by
                    rw [hdel1]; simp only [hws0, hdrWords140, hdrChunkA, hdrChunkB, hdrChunkC,
                      hdrChunkD]; rfl
                  have hws0_109 : ws0[109] = hd1.extend_cap := by
                    rw [hext1]; simp only [hws0, hdrWords140, hdrChunkA, hdrChunkB, hdrChunkC,
                      hdrChunkD]; rfl
                  sym =>
                    fsteps
                    ftactic => (
                      rename_i m_out pk_out pk_h_out hpk_out hm_out
                      refine hQ hd1 m_out hp1 hdel1 hext1 ?_
                      have heq : pk_out = hdrWords140 (arenasTailUpd hd1 avail_dyn.toNat) := by
                        rw_pk_sets
                        simp only [hws0_52, hws0_109, hws1, hs3a, hs3w, hs3r, hs1a, hs1w, hs1r]
                        rfl
                      rw [← heq]
                      exact hm_out)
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

/-- WP soundness proof for `kissat_init_arenas`. -/
public theorem kissat_init_arenas_wp (Γ : Env)
    (hPtrs : Γ.Has "kissat_init_ptrs" kissatInitPtrsSpec) :
    ∀ a m Q X, kissatInitArenasSpec a m Q X → Func.wp Γ kissat_init_arenas_body a m Q X := by
  rintro ⟨hp, hdr_addr, max_v, adyn, ⟨⟩⟩ m Q X ⟨hd, R, hmx, hdel, hext, hm, hQ⟩
  rw [hdrAt_eq_dimacs_array64] at hm
  refine kissat_init_arenas_wp_gen Γ hd (fun hd1 => hd1 = initPtrsUpd hd hdr_addr max_v.toNat)
    hp hdr_addr max_v adyn m (Eq (hd.d.At hp) ⋆ R) Q X
    (fun m0 Q0 X0 hm0 hQ0 => ?_) hmx hdel hext (by framecalc)
    fun hd1 m' hp1 _ _ hm' => ?_
  · refine hPtrs (hp, hdr_addr, max_v, ()) m0 Q0 X0
      ⟨hd, R, hmx, by rw [hdrAt_eq_dimacs_array64]; framecalc, fun m1 hm1 => ?_⟩
    have hd1d : (initPtrsUpd hd hdr_addr max_v.toNat).d = hd.d := by
      set_option maxRecDepth 4096 in rfl
    rw [hdrAt_eq_dimacs_array64, hd1d] at hm1
    exact hQ0 (initPtrsUpd hd hdr_addr max_v.toNat) m1 rfl
      (by set_option maxRecDepth 4096 in rfl) (by set_option maxRecDepth 4096 in rfl)
      (by framecalc)
  · subst hp1
    refine hQ m' ?_
    have hinit : arenasTailUpd (initPtrsUpd hd hdr_addr max_v.toNat) adyn.toNat =
        initArenasUpd hd hdr_addr max_v.toNat adyn.toNat := by
      set_option maxRecDepth 4096 in rfl
    have hd2d : (initArenasUpd hd hdr_addr max_v.toNat adyn.toNat).d = hd.d := by
      set_option maxRecDepth 4096 in rfl
    rw [hinit] at hm'
    rw [hdrAt_eq_dimacs_array64, hd2d]
    framecalc

end LeanQbe.T.Examples.Kissat.Proofs.Internal