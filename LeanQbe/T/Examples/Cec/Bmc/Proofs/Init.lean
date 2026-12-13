/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Cec.Bmc.Src.Module
public import LeanQbe.T.Examples.Cec.Bmc.Spec.Stages
public import LeanQbe.T.Examples.Cec.Witness.Spec.Stages
public import LeanQbe.T.Examples.Cec.Bmc.Proofs.Common
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proofs for `bmc_init` and `bmc_setup` (`Cec/Bmc/Proofs/Init.lean`)

Proves `bmc_init_wp` and `bmc_setup_wp` (`set_option framecalc.check true`, `<= std3`). The
`bmc_setup` success postcondition is discharged by `bmc_setup_post` (separate declaration to stay
within the per-declaration heartbeat budget); the arena tail is carved by `bmc_carve`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.compactSteps true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.Bmc.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Spec (align8Nat)
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs
open LeanQbe.T.Examples.Cec.Bmc.Spec
open LeanQbe.T.Examples.Cec.Bmc.Src.Bmc
open LeanQbe.T.Examples.Cec.Ref (cecMaxOut cecMaxNodes)

/-! ## 1. Arithmetic Helpers -/

private theorem bi_fitN_of_guard {wp need cap L g o : Nat}
    (hNeed : need ≤ cap) (hNw : wp + cap < 2 ^ 64)
    (hFit : 48 + 4 * L + 4 * L + (20 + 8 * g + 8 * o) ≤
      (2 ^ 64 - (wp + need) + (wp + cap)) % 2 ^ 64) :
    48 + 8 * L + (20 + 8 * g + 8 * o) ≤ cap - need := by
  have h1 : wp + need ≤ wp + cap := Nat.add_le_add_left hNeed wp
  have h2 : 2 ^ 64 - (wp + need) + (wp + cap) = 2 ^ 64 + (cap - need) := by omega
  have h3 : (2 ^ 64 + (cap - need)) % 2 ^ 64 = cap - need := by
    rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  rw [h2, h3] at hFit
  have h44 : 4 * L + 4 * L = 8 * L := by rw [← Nat.add_mul]
  rw [Nat.add_assoc 48 (4 * L) (4 * L), h44] at hFit
  exact hFit

private theorem bi_tnz_false {wp need : Nat} (h : wp + (168 + need) = 0) : False := by omega

private theorem bi_outN_arith {wp need cap L g o : Nat}
    (hNeed : need ≤ cap) (hNw : wp + cap < 2 ^ 64)
    (hFitN : 48 + 8 * L + (20 + 8 * g + 8 * o) ≤ cap - need) :
    wp + need + (48 + 4 * L + 4 * L + 20 + 8 * g) < 2 ^ 64 ∧
    wp + need + (48 + 4 * L + 4 * L + 20 + 8 * g) = wp + need + 48 + 8 * L + 20 + 8 * g := by
  omega

private theorem bi_rest_arith {wp need cap L g o : Nat} :
    wp + cap - (wp + need + 48 + 8 * L + 20 + 8 * g + 8 * o) =
      cap - need - (48 + 8 * L + (20 + 8 * g + 8 * o)) := by
  have h1 : wp + cap - (wp + need + 48 + 8 * L + 20 + 8 * g + 8 * o) =
      cap - (need + 48 + 8 * L + 20 + 8 * g + 8 * o) := by
    rw [Nat.add_assoc wp need, Nat.add_assoc wp (need + 48), Nat.add_assoc wp (need + 48 + 8 * L),
      Nat.add_assoc wp (need + 48 + 8 * L + 20),
      Nat.add_assoc wp (need + 48 + 8 * L + 20 + 8 * g), Nat.add_sub_add_left]
  rw [h1, Nat.sub_sub]
  congr 1; simp only [Nat.add_assoc]

private theorem bi_nodes_parts {ki L g : Nat} (h : ki + L + 1 + g < 67108864) :
    g < 67108864 ∧ ki < 67108864 ∧ ki + L < 67108864 := by omega

private theorem bi_tail_fit_arith {wp need cap L g o : Nat}
    (hNeed : need ≤ cap)
    (hFitN : 48 + 8 * L + (20 + 8 * g + 8 * o) ≤ cap - need) :
    wp + need + 48 + 8 * L + (20 + 8 * g + 8 * o) ≤ wp + cap := by omega

private theorem bi_cap_sub_le_u64 {wp cap need : Nat} (hNw : wp + cap < 2 ^ 64) :
    cap - need ≤ 2 ^ 64 := by omega

private theorem bi_hdr_mod {x : Nat} (h : x < 2 ^ 32) : x % 2 ^ 32 = x := Nat.mod_eq_of_lt h

/-- The C0 arena tail `state + align8 L` is `bmcTail s`. -/
private theorem bmc_tail_eq {s : WcCtxState} (hPtrs : WcArenaPtrs s) :
    s.state + ((BitVec.setWidth 64 s.L + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) = bmcTail s := by
  rcases hPtrs with ⟨hLnxt, hLrst, hBad, hCons, hAnds, hVal, hSt, hNeed⟩
  have hL : s.L.toNat < 2 ^ 32 := s.L.isLt
  have hAl : ((BitVec.setWidth 64 s.L + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) =
      BitVec.ofNat 64 (align8Nat s.L.toNat) := by
    rw [cec_bv64_setWidth32_eq_ofNat s.L]
    exact bv64_align8_eq (by omega)
  rw [hAl, hSt, hVal, hAnds, hCons, hBad, hLrst, hLnxt]
  simp only [bmcTail, wcArenaTail, wcNeedBytes, ptr_add_ofNat_assoc]

private theorem bmc_tail_toNat {s : WcCtxState} (hPtrs : WcArenaPtrs s)
    (hNw : s.work_ptr.toNat + s.work_cap.toNat < 2 ^ 64) :
    (bmcTail s).toNat = s.work_ptr.toNat + wcNeedBytes s := by
  have hNeed := hPtrs.2.2.2.2.2.2.2
  have hSumLt : s.work_ptr.toNat + wcNeedBytes s < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hNeed _) hNw
  unfold bmcTail wcArenaTail
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hSumLt),
    Nat.mod_eq_of_lt hSumLt]

/-! ## 2. Arena-Tail Carving -/

/-- Carve `BmcCtx` (via `Eq ((toBmcCtx b0).At T)`), two latch maps, the `CEC2` header,
gate and output words from the arena tail. -/
private theorem bmc_carve {T : BitVec 64} {n L nG nO : Nat}
    (hLe : 48 + 8 * L + (20 + 8 * nG + 8 * nO) ≤ n) (hn : n ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region T n ⋆ R) m) :
    ∃ (b0 : BmcCtxState) (lm0 lm1 : List (BitVec 32)) (a0 a1 a2 a3 a4 : BitVec 32)
      (gJ oJ : List (BitVec 32)),
      lm0.length = L ∧ lm1.length = L ∧ gJ.length = 2 * nG ∧ oJ.length = 2 * nO ∧
      (Eq ((toBmcCtx b0).At T) ⋆ array (t := i32) (T + 48) lm0 ⋆
        array (t := i32) (T + 48 + BitVec.ofNat 64 (4 * L)) lm1 ⋆
        array (t := i32) (T + 48 + BitVec.ofNat 64 (4 * L) + BitVec.ofNat 64 (4 * L))
          [a0, a1, a2, a3, a4] ⋆
        array (t := i32) (T + 48 + BitVec.ofNat 64 (4 * L) + BitVec.ofNat 64 (4 * L) + 20) gJ ⋆
        array (t := i32) (T + 48 + BitVec.ofNat 64 (4 * L) + BitVec.ofNat 64 (4 * L) + 20 +
          BitVec.ofNat 64 (8 * nG)) oJ ⋆
        region (T + 48 + BitVec.ofNat 64 (4 * L) + BitVec.ofNat 64 (4 * L) + 20 +
          BitVec.ofNat 64 (8 * nG) + BitVec.ofNat 64 (8 * nO))
          (n - (48 + 8 * L + (20 + 8 * nG + 8 * nO))) ⋆ R) m := by
  have hm0 : (region T bmcCtxBytesNat ⋆ (region (T + 48#64) (n - 48) ⋆ R)) m := by
    rw [region_split_eq (n1 := 48) (n2 := n - 48) (by omega) hn] at hm
    change ((region T bmcCtxBytesNat ⋆ region (T + 48#64) (n - 48)) ⋆ R) m at hm
    fperm hm
  obtain ⟨b0, hmB0⟩ := region_to_bmcCtxMem_frame hm0
  rw [bmcCtxMem_eq_At] at hmB0
  have h1le : 4 * L ≤ n - 48 := Nat.le_sub_of_add_le' (by omega)
  have h2le : 4 * L ≤ n - 48 - 4 * L := by
    rw [Nat.sub_sub]; exact Nat.le_sub_of_add_le' (by omega)
  have h3le : 4 * 5 ≤ n - 48 - 4 * L - 4 * L := by
    rw [Nat.sub_sub, Nat.sub_sub]; exact Nat.le_sub_of_add_le' (by omega)
  have h4le : 4 * (2 * nG) ≤ n - 48 - 4 * L - 4 * L - 4 * 5 := by
    rw [Nat.sub_sub, Nat.sub_sub, Nat.sub_sub]; exact Nat.le_sub_of_add_le' (by omega)
  have h5le : 4 * (2 * nO) ≤ n - 48 - 4 * L - 4 * L - 4 * 5 - 4 * (2 * nG) := by
    rw [Nat.sub_sub, Nat.sub_sub, Nat.sub_sub, Nat.sub_sub]; exact Nat.le_sub_of_add_le' (by omega)
  have hn1 : n - 48 ≤ 2 ^ 64 := Nat.le_trans (Nat.sub_le _ _) hn
  have hn2 : n - 48 - 4 * L ≤ 2 ^ 64 := Nat.le_trans (Nat.sub_le _ _) hn1
  have hn3 : n - 48 - 4 * L - 4 * L ≤ 2 ^ 64 := Nat.le_trans (Nat.sub_le _ _) hn2
  have hn4 : n - 48 - 4 * L - 4 * L - 4 * 5 ≤ 2 ^ 64 := Nat.le_trans (Nat.sub_le _ _) hn3
  have hn5 : n - 48 - 4 * L - 4 * L - 4 * 5 - 4 * (2 * nG) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.sub_le _ _) hn4
  obtain ⟨lm0, hl0, h1⟩ := RegionBytes.region_carve_array32_frame (m := m) (cnt := L)
    (rem := n - 48) (R := Eq ((toBmcCtx b0).At T) ⋆ R) h1le hn1
    (by fperm hmB0 : (region (T + 48#64) (n - 48) ⋆ (Eq ((toBmcCtx b0).At T) ⋆ R)) m)
  obtain ⟨lm1, hl1, h2⟩ := RegionBytes.region_carve_array32_frame (cnt := L) h2le hn2 h1
  obtain ⟨hdr, hl2, h3⟩ := RegionBytes.region_carve_array32_frame (cnt := 5) h3le hn3 h2
  obtain ⟨gJ, hl3, h4⟩ := RegionBytes.region_carve_array32_frame (cnt := 2 * nG) h4le hn4 h3
  obtain ⟨oJ, hl4, h5⟩ := RegionBytes.region_carve_array32_frame (cnt := 2 * nO) h5le hn5 h4
  have hsubEq : n - 48 - 4 * L - 4 * L - 4 * 5 - 4 * (2 * nG) - 4 * (2 * nO) =
      n - (48 + 8 * L + (20 + 8 * nG + 8 * nO)) := by
    rw [Nat.sub_sub, Nat.sub_sub, Nat.sub_sub, Nat.sub_sub, Nat.sub_sub]
    congr 1; omega
  rw [hsubEq, show 4 * (2 * nG) = 8 * nG by omega, show 4 * (2 * nO) = 8 * nO by omega,
    show (48#64 : BitVec 64) = 48 from rfl,
    show BitVec.ofNat 64 (4 * 5) = 20 from rfl] at h5
  rcases hdr with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩ <;> simp at hl2
  exact ⟨b0, lm0, lm1, a0, a1, a2, a3, a4, gJ, oJ, hl0, hl1, hl3, hl4, sep_cast h5 (by sep_perm)⟩

/-! ## 3. `bmc_init_wp` -/

/-- FrameCalc V2 WP soundness for `bmc_init`. -/
public theorem bmc_init_wp (Γ : Env) :
    ∀ xs m Q X, bmcInitSpec xs m Q X → Func.wp Γ bmc_init_body xs m Q X := by
  rintro ⟨descPtr, ⟨⟩⟩ m Q X ⟨d, workBs, R, hDescNz, hWorkLen, hm, hQ⟩
  simp only [bmcDescMem_eq_At] at hm hQ
  sym =>
    fsteps_nogrp
    all_goals
      try (ftactic => first
        | (intro _; exact ⟨workBs, hWorkLen, hm⟩)
        | (intro h; exact absurd rfl h))
    tactic =>
      have hANz : d.aig_ptr ≠ 0#64 := ‹_›
      have hWkNz : d.work_ptr ≠ 0#64 := ‹_›
      have hMod8 : d.work_ptr.toNat % 8 = 0 := RegionBytes.bv64_mod8_zero_of_and7 ‹_›
      have hCap : wcCtxBytesNat ≤ d.work_cap.toNat := by
        have hNlt : ¬ d.work_cap.toNat < BitVec.toNat (168 : BitVec 64) := ‹_›
        change ¬ d.work_cap.toNat < wcCtxBytesNat at hNlt
        omega
      have hAigNw : d.aig_ptr.toNat + d.aig_len.toNat < 2 ^ 64 := by
        have h : ¬(d.aig_ptr.toNat + d.aig_len.toNat) % 2 ^ 64 < d.aig_ptr.toNat := ‹_›
        have := d.aig_ptr.isLt; have := d.aig_len.isLt
        omega
      have hWkNw : d.work_ptr.toNat + d.work_cap.toNat < 2 ^ 64 := by
        have h : ¬(d.work_ptr.toNat + d.work_cap.toNat) % 2 ^ 64 < d.work_ptr.toNat := ‹_›
        have := d.work_ptr.isLt; have := d.work_cap.isLt
        omega
      have hmReg := bytesMem_split_prefix_region_frame (m := m) hWorkLen hCap (by omega)
        (R := Eq ((toBmcDesc d).At descPtr) ⋆ R)
        (by fperm hm : (bytesMem d.work_ptr workBs ⋆ (Eq ((toBmcDesc d).At descPtr) ⋆ R)) m)
      obtain ⟨s0, hm0⟩ := region_to_wcCtxMem_frame hmReg
      rw [wcCtxMem_eq_At] at hm0
      clear hm hmReg
      sym =>
        fsteps_nogrp
        · ftactic => intro h; exact absurd h hWkNz
        · ftactic =>
            intro _
            let s1 : WcCtxState := {
              s0 with
              aig_ptr := d.aig_ptr, aig_len := d.aig_len, aig_pos := 0#64
              wit_ptr := 0#64, wit_len := 0#64, wit_pos := 0#64
              work_ptr := d.work_ptr, work_cap := d.work_cap
            }
            refine ⟨rfl, hANz, hWkNz, hMod8, hCap, hAigNw, hWkNw,
              s1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
            rw [wcCtxMem_eq_At]
            have hEq : toWcCtx s1 =
                ((((((((toWcCtx s0).set_aig_ptr d.aig_ptr).set_aig_len d.aig_len).set_aig_pos
                  0#64).set_wit_ptr 0#64).set_wit_len 0#64).set_wit_pos
                    0#64).set_work_ptr d.work_ptr).set_work_cap d.work_cap := rfl
            rw [hEq]
            framecalc

/-! ## 4. `bmc_setup_wp` -/

/-- Success postcondition of `bmc_setup` from the heap after the `BmcCtx` and header stores. -/
private theorem bmc_setup_post {s : WcCtxState} {d : BmcDescState} {descPtr T : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {lm0 lm1 gJ oJ : List (BitVec 32)}
    (hT : T = bmcTail s) (hPtrs : WcArenaPtrs s)
    (hNw : s.work_ptr.toNat + s.work_cap.toNat < 2 ^ 64)
    (hProp : d.prop.toNat < s.n_bad.toNat) (hKo : d.k.toNat + 1 ≤ 1048576)
    (hNodes : (d.k.toNat + 1) * s.I.toNat + s.L.toNat + 1 +
      (d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1) < 67108864)
    (hFitN : 48 + 8 * s.L.toNat + (20 + 8 * ((d.k.toNat + 1) *
      (s.A.toNat + s.C.toNat + 1)) + 8 * (d.k.toNat + 1)) ≤ s.work_cap.toNat - wcNeedBytes s)
    (hl0 : lm0.length = s.L.toNat) (hl1 : lm1.length = s.L.toNat)
    (hl3 : gJ.length = 2 * ((d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1)))
    (hl4 : oJ.length = 2 * (d.k.toNat + 1))
    (hm : (Eq ((toBmcCtx ⟨T + 48#64, T + 48#64 + 4#64 * BitVec.setWidth 64 s.L,
        T + 48#64 + 4#64 * BitVec.setWidth 64 s.L + 4#64 * BitVec.setWidth 64 s.L + 20#64,
        T + 48#64 + 4#64 * BitVec.setWidth 64 s.L + 4#64 * BitVec.setWidth 64 s.L + 20#64 +
          8#64 * ((BitVec.setWidth 64 d.k + 1#64) *
            (BitVec.setWidth 64 s.A + BitVec.setWidth 64 s.C + 1#64)),
        BitVec.setWidth 32 ((BitVec.setWidth 64 d.k + 1#64) *
          BitVec.setWidth 64 s.I + BitVec.setWidth 64 s.L),
        BitVec.setWidth 32 (BitVec.setWidth 64 s.A + BitVec.setWidth 64 s.C + 1#64),
        d.prop, d.k⟩).At T) ⋆
      (array (t := i32) (T + 48 + BitVec.ofNat 64 (4 * s.L.toNat) +
          BitVec.ofNat 64 (4 * s.L.toNat)) [843269443#32, 2#32,
        BitVec.setWidth 32 ((BitVec.setWidth 64 d.k + 1#64) * BitVec.setWidth 64 s.I +
          BitVec.setWidth 64 s.L),
        BitVec.setWidth 32 ((BitVec.setWidth 64 d.k + 1#64) *
          (BitVec.setWidth 64 s.A + BitVec.setWidth 64 s.C + 1#64)),
        BitVec.setWidth 32 (BitVec.setWidth 64 d.k + 1#64)] ⋆
      (array (t := i32) (T + 48) lm0 ⋆
      array (t := i32) (T + 48 + BitVec.ofNat 64 (4 * s.L.toNat)) lm1 ⋆
      array (t := i32) (T + 48 + BitVec.ofNat 64 (4 * s.L.toNat) +
          BitVec.ofNat 64 (4 * s.L.toNat) + 20) gJ ⋆
      array (t := i32) (T + 48 + BitVec.ofNat 64 (4 * s.L.toNat) +
          BitVec.ofNat 64 (4 * s.L.toNat) + 20 +
          BitVec.ofNat 64 (8 * ((d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1)))) oJ ⋆
      region (T + 48 + BitVec.ofNat 64 (4 * s.L.toNat) + BitVec.ofNat 64 (4 * s.L.toNat) + 20 +
          BitVec.ofNat 64 (8 * ((d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1))) +
          BitVec.ofNat 64 (8 * (d.k.toNat + 1)))
          (s.work_cap.toNat - wcNeedBytes s - (48 + 8 * s.L.toNat + (20 + 8 * ((d.k.toNat + 1) *
            (s.A.toNat + s.C.toNat + 1)) + 8 * (d.k.toNat + 1)))) ⋆
      Eq ((toWcCtx s).At s.work_ptr) ⋆ Eq ((toBmcDesc d).At descPtr) ⋆ R))) m) :
    T = bmcTail s ∧
      ∃ (b : BmcCtxState) (lm0 lm1 gJ oJ : List (BitVec 32)),
        b.prop = d.prop ∧ b.k = d.k ∧
        d.prop.toNat < s.n_bad.toNat ∧
        d.k.toNat + 1 ≤ cecMaxOut ∧
        b.n_pi.toNat = (d.k.toNat + 1) * s.I.toNat + s.L.toNat ∧
        b.blk.toNat = s.A.toNat + s.C.toNat + 1 ∧
        b.n_pi.toNat + 1 + (d.k.toNat + 1) * b.blk.toNat < cecMaxNodes ∧
        BmcTailPtrs s b ∧
        lm0.length = s.L.toNat ∧ lm1.length = s.L.toNat ∧
        gJ.length = 2 * ((d.k.toNat + 1) * b.blk.toNat) ∧
        oJ.length = 2 * (d.k.toNat + 1) ∧
        (Eq ((toWcCtx s).At s.work_ptr) ⋆ Eq ((toBmcDesc d).At descPtr) ⋆
          bmcCtxMem (bmcTail s) b ⋆
          array (t := i32) b.lm0 lm0 ⋆ array (t := i32) b.lm1 lm1 ⋆
          array (t := i32) (b.gate0 - 20#64)
            (bmcHdrWords b.n_pi.toNat ((d.k.toNat + 1) * b.blk.toNat) (d.k.toNat + 1)) ⋆
          array (t := i32) b.gate0 gJ ⋆ array (t := i32) b.out0 oJ ⋆
          region (b.out0 + BitVec.ofNat 64 (8 * (d.k.toNat + 1))) (bmcRestBytes s b) ⋆
          R) m := by
  subst hT
  have hTN := bmc_tail_toNat hPtrs hNw
  have hNeed := hPtrs.2.2.2.2.2.2.2
  have h32_64 : ∀ x : BitVec 32, x.toNat < 2 ^ 64 := fun x => Nat.lt_trans x.isLt (by decide)
  have hBlkLe : s.A.toNat + s.C.toNat + 1 ≤ (d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h4L : 4#64 * BitVec.setWidth 64 s.L = BitVec.ofNat 64 (4 * s.L.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, show (4#64 : BitVec 64).toNat = 4 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h32_64 _)]
  have hAC1_64 : (BitVec.setWidth 64 s.A + BitVec.setWidth 64 s.C + 1#64).toNat =
      s.A.toNat + s.C.toNat + 1 := by
    have hlt1 : s.A.toNat + s.C.toNat < 2 ^ 64 :=
      (fun a c (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) => by omega)
        s.A.toNat s.C.toNat s.A.isLt s.C.isLt
    have hlt2 : s.A.toNat + s.C.toNat + 1 < 2 ^ 64 :=
      (fun a c (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) => by omega)
        s.A.toNat s.C.toNat s.A.isLt s.C.isLt
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (h32_64 _),
      Nat.mod_eq_of_lt (h32_64 _), Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  have hK1_64 : (BitVec.setWidth 64 d.k + 1#64).toNat = d.k.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (h32_64 _),
      Nat.mod_eq_of_lt ((fun k (hk : k < 2 ^ 32) => by omega) d.k.toNat d.k.isLt)]
  have ⟨hG_lt64m, hKI_lt64m, hKIL_lt64m⟩ := bi_nodes_parts hNodes
  have hG64 : ((BitVec.setWidth 64 d.k + 1#64) *
      (BitVec.setWidth 64 s.A + BitVec.setWidth 64 s.C + 1#64)).toNat =
      (d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1) := by
    rw [BitVec.toNat_mul, hK1_64, hAC1_64,
      Nat.mod_eq_of_lt (Nat.lt_trans hG_lt64m (by decide))]
  have h8G : 8#64 * ((BitVec.setWidth 64 d.k + 1#64) *
      (BitVec.setWidth 64 s.A + BitVec.setWidth 64 s.C + 1#64)) =
      BitVec.ofNat 64 (8 * ((d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1))) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hG64, BitVec.toNat_ofNat]
    rfl
  have hNpi32 : (BitVec.setWidth 32 ((BitVec.setWidth 64 d.k + 1#64) *
      BitVec.setWidth 64 s.I + BitVec.setWidth 64 s.L)).toNat =
      (d.k.toNat + 1) * s.I.toNat + s.L.toNat := by
    have hKI_lt : (d.k.toNat + 1) * s.I.toNat < 2 ^ 64 :=
      Nat.lt_trans hKI_lt64m (by decide)
    have hKIL_lt : (d.k.toNat + 1) * s.I.toNat + s.L.toNat < 2 ^ 32 :=
      Nat.lt_trans hKIL_lt64m (by decide)
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul, hK1_64,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (h32_64 _),
      Nat.mod_eq_of_lt (h32_64 _), Nat.mod_eq_of_lt hKI_lt,
      Nat.mod_eq_of_lt (Nat.lt_trans hKIL_lt (by decide)), Nat.mod_eq_of_lt hKIL_lt]
  have hBlk32 : (BitVec.setWidth 32
      (BitVec.setWidth 64 s.A + BitVec.setWidth 64 s.C + 1#64)).toNat =
      s.A.toNat + s.C.toNat + 1 := by
    rw [BitVec.toNat_setWidth, hAC1_64,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt hBlkLe hG_lt64m)
        (by decide))]
  have hNG32 : (BitVec.setWidth 32 ((BitVec.setWidth 64 d.k + 1#64) *
      (BitVec.setWidth 64 s.A + BitVec.setWidth 64 s.C + 1#64))).toNat =
      (d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1) := by
    rw [BitVec.toNat_setWidth, hG64,
      Nat.mod_eq_of_lt (Nat.lt_trans hG_lt64m (by decide))]
  have hNo32 : (BitVec.setWidth 32 (BitVec.setWidth 64 d.k + 1#64)).toNat =
      d.k.toNat + 1 := by
    rw [BitVec.toNat_setWidth, hK1_64,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hKo (by decide))]
  rw [h4L, h8G] at hm
  refine ⟨rfl, ⟨bmcTail s + 48#64, bmcTail s + 48#64 + BitVec.ofNat 64 (4 * s.L.toNat),
    bmcTail s + 48#64 + BitVec.ofNat 64 (4 * s.L.toNat) + BitVec.ofNat 64 (4 * s.L.toNat) +
      20#64,
    bmcTail s + 48#64 + BitVec.ofNat 64 (4 * s.L.toNat) + BitVec.ofNat 64 (4 * s.L.toNat) +
      20#64 + BitVec.ofNat 64 (8 * ((d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1))),
    BitVec.setWidth 32 ((BitVec.setWidth 64 d.k + 1#64) * BitVec.setWidth 64 s.I +
      BitVec.setWidth 64 s.L),
    BitVec.setWidth 32 (BitVec.setWidth 64 s.A + BitVec.setWidth 64 s.C + 1#64),
    d.prop, d.k⟩, lm0, lm1, gJ, oJ, rfl, rfl, hProp, hKo, hNpi32, hBlk32, ?_, ?_,
    hl0, hl1, ?_, ?_, ?_⟩
  · dsimp only; rw [hNpi32, hBlk32]; exact hNodes
  · refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · dsimp only
      rw [BitVec.add_assoc _ (BitVec.ofNat 64 (4 * s.L.toNat)) 20#64, ← BitVec.ofNat_add]
    · dsimp only; rw [hBlk32]
    · dsimp only; rw [hBlk32, hTN]; simp only [bmcCtxBytesNat]
      exact bi_tail_fit_arith hNeed hFitN
  · dsimp only; rw [hl3, hBlk32]
  · exact hl4
  · have hOutN : (bmcTail s + 48#64 + BitVec.ofNat 64 (4 * s.L.toNat) +
        BitVec.ofNat 64 (4 * s.L.toNat) + 20#64 +
        BitVec.ofNat 64 (8 * ((d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1)))).toNat =
        s.work_ptr.toNat + wcNeedBytes s + 48 + 8 * s.L.toNat + 20 +
          8 * ((d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1)) := by
      simp only [ptr_add_ofNat_assoc]
      have ⟨hSumLt', hSumEq⟩ := bi_outN_arith hNeed hNw hFitN
      have hSumLt : (bmcTail s).toNat + (48 + 4 * s.L.toNat + 4 * s.L.toNat + 20 +
          8 * ((d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1))) < 2 ^ 64 := hTN.symm ▸ hSumLt'
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hSumLt),
        Nat.mod_eq_of_lt hSumLt, hTN]
      exact hSumEq
    have hRest : bmcRestBytes s ⟨bmcTail s + 48#64,
        bmcTail s + 48#64 + BitVec.ofNat 64 (4 * s.L.toNat),
        bmcTail s + 48#64 + BitVec.ofNat 64 (4 * s.L.toNat) + BitVec.ofNat 64 (4 * s.L.toNat) +
          20#64,
        bmcTail s + 48#64 + BitVec.ofNat 64 (4 * s.L.toNat) + BitVec.ofNat 64 (4 * s.L.toNat) +
          20#64 + BitVec.ofNat 64 (8 * ((d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1))),
        BitVec.setWidth 32 ((BitVec.setWidth 64 d.k + 1#64) * BitVec.setWidth 64 s.I +
          BitVec.setWidth 64 s.L),
        BitVec.setWidth 32 (BitVec.setWidth 64 s.A + BitVec.setWidth 64 s.C + 1#64),
        d.prop, d.k⟩ = s.work_cap.toNat - wcNeedBytes s - (48 + 8 * s.L.toNat +
          (20 + 8 * ((d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1)) + 8 * (d.k.toNat + 1))) := by
      unfold bmcRestBytes; dsimp only; rw [hOutN]
      exact bi_rest_arith
    have hHdr : bmcHdrWords (BitVec.setWidth 32 ((BitVec.setWidth 64 d.k + 1#64) *
          BitVec.setWidth 64 s.I + BitVec.setWidth 64 s.L)).toNat
        ((d.k.toNat + 1) * (BitVec.setWidth 32
          (BitVec.setWidth 64 s.A + BitVec.setWidth 64 s.C + 1#64)).toNat) (d.k.toNat + 1) =
        [843269443#32, 2#32,
          BitVec.setWidth 32 ((BitVec.setWidth 64 d.k + 1#64) * BitVec.setWidth 64 s.I +
            BitVec.setWidth 64 s.L),
          BitVec.setWidth 32 ((BitVec.setWidth 64 d.k + 1#64) *
            (BitVec.setWidth 64 s.A + BitVec.setWidth 64 s.C + 1#64)),
          BitVec.setWidth 32 (BitVec.setWidth 64 d.k + 1#64)] := by
      simp only [bmcHdrWords, wcCec2HdrWords, List.cons.injEq, and_true, true_and]
      refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> rw [BitVec.toNat_ofNat]
      · exact bi_hdr_mod (BitVec.isLt _)
      · rw [hBlk32, hNG32]; exact bi_hdr_mod (Nat.lt_trans hG_lt64m (by decide))
      · rw [hNo32]; exact bi_hdr_mod (Nat.lt_of_le_of_lt hKo (by decide))
    rw [hRest]
    dsimp only
    rw [hHdr, BitVec.add_sub_cancel, bmcCtxMem_eq_At]
    rw [show (48 : BitVec 64) = 48#64 from rfl, show (20 : BitVec 64) = 20#64 from rfl] at hm
    fperm hm

/-- FrameCalc V2 WP soundness for `bmc_setup`. -/
public theorem bmc_setup_wp (Γ : Env) :
    ∀ xs m Q X, bmcSetupSpec xs m Q X → Func.wp Γ bmc_setup_body xs m Q X := by
  rintro ⟨cx, descPtr, ⟨⟩⟩ m Q X ⟨s, d, R, hCx, hPtrs, hNw, hMBd, hMSum, hm, hQ⟩
  subst hCx
  simp only [wcCtxMem_eq_At, bmcDescMem_eq_At] at hm hQ
  sym =>
    fsteps_nogrp
    all_goals
      try (ftactic => first
        | (intro _; exact hm)
        | (intro h; exact absurd rfl h))
    tactic =>
      rename_i hProp hKo hNodes
      have hFit := hc
      have hT := bmc_tail_eq hPtrs
      wnf at hProp hKo hNodes hFit
      have hNeed := hPtrs.2.2.2.2.2.2.2
      have hTn : (s.state.toNat + (s.L.toNat + 7 - (s.L.toNat + 7) % 8)) % 2 ^ 64 =
          s.work_ptr.toNat + wcNeedBytes s := by
        have h := congrArg BitVec.toNat hT
        rw [bmc_tail_toNat hPtrs hNw] at h
        wnf at h
        exact h
      rw [hTn] at hFit
      have hFitN : 48 + 8 * s.L.toNat + (20 + 8 * ((d.k.toNat + 1) *
          (s.A.toNat + s.C.toNat + 1)) + 8 * (d.k.toNat + 1)) ≤
          s.work_cap.toNat - wcNeedBytes s :=
        bi_fitN_of_guard hNeed hNw hFit
      have hm1 : (region (bmcTail s) (s.work_cap.toNat - wcNeedBytes s) ⋆
          (Eq ((toWcCtx s).At s.work_ptr) ⋆ Eq ((toBmcDesc d).At descPtr) ⋆ R)) m :=
        sep_cast hm (by sep_perm)
      obtain ⟨b0, lm0, lm1, a0, a1, a2, a3, a4, gJ, oJ, hl0, hl1, hl3, hl4, hmC⟩ :=
        bmc_carve hFitN (bi_cap_sub_le_u64 hNw) hm1
      have hL32 : s.L.toNat < 2 ^ 32 := s.L.isLt
      have h4L : 4#64 * BitVec.setWidth 64 s.L = BitVec.ofNat 64 (4 * s.L.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, BitVec.toNat_setWidth, show (4#64 : BitVec 64).toNat = 4 from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hL32 (by decide))]
      have hTnz : bmcTail s ≠ 0#64 := by
        intro h0
        have h := congrArg BitVec.toNat h0
        rw [bmc_tail_toNat hPtrs hNw] at h
        simp only [wcNeedBytes, wcCtxBytesNat, BitVec.toNat_ofNat, Nat.add_assoc] at h
        exact bi_tnz_false h
      let Rtail : Mem 64 → Prop :=
        array (t := i32) (bmcTail s + 48) lm0 ⋆
        array (t := i32) (bmcTail s + 48 + BitVec.ofNat 64 (4 * s.L.toNat)) lm1 ⋆
        array (t := i32) (bmcTail s + 48 + BitVec.ofNat 64 (4 * s.L.toNat) +
            BitVec.ofNat 64 (4 * s.L.toNat) + 20) gJ ⋆
        array (t := i32) (bmcTail s + 48 + BitVec.ofNat 64 (4 * s.L.toNat) +
            BitVec.ofNat 64 (4 * s.L.toNat) + 20 +
            BitVec.ofNat 64 (8 * ((d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1)))) oJ ⋆
        region (bmcTail s + 48 + BitVec.ofNat 64 (4 * s.L.toNat) +
            BitVec.ofNat 64 (4 * s.L.toNat) + 20 +
            BitVec.ofNat 64 (8 * ((d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1))) +
            BitVec.ofNat 64 (8 * (d.k.toNat + 1)))
            (s.work_cap.toNat - wcNeedBytes s - (48 + 8 * s.L.toNat + (20 + 8 * ((d.k.toNat + 1) *
              (s.A.toNat + s.C.toNat + 1)) + 8 * (d.k.toNat + 1)))) ⋆
        Eq ((toWcCtx s).At s.work_ptr) ⋆ Eq ((toBmcDesc d).At descPtr) ⋆ R
      have hmC' : (Eq ((toBmcCtx b0).At (bmcTail s)) ⋆
          array (t := i32) (bmcTail s + 48 + BitVec.ofNat 64 (4 * s.L.toNat) +
            BitVec.ofNat 64 (4 * s.L.toNat)) [a0, a1, a2, a3, a4] ⋆ Rtail) m := by
        dsimp only [Rtail]
        fperm hmC
      clear hm hm1 hmC
      generalize hRtail : Rtail = RtailO at hmC'
      rw [← hT] at hmC'
      sym =>
        fsteps_nogrp
        · ftactic =>
            intro h
            exact absurd (hT ▸ h) hTnz
        · ftactic =>
            intro _
            rename_i hmF hTz
            rw [← hRtail] at hmF
            dsimp only [Rtail] at hmF
            rw [← hT] at hmF
            exact bmc_setup_post hT hPtrs hNw hProp hKo hNodes hFitN hl0 hl1 hl3 hl4 hmF

end LeanQbe.T.Examples.Cec.Bmc.Proofs
