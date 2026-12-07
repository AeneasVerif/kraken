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

/-- The C0 arena tail `state + align8 L` is `bmcTail s`. -/
private theorem bmc_tail_eq {s : WcCtxState} (hPtrs : WcArenaPtrs s) :
    s.state + ((BitVec.setWidth 64 s.L + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) = bmcTail s := by
  rcases hPtrs with ⟨hLnxt, hLrst, hBad, hCons, hAnds, hVal, hSt, hNeed⟩
  have hL : s.L.toNat < 2 ^ 32 := s.L.isLt
  have hAl : ((BitVec.setWidth 64 s.L + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) =
      BitVec.ofNat 64 (align8Nat s.L.toNat) := by
    rw [show BitVec.setWidth 64 s.L = BitVec.ofNat 64 s.L.toNat by
      apply BitVec.eq_of_toNat_eq; simp]
    exact bv64_align8_eq (by omega)
  rw [hAl, hSt, hVal, hAnds, hCons, hBad, hLrst, hLnxt]
  simp only [bmcTail, wcNeedBytes, ptr_add_ofNat_assoc]

private theorem bmc_tail_toNat {s : WcCtxState} (hPtrs : WcArenaPtrs s)
    (hNw : s.work_ptr.toNat + s.work_cap.toNat < 2 ^ 64) :
    (bmcTail s).toNat = s.work_ptr.toNat + wcNeedBytes s := by
  have hNeed := hPtrs.2.2.2.2.2.2.2
  unfold bmcTail
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := wcNeedBytes s) (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem bv_add_ofNat_toNat {p : BitVec 64} {a : Nat} (h : p.toNat + a < 2 ^ 64) :
    (p + BitVec.ofNat 64 a).toNat = p.toNat + a := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt h]

/-! ## 2. Arena-Tail Carving -/

/-- Carve `BmcCtx` (via `Eq ((toBmcCtx b0).At T)`), two latch maps, the `CEC2` header,
gate and output words from the arena tail. -/
private theorem bmc_carve {T : BitVec 64} {n L nG nO : Nat}
    (hLe : 48 + 8 * L + (20 + 8 * nG + 8 * nO) ≤ n) (hn : n ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region T n ⋆ R) m) :
    ∃ (b0 : BmcCtxState) (lm0 lm1 hdr gJ oJ : List (BitVec 32)),
      lm0.length = L ∧ lm1.length = L ∧ hdr.length = 5 ∧ gJ.length = 2 * nG ∧
      oJ.length = 2 * nO ∧
      (Eq ((toBmcCtx b0).At T) ⋆ array (t := i32) (T + 48) lm0 ⋆
        array (t := i32) (T + 48 + BitVec.ofNat 64 (4 * L)) lm1 ⋆
        array (t := i32) (T + 48 + BitVec.ofNat 64 (4 * L) + BitVec.ofNat 64 (4 * L)) hdr ⋆
        array (t := i32) (T + 48 + BitVec.ofNat 64 (4 * L) + BitVec.ofNat 64 (4 * L) + 20) gJ ⋆
        array (t := i32) (T + 48 + BitVec.ofNat 64 (4 * L) + BitVec.ofNat 64 (4 * L) + 20 +
          BitVec.ofNat 64 (8 * nG)) oJ ⋆
        region (T + 48 + BitVec.ofNat 64 (4 * L) + BitVec.ofNat 64 (4 * L) + 20 +
          BitVec.ofNat 64 (8 * nG) + BitVec.ofNat 64 (8 * nO))
          (n - (48 + 8 * L + (20 + 8 * nG + 8 * nO))) ⋆ R) m := by
  have hm0 : (region T bmcCtxBytesNat ⋆ (region (T + 48#64) (n - 48) ⋆ R)) m := by
    rw [region_split_eq (n1 := 48) (n2 := n - 48) (by omega) hn] at hm
    change ((region T bmcCtxBytesNat ⋆ region (T + 48#64) (n - 48)) ⋆ R) m at hm
    framecalc using hm
  obtain ⟨b0, hmB0⟩ := region_to_bmcCtxMem_frame hm0
  rw [bmcCtxMem_eq_At] at hmB0
  obtain ⟨lm0, hl0, h1⟩ := RegionBytes.region_carve_array32_frame (m := m) (cnt := L)
    (rem := n - 48) (by omega) (by omega) (by framecalc using hmB0)
  obtain ⟨lm1, hl1, h2⟩ := RegionBytes.region_carve_array32_frame
    (cnt := L) (by omega) (by omega) h1
  obtain ⟨hdr, hl2, h3⟩ := RegionBytes.region_carve_array32_frame
    (cnt := 5) (by omega) (by omega) h2
  obtain ⟨gJ, hl3, h4⟩ := RegionBytes.region_carve_array32_frame
    (cnt := 2 * nG) (by omega) (by omega) h3
  obtain ⟨oJ, hl4, h5⟩ := RegionBytes.region_carve_array32_frame
    (cnt := 2 * nO) (by omega) (by omega) h4
  refine ⟨b0, lm0, lm1, hdr, gJ, oJ, hl0, hl1, hl2, hl3, hl4, ?_⟩
  rw [show 4 * (2 * nG) = 8 * nG by omega, show 4 * (2 * nO) = 8 * nO by omega,
    show n - 48 - 4 * L - 4 * L - 4 * 5 - 8 * nG - 8 * nO =
      n - (48 + 8 * L + (20 + 8 * nG + 8 * nO)) by omega] at h5
  framecalc using h5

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
        (R := Eq ((toBmcDesc d).At descPtr) ⋆ R) (by framecalc using hm)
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
      (array (t := i32) (T + 48) lm0 ⋆
      (array (t := i32) (T + 48 + BitVec.ofNat 64 (4 * s.L.toNat)) lm1 ⋆
      (array (t := i32) (T + 48 + BitVec.ofNat 64 (4 * s.L.toNat) +
          BitVec.ofNat 64 (4 * s.L.toNat)) [843269443#32, 2#32,
        BitVec.setWidth 32 ((BitVec.setWidth 64 d.k + 1#64) * BitVec.setWidth 64 s.I +
          BitVec.setWidth 64 s.L),
        BitVec.setWidth 32 ((BitVec.setWidth 64 d.k + 1#64) *
          (BitVec.setWidth 64 s.A + BitVec.setWidth 64 s.C + 1#64)),
        BitVec.setWidth 32 (BitVec.setWidth 64 d.k + 1#64)] ⋆
      (array (t := i32) (T + 48 + BitVec.ofNat 64 (4 * s.L.toNat) +
          BitVec.ofNat 64 (4 * s.L.toNat) + 20) gJ ⋆
      (array (t := i32) (T + 48 + BitVec.ofNat 64 (4 * s.L.toNat) +
          BitVec.ofNat 64 (4 * s.L.toNat) + 20 +
          BitVec.ofNat 64 (8 * ((d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1)))) oJ ⋆
      (region (T + 48 + BitVec.ofNat 64 (4 * s.L.toNat) + BitVec.ofNat 64 (4 * s.L.toNat) + 20 +
          BitVec.ofNat 64 (8 * ((d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1))) +
          BitVec.ofNat 64 (8 * (d.k.toNat + 1)))
          (s.work_cap.toNat - wcNeedBytes s - (48 + 8 * s.L.toNat + (20 + 8 * ((d.k.toNat + 1) *
            (s.A.toNat + s.C.toNat + 1)) + 8 * (d.k.toNat + 1)))) ⋆
      (Eq ((toWcCtx s).At s.work_ptr) ⋆ (Eq ((toBmcDesc d).At descPtr) ⋆ R))))))))) m) :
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
  have hL32 : s.L.toNat < 2 ^ 32 := s.L.isLt
  have hK32 : d.k.toNat < 2 ^ 32 := d.k.isLt
  have hBlkLe : s.A.toNat + s.C.toNat + 1 ≤ (d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hIle : s.I.toNat ≤ (d.k.toNat + 1) * s.I.toNat := Nat.le_mul_of_pos_left _ (by omega)
  have h4L : 4#64 * BitVec.setWidth 64 s.L = BitVec.ofNat 64 (4 * s.L.toNat) := by
    apply BitVec.eq_of_toNat_eq; wnf; omega
  have hG64 : ((BitVec.setWidth 64 d.k + 1#64) *
      (BitVec.setWidth 64 s.A + BitVec.setWidth 64 s.C + 1#64)).toNat =
      (d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1) := by
    wnf; omega
  have h8G : 8#64 * ((BitVec.setWidth 64 d.k + 1#64) *
      (BitVec.setWidth 64 s.A + BitVec.setWidth 64 s.C + 1#64)) =
      BitVec.ofNat 64 (8 * ((d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1))) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hG64, BitVec.toNat_ofNat]
    rfl
  have hNpi32 : (BitVec.setWidth 32 ((BitVec.setWidth 64 d.k + 1#64) *
      BitVec.setWidth 64 s.I + BitVec.setWidth 64 s.L)).toNat =
      (d.k.toNat + 1) * s.I.toNat + s.L.toNat := by
    wnf; omega
  have hBlk32 : (BitVec.setWidth 32
      (BitVec.setWidth 64 s.A + BitVec.setWidth 64 s.C + 1#64)).toNat =
      s.A.toNat + s.C.toNat + 1 := by
    wnf; omega
  have hNG32 : (BitVec.setWidth 32 ((BitVec.setWidth 64 d.k + 1#64) *
      (BitVec.setWidth 64 s.A + BitVec.setWidth 64 s.C + 1#64))).toNat =
      (d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1) := by
    rw [BitVec.toNat_setWidth, hG64]; omega
  have hNo32 : (BitVec.setWidth 32 (BitVec.setWidth 64 d.k + 1#64)).toNat =
      d.k.toNat + 1 := by
    wnf; omega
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
  · dsimp only; rw [hNpi32, hBlk32]; simp only [cecMaxNodes]; omega
  · refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · dsimp only
      rw [BitVec.add_assoc _ (BitVec.ofNat 64 (4 * s.L.toNat)) 20#64, ← BitVec.ofNat_add]
    · dsimp only; rw [hBlk32]
    · dsimp only; rw [hBlk32, hTN]; simp only [bmcCtxBytesNat]; omega
  · dsimp only; rw [hl3, hBlk32]
  · exact hl4
  · have hOutN : (bmcTail s + 48#64 + BitVec.ofNat 64 (4 * s.L.toNat) +
        BitVec.ofNat 64 (4 * s.L.toNat) + 20#64 +
        BitVec.ofNat 64 (8 * ((d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1)))).toNat =
        s.work_ptr.toNat + wcNeedBytes s + 48 + 8 * s.L.toNat + 20 +
          8 * ((d.k.toNat + 1) * (s.A.toNat + s.C.toNat + 1)) := by
      simp only [ptr_add_ofNat_assoc]
      rw [bv_add_ofNat_toNat (by rw [hTN]; omega), hTN]
      omega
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
      unfold bmcRestBytes; dsimp only; rw [hOutN]; omega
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
      simp only [bmcHdrWords, List.cons.injEq, and_true, true_and]
      refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> rw [BitVec.toNat_ofNat]
      · omega
      · rw [hBlk32, hNG32]; omega
      · rw [hNo32]; omega
    rw [hRest]
    dsimp only
    rw [hHdr, BitVec.add_sub_cancel, bmcCtxMem_eq_At]
    framecalc using hm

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
      have hTn : (s.state.toNat + (s.L.toNat + 7 &&& 18446744073709551608)) % 2 ^ 64 =
          s.work_ptr.toNat + wcNeedBytes s := by
        have h := congrArg BitVec.toNat hT
        rw [bmc_tail_toNat hPtrs hNw] at h
        wnf at h
        exact h
      rw [hTn] at hFit
      have hFitN : 48 + 8 * s.L.toNat + (20 + 8 * ((d.k.toNat + 1) *
          (s.A.toNat + s.C.toNat + 1)) + 8 * (d.k.toNat + 1)) ≤
          s.work_cap.toNat - wcNeedBytes s := by omega
      have hm1 : (region (bmcTail s) (s.work_cap.toNat - wcNeedBytes s) ⋆
          (Eq ((toWcCtx s).At s.work_ptr) ⋆ Eq ((toBmcDesc d).At descPtr) ⋆ R)) m := by
        framecalc using hm
      obtain ⟨b0, lm0, lm1, hdr, gJ, oJ, hl0, hl1, hl2, hl3, hl4, hmC⟩ :=
        bmc_carve hFitN (by omega) hm1
      obtain ⟨a0, a1, a2, a3, a4, rfl⟩ :
          ∃ a0 a1 a2 a3 a4, hdr = [a0, a1, a2, a3, a4] := by
        match hdr, hl2 with
        | [a0, a1, a2, a3, a4], _ => exact ⟨a0, a1, a2, a3, a4, rfl⟩
      have hL32 : s.L.toNat < 2 ^ 32 := s.L.isLt
      have h4L : 4#64 * BitVec.setWidth 64 s.L = BitVec.ofNat 64 (4 * s.L.toNat) := by
        apply BitVec.eq_of_toNat_eq; wnf; omega
      have hTnz : bmcTail s ≠ 0#64 := by
        intro h0
        have h := congrArg BitVec.toNat h0
        rw [bmc_tail_toNat hPtrs hNw] at h
        simp only [wcNeedBytes, wcCtxBytesNat, BitVec.toNat_ofNat] at h
        omega
      rw [← hT] at hmC
      clear hm hm1
      sym =>
        fsteps_nogrp
        · ftactic =>
            intro h
            exact absurd (hT ▸ h) hTnz
        · ftactic =>
            intro _
            rename_i hmF hTz
            subst_vars
            exact bmc_setup_post hT hPtrs hNw hProp hKo hNodes hFitN hl0 hl1 hl3 hl4 hmF

end LeanQbe.T.Examples.Cec.Bmc.Proofs
