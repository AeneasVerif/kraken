/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
public import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Wasm.BulkSafety
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `bv_solve_bytes_arisca_native`
(`Proofs.ArtSolver.bv_solve_bytes_arisca_native`)

Proves `Γ`-parametric `Func.wp` soundness for `bv_solve_bytes_arisca_native` against
`bvSolveBytesAriscaNativeSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver

open Std Std.ExtHashMap Std.Tactic.BVDecide LeanQbe.T LeanQbe.T.FC LeanQbe.T.Wasm
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Proofs.Lib LeanQbe.T.Examples.Bitblast.Spec.ArtSolver

open scoped LeanQbe.T.C0Grind

private theorem bv_native_ml0_le (wmemCap : BitVec 64) :
    ((wmemCap >>> (1 : Nat)) &&& 0xFFFFFFFFFFFF0000#64).toNat ≤ wmemCap.toNat := by
  have hand : ((wmemCap >>> (1 : Nat)) &&& 0xFFFFFFFFFFFF0000#64).toNat ≤
      (wmemCap >>> (1 : Nat)).toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_left
  have hshr : (wmemCap >>> (1 : Nat)).toNat = wmemCap.toNat / 2 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  c0_grind

private abbrev bv_native_u64max_sub_bv := bv64_max_sub_eq
private abbrev bv_native_pad_bv := bv64_pad8_bv

private theorem bv_native_split_work {P R : Mem 64 → Prop} {workPtr pad : BitVec 64}
    {workCapNat : Nat} {m : Mem 64}
    (hpad : pad.toNat + 32 ≤ workCapNat) (hcap_64 : workCapNat ≤ 2 ^ 64)
    (hm : (P ⋆ region workPtr workCapNat ⋆ R) m) :
    ∃ x0 x1 x2 x3 : BitVec 64,
      (P ⋆ (cell64 (workPtr + pad) x0 ⋆
        cell64 (workPtr + pad + 8#64) x1 ⋆
        cell64 (workPtr + pad + 16#64) x2 ⋆
        cell64 (workPtr + pad + 24#64) x3) ⋆
        region (workPtr + pad + 32#64) (workCapNat - pad.toNat - 32) ⋆
        region workPtr pad.toNat ⋆ R) m := by
  have htot : workCapNat =
      pad.toNat + (8 + (8 + (8 + (8 + (workCapNat - pad.toNat - 32))))) := by omega
  rw [htot] at hm
  repeat rw [region_split (by omega)] at hm
  rw [show workPtr + BitVec.ofNat 64 pad.toNat = workPtr + pad by simp,
    BitVec.add_assoc (workPtr + pad), show (8#64 + 8#64 : BitVec 64) = 16#64 from rfl,
    BitVec.add_assoc (workPtr + pad), show (16#64 + 8#64 : BitVec 64) = 24#64 from rfl,
    BitVec.add_assoc (workPtr + pad), show (24#64 + 8#64 : BitVec 64) = 32#64 from rfl] at hm
  obtain ⟨x0, h0⟩ := sep_ex_l.mp (sep_mono (P := region (workPtr + pad) 8)
    (fun _ => region_to_cell_bits (b := 8)) (by fperm hm))
  obtain ⟨x1, h1⟩ := sep_ex_l.mp (sep_mono (P := region (workPtr + pad + 8#64) 8)
    (fun _ => region_to_cell_bits (b := 8)) (by fperm h0))
  obtain ⟨x2, h2⟩ := sep_ex_l.mp (sep_mono (P := region (workPtr + pad + 16#64) 8)
    (fun _ => region_to_cell_bits (b := 8)) (by fperm h1))
  obtain ⟨x3, h3⟩ := sep_ex_l.mp (sep_mono (P := region (workPtr + pad + 24#64) 8)
    (fun _ => region_to_cell_bits (b := 8)) (by fperm h2))
  have hc64 : ∀ a v, cell (t := .bits 64) a v = cell64 a v := fun _ _ => rfl
  rw [hc64, hc64, hc64, hc64] at h3
  exact ⟨x0, x1, x2, x3, by fperm h3⟩

private theorem bv_native_restore_work {P R : Mem 64 → Prop} {workPtr pad : BitVec 64}
    {workCapNat : Nat} {x0 x1 x2 x3 : BitVec 64} {m : Mem 64}
    (hpad : pad.toNat + 32 ≤ workCapNat) (hcap_64 : workCapNat ≤ 2 ^ 64)
    (hm : WasmMemInv true (workPtr + pad) x0 x1 x2
      (P ⋆ region (workPtr + pad + (32 : BitVec 64)) (workCapNat - pad.toNat - 32) ⋆
        (region workPtr pad.toNat ⋆ cell64 (workPtr + pad + 24#64) x3 ⋆ R)) m) :
    (P ⋆ region x0 x2.toNat ⋆ region workPtr workCapNat ⋆ R) m := by
  unfold WasmMemInv at hm
  simp only [↓reduceIte] at hm
  obtain ⟨_, hmem⟩ := hm
  have hr0 := sep_mono (P := cell64 (workPtr + pad) x0)
    (fun _ => cell_to_region (b := 8)) (by fperm hmem)
  have hr1 := sep_mono (P := cell64 (workPtr + pad + 8#64) x1)
    (fun _ => cell_to_region (b := 8)) (by fperm hr0)
  have hr2 := sep_mono (P := cell64 (workPtr + pad + 16#64) x2)
    (fun _ => cell_to_region (b := 8)) (by fperm hr1)
  have hr3 := sep_mono (P := cell64 (workPtr + pad + 24#64) x3)
    (fun _ => cell_to_region (b := 8)) (by fperm hr2)
  rw [show workCapNat = pad.toNat + (8 + (8 + (8 + (8 + (workCapNat - pad.toNat - 32))))) by omega]
  repeat rw [region_split (by omega)]
  rw [show workPtr + BitVec.ofNat 64 pad.toNat = workPtr + pad by simp]
  simp only [BitVec.add_assoc, show (8#64 + 8#64 : BitVec 64) = 16#64 from rfl,
    show (16#64 + 8#64 : BitVec 64) = 24#64 from rfl,
    show (24#64 + 8#64 : BitVec 64) = 32#64 from rfl]
  fperm! hr3

/-- `Γ`-parametric FrameCalc WP soundness proof for `bv_solve_bytes_arisca_native` against
`bvSolveBytesAriscaNativeSpec`. -/
public theorem bv_solve_bytes_arisca_native_wp (Γ : Env)
    (hBv : Γ.Has "bv_solve_bytes_arisca" bvSolveBytesAriscaSpec) :
    bvSolveBytesAriscaNativeSpec.Le (Func.wp Γ bv_solve_bytes_arisca_native_body) := by
  rintro ⟨progPtr, progLen, wmemPtr, wmemCap, workPtr, workCap, ⟨⟩⟩ mem Q X
    ⟨progBytes, R, hplen, hm, hQ⟩
  unfold Func.wp bv_solve_bytes_arisca_native_body
  have hret : ∀ r : BitVec 64, r ≠ 20#64 → Q (r, ()) mem :=
    fun r hr => hQ r mem (fun h20 => absurd h20 hr) hm
  have hcap_64 : workCap.toNat ≤ 2 ^ 64 := Nat.le_of_lt workCap.isLt
  sym =>
    fstep; fstep
    · fsteps; ftactic => exact hret _ (by decide)
    · fstep; fstep
      · fsteps; ftactic => exact hret _ (by decide)
      · fstep; fstep
        · fsteps; ftactic => exact hret _ (by decide)
        · fstep
          ftactic =>
            rename_i hc_p0 hc_m0
            clear hc_p0 hc_m0 hc
            rw [bv_native_u64max_sub_bv progPtr]
            sym =>
              fstep; fstep
              · fsteps; ftactic => exact hret _ (by decide)
              · fstep
                ftactic =>
                  clear hc
                  rw [bv_native_u64max_sub_bv wmemPtr]
                  sym =>
                    fstep; fstep
                    · fsteps; ftactic => exact hret _ (by decide)
                    · fstep
                      ftactic =>
                        clear hc
                        rw [bv_native_u64max_sub_bv workPtr]
                        sym =>
                          fstep; fstep
                          · fsteps; ftactic => exact hret _ (by decide)
                          · fstep; fstep
                            · fsteps; ftactic => exact hret _ (by decide)
                            · fstep; fstep
                              · fsteps; ftactic => exact hret _ (by decide)
                              · fstep; fstep; fstep
                                ftactic =>
                                  rename_i hc_wcap hc_min
                                  simp only [BitVec.reduceToNat] at hc_min
                                  have hge_wmem : 0x120000 ≤ wmemCap.toNat := by c0_grind
                                  clear hc_wcap hc_min hc
                                  rw [bv_native_pad_bv workPtr]
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => exact hret _ (by decide)
                                    · ftactic =>
                                        have hpad_lt : (8 - workPtr.toNat % 8) % 8 < 8 :=
                                          Nat.mod_lt _ (by decide)
                                        have hpad64 : (8 - workPtr.toNat % 8) % 8 < 2 ^ 64 :=
                                          Nat.lt_trans hpad_lt (by decide)
                                        have hpad16_lt :
                                            (8 - workPtr.toNat % 8) % 8 + 16384 < 2 ^ 64 :=
                                          Nat.lt_trans (Nat.add_lt_add_right hpad_lt 16384)
                                            (by decide)
                                        simp only [BitVec.reduceToNat] at hc
                                        rw [Nat.mod_eq_of_lt hpad16_lt] at hc
                                        let pad : BitVec 64 :=
                                          BitVec.ofNat 64 ((8 - workPtr.toNat % 8) % 8)
                                        have hpad_nat : pad.toNat = (8 - workPtr.toNat % 8) % 8 :=
                                          by dsimp only [pad]; exact Nat.mod_eq_of_lt hpad64
                                        have hwcap_ge : pad.toNat + 16384 ≤ workCap.toNat := by
                                          rw [hpad_nat]; c0_grind
                                        clear hc hpad64 hpad16_lt
                                        let workBase : BitVec 64 := workPtr + pad
                                        let avail : BitVec 64 := workCap - pad
                                        have hsplit_ok : pad.toNat + 32 ≤ workCap.toNat := by omega
                                        have hm_sp : ((bytes progPtr progBytes ⋆
                                            region wmemPtr wmemCap.toNat) ⋆
                                            region workPtr workCap.toNat ⋆ R) mem := by fperm hm
                                        obtain ⟨x0, x1, x2, x3, hm1⟩ :=
                                          bv_native_split_work hsplit_ok hcap_64 hm_sp
                                        have hm2 : (cell64 workBase x0 ⋆
                                            cell64 (workBase + 8#64) x1 ⋆
                                            cell64 (workBase + 16#64) x2 ⋆
                                            cell64 (workBase + 24#64) x3 ⋆
                                            region (workBase + 32#64)
                                              (workCap.toNat - pad.toNat - 32) ⋆
                                            region workPtr pad.toNat ⋆ bytes progPtr progBytes ⋆
                                            region wmemPtr wmemCap.toNat ⋆ R) mem := by
                                          dsimp only [workBase]
                                          fperm hm1
                                        have hle1 : pad ≤ workCap := BitVec.le_def.mpr (by c0_grind)
                                        have hle2 : 32#64 ≤ avail := by
                                          dsimp only [avail]
                                          rw [BitVec.le_def, BitVec.toNat_sub_of_le hle1]
                                          change 32 ≤ workCap.toNat - pad.toNat; c0_grind
                                        have hav_eq : (avail - (32 : BitVec 64)).toNat =
                                            workCap.toNat - pad.toNat - 32 := by
                                          dsimp only [avail]
                                          change ((workCap - pad) - 32#64).toNat = _
                                          rw [BitVec.toNat_sub_of_le hle2,
                                            BitVec.toNat_sub_of_le hle1]; rfl
                                        dsimp only [avail, pad] at hav_eq
                                        clear hm hm_sp hm1
                                        refine wp_join_state1 (t := i64) (α := BitVec 64)
                                          (fun x => x)
                                          (fun memLen ml =>
                                            memLen.toNat ≤ wmemCap.toNat ∧ ml = mem) ?_ ?_
                                        · rintro J1 memLen ml1 ⟨hml_le, hml1⟩
                                          subst ml1
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              refine wp_join_state1 (t := i64) (α := BitVec 64)
                                                (fun x => x) (fun _ ml => ml = mem) ?_ ?_
                                              · rintro J2 fuel ml2 hml2
                                                subst ml2
                                                ffocus [cell64 workBase x0,
                                                  cell64 (workBase + 8#64) x1,
                                                  cell64 (workBase + 16#64) x2] at hm2 as Frest
                                                sym =>
                                                  fsteps
                                                  ftactic =>
                                                    refine wp_call_of_spec _ _ (hBv _ _ _ _
                                                      ⟨progBytes, wmemPtr, memLen, wmemCap,
                                                        region workPtr pad.toNat ⋆
                                                          cell64 (workBase + 24#64) x3 ⋆ R,
                                                        hplen, ⟨hml_le, by
                                                          dsimp only [vals, Arg.val,
                                                            Prod.fst, Prod.snd]
                                                          rw [hav_eq]
                                                          funfocus Frest at *
                                                          dsimp only [workBase, avail, pad] at *
                                                          fperm!⟩,
                                                        fun ret m' h20 ⟨memLen', _, hwmem'⟩ => ?_⟩)
                                                    dsimp only [wp, vals, Arg.val,
                                                      Prod.fst, Prod.snd] at hwmem' ⊢
                                                    rw [hav_eq] at hwmem'
                                                    dsimp only [workBase, pad] at hsplit_ok hwmem'
                                                    exact hQ ret m' h20
                                                      (bv_native_restore_work hsplit_ok hcap_64
                                                        hwmem')
                                              · intro J2 hJ2
                                                sym =>
                                                  fsteps
                                                  · ftactic => rfl
                                                  · ftactic => rfl
                                                  · ftactic => rfl
                                        · intro J1 hJ1
                                          sym =>
                                            fsteps
                                            · ftactic =>
                                                rw [show (1179648 : BitVec 64).toNat = 0x120000
                                                  from rfl]
                                                exact ⟨by c0_grind, rfl⟩
                                            · ftactic =>
                                                exact ⟨by simpa [BitVec.ushiftRight_eq] using
                                                  bv_native_ml0_le wmemCap, rfl⟩

end LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver
