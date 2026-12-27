/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2SubrNtt
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 2 Inverse NTT (`.Lcmd_intt`, `.Lintt_mid8`, `.Lintt_p3`, `.Lintt_l6_1`) (`Core2SubrIntt`)

Kraken `CTByteSem` (`CtProfile.bao1x`, `c2Reach_loop` / `Kraken.tailrec_loop`) functional
correctness and constant-time proofs for Core 2's 7-layer SWAR Plantard GS Inverse NTT
(`0x224..0x370` → `0x070`) in `baoweb_2k1p_768_c2`:
1. `.Lintt_l6_1` (`0x354..0x370`): fused 32-bit L6 butterfly (`w[2] = 1888`, `w[3] = 1932`).
2. `.Lintt_mid8` (`0x2a0..0x2e8`): `1/8`-poly Plantard mid-reduction (16 words at `i % 16 < 2`).
3. `.Lintt_p3` (`0x2f8..0x350`): 64-word fused L6 pass on `POLY0`.
4. Full `.Lcmd_intt` (`0x224..0x350` → `.Lcmd_done` `0x070`): 6 SWAR GS layers + `mid8` + L6,
   producing canonical `< 3329` output equal to `polyScaleMod 1976 (invNtt (c2Poly st false))`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. `.Lintt_l6_1` (`0x354 → ra`) Fused 32-Bit L6 Butterfly -/

/-- Exact fixed leakage trace of `.Lintt_l6_1` (`0x354 → ra`). -/
def c2InttL61Leak (ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x354#32 4, .fetch 0x358#32 4, .fetch 0x35c#32 4, .fetch 0x360#32 4
  , .fetch 0x364#32 4, .fetch 0x368#32 4, .fetch 0x36c#32 4, .fetch 0x370#32 4, .jalr ra ]

theorem c2InttL61Leak_safe (ra : BitVec 32) : C2LeakSafe (c2InttL61Leak ra) :=
  c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
    (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
      (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
              (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                  (c2LeakSafe_cons trivial c2LeakSafe_nil))))))))

/-- **`.Lintt_l6_1` (`0x354 → ra`) `C2Reach` Spec:** given `x12 = a`, `x13 = b` (`a, b ≤ 53248`),
`x7 = 16*q`, `x8 = w[2]` (`makePlantardZu 1888`), `x9 = w[3]` (`makePlantardZu 1932`),
`x3 = 3329`, returns `x12 = ((a + b) * 1888) % 3329` and
`x13 = ((invNttRoot 1 * ((a + q - b % q) % q)) % q * 1888) % q` (both `< 3329`). -/
theorem c2_intt_l6_1_spec {regs : RegFile 32} {st : Fin 392 → BitVec 32} {csrs : CsrFile 32}
    {a b : Nat} {ra : BitVec 32}
    (ha : a ≤ 53248) (hb : b ≤ 53248) (hraEven : ra.toNat % 2 = 0)
    (hx1 : regs.get .x1 = ra) (hx3 : regs.get .x3 = 3329#32)
    (hx7 : regs.get .x7 = BitVec.ofNat 32 (16 * mlkemQ))
    (hx8 : regs.get .x8 = 0x912fe8a0#32) (hx9 : regs.get .x9 = 0x94921c26#32)
    (hx12 : regs.get .x12 = BitVec.ofNat 32 a) (hx13 : regs.get .x13 = BitVec.ofNat 32 b) :
    let outA := ((a + b) * 1888) % mlkemQ
    let outB := ((invNttRoot 1 * ((a + mlkemQ - b % mlkemQ) % mlkemQ)) % mlkemQ * 1888) % mlkemQ
    ∃ regs',
      C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x354⟩
        ⟨⟨regs', mkCore2Mem st, csrs⟩, Int64.ofBitVec (ra.zeroExtend 64)⟩ (c2InttL61Leak ra) ∧
      regs'.get .x12 = BitVec.ofNat 32 outA ∧ regs'.get .x13 = BitVec.ofNat 32 outB ∧
      (∀ r : Reg, r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → regs'.get r = regs.get r) := by
  let v14 := BitVec.ofNat 32 (a + b)
  let v15a := BitVec.ofNat 32 (b + 16 * mlkemQ)
  let v15b := BitVec.ofNat 32 (b + 16 * mlkemQ - a)
  have s0 := c2_step_alu3 (d := ⟨regs, mkCore2Mem st, csrs⟩) (rd := .x14) (v := v14) (by decide)
    (c2_fd 0x354 4 ⟨.ADD .x14 .x12 .x13⟩ (by decide))
    (Or.inl ⟨.x12, .x13, rfl, by rw [hx12, hx13, ← BitVec.ofNat_add]⟩)
  let r1 := regs.set .x14 v14
  have s1 := c2_step_alu3 (d := ⟨r1, mkCore2Mem st, csrs⟩) (rd := .x15) (v := v15a) (by decide)
    (c2_fd 0x358 4 ⟨.ADD .x15 .x13 .x7⟩ (by decide))
    (Or.inl ⟨.x13, .x7, rfl, by
      rw [RegFile.get_set_of_ne _ (by decide), hx13, RegFile.get_set_of_ne _ (by decide), hx7,
        ← BitVec.ofNat_add]⟩)
  let r2 := r1.set .x15 v15a
  have hsubBv : v15a - BitVec.ofNat 32 a = v15b := by
    apply BitVec.eq_of_toNat_eq
    have hq : mlkemQ = 3329 := rfl
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      simp only [v15a, BitVec.toNat_ofNat]; omega))]
    simp only [v15a, v15b, BitVec.toNat_ofNat]; omega
  have s2 := c2_step_alu3 (d := ⟨r2, mkCore2Mem st, csrs⟩) (rd := .x15) (v := v15b) (by decide)
    (c2_fd 0x35c 4 ⟨.SUB .x15 .x15 .x12⟩ (by decide))
    (Or.inr (Or.inl ⟨.x15, .x12, rfl, by
      rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hx12, hsubBv]⟩))
  let r3 := r2.set .x15 v15b
  have s3 := c2_step_alu3 (d := ⟨r3, mkCore2Mem st, csrs⟩) (rd := .x14) (v := v14 * 0x912fe8a0#32)
    (by decide) (c2_fd 0x360 4 ⟨.MUL .x14 .x14 .x8⟩ (by decide))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x14, .x8, rfl, by
      dsimp only [r3, r2, r1]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hx8]⟩)))))))))
  let r4 := r3.set .x14 (v14 * 0x912fe8a0#32)
  have s4 := c2_step_alu3 (d := ⟨r4, mkCore2Mem st, csrs⟩) (rd := .x15) (v := v15b * 0x94921c26#32)
    (by decide) (c2_fd 0x364 4 ⟨.MUL .x15 .x15 .x9⟩ (by decide))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x15, .x9, rfl, by
      dsimp only [r4, r3, r2, r1]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hx9]⟩)))))))))
  let r5 := r4.set .x15 (v15b * 0x94921c26#32)
  let outBvA := u32Mulhu (v14 * 0x912fe8a0#32) 3329#32
  let outBvB := u32Mulhu (v15b * 0x94921c26#32) 3329#32
  have s5 := c2_step_alu3 (d := ⟨r5, mkCore2Mem st, csrs⟩) (rd := .x12) (v := outBvA) (by decide)
    (c2_fd 0x368 4 ⟨.MULHU .x12 .x14 .x3⟩ (by decide))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x14, .x3, rfl, by
      dsimp only [r5, r4, r3, r2, r1]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hx3]⟩)))))))))
  let r6 := r5.set .x12 outBvA
  have s6 := c2_step_alu3 (d := ⟨r6, mkCore2Mem st, csrs⟩) (rd := .x13) (v := outBvB) (by decide)
    (c2_fd 0x36c 4 ⟨.MULHU .x13 .x15 .x3⟩ (by decide))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x15, .x3, rfl, by
      dsimp only [r6, r5, r4, r3, r2, r1]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hx3]⟩)))))))))
  let r7 := r6.set .x13 outBvB
  have hRet := c2_step_jr (d := ⟨r7, mkCore2Mem st, csrs⟩) (ra := ra) (by decide) hraEven
    (c2_fd 0x370 4 ⟨.JALR .x0 .x1 (.int64 0)⟩ (by decide))
    (by
      rw [show r7.get .x1 = r6.get .x1 from RegFile.get_set_of_ne r6 (by decide) outBvB,
          show r6.get .x1 = r5.get .x1 from RegFile.get_set_of_ne r5 (by decide) outBvA,
          show r5.get .x1 = r4.get .x1 from RegFile.get_set_of_ne r4 (by decide) _,
          show r4.get .x1 = r3.get .x1 from RegFile.get_set_of_ne r3 (by decide) _,
          show r3.get .x1 = r2.get .x1 from RegFile.get_set_of_ne r2 (by decide) _,
          show r2.get .x1 = r1.get .x1 from RegFile.get_set_of_ne r1 (by decide) _,
          show r1.get .x1 = regs.get .x1 from RegFile.get_set_of_ne regs (by decide) _, hx1])
  have hPid := core2Rodata_plantard_ids
  have hOutA : outBvA = BitVec.ofNat 32 (((a + b) * 1888) % mlkemQ) := by
    apply BitVec.eq_of_toNat_eq
    have h1 := plantardU_of_u32 v14 0x912fe8a0#32
    have hq32 : (3329#32 : BitVec 32) = BitVec.ofNat 32 mlkemQ := rfl
    dsimp only [outBvA]; rw [hq32, h1, hPid.2.2.1, show v14.toNat = a + b by
        simp only [v14, BitVec.toNat_ofNat]; omega,
      (mlkem_plantardU_exact (a + b) 1888 (by omega)).1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  have hOutB : outBvB = BitVec.ofNat 32
      (((invNttRoot 1 * ((a + mlkemQ - b % mlkemQ) % mlkemQ)) % mlkemQ * 1888) % mlkemQ) := by
    apply BitVec.eq_of_toNat_eq
    have h1 := plantardU_of_u32 v15b 0x94921c26#32
    have hq32 : (3329#32 : BitVec 32) = BitVec.ofNat 32 mlkemQ := rfl
    have hq : mlkemQ = 3329 := rfl
    have hr1 : invNttRoot 1 = 1600 := by decide +kernel
    have hneg : (1932 + (1600 * 1888) % mlkemQ) % mlkemQ = 0 := by decide
    have hgs := gs_butterfly_plantard_eq a b 16 1932 ((1600 * 1888) % mlkemQ) hneg
      (by omega) (by omega)
    dsimp only [outBvB]; rw [hq32, h1, hPid.2.2.2.1, show v15b.toNat = b + 16 * mlkemQ - a by
        simp only [v15b, BitVec.toNat_ofNat]; omega,
      hgs, hr1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
    have hre : ((1600 * 1888) % mlkemQ * ((a + mlkemQ - b % mlkemQ) % mlkemQ)) % mlkemQ =
        ((1600 * ((a + mlkemQ - b % mlkemQ) % mlkemQ)) % mlkemQ * 1888) % mlkemQ := by
      generalize ((a + mlkemQ - b % mlkemQ) % mlkemQ) = x
      rw [Nat.mod_mul_mod, Nat.mul_right_comm, ← Nat.mod_mul_mod]
    exact hre
  refine ⟨r7, ?_, by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
                       hOutA],
    by rw [RegFile.get_set_same _ (by decide), hOutB], fun r h12 h13 h14 h15 => ?_⟩
  · have hAll := ((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans hRet
    have hLkEq :
        ((((((([.fetch 0x354#32 4] ++ [.fetch 0x358#32 4]) ++ [.fetch 0x35c#32 4]) ++
          [.fetch 0x360#32 4]) ++ [.fetch 0x364#32 4]) ++ [.fetch 0x368#32 4]) ++
          [.fetch 0x36c#32 4]) ++ [.fetch 0x370#32 4, .jalr ra]) = c2InttL61Leak ra := rfl
    rwa [hLkEq] at hAll
  · dsimp only [r7, r6, r5, r4, r3, r2, r1]
    rw [RegFile.get_set_of_ne _ h13.symm, RegFile.get_set_of_ne _ h12.symm,
      RegFile.get_set_of_ne _ h15.symm, RegFile.get_set_of_ne _ h14.symm,
      RegFile.get_set_of_ne _ h15.symm, RegFile.get_set_of_ne _ h15.symm,
      RegFile.get_set_of_ne _ h14.symm]

/-! ## 2. `.Lintt_mid8` (`0x2a0 → 0x2ec`) Mid-Reduction (16 Words at `i % 16 < 2`) -/

noncomputable def c2InttMid8WordLeak (wIdx : Nat) (nextBne : Bool) : LeakTrace 32 :=
  let addr := 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + wIdx))
  [ .fetch 0x2ac#32 4, .load addr .W32, .fetch 0x2b0#32 4, .fetch 0x2b4#32 4
  , .fetch 0x2b8#32 4, .fetch 0x2bc#32 4, .fetch 0x2c0#32 4, .fetch 0x2c4#32 4
  , .fetch 0x2c8#32 2, .fetch 0x2ca#32 2, .fetch 0x2cc#32 2, .store addr .W32
  , .fetch 0x2ce#32 2, .fetch 0x2d0#32 4, .fetch 0x2d4#32 4, .branch nextBne ]

noncomputable def c2InttMid8GrpLeak (g : Nat) : LeakTrace 32 :=
  c2InttMid8WordLeak (16 * g) true ++ c2InttMid8WordLeak (16 * g + 1) false ++
  [ .fetch 0x2d8#32 4, .fetch 0x2dc#32 4, .branch (decide (g + 1 ≠ 8)) ]

/-- Exact secret-independent leakage trace of `.Lintt_mid8` (`0x2a0 → 0x2ec`). -/
noncomputable def c2InttMid8Leak : LeakTrace 32 :=
  [ .fetch 0x2a0#32 2, .fetch 0x2a2#32 2, .load 0x09f0#32 .W32
  , .fetch 0x2a4#32 2, .load 0x075c#32 .W32, .fetch 0x2a6#32 2, .fetch 0x2a8#32 4 ] ++
  ((List.range 8).map c2InttMid8GrpLeak).flatten ++
  [ .fetch 0x2e0#32 4, .fetch 0x2e4#32 4, .fetch 0x2e8#32 4 ]

theorem c2InttMid8Leak_safe : C2LeakSafe c2InttMid8Leak := by
  have hW : ∀ w < 128, ∀ b : Bool, C2LeakSafe (c2InttMid8WordLeak w b) := fun w hw b => by
    have ha : 0x09e0 ≤ (0x09e0#32 + BitVec.ofNat 32 (4 * (136 + w))).toNat ∧
        (0x09e0#32 + BitVec.ofNat 32 (4 * (136 + w))).toNat < 0x1000 := by
      constructor <;> wnf_omega
    exact c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
      (c2LeakSafe_cons trivial
        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
              (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                  (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                    (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                      (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                          (c2LeakSafe_cons ha
                            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                              (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                                (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                                  (c2LeakSafe_cons trivial c2LeakSafe_nil)))))))))))))))
  exact c2LeakSafe_append
    (c2LeakSafe_append (c2LeakSafe_check_events _ (by decide))
      (c2LeakSafe_flatten fun l hl => by
        rw [List.mem_map] at hl; rcases hl with ⟨g, hg, rfl⟩
        have hglt := List.mem_range.mp hg
        exact c2LeakSafe_append (c2LeakSafe_append (hW (16 * g) (by omega) true)
          (hW (16 * g + 1) (by omega) false))
          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
            (c2LeakSafe_cons (isCore2PurePc_of_check (by
                                                        decide)) (c2LeakSafe_cons trivial
                                                          c2LeakSafe_nil)))))
    (c2LeakSafe_check_events _ (by decide))

/-- Functional stack update of `.Lintt_mid8`: Plantard-reduces (`w[1] = 0x0013afb8`) the 16 words
of `POLY0` with `i % 16 < 2`. -/
noncomputable def swarInttMid8Stack (st : Fin 392 → BitVec 32) : Fin 392 → BitVec 32 :=
  fun i => if 136 ≤ i.val ∧ i.val < 264 ∧ (i.val - 136) % 16 < 2 then
    swarPlantardWord (st i) 0x0013afb8#32 else st i

/-- **`.Lintt_mid8` (`0x2a0 → 0x2ec`) `C2Reach` Spec:** Plantard-reduces `POLY0[i]` for `i % 16 < 2`
to canonical `< 3329`, resets `x8 = packSwar16 (4*q) (4*q)`, and preserves `x2, x3, x4, x5, x9, x26`
and `PolyModEq`! -/
theorem c2_intt_mid8_spec {regs : RegFile 32} {st : Fin 392 → BitVec 32} {csrs : CsrFile 32}
    (hx2 : regs.get .x2 = 0x09e0#32) (hx3 : regs.get .x3 = 3329#32)
    (hx26 : regs.get .x26 = 0xFFFF#32) (hst4 : st ⟨4, by decide⟩ = 0x0758#32) :
    let st' := swarInttMid8Stack st
    ∃ regs',
      C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x2a0⟩
        ⟨⟨regs', mkCore2Mem st', csrs⟩, Int64.ofNat 0x2ec⟩ c2InttMid8Leak ∧
      regs'.get .x8 = BitVec.ofNat 32 (packSwar16 (4 * mlkemQ) (4 * mlkemQ)) ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x8 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 →
        r ≠ .x15 → regs'.get r = regs.get r) := by
  have p0 := c2_step_imm (d := ⟨regs, mkCore2Mem st, csrs⟩) (rd := .x10)
    (v := 0x09e0#32 + BitVec.ofNat 32 (4 * 136)) (by decide)
    (c2_fd 0x2a0 2 ⟨.ADDI .x10 .x2 (.int64 544)⟩ (by decide))
    (Or.inl ⟨.x2, 544, rfl, by rw [hx2]; decide⟩)
  let r1 := regs.set .x10 (0x09e0#32 + BitVec.ofNat 32 (4 * 136))
  have p1 := c2_step_lw_stack (regs := r1) (st := st) (csrs := csrs) (idx := ⟨4, by decide⟩)
    (by decide) (c2_fd 0x2a2 2 ⟨.LW .x11 { base := .x2, offset := .int64 16 }⟩ (by decide))
    (by rw [RegFile.get_set_of_ne _ (by decide), hx2]; decide)
  rw [hst4] at p1; let r2 := r1.set .x11 0x0758#32
  have hro1 : core2RodataWords.getD 1 0#32 = 0x0013afb8#32 := by decide
  have p2 := c2_step_lw_rodata (regs := r2) (st := st) (csrs := csrs) (idx := ⟨1, by decide⟩)
    (by decide) (c2_fd 0x2a4 2 ⟨.LW .x11 { base := .x11, offset := .int64 4 }⟩ (by decide))
    (by rw [RegFile.get_set_same _ (by decide)]; decide)
  rw [hro1] at p2; let r3 := r2.set .x11 0x0013afb8#32
  have p3 := c2_step_imm (d := ⟨r3, mkCore2Mem st, csrs⟩) (rd := .x6) (v := 0#32) (by decide)
    (c2_fd 0x2a6 2 ⟨.ADDI .x6 .x0 (.int64 0)⟩ (by decide))
    (Or.inl ⟨.x0, 0, rfl, by rw [RegFile.get_x0]; decide⟩)
  let r4 := r3.set .x6 0#32
  have p4 := c2_step_imm (d := ⟨r4, mkCore2Mem st, csrs⟩) (rd := .x12)
    (v := 0x09e0#32 + BitVec.ofNat 32 (4 * 264)) (by decide)
    (c2_fd 0x2a8 4 ⟨.ADDI .x12 .x10 (.int64 512)⟩ (by decide))
    (Or.inl ⟨.x10, 512, rfl, by
      dsimp only [r4, r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)]; decide⟩)
  let r5 := r4.set .x12 (0x09e0#32 + BitVec.ofNat 32 (4 * 264))
  -- Single-word Plantard step `0x2ac → 0x2ac` (`x6: 0→1`) or `0x2d8` (`x6: 1→0`)
  have hOneWord : ∀ (rf : RegFile 32) (stM : Fin 392 →
    BitVec 32) (w : Nat) (hw : w < 128) (t : Bool),
      rf.get .x3 = 3329#32 → rf.get .x11 = 0x0013afb8#32 → rf.get .x26 = 0xFFFF#32 →
      rf.get .x6 = (if t then 1#32 else 0#32) →
      rf.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + w)) →
      let iw : Fin 392 := ⟨136 + w, by omega⟩
      ∃ rf',
        C2Reach ⟨⟨rf, mkCore2Mem stM, csrs⟩, Int64.ofNat 0x2ac⟩
          ⟨⟨rf', mkCore2Mem (c2StackSet stM iw (swarPlantardWord (stM iw) 0x0013afb8#32)), csrs⟩,
            Int64.ofNat (if t then 0x2d8 else 0x2ac)⟩ (c2InttMid8WordLeak w (!t)) ∧
        rf'.get .x6 = (if t then 0#32 else 1#32) ∧
        rf'.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + (w + 1))) ∧
        (∀ r : Reg, r ≠ .x6 → r ≠ .x10 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → rf'.get r = rf.get r) :=
          by
    intro rf stM w hw t h3 h11 h26 h6 h10
    let iw : Fin 392 := ⟨136 + w, by omega⟩
    let v := stM iw; let hi0 := v.ushiftRight 16; let lo0 := v &&& 0xFFFF#32
    let hi1 := hi0 * 0x0013afb8#32; let lo1 := lo0 * 0x0013afb8#32
    let hi2 := u32Mulhu hi1 3329#32; let lo2 := u32Mulhu lo1 3329#32
    let out := (hi2 <<< 16) ||| lo2
    have houtEq : out = swarPlantardWord v 0x0013afb8#32 := rfl
    have s0 := c2_step_lw_stack (regs := rf) (st := stM) (csrs := csrs) (idx := iw) (by decide)
      (c2_fd 0x2ac 4 ⟨.LW .x13 { base := .x10, offset := .int64 0 }⟩ (by decide))
      (by rw [h10]; simp [iw])
    let f1 := rf.set .x13 v
    have s1 := c2_step_imm (d := ⟨f1, mkCore2Mem stM, csrs⟩) (rd := .x14) (v := hi0) (by decide)
      (c2_fd 0x2b0 4 ⟨.SRLI .x14 .x13 16⟩ (by decide))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x13, 16, rfl, by decide, by
        rw [RegFile.get_set_same _ (by decide)]⟩))))))
    let f2 := f1.set .x14 hi0
    have s2 := c2_step_alu3 (d := ⟨f2, mkCore2Mem stM, csrs⟩) (rd := .x15) (v := lo0) (by decide)
      (c2_fd 0x2b4 4 ⟨.AND .x15 .x13 .x26⟩ (by decide))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x13, .x26, rfl, by
        dsimp only [f2, f1]; rw [RegFile.get_set_of_ne _ (by decide),
                                                               RegFile.get_set_same _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), h26]⟩))))))
    let f3 := f2.set .x15 lo0
    have s3 := c2_step_alu3 (d := ⟨f3, mkCore2Mem stM, csrs⟩) (rd := .x14) (v := hi1) (by decide)
      (c2_fd 0x2b8 4 ⟨.MUL .x14 .x14 .x11⟩ (by decide))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x14, .x11, rfl, by
        dsimp only [f3, f2, f1]; rw [RegFile.get_set_of_ne _ (by decide),
                                                                   RegFile.get_set_same _
                                                                     (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), h11]⟩)))))))))
    let f4 := f3.set .x14 hi1
    have s4 := c2_step_alu3 (d := ⟨f4, mkCore2Mem stM, csrs⟩) (rd := .x15) (v := lo1) (by decide)
      (c2_fd 0x2bc 4 ⟨.MUL .x15 .x15 .x11⟩ (by decide))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x15, .x11, rfl, by
        dsimp only [f4, f3, f2, f1]; rw [RegFile.get_set_of_ne _ (by decide),
                                                                       RegFile.get_set_same _
                                                                         (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), h11]⟩)))))))))
    let f5 := f4.set .x15 lo1
    have s5 := c2_step_alu3 (d := ⟨f5, mkCore2Mem stM, csrs⟩) (rd := .x14) (v := hi2) (by decide)
      (c2_fd 0x2c0 4 ⟨.MULHU .x14 .x14 .x3⟩ (by decide))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x14, .x3, rfl, by
        dsimp only [f5, f4, f3, f2, f1]; rw [RegFile.get_set_of_ne _
          (by decide), RegFile.get_set_same _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), h3]⟩)))))))))
    let f6 := f5.set .x14 hi2
    have s6 := c2_step_alu3 (d := ⟨f6, mkCore2Mem stM, csrs⟩) (rd := .x15) (v := lo2) (by decide)
      (c2_fd 0x2c4 4 ⟨.MULHU .x15 .x15 .x3⟩ (by decide))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x15, .x3, rfl, by
        dsimp only [f6, f5, f4, f3, f2,
          f1]; rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), h3]⟩)))))))))
    let f7 := f6.set .x15 lo2
    have s7 := c2_step_imm (d := ⟨f7, mkCore2Mem stM,
      csrs⟩) (rd := .x14) (v := hi2 <<< 16) (by decide)
      (c2_fd 0x2c8 2 ⟨.SLLI .x14 .x14 16⟩ (by decide))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x14, 16, rfl, by decide, by
        dsimp only [f7]; rw [RegFile.get_set_of_ne _ (by decide),
                                                           RegFile.get_set_same _
                                                             (by decide)]⟩))))))
    let f8 := f7.set .x14 (hi2 <<< 16)
    have s8 := c2_step_alu3 (d := ⟨f8, mkCore2Mem stM, csrs⟩) (rd := .x14) (v := out) (by decide)
      (c2_fd 0x2ca 2 ⟨.OR .x14 .x14 .x15⟩ (by decide))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x14, .x15, rfl, by
        dsimp only [f8, f7]; rw [RegFile.get_set_same _ (by decide),
                                                              RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)]⟩)))))
    let f9 := f8.set .x14 out
    have hf9Pres : ∀ r : Reg, r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → f9.get r = rf.get r :=
      fun r h13 h14 h15 => by
      dsimp only [f9, f8, f7, f6, f5, f4, f3, f2, f1]
      rw [RegFile.get_set_of_ne _ h14.symm, RegFile.get_set_of_ne _ h14.symm,
        RegFile.get_set_of_ne _ h15.symm, RegFile.get_set_of_ne _ h14.symm,
        RegFile.get_set_of_ne _ h15.symm, RegFile.get_set_of_ne _ h14.symm,
        RegFile.get_set_of_ne _ h15.symm, RegFile.get_set_of_ne _ h14.symm,
        RegFile.get_set_of_ne _ h13.symm]
    have s9 := c2_step_sw_stack (regs := f9) (st := stM) (csrs := csrs) (idx := iw) (by decide)
      (c2_fd 0x2cc 2 ⟨.SW .x14 { base := .x10, offset := .int64 0 }⟩ (by decide))
      (by rw [hf9Pres .x10 (by decide) (by decide) (by decide), h10]; simp [iw])
    rw [RegFile.get_set_same _ (by decide), houtEq] at s9
    let stM1 := c2StackSet stM iw (swarPlantardWord (stM iw) 0x0013afb8#32)
    let n10 := 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + (w + 1)))
    have s10 := c2_step_imm (d := ⟨f9, mkCore2Mem stM1, csrs⟩) (rd := .x10) (v := n10) (by decide)
      (c2_fd 0x2ce 2 ⟨.ADDI .x10 .x10 (.int64 4)⟩ (by decide))
      (Or.inl ⟨.x10, 4, rfl, by
        rw [hf9Pres .x10 (by decide) (by decide) (by decide), h10]; dsimp only [n10]; wnf_omega⟩)
    let f10 := f9.set .x10 n10
    let n6 : BitVec 32 := if t then 0#32 else 1#32
    have s11 := c2_step_imm (d := ⟨f10, mkCore2Mem stM1, csrs⟩) (rd := .x6) (v := n6) (by decide)
      (c2_fd 0x2d0 4 ⟨.XORI .x6 .x6 (.int64 1)⟩ (by decide))
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x6, 1, rfl, by
        rw [RegFile.get_set_of_ne _ (by decide), hf9Pres .x6 (by decide) (by decide) (by decide),
                                          h6]
        cases t <;> decide⟩))))
    let f11 := f10.set .x6 n6
    have s12 := c2_step_branch (d := ⟨f11, mkCore2Mem stM1, csrs⟩) (tgt := 0x2ac) (taken := !t)
      (by decide) (by decide) (by decide) (c2_fd 0x2d4 4 ⟨.BNE .x6 .x0 (.int64 (-40))⟩ (by decide))
      (Or.inr (Or.inl ⟨.x6, .x0, rfl, by
        rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; cases t <;> decide⟩)) (by decide)
    have hPc : (if (!t) = true then 0x2ac else 0x2d4 + 4) = if t then 0x2d8 else 0x2ac := by
      cases t <;> decide
    rw [hPc] at s12
    refine ⟨f11, ?_, RegFile.get_set_same _ (by decide) _,
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
      fun r h6r h10r h13r h14r h15r => by
        dsimp only [f11, f10]; rw [RegFile.get_set_of_ne _ h6r.symm,
          RegFile.get_set_of_ne _ h10r.symm]
        exact hf9Pres r h13r h14r h15r⟩
    have hAll := (((((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans
      s7).trans s8).trans s9).trans s10).trans s11).trans s12
    have hLk : (((((((((((([.fetch 0x2ac#32 4,
      .load (0x09e0#32 + BitVec.ofNat 32 (4 * iw.val)) .W32] ++
      [.fetch 0x2b0#32 4]) ++ [.fetch 0x2b4#32 4]) ++ [.fetch 0x2b8#32 4]) ++
        [.fetch 0x2bc#32 4]) ++
      [.fetch 0x2c0#32 4]) ++ [.fetch 0x2c4#32 4]) ++ [.fetch 0x2c8#32 2]) ++
        [.fetch 0x2ca#32 2]) ++
      [.fetch 0x2cc#32 2, .store (0x09e0#32 + BitVec.ofNat 32 (4 * iw.val)) .W32]) ++
        [.fetch 0x2ce#32 2]) ++
      [.fetch 0x2d0#32 4]) ++ [.fetch 0x2d4#32 4, .branch (!t)]) = c2InttMid8WordLeak w (!t) := rfl
    rwa [hLk] at hAll
  -- 8-group outer loop (`g = 0..7`, `0x2ac → 0x2e0`) via `c2Reach_loop`
  let InvG : Nat → MachineState 32 → Prop := fun g s =>
    ∃ rfG stG, s = ⟨⟨rfG, mkCore2Mem stG, csrs⟩, Int64.ofNat (if g = 8 then 0x2e0 else 0x2ac)⟩ ∧
      rfG.get .x6 = 0#32 ∧ rfG.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 16 * g)) ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x10 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → rfG.get r = r5.get r) ∧
      (∀ i : Fin 392, stG i =
        if 136 ≤ i.val ∧ i.val < 136 + 16 * g ∧ (i.val - 136) % 16 < 2 then
          swarPlantardWord (st i) 0x0013afb8#32 else st i)
  have hInitG : InvG 0 ⟨⟨r5, mkCore2Mem st, csrs⟩, Int64.ofNat 0x2ac⟩ :=
    ⟨r5, st, rfl, by dsimp only [r5]; rw [RegFile.get_set_of_ne _ (by decide),
                       RegFile.get_set_same _ (by decide)],
      by dsimp only [r5, r4, r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
      fun _ _ _ _ _ _ => rfl, fun i => by rw [ite_eq_right (by omega)]⟩
  obtain ⟨sG, hInvG, hLoopG⟩ := c2Reach_loop (n := 8) (Inv := InvG) (Δf := c2InttMid8GrpLeak)
    hInitG fun g hg s hs => by
      rcases hs with ⟨rfG, stG, rfl, h6, h10, hPres, hStG⟩
      simp only [show g ≠ 8 by omega, ↓reduceIte]
      have hR5Pres : ∀ r : Reg, r ≠ .x6 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r5.get r = regs.get r :=
        by
        intro r h6r h10r h11r h12r; dsimp only [r5, r4, r3, r2, r1]
        rw [RegFile.get_set_of_ne _ h12r.symm, RegFile.get_set_of_ne _ h6r.symm,
          RegFile.get_set_of_ne _ h11r.symm, RegFile.get_set_of_ne _ h11r.symm,
          RegFile.get_set_of_ne _ h10r.symm]
      have h3 : rfG.get .x3 = 3329#32 :=
        (hPres .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hR5Pres .x3 (by decide) (by decide) (by decide) (by decide)).trans hx3)
      have h26 : rfG.get .x26 = 0xFFFF#32 :=
        (hPres .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hR5Pres .x26 (by decide) (by decide) (by decide) (by decide)).trans hx26)
      have h11 : rfG.get .x11 = 0x0013afb8#32 :=
        (hPres .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (by dsimp only [r5, r4]; rw [RegFile.get_set_of_ne _ (by decide),
              RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
      have h12 : rfG.get .x12 = 0x09e0#32 + BitVec.ofNat 32 (4 * 264) :=
        (hPres .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (RegFile.get_set_same _ (by decide) _)
      obtain ⟨rf1, hW0, h6_1, h10_1, hP1⟩ :=
        hOneWord rfG stG (16 * g) (by omega) false h3 h11 h26 h6 h10
      let iw0 : Fin 392 := ⟨136 + 16 * g, by omega⟩
      let stG1 := c2StackSet stG iw0 (swarPlantardWord (stG iw0) 0x0013afb8#32)
      obtain ⟨rf2, hW1, h6_2, h10_2, hP2⟩ := hOneWord rf1 stG1 (16 * g + 1) (by omega) true
        ((hP1 .x3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3)
        ((hP1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h11)
        ((hP1 .x26 (by decide) (by decide) (by decide) (by
                                                          decide) (by decide)).trans h26) h6_1 h10_1
      let iw1 : Fin 392 := ⟨136 + (16 * g + 1), by omega⟩
      let stG2 := c2StackSet stG1 iw1 (swarPlantardWord (stG1 iw1) 0x0013afb8#32)
      let n10 := 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 16 * (g + 1)))
      have g0 := c2_step_imm (d := ⟨rf2, mkCore2Mem stG2, csrs⟩) (rd := .x10) (v := n10) (by decide)
        (c2_fd 0x2d8 4 ⟨.ADDI .x10 .x10 (.int64 56)⟩ (by decide))
        (Or.inl ⟨.x10, 56, rfl, by rw [h10_2]; dsimp only [n10]; wnf_omega⟩)
      let rf3 := rf2.set .x10 n10
      have hbne : (rf3.get .x10 != rf3.get .x12) = decide (g + 1 ≠ 8) := by
        rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
          hP2 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
          hP1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide), h12]
        dsimp only [n10]
        by_cases he : g + 1 = 8
        · rw [he]; simp
        · have hne : 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 16 * (g + 1))) ≠
              0x09e0#32 + BitVec.ofNat 32 (4 * 264) := by
            intro h; have h1 := congrArg BitVec.toNat h
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
          simp only [hne, he, bne_iff_ne, ne_eq, not_false_eq_true, decide_true]
      have g1 := c2_step_branch (d := ⟨rf3, mkCore2Mem stG2, csrs⟩) (tgt := 0x2ac)
        (taken := decide (g + 1 ≠ 8)) (by decide) (by decide) (by decide)
        (c2_fd 0x2dc 4 ⟨.BNE .x10 .x12 (.int64 (-48))⟩ (by decide))
        (Or.inr (Or.inl ⟨.x10, .x12, rfl, hbne⟩)) (by decide)
      have hPcG : (if decide (g + 1 ≠ 8) = true then 0x2ac else 0x2dc + 4) =
          if g + 1 = 8 then 0x2e0 else 0x2ac := by by_cases h : g + 1 = 8 <;> simp [h]
      rw [hPcG] at g1
      refine ⟨_, ⟨rf3, stG2, rfl, by rw [RegFile.get_set_of_ne _ (by decide), h6_2]; rfl,
        RegFile.get_set_same _ (by decide) _,
        fun r h6r h10r h13r h14r h15r => by
          rw [RegFile.get_set_of_ne _ h10r.symm, hP2 r h6r h10r h13r h14r h15r,
            hP1 r h6r h10r h13r h14r h15r, hPres r h6r h10r h13r h14r h15r],
        fun i => ?_⟩, ?_⟩
      · have h0st : stG iw0 = st iw0 := by rw [hStG iw0, ite_eq_right (by dsimp only [iw0]; omega)]
        have h1st : stG1 iw1 = st iw1 := by
          dsimp only [stG1]; rw [c2StackSet_ne _ (fun h => by
            have := congrArg Fin.val h; dsimp only [iw0, iw1] at this; omega),
            hStG iw1, ite_eq_right (by dsimp only [iw1]; omega)]
        by_cases hi1 : i = iw1
        · subst hi1; rw [show stG2 iw1 =
            swarPlantardWord (stG1 iw1) 0x0013afb8#32 from c2StackSet_same _ _ _,
            h1st, ite_eq_left (by dsimp only [iw1]; omega)]
        · dsimp only [stG2, stG1]; rw [c2StackSet_ne _ hi1]
          by_cases hi0 : i = iw0
          · subst hi0; rw [c2StackSet_same, h0st, ite_eq_left (by dsimp only [iw0]; omega)]
          · rw [c2StackSet_ne _ hi0, hStG i]
            have hne0 : i.val ≠ 136 + 16 * g := fun h => hi0 (Fin.ext h)
            have hne1 : i.val ≠ 136 + (16 * g + 1) := fun h => hi1 (Fin.ext h)
            by_cases hc : 136 ≤ i.val ∧ i.val < 136 + 16 * g ∧ (i.val - 136) % 16 < 2
            · rw [ite_eq_left hc, ite_eq_left (by omega)]
            · rw [ite_eq_right hc, ite_eq_right (by omega)]
      · have hAllG := ((hW0.trans hW1).trans g0).trans g1
        have hCast : ∀ {s1 s2 l1 l2}, C2Reach s1 s2 l1 → l1 = l2 → C2Reach s1 s2 l2 :=
          fun h e => e ▸ h
        exact hCast hAllG (by
          simp only [c2InttMid8GrpLeak, Bool.not_false, Bool.not_true,
            List.append_assoc, List.cons_append, List.nil_append])
  rcases hInvG with ⟨rfG, stG, rfl, _, _, hPresG, hStG⟩
  simp only [↓reduceIte] at hLoopG
  have hstGEq : stG = swarInttMid8Stack st := funext hStG
  rw [hstGEq] at hLoopG
  have hrfG3 : rfG.get .x3 = 3329#32 := by
    rw [hPresG .x3 (by decide) (by decide) (by decide) (by decide) (by decide)]
    dsimp only [r5, r4, r3, r2, r1]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), hx3]
  -- Bias reset `0x2e0..0x2e8`: `x8 ← packSwar16 (4*q) (4*q)`
  have e0 := c2_step_imm (d := ⟨rfG, mkCore2Mem (swarInttMid8Stack st), csrs⟩) (rd := .x8)
    (v := (3329#32 : BitVec 32) <<< 16) (by decide)
    (c2_fd 0x2e0 4 ⟨.SLLI .x8 .x3 16⟩ (by decide))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x3, 16, rfl, by decide, by rw [hrfG3]⟩))))))
  let re1 := rfG.set .x8 ((3329#32 : BitVec 32) <<< 16)
  have e1 := c2_step_alu3 (d := ⟨re1, mkCore2Mem (swarInttMid8Stack st), csrs⟩) (rd := .x8)
    (v := ((3329#32 : BitVec 32) <<< 16) ||| 3329#32) (by decide)
    (c2_fd 0x2e4 4 ⟨.OR .x8 .x8 .x3⟩ (by decide))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x8, .x3, rfl, by
      rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide), hrfG3]⟩)))))
  let re2 := re1.set .x8 (((3329#32 : BitVec 32) <<< 16) ||| 3329#32)
  have hbias4 : ((((3329#32 : BitVec 32) <<< 16) ||| 3329#32) <<< 2) =
      BitVec.ofNat 32 (packSwar16 (4 * mlkemQ) (4 * mlkemQ)) := by decide
  have e2 := c2_step_imm (d := ⟨re2, mkCore2Mem (swarInttMid8Stack st), csrs⟩) (rd := .x8)
    (v := BitVec.ofNat 32 (packSwar16 (4 * mlkemQ) (4 * mlkemQ))) (by decide)
    (c2_fd 0x2e8 4 ⟨.SLLI .x8 .x8 2⟩ (by decide))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x8, 2, rfl, by decide, by
      rw [RegFile.get_set_same _ (by decide), hbias4]⟩))))))
  let re3 := re2.set .x8 (BitVec.ofNat 32 (packSwar16 (4 * mlkemQ) (4 * mlkemQ)))
  refine ⟨re3, ?_, RegFile.get_set_same _ (by decide) _, fun r h6 h8 h10 h11 h12 h13 h14 h15 => ?_⟩
  · have hAll := (((((((p0.trans p1).trans p2).trans p3).trans p4).trans hLoopG).trans e0).trans
      e1).trans e2
    have hCast : ∀ {s1 s2 l1 l2}, C2Reach s1 s2 l1 → l1 = l2 → C2Reach s1 s2 l2 := fun h e => e ▸ h
    exact hCast hAll (by
      simp only [c2InttMid8Leak, List.append_assoc, List.cons_append, List.nil_append,
        show (0x09e0#32 + BitVec.ofNat 32 (4 * (⟨4,
          by decide⟩ : Fin 392).val)) = 0x09f0#32 by decide,
        show (0x0758#32 + BitVec.ofNat 32 (4 * (⟨1,
          by decide⟩ : Fin 90).val)) = 0x075c#32 by decide])
  · dsimp only [re3, re2, re1]
    rw [RegFile.get_set_of_ne _ h8.symm, RegFile.get_set_of_ne _ h8.symm,
      RegFile.get_set_of_ne _ h8.symm, hPresG r h6 h10 h13 h14 h15]
    dsimp only [r5, r4, r3, r2, r1]
    rw [RegFile.get_set_of_ne _ h12.symm, RegFile.get_set_of_ne _ h6.symm,
      RegFile.get_set_of_ne _ h11.symm, RegFile.get_set_of_ne _ h11.symm,
      RegFile.get_set_of_ne _ h10.symm]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
