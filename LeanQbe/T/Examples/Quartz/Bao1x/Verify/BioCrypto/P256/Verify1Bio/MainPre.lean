/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio.MulModN
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio.PointAdd

/-!
# `main` Input Validation, `Q` On-Curve Check, & Scalar Preparation (`Verify1Bio.MainPre`)

Symbolic verification over `Eventually verifyStep` of:
1. `MainMem` layout helpers for the 640-byte stack/workspace `[0x0d80, 0x1000)` (`sp = 0x0df0`).
2. `main_check_inputs_spec` (`0x9fe..0xa7a`, branching to `0xb88` if invalid): validates
   `1 ≤ r, s < n256`, `qx, qy < p256`, converts `(qx, qy)` to Montgomery form, and verifies
   `qy² ≡ qx³ - 3·qx + b256 (mod p256)` via `prog_qcheck`.
3. `main_scalars_spec` (`0xa7a..0xad4`): reduces `z mod n256`, computes `s⁻¹ mod n256` via
   `beeu_inv_n`, `u1 = (z % n256) * s⁻¹ mod n256`, `u2 = r * s⁻¹ mod n256` via `fe_mul_mod_n`,
   Joye-Yen `x3_1, x3_2` via `make_x3`, zeroes `R = ∞`, and sets loop index `524(sp) ← 256`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. `MainMem` 640-Byte Stack/Workspace Layout (`[0x0d80, 0x1000)`) -/

/-- Exact 160-word (`640 B`) separation layout of `main` (`sp = 0x0df0`):
- `[0x0d80, 0x0df0)`: 28-word callee scratch stack `calStk`
- `[0x0df0, 0x0f70)`: 96-word (12-slot) workspace `ws`
- `[0x0f70, 0x0f90)`: 8-word `u1` (`sp+384`)
- `[0x0f90, 0x0fb4)`: 9-word `x3_1` (`sp+416`)
- `[0x0fb4, 0x0fd4)`: 8-word `u2` (`sp+452`)
- `[0x0fd4, 0x0ff8)`: 9-word `x3_2` (`sp+484`)
- `[0x0ff8, 0x0ffc)`: 1-word `startCyc` (`sp+520`)
- `[0x0ffc, 0x1000)`: 1-word `flagW` (`sp+524`) -/
noncomputable def MainMem (calStk ws u1Ws x31Ws u2Ws x32Ws : List (BitVec 32))
    (startCyc flagW : BitVec 32) (R : Mem 32 → Prop) : Mem 32 → Prop :=
  WordsAt 0x0d80#32 calStk ⋆ (WordsAt 0x0df0#32 ws ⋆ (WordsAt 0x0f70#32 u1Ws ⋆
    (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
      (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))))

/-- Tail frame beyond the 12-slot workspace (`[0x0f70, 0x1000)` + `R`). -/
noncomputable def MainTail (u1Ws x31Ws u2Ws x32Ws : List (BitVec 32))
    (startCyc flagW : BitVec 32) (R : Mem 32 → Prop) : Mem 32 → Prop :=
  WordsAt 0x0f70#32 u1Ws ⋆ (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆
    (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆
      (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))

theorem mainMem_eq_tail (calStk ws u1Ws x31Ws u2Ws x32Ws : List (BitVec 32))
    (startCyc flagW : BitVec 32) (R : Mem 32 → Prop) :
    MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc flagW R =
      WordsAt 0x0d80#32 calStk ⋆ (WordsAt 0x0df0#32 ws ⋆
        MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R) := rfl

theorem calStk_split {calStk : List (BitVec 32)} (hL : calStk.length = 28)
    (k : Nat) (hk : k ≤ 28) :
    WordsAt 0x0d80#32 calStk =
      WordsAt 0x0d80#32 (calStk.take (28 - k)) ⋆
      WordsAt (0x0df0#32 - BitVec.ofNat 32 (4 * k)) (calStk.drop (28 - k)) := by
  have h := WordsAt_append 0x0d80#32 (calStk.take (28 - k)) (calStk.drop (28 - k))
    (by simp only [List.length_take, List.length_drop, hL]; omega)
  rw [List.take_append_drop, List.length_take_of_le (by omega)] at h
  have haddr : 0x0d80#32 + BitVec.ofNat 32 (4 * (28 - k)) = 0x0df0#32 - BitVec.ofNat 32 (4 * k) :=
    by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
      show (0x0d80#32 : BitVec 32).toNat = 0x0d80 from rfl,
      show (0x0df0#32 : BitVec 32).toNat = 0x0df0 from rfl]
    omega
  rwa [haddr] at h

theorem calStk_rejoin {lo hi : List (BitVec 32)} {k : Nat} (hk : k ≤ 28)
    (hlo : lo.length = 28 - k) (hhi : hi.length = k) :
    WordsAt 0x0d80#32 lo ⋆ WordsAt (0x0df0#32 - BitVec.ofNat 32 (4 * k)) hi =
      WordsAt 0x0d80#32 (lo ++ hi) := by
  have h := WordsAt_append 0x0d80#32 lo hi (by simp only [hlo, hhi]; omega)
  have haddr : 0x0d80#32 + BitVec.ofNat 32 (4 * (28 - k)) = 0x0df0#32 - BitVec.ofNat 32 (4 * k) :=
    by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
      show (0x0d80#32 : BitVec 32).toNat = 0x0d80 from rfl,
      show (0x0df0#32 : BitVec 32).toNat = 0x0df0 from rfl]
    omega
  rw [hlo, haddr] at h
  exact h.symm

theorem mainMem_hasWs {dm : Mem 32} {calStk ws u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)}
    {startCyc flagW : BitVec 32} {R : Mem 32 → Prop} (hwsL : ws.length = 96)
    (hm : dm =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc flagW R) :
    MemHasWords dm 0x0df0#32 ws := by
  rw [mainMem_eq_tail] at hm
  have hc := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 calStk) (WordsAt 0x0df0#32 ws)
    (MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
  exact memHasWords_of_sep (hc ▸ hm) (by rw [hwsL]; decide)

theorem mainMem_hasSlot {dm : Mem 32} {calStk ws u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)}
    {startCyc flagW : BitVec 32} {R : Mem 32 → Prop} (hwsL : ws.length = 96)
    (hm : dm =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
    (i : Nat) (hi : i < 12) :
    MemHasWords dm (0x0df0#32 + BitVec.ofNat 32 (32 * i)) (slotWords ws i) := by
  have h1 := memHasWords_slice (mainMem_hasWs hwsL hm) (by rw [hwsL]; decide)
    (off := 8 * i) (len := 8) (by omega)
  simpa only [slotWords, show 4 * (8 * i) = 32 * i by omega] using h1

theorem mainMem_hasFlag {dm : Mem 32} {calStk ws u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)}
    {startCyc flagW : BitVec 32} {R : Mem 32 → Prop}
    (hm : dm =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc flagW R) :
    MemHasU32 dm 0x0ffc#32 flagW := by
  unfold MainMem at hm
  have h1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0ff8#32 [startCyc]) (WordsAt 0x0ffc#32 [flagW]) R
  have h2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0fd4#32 x32Ws) (WordsAt 0x0ffc#32 [flagW])
    (WordsAt 0x0ff8#32 [startCyc] ⋆ R)
  have h3 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0fb4#32 u2Ws) (WordsAt 0x0ffc#32 [flagW])
    (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆ R))
  have h4 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f90#32 x31Ws) (WordsAt 0x0ffc#32 [flagW])
    (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆ R)))
  have h5 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f70#32 u1Ws) (WordsAt 0x0ffc#32 [flagW])
    (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
      (WordsAt 0x0ff8#32 [startCyc] ⋆ R))))
  have h6 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws) (WordsAt 0x0ffc#32 [flagW])
    (WordsAt 0x0f70#32 u1Ws ⋆ (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆
      (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆ R)))))
  have h7 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 calStk) (WordsAt 0x0ffc#32 [flagW])
    (WordsAt 0x0df0#32 ws ⋆ (WordsAt 0x0f70#32 u1Ws ⋆ (WordsAt 0x0f90#32 x31Ws ⋆
      (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆ R))))))
  rw [h1, h2, h3, h4, h5, h6, h7] at hm
  have hw := memHasWords_of_sep hm (by simp)
  simpa using memHasWords_idx hw (by simp) (i := 0) (by simp)

theorem mainMem_hasU1 {dm : Mem 32} {calStk ws u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)}
    {startCyc flagW : BitVec 32} {R : Mem 32 → Prop} (hu1L : u1Ws.length = 8)
    (hm : dm =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc flagW R) :
    MemHasWords dm 0x0f70#32 u1Ws := by
  unfold MainMem at hm
  have h1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws) (WordsAt 0x0f70#32 u1Ws)
    (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
      (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))
  have h2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 calStk) (WordsAt 0x0f70#32 u1Ws)
    (WordsAt 0x0df0#32 ws ⋆ (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆
      (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆
      R))))))
  rw [h1, h2] at hm
  exact memHasWords_of_sep hm (by rw [hu1L]; decide)

theorem mainMem_hasX31 {dm : Mem 32} {calStk ws u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)}
    {startCyc flagW : BitVec 32} {R : Mem 32 → Prop} (hxL : x31Ws.length = 9)
    (hm : dm =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc flagW R) :
    MemHasWords dm 0x0f90#32 x31Ws := by
  unfold MainMem at hm
  have h1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f70#32 u1Ws) (WordsAt 0x0f90#32 x31Ws)
    (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆
      (WordsAt 0x0ffc#32 [flagW] ⋆ R))))
  have h2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws) (WordsAt 0x0f90#32 x31Ws)
    (WordsAt 0x0f70#32 u1Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
      (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))
  have h3 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 calStk) (WordsAt 0x0f90#32 x31Ws)
    (WordsAt 0x0df0#32 ws ⋆ (WordsAt 0x0f70#32 u1Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆
      (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆
      R))))))
  rw [h1, h2, h3] at hm
  exact memHasWords_of_sep hm (by rw [hxL]; decide)

theorem mainMem_hasU2 {dm : Mem 32} {calStk ws u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)}
    {startCyc flagW : BitVec 32} {R : Mem 32 → Prop} (hu2L : u2Ws.length = 8)
    (hm : dm =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc flagW R) :
    MemHasWords dm 0x0fb4#32 u2Ws := by
  unfold MainMem at hm
  have h1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f90#32 x31Ws) (WordsAt 0x0fb4#32 u2Ws)
    (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))
  have h2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f70#32 u1Ws) (WordsAt 0x0fb4#32 u2Ws)
    (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆
      (WordsAt 0x0ffc#32 [flagW] ⋆ R))))
  have h3 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws) (WordsAt 0x0fb4#32 u2Ws)
    (WordsAt 0x0f70#32 u1Ws ⋆ (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fd4#32 x32Ws ⋆
      (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))
  have h4 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 calStk) (WordsAt 0x0fb4#32 u2Ws)
    (WordsAt 0x0df0#32 ws ⋆ (WordsAt 0x0f70#32 u1Ws ⋆ (WordsAt 0x0f90#32 x31Ws ⋆
      (WordsAt 0x0fd4#32 x32Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆
      R))))))
  rw [h1, h2, h3, h4] at hm
  exact memHasWords_of_sep hm (by rw [hu2L]; decide)

theorem mainMem_hasX32 {dm : Mem 32} {calStk ws u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)}
    {startCyc flagW : BitVec 32} {R : Mem 32 → Prop} (hxL : x32Ws.length = 9)
    (hm : dm =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc flagW R) :
    MemHasWords dm 0x0fd4#32 x32Ws := by
  unfold MainMem at hm
  have h1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0fb4#32 u2Ws) (WordsAt 0x0fd4#32 x32Ws)
    (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R))
  have h2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f90#32 x31Ws) (WordsAt 0x0fd4#32 x32Ws)
    (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))
  have h3 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0f70#32 u1Ws) (WordsAt 0x0fd4#32 x32Ws)
    (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆
      (WordsAt 0x0ffc#32 [flagW] ⋆ R))))
  have h4 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws) (WordsAt 0x0fd4#32 x32Ws)
    (WordsAt 0x0f70#32 u1Ws ⋆ (WordsAt 0x0f90#32 x31Ws ⋆ (WordsAt 0x0fb4#32 u2Ws ⋆
      (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R)))))
  have h5 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 calStk) (WordsAt 0x0fd4#32 x32Ws)
    (WordsAt 0x0df0#32 ws ⋆ (WordsAt 0x0f70#32 u1Ws ⋆ (WordsAt 0x0f90#32 x31Ws ⋆
      (WordsAt 0x0fb4#32 u2Ws ⋆ (WordsAt 0x0ff8#32 [startCyc] ⋆ (WordsAt 0x0ffc#32 [flagW] ⋆ R))))))
  rw [h1, h2, h3, h4, h5] at hm
  exact memHasWords_of_sep hm (by rw [hxL]; decide)

theorem framePreserved_main_sub {base : BitVec 32} {n : Nat} {F : Mem 32 → Prop}
    (hF : FramePreserved 0x0d80#32 160 F)
    (hlo : 0x0d80 ≤ base.toNat) (hhi : base.toNat + 4 * n ≤ 0x1000) :
    FramePreserved base n F :=
  fun dm a v hFd ha1 ha2 =>
    hF dm a v hFd (by have : (0x0d80#32 : BitVec 32).toNat = 0x0d80 := rfl; omega)
      (by have : (0x0d80#32 : BitVec 32).toNat = 0x0d80 := rfl; omega)

theorem ret_invalid_step {d : MachineData 32} {post : MachineState 32 → Prop}
    (hcont : post ⟨{ d with regs := d.regs.set .x10 0#32 }, Int64.ofNat 0xb8e⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0xb88⟩ := by
  refine verifyStep_alu (pc := 0xb88) (sz := 2) (op := .ADDI .x10 .x0 (.int64 0))
    (by decide) rfl ?_
  refine verifyStep_jal (pc := 0xb8a) (sz := 2) (tgt := 0xb8e) (rd := .x0) (off := 4)
    (by decide) (by decide) (by decide) (by decide) ?_
  have hr : ((execAluOp 0xb88 d.regs (.ADDI .x10 .x0 (.int64 0))).set .x0 (BitVec.ofNat 32 (0xb8a +
    2))) =
      d.regs.set .x10 0#32 := by
    apply RegFile.ext
    intro r
    by_cases hr0 : r = .x0
    · subst hr0; simp [RegFile.get_x0]
    · by_cases hr10 : r = .x10
      · subst hr10; vreg_norm; exact bv32_pos0
      · simp only [execAluOp, stepAluOp, Option.getD_some,
          RegFile.get_set_of_ne _ (Ne.symm hr0), RegFile.get_set_of_ne _ (Ne.symm hr10)]
  exact .done _ (by simpa only [hr] using hcont)

/-! ## 2. Phase 1 (`0x9fe..0xa7a`): Input Range & `Q` On-Curve Verification -/

private theorem main_qcheck_tail_spec {d7 : MachineData 32}
    {cal7 ws ws7 u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)} {startCyc flagW : BitVec 32}
    {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hcal7L : cal7.length = 28) (hws7L : ws7.length = 96)
    (hF : FramePreserved 0x0d80#32 160 F)
    (hrOk : 1 ≤ slotVal ws 7 ∧ slotVal ws 7 < n256)
    (hsOk : 1 ≤ slotVal ws 6 ∧ slotVal ws 6 < n256)
    (hqxOk : slotVal ws 9 < p256) (hqyOk : slotVal ws 10 < p256)
    (hws7_6 : slotWords ws7 6 = slotWords ws 6)
    (hws7_8 : slotWords ws7 8 = slotWords ws 8)
    (hws7_11 : slotWords ws7 11 = slotWords ws 7)
    (hqxM7 : slotM ws7 9 = toFp (slotVal ws 9))
    (hqyM7 : slotM ws7 10 = toFp (slotVal ws 10))
    (hsp7 : d7.regs.get .x2 = 0x0df0#32)
    (hmem7M : d7.dmem =⋆ MainMem cal7 ws7 u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
    (hFro7 : F d7.dmem ∧ HasVerifyRodata d7.dmem)
    (hValid : ∀ (d' : MachineData 32) (cal' ws' : List (BitVec 32)),
      cal'.length = 28 → ws'.length = 96 →
      1 ≤ slotVal ws 7 → slotVal ws 7 < n256 →
      1 ≤ slotVal ws 6 → slotVal ws 6 < n256 →
      (AffPt.pt (slotVal ws 9) (slotVal ws 10)).onCurve →
      slotWords ws' 6 = slotWords ws 6 →
      slotWords ws' 8 = slotWords ws 8 →
      slotWords ws' 11 = slotWords ws 7 →
      slotM ws' 9 = toFp (slotVal ws 9) →
      slotM ws' 10 = toFp (slotVal ws 10) →
      d'.regs.get .x2 = 0x0df0#32 →
      (d'.dmem =⋆ MainMem cal' ws' u1Ws x31Ws u2Ws x32Ws startCyc flagW R) →
      HasVerifyRodata d'.dmem → F d'.dmem →
      Eventually verifyStep post ⟨d', Int64.ofNat 0xa7a⟩)
    (hInvalid : ∀ (d' : MachineData 32) (cal' ws' : List (BitVec 32)),
      cal'.length = 28 → ws'.length = 96 →
      (decide (1 ≤ slotVal ws 7 ∧ slotVal ws 7 < n256 ∧
        1 ≤ slotVal ws 6 ∧ slotVal ws 6 < n256) &&
       ecdsaP256OnCurveB (slotVal ws 9) (slotVal ws 10)) = false →
      d'.regs.get .x2 = 0x0df0#32 → d'.regs.get .x10 = 0#32 →
      (d'.dmem =⋆ MainMem cal' ws' u1Ws x31Ws u2Ws x32Ws startCyc flagW R) →
      HasVerifyRodata d'.dmem → F d'.dmem →
      post ⟨d', Int64.ofNat 0xb8e⟩) :
    Eventually verifyStep post ⟨d7, Int64.ofNat 0xa56⟩ := by
  let Fro : Mem 32 → Prop := fun dm => F dm ∧ HasVerifyRodata dm
  have hFroAll : FramePreserved 0x0d80#32 160 Fro :=
    framePreserved_and hF (framePreserved_rodata (by decide) (by decide))
  have hFroSub : ∀ (base : BitVec 32) (n : Nat),
      0x0d80 ≤ base.toNat → base.toNat + 4 * n ≤ 0x1000 → FramePreserved base n Fro :=
    fun _ _ hlo hhi => framePreserved_main_sub hFroAll hlo hhi
  refine verifyStep_alu (pc := 0xa56) (sz := 2) (op := .ADDI .x10 .x2 (.int64 128))
    (by decide) rfl ?_
  refine verifyStep_la (pc := 0xa58) (rd := .x11) (addr := 0x0ca4#32) (hi := 0) (lo := 588)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine verifyStep_alu (pc := 0xa60) (sz := 2) (op := .ADDI .x12 .x0 (.int64 8))
    (by decide) rfl ?_
  refine verifyStep_jal (pc := 0xa62) (sz := 2) (tgt := 0x504) (rd := .x1) (off := -1374)
    (by decide) (by decide) (by decide) (by decide) ?_
  have hmemS4 : d7.dmem =⋆ WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 4)) (slotWords ws7 4) ⋆
      ((WordsAt 0x0df0#32 (ws7.take 32) ⋆
        WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 5)) (ws7.drop 40)) ⋆
        (WordsAt 0x0d80#32 cal7 ⋆ MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)) := by
    have hm := hmem7M
    rw [mainMem_eq_tail] at hm
    have c := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 cal7) (WordsAt 0x0df0#32 ws7)
      (MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
    rw [c, wordsAt_ws_slice hws7L (by decide : 4 < 12), Std.ExtHashMap.sep_assoc] at hm
    exact hm
  refine eventually_verifyStep_join (copy_w_spec (n := 8) (retPc := 0xa64)
    (dst := 0x0df0#32 + BitVec.ofNat 32 (32 * 4)) (src := 0x0ca4#32)
    (srcWs := constBMontWords) (by decide) (slotWords_len hws7L (by decide)) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inr (by decide))) (hFroSub _ 8 (by decide) (by decide))
    (by vreg_norm) (by vreg_norm; rw [hsp7]; decide) (by vreg_norm)
    (by vreg_norm; exact bv32_pos8) hmemS4 (hasVerifyRodata_constBMont hFro7.2) hFro7
    fun d8 hlp8 hmem8 hFro8 => ?_)
  have hsp8 : d8.regs.get .x2 = 0x0df0#32 := by rw [hlp8.1]; vreg_norm; exact hsp7
  let ws8 := setSlotWords ws7 4 constBMontWords
  have hws8L : ws8.length = 96 := setSlotWords_len hws7L (by decide) (by decide)
  have hmem8M : d8.dmem =⋆ MainMem cal7 ws8 u1Ws x31Ws u2Ws x32Ws startCyc flagW R := by
    rw [← Std.ExtHashMap.sep_assoc (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 4)) constBMontWords),
      wordsAt_ws_rejoin hws7L (by decide) (by decide)] at hmem8
    rw [mainMem_eq_tail]
    have c := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws8) (WordsAt 0x0d80#32 cal7)
      (MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
    exact c ▸ hmem8
  refine verifyStep_la (pc := 0xa64) (rd := .x10) (addr := 0x0b9c#32) (hi := 0) (lo := 312)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine verifyStep_alu (pc := 0xa6c) (sz := 2) (op := .ADD .x11 .x0 .x2) (by decide) rfl ?_
  refine verifyStep_jal (pc := 0xa6e) (sz := 2) (tgt := 0x8d4) (rd := .x1) (off := -410)
    (by decide) (by decide) (by decide) (by decide) ?_
  have hmemQc : d8.dmem =⋆ WordsAt (0x0df0#32 - 96#32) (cal7.drop 4) ⋆
      (WordsAt 0x0df0#32 ws8 ⋆
        (WordsAt 0x0d80#32 (cal7.take 4) ⋆ MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)) := by
    have hm := hmem8M
    rw [mainMem_eq_tail, calStk_split hcal7L 24 (by decide)] at hm
    simp only [show BitVec.ofNat 32 (4 * 24) = 96#32 by decide,
      show 28 - 24 = 4 by decide, Std.ExtHashMap.sep_assoc] at hm
    have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (cal7.take 4))
      (WordsAt (0x0df0#32 - 96#32) (cal7.drop 4))
      (WordsAt 0x0df0#32 ws8 ⋆ MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
    have c2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (cal7.take 4))
      (WordsAt 0x0df0#32 ws8) (MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
    rw [c1, c2] at hm
    exact hm
  refine eventually_verifyStep_join (exec_ops_spec (retPc := 0xa70) (hs := progQcheckHalfs)
    (fr := fun _ => false) progQcheck_valid (by simp [hcal7L]) hws8L (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (framePreserved_main_sub hF (by decide) (by decide))
    (framePreserved_main_sub hF (by decide) (by decide)) (fun _ hf => by cases hf)
    (by vreg_norm) (by vreg_norm; exact hsp8) (by vreg_norm) (by vreg_norm; exact hsp8)
    hmemQc (hasVerifyRodata_progQcheck hFro8.2) hFro8.2 hFro8.1
    fun d9 stk9 ws9 hstk9L hws9L hM9 hFr9 hTouch9 hsp9 hmem9 hro9 hF9 => ?_)
  let cal9 := cal7.take 4 ++ stk9
  have hcal9L : cal9.length = 28 := by simp [cal9, hcal7L, hstk9L]
  have hmem9M : d9.dmem =⋆ MainMem cal9 ws9 u1Ws x31Ws u2Ws x32Ws startCyc flagW R := by
    rw [mainMem_eq_tail, calStk_split hcal9L 24 (by decide)]
    have htk : cal9.take 4 = cal7.take 4 := by
      dsimp only [cal9]
      rw [List.take_append_of_le_length (by simp [hcal7L]),
        List.take_of_length_le (by simp [hcal7L])]
    have hdr : cal9.drop 4 = stk9 := by
      dsimp only [cal9]
      rw [List.drop_append, List.drop_of_length_le (by simp [hcal7L]),
        List.nil_append, List.length_take_of_le (by omega : 4 ≤ cal7.length),
        Nat.sub_self, List.drop_zero]
    rw [show 28 - 24 = 4 by decide, show BitVec.ofNat 32 (4 * 24) = 96#32 by decide, htk, hdr]
    have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws9)
      (WordsAt 0x0d80#32 (cal7.take 4)) (MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
    have c2 := Std.ExtHashMap.sep_comm_l (WordsAt (0x0df0#32 - 96#32) stk9)
      (WordsAt 0x0d80#32 (cal7.take 4))
      (WordsAt 0x0df0#32 ws9 ⋆ MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
    rw [c1, c2, ← Std.ExtHashMap.sep_assoc (WordsAt 0x0d80#32 (cal7.take 4))] at hmem9
    exact hmem9
  have hqxM_eq : slotM ws8 9 = toFp (slotVal ws 9) := by
    dsimp only [ws8]
    rw [slotM_setSlotWords hws7L (by decide) (by decide) (by decide), ite_eq_right (by decide)]
    exact hqxM7
  have hqyM_eq : slotM ws8 10 = toFp (slotVal ws 10) := by
    dsimp only [ws8]
    rw [slotM_setSlotWords hws7L (by decide) (by decide) (by decide), ite_eq_right (by decide)]
    exact hqyM7
  have hbM_eq : slotM ws8 4 = toFp b256 := by
    dsimp only [ws8]
    rw [slotM_setSlotWords hws7L (by decide) (by decide) (by decide), ite_eq_left rfl,
      evalWords32_constBMont, toFp_toMont_cancel]
  refine verifyStep_aluRun (pc := 0xa70) (n := 2) (pcEnd := 0xa74)
    (ops := [(0xa70, .ADD .x10 .x0 .x2), (0xa72, .ADDI .x11 .x2 (.int64 32))]) (by decide) ?_
  refine verifyStep_jal (pc := 0xa74) (sz := 2) (tgt := 0x54a) (rd := .x1) (off := -1322)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine eventually_verifyStep_join (eq8_spec (retPc := 0xa76)
    (a := 0x0df0#32) (b := 0x0df0#32 + BitVec.ofNat 32 (32 * 1))
    (xs := slotWords ws9 0) (ys := slotWords ws9 1)
    (slotWords_len hws9L (by decide)) (slotWords_len hws9L (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by vreg_norm) (by vreg_norm; exact hsp9) (by vreg_norm; rw [hsp9]; decide)
    (by simpa using mainMem_hasSlot hws9L hmem9M 0 (by decide))
    (mainMem_hasSlot hws9L hmem9M 1 (by decide)) fun d10 hd10m hlp10 ha0_10 => ?_)
  have hsp10 : d10.regs.get .x2 = 0x0df0#32 := by rw [hlp10.1]; vreg_norm; exact hsp9
  refine verifyStep_beq (pc := 0xa76) (sz := 4) (tgt := 0xb88) (rs1 := .x10) (rs2 := .x0)
    (off := 274) (by decide) (by decide) (by decide) (by decide) ?_
  rw [ha0_10, RegFile.get_x0]
  have hfr0 : slotVal ws9 0 < p256 := hFr9 0 progQcheck_frozen.1
  have hfr1 : slotVal ws9 1 < p256 := hFr9 1 progQcheck_frozen.2
  have hm0_9 : slotM ws9 0 = toFp (slotVal ws 10) * toFp (slotVal ws 10) := by
    have hm := hM9 0
    rw [(progQcheck_eval (fun i => slotM ws8 i.val)).1] at hm
    change slotM ws9 0 = slotM ws8 10 * slotM ws8 10 at hm
    rw [hqyM_eq] at hm
    exact hm
  have hm1_9 : slotM ws9 1 =
      toFp (slotVal ws 9) * toFp (slotVal ws 9) * toFp (slotVal ws 9) -
      (toFp (slotVal ws 9) + toFp (slotVal ws 9) + toFp (slotVal ws 9)) + toFp b256 := by
    have hm := hM9 1
    rw [(progQcheck_eval (fun i => slotM ws8 i.val)).2] at hm
    change slotM ws9 1 = slotM ws8 9 * slotM ws8 9 * slotM ws8 9 -
      (slotM ws8 9 + slotM ws8 9 + slotM ws8 9) + slotM ws8 4 at hm
    rw [hqxM_eq, hbM_eq] at hm
    exact hm
  have ha256Fp : toFp a256 = -(3 : Fin p256) := by decide
  have hEqCurve : evalWords32 (slotWords ws9 0) = evalWords32 (slotWords ws9 1) ↔
      (AffPt.pt (slotVal ws 9) (slotVal ws 10)).onCurve := by
    have h01 : evalWords32 (slotWords ws9 0) = evalWords32 (slotWords ws9 1) ↔
        slotM ws9 0 = slotM ws9 1 := by
      constructor
      · intro heq; unfold slotM slotVal; rw [heq]
      · intro heq
        unfold slotM at heq
        rw [Fin.mul_comm (toFp (slotVal ws9 0)), Fin.mul_comm (toFp (slotVal ws9 1))] at heq
        have h1 := fp_mul_cancel toFp_p256RInv_ne_zero heq
        have h2 := congrArg Fin.val h1
        rw [toFp_val_of_lt hfr0, toFp_val_of_lt hfr1] at h2
        exact h2
    rw [h01, hm0_9, hm1_9]
    constructor
    · intro hfeq
      refine ⟨hqxOk, hqyOk, ?_⟩
      have h1 : toFp (fpSqr (slotVal ws 10)) =
          toFp (fpAdd (fpAdd (fpMul (fpSqr (slotVal ws 9)) (slotVal ws 9))
            (fpMul a256 (slotVal ws 9))) b256) := by
        simp only [toFp_add, toFp_mul, toFp_sqr, ha256Fp]
        grobner
      have h2 := congrArg Fin.val h1
      have hltL : fpSqr (slotVal ws 10) < p256 := Nat.mod_lt _ (by decide : 0 < p256)
      have hltR : fpAdd (fpAdd (fpMul (fpSqr (slotVal ws 9)) (slotVal ws 9))
          (fpMul a256 (slotVal ws 9))) b256 < p256 := Nat.mod_lt _ (by decide : 0 < p256)
      rw [toFp_val_of_lt hltL, toFp_val_of_lt hltR] at h2
      exact h2
    · intro ⟨_, _, hc⟩
      have h1 := congrArg toFp hc
      simp only [toFp_add, toFp_mul, toFp_sqr, ha256Fp] at h1
      grobner
  by_cases hQc : evalWords32 (slotWords ws9 0) = evalWords32 (slotWords ws9 1)
  · rw [ite_eq_left hQc, ite_eq_right (by decide : 1#32 ≠ 0#32)]
    have hQon := hEqCurve.mp hQc
    have hws9_6 : slotWords ws9 6 = slotWords ws 6 := by
      have h1 : slotWords ws9 6 = slotWords ws8 6 := hTouch9 6 progQcheck_untouched.2.2.2.1
      rw [h1]; dsimp only [ws8]
      rw [slotWords_setSlotWords hws7L (by decide) (by decide) (by decide),
        ite_eq_right (by decide)]
      exact hws7_6
    have hws9_8 : slotWords ws9 8 = slotWords ws 8 := by
      have h1 : slotWords ws9 8 = slotWords ws8 8 := hTouch9 8 progQcheck_untouched.2.2.2.2.2
      rw [h1]; dsimp only [ws8]
      rw [slotWords_setSlotWords hws7L (by decide) (by decide) (by decide),
        ite_eq_right (by decide)]
      exact hws7_8
    have hws9_11 : slotWords ws9 11 = slotWords ws 7 := by
      have h1 : slotWords ws9 11 = slotWords ws8 11 := hTouch9 11 progQcheck_untouched.2.2.1
      rw [h1]; dsimp only [ws8]
      rw [slotWords_setSlotWords hws7L (by decide) (by decide) (by decide),
        ite_eq_right (by decide)]
      exact hws7_11
    have hws9_9M : slotM ws9 9 = toFp (slotVal ws 9) := by
      have h1 : slotWords ws9 9 = slotWords ws8 9 := hTouch9 9 progQcheck_untouched.1
      unfold slotM slotVal at hqxM_eq ⊢; rw [h1]; exact hqxM_eq
    have hws9_10M : slotM ws9 10 = toFp (slotVal ws 10) := by
      have h1 : slotWords ws9 10 = slotWords ws8 10 := hTouch9 10 progQcheck_untouched.2.1
      unfold slotM slotVal at hqyM_eq ⊢; rw [h1]; exact hqyM_eq
    exact hValid d10 cal9 ws9 hcal9L hws9L hrOk.1 hrOk.2 hsOk.1 hsOk.2 hQon
      hws9_6 hws9_8 hws9_11 hws9_9M hws9_10M hsp10 (hd10m.symm ▸ hmem9M)
      (hd10m.symm ▸ hro9) (hd10m.symm ▸ hF9)
  · rw [ite_eq_right hQc, ite_eq_left rfl]
    have hNotOn : ecdsaP256OnCurveB (slotVal ws 9) (slotVal ws 10) = false := by
      unfold ecdsaP256OnCurveB
      rw [decide_eq_false_iff_not]
      intro hc
      exact hQc (hEqCurve.mpr hc)
    exact ret_invalid_step (hInvalid _ cal9 ws9 hcal9L hws9L (by simp [hNotOn])
      (by vreg_norm; exact hsp10) (by vreg_norm) (hd10m.symm ▸ hmem9M)
      (hd10m.symm ▸ hro9) (hd10m.symm ▸ hF9))

/-- Phase 1 of `main` (`0x9fe..0xa7a`): validates `1 ≤ r, s < n256` and `ecdsaP256OnCurveB qx qy`.
On failure, jumps to `0xb8e` with `x10 = 0#32`. On success, reaches `0xa7a` with `qx, qy` in
Montgomery form in slots 9, 10, `r` in slot 11, `s` in slot 6, `z` in slot 8. -/
theorem main_check_inputs_spec {d : MachineData 32}
    {calStk ws u1Ws x31Ws u2Ws x32Ws : List (BitVec 32)} {startCyc flagW : BitVec 32}
    {R F : Mem 32 → Prop} {post : MachineState 32 → Prop}
    (hcalL : calStk.length = 28) (hwsL : ws.length = 96)
    (hF : FramePreserved 0x0d80#32 160 F)
    (hsp : d.regs.get .x2 = 0x0df0#32)
    (hmem : d.dmem =⋆ MainMem calStk ws u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
    (hro : HasVerifyRodata d.dmem) (hFd : F d.dmem)
    (hInvalid : ∀ (d' : MachineData 32) (cal' ws' : List (BitVec 32)),
      cal'.length = 28 → ws'.length = 96 →
      (decide (1 ≤ slotVal ws 7 ∧ slotVal ws 7 < n256 ∧ 1 ≤ slotVal ws 6 ∧ slotVal ws 6 < n256) &&
        ecdsaP256OnCurveB (slotVal ws 9) (slotVal ws 10)) = false →
      d'.regs.get .x2 = 0x0df0#32 → d'.regs.get .x10 = 0#32 →
      (d'.dmem =⋆ MainMem cal' ws' u1Ws x31Ws u2Ws x32Ws startCyc flagW R) →
      HasVerifyRodata d'.dmem → F d'.dmem → post ⟨d', Int64.ofNat 0xb8e⟩)
    (hValid : ∀ (d' : MachineData 32) (cal' ws' : List (BitVec 32)),
      cal'.length = 28 → ws'.length = 96 →
      1 ≤ slotVal ws 7 → slotVal ws 7 < n256 →
      1 ≤ slotVal ws 6 → slotVal ws 6 < n256 →
      (AffPt.pt (slotVal ws 9) (slotVal ws 10)).onCurve →
      slotWords ws' 6 = slotWords ws 6 →
      slotWords ws' 8 = slotWords ws 8 →
      slotWords ws' 11 = slotWords ws 7 →
      slotM ws' 9 = toFp (slotVal ws 9) →
      slotM ws' 10 = toFp (slotVal ws 10) →
      d'.regs.get .x2 = 0x0df0#32 →
      (d'.dmem =⋆ MainMem cal' ws' u1Ws x31Ws u2Ws x32Ws startCyc flagW R) →
      HasVerifyRodata d'.dmem → F d'.dmem →
      Eventually verifyStep post ⟨d', Int64.ofNat 0xa7a⟩) :
    Eventually verifyStep post ⟨d, Int64.ofNat 0x9fe⟩ := by
  let Fro : Mem 32 → Prop := fun dm => F dm ∧ HasVerifyRodata dm
  have hFroAll : FramePreserved 0x0d80#32 160 Fro :=
    framePreserved_and hF (framePreserved_rodata (by decide) (by decide))
  have hFroSub : ∀ (base : BitVec 32) (n : Nat),
      0x0d80 ≤ base.toNat → base.toNat + 4 * n ≤ 0x1000 → FramePreserved base n Fro :=
    fun base n h1 h2 => framePreserved_main_sub hFroAll h1 h2
  -- Copy `r` (`sp+224` = slot 7) to `sp+352` (slot 11)
  refine verifyStep_aluRun (pc := 0x9fe) (n := 3) (pcEnd := 0xa04)
    (ops := [(0x9fe, .ADDI .x10 .x2 (.int64 352)), (0xa00, .ADDI .x11 .x2 (.int64 224)),
      (0xa02, .ADDI .x12 .x0 (.int64 8))]) (by decide) ?_
  refine verifyStep_jal (pc := 0xa04) (sz := 2) (tgt := 0x504) (rd := .x1) (off := -1280)
    (by decide) (by decide) (by decide) (by decide) ?_
  have hmemS11 : d.dmem =⋆ WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 11)) (slotWords ws 11) ⋆
      ((WordsAt 0x0df0#32 (ws.take 88) ⋆
        WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 12)) (ws.drop 96)) ⋆
        (WordsAt 0x0d80#32 calStk ⋆ MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)) := by
    rw [mainMem_eq_tail] at hmem
    have c := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 calStk) (WordsAt 0x0df0#32 ws)
      (MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
    rw [c, wordsAt_ws_slice hwsL (by decide : 11 < 12), Std.ExtHashMap.sep_assoc] at hmem
    exact hmem
  have hhas7 : MemHasWords d.dmem (0x0df0#32 + BitVec.ofNat 32 (32 * 7)) (slotWords ws 7) :=
    mainMem_hasSlot hwsL hmem 7 (by decide)
  refine eventually_verifyStep_join (copy_w_spec (n := 8) (retPc := 0xa06)
    (dst := 0x0df0#32 + BitVec.ofNat 32 (32 * 11)) (src := 0x0df0#32 + BitVec.ofNat 32 (32 * 7))
    (srcWs := slotWords ws 7) (by decide) (slotWords_len hwsL (by decide))
    (slotWords_len hwsL (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (Or.inr (Or.inr (by decide))) (hFroSub _ 8 (by decide) (by decide))
    (by vreg_norm) (by vreg_norm; rw [hsp]; decide) (by vreg_norm; rw [hsp]; decide)
    (by vreg_norm; exact bv32_pos8) hmemS11 hhas7 ⟨hFd, hro⟩ fun d1 hlp1 hmem1 hFro1 => ?_)
  have hsp1 : d1.regs.get .x2 = 0x0df0#32 := by rw [hlp1.1]; vreg_norm; exact hsp
  let ws1 := setSlotWords ws 11 (slotWords ws 7)
  have hws1L : ws1.length = 96 := setSlotWords_len hwsL (slotWords_len hwsL (by decide)) (by decide)
  have hmem1M : d1.dmem =⋆ MainMem calStk ws1 u1Ws x31Ws u2Ws x32Ws startCyc flagW R := by
    rw [← Std.ExtHashMap.sep_assoc (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 *
      11)) (slotWords ws 7)),
      wordsAt_ws_rejoin hwsL (slotWords_len hwsL (by decide)) (by decide)] at hmem1
    rw [mainMem_eq_tail]
    have c := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws1) (WordsAt 0x0d80#32 calStk)
      (MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
    exact c ▸ hmem1
  have hws1_s : ∀ j, j < 12 → slotWords ws1 j = if j = 11 then slotWords ws 7 else slotWords ws j :=
    fun j hj => slotWords_setSlotWords hwsL (slotWords_len hwsL (by decide)) (by decide) hj
  -- Check `1 ≤ r < n256` (`0xa06..0xa0a`)
  refine verifyStep_alu (pc := 0xa06) (sz := 2) (op := .ADDI .x10 .x2 (.int64 352))
    (by decide) rfl ?_
  refine verifyStep_jal (pc := 0xa08) (sz := 2) (tgt := 0x8ba) (rd := .x1) (off := -334)
    (by decide) (by decide) (by decide) (by decide) ?_
  refine eventually_verifyStep_join (chk_1_lt_n_spec (retPc := 0xa0a) (base := 0x0df0#32 +
    BitVec.ofNat 32 (32 * 11))
    (xs := slotWords ws1 11) (slotWords_len hws1L (by decide)) (by decide) (by decide) (by decide)
    (by decide) (by vreg_norm) (by vreg_norm; rw [hsp1]; decide)
    (mainMem_hasSlot hws1L hmem1M 11 (by decide)) hFro1.2 fun d2 hd2m hsp2 ha0_2 => ?_)
  have hsp2' : d2.regs.get .x2 = 0x0df0#32 := by rw [hsp2]; vreg_norm; exact hsp1
  refine verifyStep_beq (pc := 0xa0a) (sz := 4) (tgt := 0xb88) (rs1 := .x10) (rs2 := .x0)
    (off := 382) (by decide) (by decide) (by decide) (by decide) ?_
  rw [ha0_2, RegFile.get_x0, hws1_s 11 (by decide), ite_eq_left rfl]
  by_cases hrOk : 1 ≤ slotVal ws 7 ∧ slotVal ws 7 < n256
  · rw [ite_eq_left (by exact hrOk : 1 ≤ evalWords32 (slotWords ws 7) ∧
      evalWords32 (slotWords ws 7) < n256), ite_eq_right (by decide : 1#32 ≠ 0#32)]
    -- Check `1 ≤ s < n256` (`0xa0e..0xa12`)
    refine verifyStep_alu (pc := 0xa0e) (sz := 2) (op := .ADDI .x10 .x2 (.int64 192))
      (by decide) rfl ?_
    refine verifyStep_jal (pc := 0xa10) (sz := 2) (tgt := 0x8ba) (rd := .x1) (off := -342)
      (by decide) (by decide) (by decide) (by decide) ?_
    refine eventually_verifyStep_join (chk_1_lt_n_spec (retPc := 0xa12)
      (base := 0x0df0#32 + BitVec.ofNat 32 (32 * 6)) (xs := slotWords ws1 6)
      (slotWords_len hws1L (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by vreg_norm) (by vreg_norm; rw [hsp2']; decide)
      (hd2m.symm ▸ mainMem_hasSlot hws1L hmem1M 6 (by decide)) (hd2m.symm ▸ hFro1.2)
      fun d3 hd3m hsp3 ha0_3 => ?_)
    have hsp3' : d3.regs.get .x2 = 0x0df0#32 := by rw [hsp3]; vreg_norm; exact hsp2'
    have hd3m' : d3.dmem = d1.dmem := hd3m.trans hd2m
    refine verifyStep_beq (pc := 0xa12) (sz := 4) (tgt := 0xb88) (rs1 := .x10) (rs2 := .x0)
      (off := 374) (by decide) (by decide) (by decide) (by decide) ?_
    rw [ha0_3, RegFile.get_x0, hws1_s 6 (by decide), ite_eq_right (by decide : 6 ≠ 11)]
    by_cases hsOk : 1 ≤ slotVal ws 6 ∧ slotVal ws 6 < n256
    · rw [ite_eq_left (by exact hsOk : 1 ≤ evalWords32 (slotWords ws 6) ∧
        evalWords32 (slotWords ws 6) < n256), ite_eq_right (by decide : 1#32 ≠ 0#32)]
      -- Check `qx < p256` (`0xa16..0xa22`)
      refine verifyStep_alu (pc := 0xa16) (sz := 2) (op := .ADDI .x10 .x2 (.int64 288))
        (by decide) rfl ?_
      refine verifyStep_la (pc := 0xa18) (rd := .x11) (addr := 0x0c24#32) (hi := 0) (lo := 524)
        (by decide) (by decide) (by decide) (by decide) ?_
      refine verifyStep_jal (pc := 0xa20) (sz := 2) (tgt := 0x564) (rd := .x1) (off := -1212)
        (by decide) (by decide) (by decide) (by decide) ?_
      refine eventually_verifyStep_join (lt8_spec (retPc := 0xa22)
        (a := 0x0df0#32 + BitVec.ofNat 32 (32 * 9)) (b := 0x0c24#32)
        (xs := slotWords ws1 9) (ys := constPWords) (slotWords_len hws1L (by decide)) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by vreg_norm) (by vreg_norm; rw [hsp3']; decide) (by vreg_norm)
        (hd3m'.symm ▸ mainMem_hasSlot hws1L hmem1M 9 (by decide))
        (hasVerifyRodata_constP (hd3m'.symm ▸ hFro1.2)) fun d4 hd4m hlp4 ha0_4 => ?_)
      have hsp4' : d4.regs.get .x2 = 0x0df0#32 := by rw [hlp4.1]; vreg_norm; exact hsp3'
      have hd4m' : d4.dmem = d1.dmem := hd4m.trans hd3m'
      refine verifyStep_beq (pc := 0xa22) (sz := 4) (tgt := 0xb88) (rs1 := .x10) (rs2 := .x0)
        (off := 358) (by decide) (by decide) (by decide) (by decide) ?_
      rw [ha0_4, RegFile.get_x0, evalWords32_constP, hws1_s 9 (by decide),
        ite_eq_right (by decide : 9 ≠ 11)]
      by_cases hqxOk : slotVal ws 9 < p256
      · rw [ite_eq_left (by exact hqxOk : evalWords32 (slotWords ws 9) < p256),
          ite_eq_right (by decide : 1#32 ≠ 0#32)]
        -- Check `qy < p256` (`0xa26..0xa32`)
        refine verifyStep_alu (pc := 0xa26) (sz := 2) (op := .ADDI .x10 .x2 (.int64 320))
          (by decide) rfl ?_
        refine verifyStep_la (pc := 0xa28) (rd := .x11) (addr := 0x0c24#32) (hi := 0) (lo := 508)
          (by decide) (by decide) (by decide) (by decide) ?_
        refine verifyStep_jal (pc := 0xa30) (sz := 2) (tgt := 0x564) (rd := .x1) (off := -1228)
          (by decide) (by decide) (by decide) (by decide) ?_
        refine eventually_verifyStep_join (lt8_spec (retPc := 0xa32)
          (a := 0x0df0#32 + BitVec.ofNat 32 (32 * 10)) (b := 0x0c24#32)
          (xs := slotWords ws1 10) (ys := constPWords) (slotWords_len hws1L (by decide)) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by vreg_norm) (by vreg_norm; rw [hsp4']; decide) (by vreg_norm)
          (hd4m'.symm ▸ mainMem_hasSlot hws1L hmem1M 10 (by decide))
          (hasVerifyRodata_constP (hd4m'.symm ▸ hFro1.2)) fun d5 hd5m hlp5 ha0_5 => ?_)
        have hsp5' : d5.regs.get .x2 = 0x0df0#32 := by rw [hlp5.1]; vreg_norm; exact hsp4'
        have hd5m' : d5.dmem = d1.dmem := hd5m.trans hd4m'
        refine verifyStep_beq (pc := 0xa32) (sz := 4) (tgt := 0xb88) (rs1 := .x10) (rs2 := .x0)
          (off := 342) (by decide) (by decide) (by decide) (by decide) ?_
        rw [ha0_5, RegFile.get_x0, evalWords32_constP, hws1_s 10 (by decide),
          ite_eq_right (by decide : 10 ≠ 11)]
        by_cases hqyOk : slotVal ws 10 < p256
        · rw [ite_eq_left (by exact hqyOk : evalWords32 (slotWords ws 10) < p256),
            ite_eq_right (by decide : 1#32 ≠ 0#32)]
          -- Convert `qx` (slot 9) to Montgomery form via `fe_mul` (`0xa36..0xa42`)
          refine verifyStep_aluRun (pc := 0xa36) (n := 2) (pcEnd := 0xa3a)
            (ops := [(0xa36, .ADDI .x10 .x2 (.int64 288)), (0xa38, .ADD .x11 .x0 .x10)])
            (by decide) ?_
          refine verifyStep_la (pc := 0xa3a) (rd := .x12) (addr := 0x0c64#32) (hi := 0) (lo := 554)
            (by decide) (by decide) (by decide) (by decide) ?_
          refine verifyStep_jal (pc := 0xa42) (sz := 4) (tgt := 0x0f8) (rd := .x1) (off := -2378)
            (by decide) (by decide) (by decide) (by decide) ?_
          have hmemMul9 : d5.dmem =⋆ WordsAt (0x0df0#32 - 80#32) (calStk.drop 8) ⋆
              (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 9)) (slotWords ws1 9) ⋆
                ((WordsAt 0x0df0#32 (ws1.take 72) ⋆
                  WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 10)) (ws1.drop 80)) ⋆
                  (WordsAt 0x0d80#32 (calStk.take 8) ⋆
                    MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R))) := by
            rw [hd5m']
            have hm := hmem1M
            rw [mainMem_eq_tail, calStk_split hcalL 20 (by decide),
              wordsAt_ws_slice hws1L (by decide : 9 < 12)] at hm
            simp only [show BitVec.ofNat 32 (4 * 20) = 80#32 by decide,
              show 28 - 20 = 8 by decide, Std.ExtHashMap.sep_assoc] at hm
            have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (calStk.take 8))
              (WordsAt (0x0df0#32 - 80#32) (calStk.drop 8))
              (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 9)) (slotWords ws1 9) ⋆
                (WordsAt 0x0df0#32 (ws1.take 72) ⋆
                  (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 10)) (ws1.drop 80) ⋆
                    MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)))
            have c2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (calStk.take 8))
              (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 9)) (slotWords ws1 9))
              (WordsAt 0x0df0#32 (ws1.take 72) ⋆
                (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 10)) (ws1.drop 80) ⋆
                  MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R))
            have c3 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (calStk.take 8))
              (WordsAt 0x0df0#32 (ws1.take 72))
              (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 10)) (ws1.drop 80) ⋆
                MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
            have c4 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (calStk.take 8))
              (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 10)) (ws1.drop 80))
              (MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
            rw [c1, c2, c3, c4] at hm
            simpa only [Std.ExtHashMap.sep_assoc] using hm
          refine eventually_verifyStep_join (fe_mul_spec (retPc := 0xa46) (sp := 0x0df0#32)
            (dst := 0x0df0#32 + BitVec.ofNat 32 (32 * 9))
            (a := 0x0df0#32 + BitVec.ofNat 32 (32 * 9)) (b := 0x0c64#32)
            (aWs := slotWords ws1 9) (bWs := constR2pWords)
            (slotWords_len hws1L (by decide)) (by decide) (slotWords_len hws1L (by decide))
            (by simp [hcalL]) (by decide) (by decide) (by decide) (by decide) (by decide) (by
              decide)
            (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide)) (Or.inr (by
              decide))
            (hFroSub _ 8 (by decide) (by decide)) (hFroSub _ 20 (by decide) (by decide))
            (by vreg_norm) (by vreg_norm; exact hsp5') (by vreg_norm; rw [hsp5']; decide)
            (by vreg_norm; rw [hsp5']; decide) (by vreg_norm)
            (hd5m'.symm ▸ mainMem_hasSlot hws1L hmem1M 9 (by decide))
            (hasVerifyRodata_constR2p (hd5m'.symm ▸ hFro1.2)) hmemMul9 (hd5m'.symm ▸ hFro1)
            fun d6 qxM stk6 hqxML hstk6L hqxMEq hsp6 _ hmem6 hFro6 => ?_)
          let cal6 := calStk.take 8 ++ stk6
          let ws6 := setSlotWords ws1 9 qxM
          have hcal6L : cal6.length = 28 := by simp [cal6, hcalL, hstk6L]
          have hws6L : ws6.length = 96 := setSlotWords_len hws1L hqxML (by decide)
          have hmem6M : d6.dmem =⋆ MainMem cal6 ws6 u1Ws x31Ws u2Ws x32Ws startCyc flagW R := by
            rw [mainMem_eq_tail, calStk_split hcal6L 20 (by decide)]
            have htk : cal6.take 8 = calStk.take 8 := by
              dsimp only [cal6]; rw [List.take_append_of_le_length (by simp [hcalL]),
                List.take_of_length_le (by simp [hcalL])]
            have hdr : cal6.drop 8 = stk6 := by
              dsimp only [cal6]; rw [List.drop_append, List.drop_of_length_le (by simp [hcalL]),
                List.nil_append, List.length_take_of_le (by omega : 8 ≤ calStk.length),
                Nat.sub_self, List.drop_zero]
            rw [show 28 - 20 = 8 by decide, show BitVec.ofNat 32 (4 * 20) = 80#32 by decide,
              htk, hdr]
            rw [← Std.ExtHashMap.sep_assoc (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 9)) qxM),
              wordsAt_ws_rejoin hws1L hqxML (by decide)] at hmem6
            have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws6)
              (WordsAt 0x0d80#32 (calStk.take 8)) (MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
            have c2 := Std.ExtHashMap.sep_comm_l (WordsAt (0x0df0#32 - 80#32) stk6)
              (WordsAt 0x0d80#32 (calStk.take 8))
              (WordsAt 0x0df0#32 ws6 ⋆ MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
            rw [c1, c2, ← Std.ExtHashMap.sep_assoc (WordsAt 0x0d80#32 (calStk.take 8))] at hmem6
            exact hmem6
          -- Convert `qy` (slot 10) to Montgomery form via `fe_mul` (`0xa46..0xa52`)
          refine verifyStep_aluRun (pc := 0xa46) (n := 2) (pcEnd := 0xa4a)
            (ops := [(0xa46, .ADDI .x10 .x2 (.int64 320)), (0xa48, .ADD .x11 .x0 .x10)])
            (by decide) ?_
          refine verifyStep_la (pc := 0xa4a) (rd := .x12) (addr := 0x0c64#32) (hi := 0) (lo := 538)
            (by decide) (by decide) (by decide) (by decide) ?_
          refine verifyStep_jal (pc := 0xa52) (sz := 4) (tgt := 0x0f8) (rd := .x1) (off := -2394)
            (by decide) (by decide) (by decide) (by decide) ?_
          have hmemMul10 : d6.dmem =⋆ WordsAt (0x0df0#32 - 80#32) (cal6.drop 8) ⋆
              (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 10)) (slotWords ws6 10) ⋆
                ((WordsAt 0x0df0#32 (ws6.take 80) ⋆
                  WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 11)) (ws6.drop 88)) ⋆
                  (WordsAt 0x0d80#32 (cal6.take 8) ⋆
                    MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R))) := by
            have hm := hmem6M
            rw [mainMem_eq_tail, calStk_split hcal6L 20 (by decide),
              wordsAt_ws_slice hws6L (by decide : 10 < 12)] at hm
            simp only [show BitVec.ofNat 32 (4 * 20) = 80#32 by decide,
              show 28 - 20 = 8 by decide, Std.ExtHashMap.sep_assoc] at hm
            have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (cal6.take 8))
              (WordsAt (0x0df0#32 - 80#32) (cal6.drop 8))
              (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 10)) (slotWords ws6 10) ⋆
                (WordsAt 0x0df0#32 (ws6.take 80) ⋆
                  (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 11)) (ws6.drop 88) ⋆
                    MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)))
            have c2 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (cal6.take 8))
              (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 10)) (slotWords ws6 10))
              (WordsAt 0x0df0#32 (ws6.take 80) ⋆
                (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 11)) (ws6.drop 88) ⋆
                  MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R))
            have c3 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (cal6.take 8))
              (WordsAt 0x0df0#32 (ws6.take 80))
              (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 11)) (ws6.drop 88) ⋆
                MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
            have c4 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0d80#32 (cal6.take 8))
              (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 11)) (ws6.drop 88))
              (MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
            rw [c1, c2, c3, c4] at hm
            simpa only [Std.ExtHashMap.sep_assoc] using hm
          refine eventually_verifyStep_join (fe_mul_spec (retPc := 0xa56) (sp := 0x0df0#32)
            (dst := 0x0df0#32 + BitVec.ofNat 32 (32 * 10))
            (a := 0x0df0#32 + BitVec.ofNat 32 (32 * 10)) (b := 0x0c64#32)
            (aWs := slotWords ws6 10) (bWs := constR2pWords)
            (slotWords_len hws6L (by decide)) (by decide) (slotWords_len hws6L (by decide))
            (by simp [hcal6L]) (by decide) (by decide) (by decide) (by decide) (by decide) (by
              decide)
            (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide)) (Or.inr (by
              decide))
            (hFroSub _ 8 (by decide) (by decide)) (hFroSub _ 20 (by decide) (by decide))
            (by vreg_norm) (by vreg_norm; exact hsp6) (by vreg_norm; rw [hsp6]; decide)
            (by vreg_norm; rw [hsp6]; decide) (by vreg_norm)
            (mainMem_hasSlot hws6L hmem6M 10 (by decide)) (hasVerifyRodata_constR2p hFro6.2)
            hmemMul10 hFro6 fun d7 qyM stk7 hqyML hstk7L hqyMEq hsp7 _ hmem7 hFro7 => ?_)
          let cal7 := cal6.take 8 ++ stk7
          let ws7 := setSlotWords ws6 10 qyM
          have hcal7L : cal7.length = 28 := by simp [cal7, hcal6L, hstk7L]
          have hws7L : ws7.length = 96 := setSlotWords_len hws6L hqyML (by decide)
          have hmem7M : d7.dmem =⋆ MainMem cal7 ws7 u1Ws x31Ws u2Ws x32Ws startCyc flagW R := by
            rw [mainMem_eq_tail, calStk_split hcal7L 20 (by decide)]
            have htk : cal7.take 8 = cal6.take 8 := by
              dsimp only [cal7]; rw [List.take_append_of_le_length (by simp [hcal6L]),
                List.take_of_length_le (by simp [hcal6L])]
            have hdr : cal7.drop 8 = stk7 := by
              dsimp only [cal7]; rw [List.drop_append, List.drop_of_length_le (by simp [hcal6L]),
                List.nil_append, List.length_take_of_le (by omega : 8 ≤ cal6.length),
                Nat.sub_self, List.drop_zero]
            rw [show 28 - 20 = 8 by decide, show BitVec.ofNat 32 (4 * 20) = 80#32 by decide,
              htk, hdr]
            rw [← Std.ExtHashMap.sep_assoc (WordsAt (0x0df0#32 + BitVec.ofNat 32 (32 * 10)) qyM),
              wordsAt_ws_rejoin hws6L hqyML (by decide)] at hmem7
            have c1 := Std.ExtHashMap.sep_comm_l (WordsAt 0x0df0#32 ws7)
              (WordsAt 0x0d80#32 (cal6.take 8)) (MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
            have c2 := Std.ExtHashMap.sep_comm_l (WordsAt (0x0df0#32 - 80#32) stk7)
              (WordsAt 0x0d80#32 (cal6.take 8))
              (WordsAt 0x0df0#32 ws7 ⋆ MainTail u1Ws x31Ws u2Ws x32Ws startCyc flagW R)
            rw [c1, c2, ← Std.ExtHashMap.sep_assoc (WordsAt 0x0d80#32 (cal6.take 8))] at hmem7
            exact hmem7
          have hR2p_M : toFp (evalWords32 constR2pWords) * toFp p256RInv = toFp (2 ^ 256) := by
            rw [evalWords32_constR2p]
            have h1 : toFp ((2 ^ 256 * 2 ^ 256) % p256) = toFp (2 ^ 256) * toFp (2 ^ 256) := by
              apply Fin.ext; change ((2 ^ 256 * 2 ^ 256) % p256) % p256 = _
              rw [Nat.mod_mod, Nat.mul_mod]; rfl
            rw [h1, Fin.mul_assoc]
            have hr : toFp (2 ^ 256) * toFp p256RInv = 1 := by
              apply Fin.ext; change ((2 ^ 256 % p256) * (p256RInv % p256)) % p256 = 1 % p256
              rw [← Nat.mul_mod]; exact p256R_mul_RInv
            rw [hr, Fin.mul_one]
          have hqxM7 : slotM ws7 9 = toFp (slotVal ws 9) := by
            have h1 : slotWords ws7 9 = qxM := by
              dsimp only [ws7, ws6]
              rw [slotWords_setSlotWords hws6L hqyML (by decide) (by decide),
                ite_eq_right (by decide),
                slotWords_setSlotWords hws1L hqxML (by decide) (by decide), ite_eq_left rfl]
            unfold slotM slotVal; rw [h1]
            have h2 : toFp (evalWords32 qxM) =
              toFp (montMul (slotVal ws1 9) (evalWords32 constR2pWords)) := by
              apply Fin.ext; change evalWords32 qxM % p256 = montMul _ _ % p256
              dsimp only [slotVal]; rw [hqxMEq]; unfold montMul p256MontMul; rw [Nat.mod_mod]
            rw [h2, toFp_montMul, hR2p_M]; unfold slotVal
            rw [hws1_s 9 (by decide), ite_eq_right (by decide)]
            have hr : toFp p256RInv * toFp (2 ^ 256) = 1 := by
              rw [Fin.mul_comm]; apply Fin.ext
              change ((2 ^ 256 % p256) * (p256RInv % p256)) % p256 = 1 % p256
              rw [← Nat.mul_mod]; exact p256R_mul_RInv
            rw [Fin.mul_assoc, hr, Fin.mul_one]
          have hqyM7 : slotM ws7 10 = toFp (slotVal ws 10) := by
            have h1 : slotWords ws7 10 = qyM := by
              dsimp only [ws7]
              rw [slotWords_setSlotWords hws6L hqyML (by decide) (by decide), ite_eq_left rfl]
            have hws6_10 : slotWords ws6 10 = slotWords ws 10 := by
              dsimp only [ws6]
              rw [slotWords_setSlotWords hws1L hqxML (by decide) (by decide),
                ite_eq_right (by decide),
                hws1_s 10 (by decide), ite_eq_right (by decide)]
            unfold slotM slotVal; rw [h1]
            have h2 : toFp (evalWords32 qyM) =
              toFp (montMul (slotVal ws6 10) (evalWords32 constR2pWords)) := by
              apply Fin.ext; change evalWords32 qyM % p256 = montMul _ _ % p256
              dsimp only [slotVal]; rw [hqyMEq]; unfold montMul p256MontMul; rw [Nat.mod_mod]
            rw [h2, toFp_montMul, hR2p_M]; unfold slotVal; rw [hws6_10]
            have hr : toFp p256RInv * toFp (2 ^ 256) = 1 := by
              rw [Fin.mul_comm]; apply Fin.ext
              change ((2 ^ 256 % p256) * (p256RInv % p256)) % p256 = 1 % p256
              rw [← Nat.mul_mod]; exact p256R_mul_RInv
            rw [Fin.mul_assoc, hr, Fin.mul_one]
          have hws7_6 : slotWords ws7 6 = slotWords ws 6 := by
            dsimp only [ws7, ws6]
            rw [slotWords_setSlotWords hws6L hqyML (by decide) (by decide),
              ite_eq_right (by decide),
              slotWords_setSlotWords hws1L hqxML (by decide) (by decide), ite_eq_right (by decide),
              hws1_s 6 (by decide), ite_eq_right (by decide)]
          have hws7_8 : slotWords ws7 8 = slotWords ws 8 := by
            dsimp only [ws7, ws6]
            rw [slotWords_setSlotWords hws6L hqyML (by decide) (by decide),
              ite_eq_right (by decide),
              slotWords_setSlotWords hws1L hqxML (by decide) (by decide), ite_eq_right (by decide),
              hws1_s 8 (by decide), ite_eq_right (by decide)]
          have hws7_11 : slotWords ws7 11 = slotWords ws 7 := by
            dsimp only [ws7, ws6]
            rw [slotWords_setSlotWords hws6L hqyML (by decide) (by decide),
              ite_eq_right (by decide),
              slotWords_setSlotWords hws1L hqxML (by decide) (by decide), ite_eq_right (by decide),
              hws1_s 11 (by decide), ite_eq_left rfl]
          exact main_qcheck_tail_spec hcal7L hws7L hF hrOk hsOk hqxOk hqyOk
            hws7_6 hws7_8 hws7_11 hqxM7 hqyM7 hsp7 hmem7M hFro7 hValid hInvalid
        · rw [ite_eq_right (by exact hqyOk : ¬evalWords32 (slotWords ws 10) < p256),
            ite_eq_left rfl]
          have hNotOn : ecdsaP256OnCurveB (slotVal ws 9) (slotVal ws 10) = false := by
            unfold ecdsaP256OnCurveB; rw [decide_eq_false_iff_not]; intro h; exact hqyOk h.2.1
          exact ret_invalid_step (hInvalid _ calStk ws1 hcalL hws1L (by simp [hNotOn])
            (by vreg_norm; exact hsp5') (by vreg_norm) (hd5m'.symm ▸ hmem1M)
            (hd5m'.symm ▸ hFro1.2) (hd5m'.symm ▸ hFro1.1))
      · rw [ite_eq_right (by exact hqxOk : ¬evalWords32 (slotWords ws 9) < p256),
          ite_eq_left rfl]
        have hNotOn : ecdsaP256OnCurveB (slotVal ws 9) (slotVal ws 10) = false := by
          unfold ecdsaP256OnCurveB; rw [decide_eq_false_iff_not]; intro h; exact hqxOk h.1
        exact ret_invalid_step (hInvalid _ calStk ws1 hcalL hws1L (by simp [hNotOn])
          (by vreg_norm; exact hsp4') (by vreg_norm) (hd4m'.symm ▸ hmem1M)
          (hd4m'.symm ▸ hFro1.2) (hd4m'.symm ▸ hFro1.1))
    · rw [ite_eq_right (by exact hsOk : ¬(1 ≤ evalWords32 (slotWords ws 6) ∧
        evalWords32 (slotWords ws 6) < n256)), ite_eq_left rfl]
      exact ret_invalid_step (hInvalid _ calStk ws1 hcalL hws1L
        (by rw [decide_eq_false (by omega)]; rfl)
        (by vreg_norm; exact hsp3') (by vreg_norm) (hd3m'.symm ▸ hmem1M)
        (hd3m'.symm ▸ hFro1.2) (hd3m'.symm ▸ hFro1.1))
  · rw [ite_eq_right (by exact hrOk : ¬(1 ≤ evalWords32 (slotWords ws 7) ∧
      evalWords32 (slotWords ws 7) < n256)), ite_eq_left rfl]
    exact ret_invalid_step (hInvalid _ calStk ws1 hcalL hws1L
      (by rw [decide_eq_false (by omega)]; rfl)
      (by vreg_norm; exact hsp2') (by vreg_norm) (hd2m.symm ▸ hmem1M)
      (hd2m.symm ▸ hFro1.2) (hd2m.symm ▸ hFro1.1))

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
