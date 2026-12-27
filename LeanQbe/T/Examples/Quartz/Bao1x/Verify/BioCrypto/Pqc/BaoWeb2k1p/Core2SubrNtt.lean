/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2IoRules
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 2 Subroutines: `_start`, `.L_cmd_halt`, `get_buf_ptr`, `scale_poly`, `do_ntt`,
  `poly_op` (`Core2SubrNtt`)

Kraken `CTByteSem` (`CtProfile.bao1x`, `c2Reach_loop` / `Kraken.tailrec_loop`) functional &
constant-time proofs for Core 2's pure-compute subroutines in `baoweb_2k1p_768_c2`:
1. `_start` (`0x000..0x020`): initializes `sp = 0x9e0`, `gp = 3329`, header slots, `rodata = 0x758`.
2. `.L_cmd_halt` (`0x0b0..0x0c8` + trap `0x0c8`): scrubs `x5..x15, x26` to `0` and traps cleanly.
3. `get_buf_ptr` (`0x0e4..0x0ee`): selects `POLY0 = 0xc00` (`buf = 0`) or `POLY1 = 0xa00` (`buf =
  1`).
4. `scale_poly` (`0x108..0x138`): 128-word SWAR Plantard scaling
  (`w[1]` canonical / `w[6]` `* 1976`).
5. `do_ntt` (`0x194..0x222`) & `.Lcmd_ntt` (`0x17c..0x190`): `+7q` half-bias + 7-layer SWAR CT NTT
   matching `BoringSsl.Ref.MlKem768.ntt` mod `3329` with output bounds `[7, 49931]`.
6. `.Lcmd_poly_op` (`0x708..0x74c`, `arg ∈ {0, 1}`): SWAR `polyAdd`/`polySub` + `scale_poly`.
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

/-! ## 1. Shared SWAR Plantard Helper & `C2LeakSafe` Builders -/

/-- Exact 8-instruction 16-bit SWAR Plantard reduction of both lanes of `w` by `zu`. -/
noncomputable def swarPlantardWord (w zu : BitVec 32) : BitVec 32 :=
  let hi := u32Mulhu ((w.ushiftRight 16) * zu) 3329#32
  let lo := u32Mulhu ((w &&& 0xFFFF#32) * zu) 3329#32
  (hi <<< 16) ||| lo

theorem swarPlantardWord_lanes (w zu : BitVec 32) :
    swarLo16 (swarPlantardWord w zu).toNat = plantardU mlkemQ (swarLo16 w.toNat) zu.toNat ∧
    swarHi16 (swarPlantardWord w zu).toNat = plantardU mlkemQ (swarHi16 w.toNat) zu.toNat := by
  have hloMask : (w &&& 0xFFFF#32).toNat = swarLo16 w.toNat := by
    unfold swarLo16; rw [BitVec.toNat_and]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [show (65535 : Nat) = 2 ^ 16 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hhiSh : (w.ushiftRight 16).toNat = swarHi16 w.toNat := by
    unfold swarHi16; rw [show w.ushiftRight 16 = w >>> 16 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
  have hloP : (u32Mulhu ((w &&& 0xFFFF#32) * zu) 3329#32).toNat =
      plantardU mlkemQ (swarLo16 w.toNat) zu.toNat := by
    change (u32Mulhu ((w &&& 0xFFFF#32) * zu) (BitVec.ofNat 32 mlkemQ)).toNat = _
    rw [plantardU_of_u32, hloMask]
  have hhiP : (u32Mulhu ((w.ushiftRight 16) * zu) 3329#32).toNat =
      plantardU mlkemQ (swarHi16 w.toNat) zu.toNat := by
    change (u32Mulhu ((w.ushiftRight 16) * zu) (BitVec.ofNat 32 mlkemQ)).toNat = _
    rw [plantardU_of_u32, hhiSh]
  have hloLt : (u32Mulhu ((w &&& 0xFFFF#32) * zu) 3329#32).toNat < 3329 := by
    rw [hloP]; exact plantardU_lt mlkemQ _ _ (by decide)
  have hhiLt : (u32Mulhu ((w.ushiftRight 16) * zu) 3329#32).toNat < 3329 := by
    rw [hhiP]; exact plantardU_lt mlkemQ _ _ (by decide)
  have hpack : (swarPlantardWord w zu).toNat =
      packSwar16 (plantardU mlkemQ (swarLo16 w.toNat) zu.toNat)
        (plantardU mlkemQ (swarHi16 w.toNat) zu.toNat) := by
    unfold swarPlantardWord packSwar16
    dsimp only
    rw [← hloP, ← hhiP]
    generalize u32Mulhu ((w &&& 0xFFFF#32) * zu) 3329#32 = l at hloLt ⊢
    generalize u32Mulhu ((w.ushiftRight 16) * zu) 3329#32 = h at hhiLt ⊢
    wnf_omega
  rw [hpack]
  exact swar16_unpack_pack _ _ (by rw [← hloP]; omega)

theorem swarPlantardWord_exact (w : BitVec 32) (z : Nat) :
    let zu := BitVec.ofNat 32 (makePlantardZu mlkemQ mlkemQInv32 z)
    swarLo16 (swarPlantardWord w zu).toNat = (swarLo16 w.toNat * z) % mlkemQ ∧
    swarHi16 (swarPlantardWord w zu).toNat = (swarHi16 w.toNat * z) % mlkemQ ∧
    swarLo16 (swarPlantardWord w zu).toNat < mlkemQ ∧
    swarHi16 (swarPlantardWord w zu).toNat < mlkemQ := by
  dsimp only
  have hzu : (BitVec.ofNat 32 (makePlantardZu mlkemQ mlkemQInv32 z)).toNat =
      makePlantardZu mlkemQ mlkemQInv32 z := by
    rw [BitVec.toNat_ofNat]
    unfold makePlantardZu
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have ⟨hl, hh⟩ := swarPlantardWord_lanes w (BitVec.ofNat 32 (makePlantardZu mlkemQ mlkemQInv32 z))
  rw [hzu] at hl hh
  have hloBound : swarLo16 w.toNat ≤ 1290167 := by unfold swarLo16; omega
  have hhiBound : swarHi16 w.toNat ≤ 1290167 := by have := w.isLt; unfold swarHi16; omega
  have h1 := mlkem_plantardU_exact (swarLo16 w.toNat) z hloBound
  have h2 := mlkem_plantardU_exact (swarHi16 w.toNat) z hhiBound
  exact ⟨hl.trans h1.1, hh.trans h2.1, hl ▸ h1.2, hh ▸ h2.2⟩

/-- Decidable check for `IsCore2PurePc (BitVec.ofNat 32 pc)` on concrete `pc`. -/
def checkCore2PurePcNat (pc : Nat) : Bool :=
  decide (pc < 1880) && decide (pc % 2 = 0) && !isCore2IoPcNat pc &&
  (if pc % 4 == 2 then
    !(((core2ImemWords.getD (pc / 4) 0#32).extractLsb' 0 16).extractLsb' 0 2 == 3#2)
   else true)

theorem isCore2PurePc_of_check {pc : Nat} (h : checkCore2PurePcNat pc = true) :
    IsCore2PurePc (BitVec.ofNat 32 pc) := by
  unfold checkCore2PurePcNat at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  have hnat : (BitVec.ofNat 32 pc).toNat = pc := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, by omega, by rw [hnat]; exact h.1.2, fun hm2 => ?_⟩
  rw [hnat] at hm2
  have h4 : (pc % 4 == 2) = true := beq_iff_eq.mpr hm2
  have h2 := h.2
  rw [ite_eq_left h4] at h2
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h2
  rwa [hnat]

theorem c2LeakSafe_cons {e : LeakEvent 32} {rest : LeakTrace 32}
    (he : match e with
      | .fetch pc _ => IsCore2PurePc pc
      | .store a _ => 0x09e0 ≤ a.toNat ∧ a.toNat < 0x1000
      | _ => True)
    (hr : C2LeakSafe rest) : C2LeakSafe (e :: rest) := by
  refine ⟨fun pc sz hm => ?_, fun a mw hm => ?_⟩
  · rcases List.mem_cons.mp hm with rfl | hm'
    · exact he
    · exact hr.1 pc sz hm'
  · rcases List.mem_cons.mp hm with rfl | hm'
    · exact he
    · exact hr.2 a mw hm'

theorem c2LeakSafe_check_events (L : LeakTrace 32)
    (h : L.all (fun
      | .fetch pc _ => checkCore2PurePcNat pc.toNat && decide (pc.toNat < 2 ^ 32)
      | .store a _ => decide (0x09e0 ≤ a.toNat && a.toNat < 0x1000)
      | _ => true) = true) :
    C2LeakSafe L := by
  refine ⟨fun pc sz hm => ?_, fun a mw hm => ?_⟩
  · have h1 := List.all_eq_true.mp h _ hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    simpa [BitVec.ofNat_toNat] using isCore2PurePc_of_check h1.1
  · have h1 := List.all_eq_true.mp h _ hm
    simpa [decide_eq_true_eq, Bool.and_eq_true] using h1

/-- Stack base word index of polynomial buffer `buf`: `0 → POLY0 (136)`, `1 → POLY1 (8)`. -/
def polyBufWordOff (buf : Bool) : Nat := if buf then 8 else 136

/-- Byte address of polynomial buffer `buf`: `0 → 0xc00`, `1 → 0xa00`. -/
def polyBufAddr (buf : Bool) : BitVec 32 :=
  0x09e0#32 + BitVec.ofNat 32 (4 * polyBufWordOff buf)

theorem polyBufAddr_eq (buf : Bool) :
    polyBufAddr buf = if buf then 0x0a00#32 else 0x0c00#32 := by
  cases buf <;> decide

/-- Read the 128-word polynomial from buffer `buf` (`false = POLY0`, `true = POLY1`) in stack `st`.
-/
noncomputable def c2PolyWords (st : Fin 392 → BitVec 32) (buf : Bool) : List (BitVec 32) :=
  c2StackSlice st (polyBufWordOff buf) 128 (by cases buf <;> decide)

/-- Read the 256-coefficient `Poly` stored in buffer `buf` of stack `st`. -/
noncomputable def c2Poly (st : Fin 392 → BitVec 32) (buf : Bool) : Poly :=
  polyOfWords128 (c2PolyWords st buf)

theorem c2PolyWords_getD (st : Fin 392 → BitVec 32) (buf : Bool) {i : Nat} (hi : i < 128) :
    (c2PolyWords st buf).getD i 0#32 =
      st ⟨polyBufWordOff buf + i, by cases buf <;> simp [polyBufWordOff] <;> omega⟩ := by
  unfold c2PolyWords c2StackSlice
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi),
    List.getElem_ofFn, Option.getD_some]

/-- O(1) concrete instruction fetch-decode helper into `core2TextImg`. -/
theorem c2_fd (pc sz : Nat) (ins : Instr) (h : checkCore2InstrAt pc sz ins = true) :
    fetchDecode Config.rv32imc core2TextImg 0#32 (Int64.ofNat pc) = some (sz, ins) :=
  fetchDecode_of_checkCore2InstrAt h

/-! ## 2. `C2Reach` Specs for `_start`, `.L_cmd_halt`, `get_buf_ptr`, `scale_poly` -/

/-- Exact fixed leakage trace of `_start` (`0x000 → 0x020`). -/
def c2StartLeak : LeakTrace 32 :=
  [ .fetch 0x000#32 4, .fetch 0x004#32 4, .fetch 0x008#32 2
  , .fetch 0x00a#32 2, .store 0x09e8#32 .W32
  , .fetch 0x00c#32 2, .store 0x09e4#32 .W32
  , .fetch 0x00e#32 2, .store 0x09ec#32 .W32
  , .fetch 0x010#32 4, .fetch 0x014#32 4, .fetch 0x018#32 4
  , .fetch 0x01c#32 4, .store 0x09f0#32 .W32 ]

theorem c2StartLeak_safe : C2LeakSafe c2StartLeak :=
  c2LeakSafe_check_events c2StartLeak (by decide)

/-- **`_start` (`0x000 → 0x020`) `C2Reach` Spec:** initializes `x2 = 0x09e0`, `x3 = 3329`,
header slots `4(sp)=8(sp)=12(sp)=0`, `16(sp)=0x0758` (`.Lp_consts`), leaving all other stack
words untouched. -/
theorem c2_start_spec (regs : RegFile 32) (st : Fin 392 → BitVec 32) (csrs : CsrFile 32) :
    let st1 := c2StackSet (c2StackSet (c2StackSet (c2StackSet st ⟨2, by decide⟩ 0#32)
      ⟨1, by decide⟩ 0#32) ⟨3, by decide⟩ 0#32) ⟨4, by decide⟩ 0x0758#32
    ∃ regs',
      C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x000⟩
        ⟨⟨regs', mkCore2Mem st1, csrs⟩, Int64.ofNat 0x020⟩ c2StartLeak ∧
      regs'.get .x2 = 0x09e0#32 ∧ regs'.get .x3 = 3329#32 ∧ regs'.get .x10 = 0x0758#32 := by
  dsimp only
  have s0 := c2_step_imm (d := ⟨regs, mkCore2Mem st, csrs⟩) (rd := .x2) (v := 0x1000#32)
    (by decide) (c2_fd 0x000 4 ⟨.LUI .x2 (.int64 1)⟩ (by decide)) (Or.inr (Or.inl ⟨1, rfl,
          by decide⟩))
  let r1 := regs.set .x2 0x1000#32
  have s1 := c2_step_imm (d := ⟨r1, mkCore2Mem st, csrs⟩) (rd := .x2) (v := 0x09e0#32)
    (by decide) (c2_fd 0x004 4 ⟨.ADDI .x2 .x2 (.int64 (-1568))⟩ (by decide))
    (Or.inl ⟨.x2, -1568, rfl, by rw [RegFile.get_set_same _ (by decide)]; decide⟩)
  let r2 := r1.set .x2 0x09e0#32
  have s2 := c2_step_imm (d := ⟨r2, mkCore2Mem st, csrs⟩) (rd := .x3) (v := 0x1000#32)
    (by decide) (c2_fd 0x008 2 ⟨.LUI .x3 (.int64 1)⟩ (by decide)) (Or.inr (Or.inl ⟨1, rfl,
          by decide⟩))
  let r3 := r2.set .x3 0x1000#32
  have hr3x2 : r3.get .x2 = 0x09e0#32 := by
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
  have s3 := c2_step_sw_stack (regs := r3) (st := st) (csrs := csrs) (idx := ⟨2, by decide⟩)
    (by decide) (c2_fd 0x00a 2 ⟨.SW .x0 { base := .x2, offset := .int64 8 }⟩ (by decide))
    (by rw [hr3x2]; decide)
  let stA := c2StackSet st ⟨2, by decide⟩ 0#32
  have s4 := c2_step_sw_stack (regs := r3) (st := stA) (csrs := csrs) (idx := ⟨1, by decide⟩)
    (by decide) (c2_fd 0x00c 2 ⟨.SW .x0 { base := .x2, offset := .int64 4 }⟩ (by decide))
    (by rw [hr3x2]; decide)
  let stB := c2StackSet stA ⟨1, by decide⟩ 0#32
  have s5 := c2_step_sw_stack (regs := r3) (st := stB) (csrs := csrs) (idx := ⟨3, by decide⟩)
    (by decide) (c2_fd 0x00e 2 ⟨.SW .x0 { base := .x2, offset := .int64 12 }⟩ (by decide))
    (by rw [hr3x2]; decide)
  let stC := c2StackSet stB ⟨3, by decide⟩ 0#32
  have s6 := c2_step_imm (d := ⟨r3, mkCore2Mem stC, csrs⟩) (rd := .x3) (v := 3329#32)
    (by decide) (c2_fd 0x010 4 ⟨.ADDI .x3 .x3 (.int64 (-767))⟩ (by decide))
    (Or.inl ⟨.x3, -767, rfl, by rw [RegFile.get_set_same _ (by decide)]; decide⟩)
  let r4 := r3.set .x3 3329#32
  have s7 := c2_step_imm (d := ⟨r4, mkCore2Mem stC, csrs⟩) (rd := .x10) (v := 0x014#32)
    (by decide) (c2_fd 0x014 4 ⟨.AUIPC .x10 (.int64 0)⟩ (by decide))
    (Or.inr (Or.inr (Or.inl ⟨0, rfl, by decide⟩)))
  let r5 := r4.set .x10 0x014#32
  have s8 := c2_step_imm (d := ⟨r5, mkCore2Mem stC, csrs⟩) (rd := .x10) (v := 0x0758#32)
    (by decide) (c2_fd 0x018 4 ⟨.ADDI .x10 .x10 (.int64 1860)⟩ (by decide))
    (Or.inl ⟨.x10, 1860, rfl, by rw [RegFile.get_set_same _ (by decide)]; decide⟩)
  let r6 := r5.set .x10 0x0758#32
  have hr6x2 : r6.get .x2 = 0x09e0#32 := by
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), hr3x2]
  have s9 := c2_step_sw_stack (regs := r6) (st := stC) (csrs := csrs) (idx := ⟨4, by decide⟩)
    (by decide) (c2_fd 0x01c 4 ⟨.SW .x10 { base := .x2, offset := .int64 16 }⟩ (by decide))
    (by rw [hr6x2]; decide)
  have hr6x10 : r6.get .x10 = 0x0758#32 := RegFile.get_set_same _ (by decide) _
  rw [hr6x10] at s9
  have hr3x0 : r3.get .x0 = 0#32 := rfl
  rw [hr3x0] at s3 s4 s5
  refine ⟨r6, ?_, hr6x2, ?_, hr6x10⟩
  · simpa [c2StartLeak, stA, stB, stC, List.append_assoc] using
      ((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans
        s8).trans s9
  · rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_same _ (by decide)]

/-- Exact fixed leakage trace of `.L_cmd_halt` register scrubbing (`0x0b0 → 0x0c8`). -/
def c2HaltScrubLeak : LeakTrace 32 :=
  [ .fetch 0x0b0#32 2, .fetch 0x0b2#32 2, .fetch 0x0b4#32 2, .fetch 0x0b6#32 2
  , .fetch 0x0b8#32 2, .fetch 0x0ba#32 2, .fetch 0x0bc#32 2, .fetch 0x0be#32 2
  , .fetch 0x0c0#32 2, .fetch 0x0c2#32 2, .fetch 0x0c4#32 2, .fetch 0x0c6#32 2 ]

theorem c2HaltScrubLeak_safe : C2LeakSafe c2HaltScrubLeak :=
  c2LeakSafe_check_events c2HaltScrubLeak (by decide)

/-- **`.L_cmd_halt` Scrub (`0x0b0 → 0x0c8`) `C2Reach` Spec:** zeroes all 12 scratch/temp
registers `x5..x15, x26` before reaching the `.word 0x00000000` halt trap at `0x0c8`. -/
theorem c2_halt_scrub_spec (regs : RegFile 32) (st : Fin 392 → BitVec 32) (csrs : CsrFile 32) :
    ∃ regs',
      C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x0b0⟩
        ⟨⟨regs', mkCore2Mem st, csrs⟩, Int64.ofNat 0x0c8⟩ c2HaltScrubLeak ∧
      (∀ r ∈ ([Reg.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x26] : List Reg),
        regs'.get r = 0#32) := by
  have hclr : ∀ (rf : RegFile 32) (pc : Nat) (rd : Reg),
      checkCore2InstrAt pc 2 ⟨.ADDI rd .x0 (.int64 0)⟩ = true → pc + 2 < 2 ^ 32 →
      C2Reach ⟨⟨rf, mkCore2Mem st, csrs⟩, Int64.ofNat pc⟩
        ⟨⟨rf.set rd 0#32, mkCore2Mem st, csrs⟩, Int64.ofNat (pc + 2)⟩
        [.fetch (BitVec.ofNat 32 pc) 2] := fun rf pc rd hm hfit =>
    c2_step_imm hfit (c2_fd pc 2 _ hm)
      (Or.inl ⟨.x0, 0, rfl, by rw [show rf.get .x0 = 0#32 from rfl]; decide⟩)
  let r1 := regs.set .x5 0#32; let r2 := r1.set .x6 0#32; let r3 := r2.set .x7 0#32
  let r4 := r3.set .x8 0#32; let r5 := r4.set .x9 0#32; let r6 := r5.set .x10 0#32
  let r7 := r6.set .x11 0#32; let r8 := r7.set .x12 0#32; let r9 := r8.set .x13 0#32
  let r10 := r9.set .x14 0#32; let r11 := r10.set .x15 0#32; let r12 := r11.set .x26 0#32
  refine ⟨r12, ?_, fun r hr => ?_⟩
  · simpa [c2HaltScrubLeak, List.append_assoc] using
      (((((((((((hclr regs 0x0b0 .x5 (by decide) (by decide)).trans
        (hclr r1 0x0b2 .x6 (by decide) (by decide))).trans
        (hclr r2 0x0b4 .x7 (by decide) (by decide))).trans
        (hclr r3 0x0b6 .x8 (by decide) (by decide))).trans
        (hclr r4 0x0b8 .x9 (by decide) (by decide))).trans
        (hclr r5 0x0ba .x10 (by decide) (by decide))).trans
        (hclr r6 0x0bc .x11 (by decide) (by decide))).trans
        (hclr r7 0x0be .x12 (by decide) (by decide))).trans
        (hclr r8 0x0c0 .x13 (by decide) (by decide))).trans
        (hclr r9 0x0c2 .x14 (by decide) (by decide))).trans
        (hclr r10 0x0c4 .x15 (by decide) (by decide))).trans
        (hclr r11 0x0c6 .x26 (by decide) (by decide))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
       repeat rw [RegFile.get_set_of_ne _ (by decide)]
       exact RegFile.get_set_same _ (by decide) _)

/-- Exact leakage trace of `get_buf_ptr` (`0x0e4 → ra`) for `buf ∈ {false (POLY0), true (POLY1)}`.
-/
def c2GetBufPtrLeak (buf : Bool) (ra : BitVec 32) : LeakTrace 32 :=
  if buf then
    [.fetch 0x0e4#32 4, .branch false, .fetch 0x0e8#32 2, .fetch 0x0ea#32 2, .jalr ra]
  else
    [.fetch 0x0e4#32 4, .branch true, .fetch 0x0ec#32 2, .fetch 0x0ee#32 2, .jalr ra]

theorem c2GetBufPtrLeak_safe (buf : Bool) (ra : BitVec 32) :
    C2LeakSafe (c2GetBufPtrLeak buf ra) := by
  cases buf <;> dsimp only [c2GetBufPtrLeak] <;>
    exact c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
      (c2LeakSafe_cons trivial
        (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
            (c2LeakSafe_cons trivial c2LeakSafe_nil))))

/-- **`get_buf_ptr` (`0x0e4 → ra`) `C2Reach` Spec:** `x10 = 0` returns `0x0c00` (`POLY0`),
`x10 = 1` returns `0x0a00` (`POLY1`), preserving all registers except `x10`. -/
theorem c2_get_buf_ptr_spec {regs : RegFile 32} {st : Fin 392 → BitVec 32} {csrs : CsrFile 32}
    {buf : Bool} {ra : BitVec 32}
    (hx2 : regs.get .x2 = 0x09e0#32) (hx10 : regs.get .x10 = if buf then 1#32 else 0#32)
    (hx26 : regs.get .x26 = ra) (hraEven : ra.toNat % 2 = 0) :
    C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x0e4⟩
      ⟨⟨regs.set .x10 (polyBufAddr buf), mkCore2Mem st, csrs⟩, Int64.ofBitVec (ra.zeroExtend 64)⟩
      (c2GetBufPtrLeak buf ra) := by
  cases buf
  · have s0 := c2_step_branch (d := ⟨regs, mkCore2Mem st, csrs⟩) (tgt := 0x0ec) (taken := true)
      (by decide) (by decide) (by decide)
      (c2_fd 0x0e4 4 ⟨.BEQ .x10 .x0 (.int64 8)⟩ (by decide))
      (Or.inl ⟨.x10, .x0, rfl, by rw [hx10]; rfl⟩) (by decide)
    have s1 := c2_step_imm (d := ⟨regs, mkCore2Mem st, csrs⟩) (rd := .x10) (v := polyBufAddr false)
      (by decide) (c2_fd 0x0ec 2 ⟨.ADDI .x10 .x2 (.int64 544)⟩ (by decide))
      (Or.inl ⟨.x2, 544, rfl, by rw [hx2]; decide⟩)
    have s2 := c2_step_jr (d := ⟨regs.set .x10 (polyBufAddr false), mkCore2Mem st, csrs⟩)
      (ra := ra) (by decide) hraEven (c2_fd 0x0ee 2 ⟨.JALR .x0 .x26 (.int64 0)⟩ (by decide))
      (by rw [RegFile.get_set_of_ne _ (by decide), hx26])
    simpa [c2GetBufPtrLeak, List.append_assoc] using (s0.trans s1).trans s2
  · have s0 := c2_step_branch (d := ⟨regs, mkCore2Mem st, csrs⟩) (tgt := 0x0ec) (taken := false)
      (by decide) (by decide) (by decide)
      (c2_fd 0x0e4 4 ⟨.BEQ .x10 .x0 (.int64 8)⟩ (by decide))
      (Or.inl ⟨.x10, .x0, rfl, by rw [hx10]; rfl⟩) (by decide)
    have s1 := c2_step_imm (d := ⟨regs, mkCore2Mem st, csrs⟩) (rd := .x10) (v := polyBufAddr true)
      (by decide) (c2_fd 0x0e8 2 ⟨.ADDI .x10 .x2 (.int64 32)⟩ (by decide))
      (Or.inl ⟨.x2, 32, rfl, by rw [hx2]; decide⟩)
    have s2 := c2_step_jr (d := ⟨regs.set .x10 (polyBufAddr true), mkCore2Mem st, csrs⟩)
      (ra := ra) (by decide) hraEven (c2_fd 0x0ea 2 ⟨.JALR .x0 .x26 (.int64 0)⟩ (by decide))
      (by rw [RegFile.get_set_of_ne _ (by decide), hx26])
    simpa [c2GetBufPtrLeak, List.append_assoc] using (s0.trans s1).trans s2

/-- Exact per-iteration leakage trace of `.Lsp_loop` (`scale_poly`, `k < 128`). -/
noncomputable def c2ScalePolyIterLeak (buf : Bool) (k : Nat) : LeakTrace 32 :=
  let addr := 0x09e0#32 + BitVec.ofNat 32 (4 * (polyBufWordOff buf + k))
  [ .fetch 0x110#32 4, .load addr .W32, .fetch 0x114#32 4, .fetch 0x118#32 4
  , .fetch 0x11c#32 4, .fetch 0x120#32 4, .fetch 0x124#32 4, .fetch 0x128#32 4
  , .fetch 0x12c#32 2, .fetch 0x12e#32 2, .fetch 0x130#32 2, .store addr .W32
  , .fetch 0x132#32 2, .fetch 0x134#32 4, .branch (decide (k + 1 ≠ 128)) ]

/-- Exact total secret-independent leakage trace of `scale_poly` (`0x108 → ra`). -/
noncomputable def c2ScalePolyLeak (buf : Bool) (ra : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x108#32 4, .fetch 0x10c#32 2, .fetch 0x10e#32 2 ] ++
  ((List.range 128).map (c2ScalePolyIterLeak buf)).flatten ++
  [ .fetch 0x138#32 4, .jalr ra ]

theorem c2ScalePolyLeak_safe (buf : Bool) (ra : BitVec 32) :
    C2LeakSafe (c2ScalePolyLeak buf ra) := by
  have hIter : ∀ k < 128, C2LeakSafe (c2ScalePolyIterLeak buf k) := fun k hk => by
    have hAddr : 0x09e0 ≤ (0x09e0#32 + BitVec.ofNat 32 (4 * (polyBufWordOff buf + k))).toNat ∧
        (0x09e0#32 + BitVec.ofNat 32 (4 * (polyBufWordOff buf + k))).toNat < 0x1000 := by
      cases buf <;> (simp only [polyBufWordOff, Bool.false_eq_true,
        ↓reduceIte]; constructor <;> wnf_omega)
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
                          (c2LeakSafe_cons hAddr
                            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                              (c2LeakSafe_cons (isCore2PurePc_of_check (by decide))
                                (c2LeakSafe_cons trivial c2LeakSafe_nil))))))))))))))
  refine c2LeakSafe_append (c2LeakSafe_append (c2LeakSafe_check_events _ (by decide)) ?_)
    (c2LeakSafe_cons (isCore2PurePc_of_check (by decide)) (c2LeakSafe_cons trivial c2LeakSafe_nil))
  refine c2LeakSafe_flatten fun l hl => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
  exact hIter k (List.mem_range.mp hk)

/-- **`scale_poly` (`0x108 → ra`) `C2Reach` Spec (`c2Reach_loop` / `Kraken.tailrec_loop`):**
Applies `swarPlantardWord w zu` in-place to all 128 words of `POLY{0,1}` (`buf`), leaving all
other stack words and registers outside `{x10, x12, x13, x14, x15, x26}` untouched. -/
theorem c2_scale_poly_spec {regs : RegFile 32} {st : Fin 392 → BitVec 32} {csrs : CsrFile 32}
    {buf : Bool} {zu ra : BitVec 32}
    (hx1 : regs.get .x1 = ra) (hraEven : ra.toNat % 2 = 0)
    (hx3 : regs.get .x3 = 3329#32)
    (hx10 : regs.get .x10 = polyBufAddr buf) (hx11 : regs.get .x11 = zu) :
    let base := polyBufWordOff buf
    let st' : Fin 392 → BitVec 32 := fun i =>
      if base ≤ i.val ∧ i.val < base + 128 then swarPlantardWord (st i) zu else st i
    ∃ regs',
      C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x108⟩
        ⟨⟨regs', mkCore2Mem st', csrs⟩, Int64.ofBitVec (ra.zeroExtend 64)⟩
        (c2ScalePolyLeak buf ra) ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x26 →
        regs'.get r = regs.get r) := by
  let base := polyBufWordOff buf
  have hBaseLe : base + 128 ≤ 392 := by cases buf <;> decide
  let endAddr : BitVec 32 := polyBufAddr buf + 512#32
  have s0 := c2_step_imm (d := ⟨regs, mkCore2Mem st, csrs⟩) (rd := .x12) (v := endAddr)
    (by decide) (c2_fd 0x108 4 ⟨.ADDI .x12 .x10 (.int64 512)⟩ (by decide))
    (Or.inl ⟨.x10, 512, rfl, by rw [hx10]; rfl⟩)
  let r1 := regs.set .x12 endAddr
  have s1 := c2_step_imm (d := ⟨r1, mkCore2Mem st, csrs⟩) (rd := .x26) (v := 0x10000#32)
    (by decide) (c2_fd 0x10c 2 ⟨.LUI .x26 (.int64 16)⟩ (by decide)) (Or.inr (Or.inl ⟨16, rfl,
          by decide⟩))
  let r2 := r1.set .x26 0x10000#32
  have s2 := c2_step_imm (d := ⟨r2, mkCore2Mem st, csrs⟩) (rd := .x26) (v := 0xFFFF#32)
    (by decide) (c2_fd 0x10e 2 ⟨.ADDI .x26 .x26 (.int64 (-1))⟩ (by decide))
    (Or.inl ⟨.x26, -1, rfl, by rw [RegFile.get_set_same _ (by decide)]; decide⟩)
  let r3 := r2.set .x26 0xFFFF#32
  let Inv : Nat → MachineState 32 → Prop := fun k ms =>
    ∃ (rf : RegFile 32) (stK : Fin 392 → BitVec 32),
      ms = ⟨⟨rf, mkCore2Mem stK, csrs⟩, Int64.ofNat (if k = 128 then 0x138 else 0x110)⟩ ∧
      rf.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + k)) ∧
      rf.get .x12 = endAddr ∧ rf.get .x26 = 0xFFFF#32 ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x26 →
        rf.get r = regs.get r) ∧
      (∀ i : Fin 392, stK i =
        if base ≤ i.val ∧ i.val < base + k then swarPlantardWord (st i) zu else st i)
  have hInit : Inv 0 ⟨⟨r3, mkCore2Mem st, csrs⟩, Int64.ofNat 0x110⟩ := by
    refine ⟨r3, st, rfl, ?_, ?_, RegFile.get_set_same _ (by decide) _, ?_, fun i => by
      simp only [Nat.add_zero, show ¬ (base ≤ i.val ∧ i.val < base) by omega, ↓reduceIte]⟩
    · dsimp only [r3, r2, r1]
      repeat rw [RegFile.get_set_of_ne _ (by decide)]
      rw [hx10, polyBufAddr]; simp [base]
    · dsimp only [r3, r2, r1]
      repeat rw [RegFile.get_set_of_ne _ (by decide)]
      exact RegFile.get_set_same _ (by decide) _
    · intro r h10 h12 h13 h14 h15 h26
      dsimp only [r3, r2, r1]
      rw [RegFile.get_set_of_ne _ h26.symm, RegFile.get_set_of_ne _ h26.symm,
        RegFile.get_set_of_ne _ h12.symm]
  obtain ⟨sF, hInvF, hLoop⟩ := c2Reach_loop (n := 128) (Inv := Inv) (Δf := c2ScalePolyIterLeak buf)
    hInit fun k hk s hs => by
      rcases hs with ⟨rf, stK, rfl, h10, h12, h26, hPres, hStK⟩
      have hne128 : k ≠ 128 := by omega
      simp only [hne128, ↓reduceIte]
      have h3 : rf.get .x3 = 3329#32 := (hPres .x3 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hx3
      have h11 : rf.get .x11 = zu := (hPres .x11 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hx11
      let idx : Fin 392 := ⟨base + k, by omega⟩
      have hwEq : stK idx = st idx := by
        rw [hStK idx]; simp [idx, show ¬ (base + k < base + k) by omega]
      let w := st idx
      have a0 := c2_step_lw_stack (regs := rf) (st := stK) (csrs := csrs) (idx := idx)
        (by decide) (c2_fd 0x110 4 ⟨.LW .x13 { base := .x10, offset := .int64 0 }⟩ (by decide))
        (by rw [h10]; simp [idx])
      rw [hwEq] at a0
      let rf1 := rf.set .x13 w
      let hi0 := w.ushiftRight 16
      have a1 := c2_step_imm (d := ⟨rf1, mkCore2Mem stK, csrs⟩) (rd := .x14) (v := hi0)
        (by decide) (c2_fd 0x114 4 ⟨.SRLI .x14 .x13 16⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x13, 16, rfl, by decide, by
          rw [RegFile.get_set_same _ (by decide)]⟩))))))
      let rf2 := rf1.set .x14 hi0
      let lo0 := w &&& 0xFFFF#32
      have a2 := c2_step_alu3 (d := ⟨rf2, mkCore2Mem stK, csrs⟩) (rd := .x15) (v := lo0)
        (by decide) (c2_fd 0x118 4 ⟨.AND .x15 .x13 .x26⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x13, .x26, rfl, by
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), h26]⟩))))))
      let rf3 := rf2.set .x15 lo0
      have a3 := c2_step_alu3 (d := ⟨rf3, mkCore2Mem stK, csrs⟩) (rd := .x14) (v := hi0 * zu)
        (by decide) (c2_fd 0x11c 4 ⟨.MUL .x14 .x14 .x11⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x14, .x11, rfl, by
          dsimp only [rf3, rf2, rf1]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), h11]⟩)))))))))
      let rf4 := rf3.set .x14 (hi0 * zu)
      have a4 := c2_step_alu3 (d := ⟨rf4, mkCore2Mem stK, csrs⟩) (rd := .x15) (v := lo0 * zu)
        (by decide) (c2_fd 0x120 4 ⟨.MUL .x15 .x15 .x11⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x15, .x11, rfl, by
          dsimp only [rf4, rf3, rf2, rf1]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), h11]⟩)))))))))
      let rf5 := rf4.set .x15 (lo0 * zu)
      have a5 := c2_step_alu3 (d := ⟨rf5, mkCore2Mem stK, csrs⟩) (rd := .x14)
        (v := u32Mulhu (hi0 * zu) 3329#32) (by decide)
        (c2_fd 0x124 4 ⟨.MULHU .x14 .x14 .x3⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x14, .x3, rfl, by
          dsimp only [rf5, rf4, rf3, rf2, rf1]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), h3]⟩)))))))))
      let rf6 := rf5.set .x14 (u32Mulhu (hi0 * zu) 3329#32)
      have a6 := c2_step_alu3 (d := ⟨rf6, mkCore2Mem stK, csrs⟩) (rd := .x15)
        (v := u32Mulhu (lo0 * zu) 3329#32) (by decide)
        (c2_fd 0x128 4 ⟨.MULHU .x15 .x15 .x3⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x15, .x3, rfl, by
          dsimp only [rf6, rf5, rf4, rf3, rf2, rf1]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), h3]⟩)))))))))
      let rf7 := rf6.set .x15 (u32Mulhu (lo0 * zu) 3329#32)
      have a7 := c2_step_imm (d := ⟨rf7, mkCore2Mem stK, csrs⟩) (rd := .x14)
        (v := u32Mulhu (hi0 * zu) 3329#32 <<< 16) (by decide)
        (c2_fd 0x12c 2 ⟨.SLLI .x14 .x14 16⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x14, 16, rfl, by decide, by
          dsimp only [rf7, rf6]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]⟩))))))
      let rf8 := rf7.set .x14 (u32Mulhu (hi0 * zu) 3329#32 <<< 16)
      have a8 := c2_step_alu3 (d := ⟨rf8, mkCore2Mem stK, csrs⟩) (rd := .x14)
        (v := swarPlantardWord w zu) (by decide)
        (c2_fd 0x12e 2 ⟨.OR .x14 .x14 .x15⟩ (by decide))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x14, .x15, rfl, by
          dsimp only [rf8, rf7, swarPlantardWord, hi0, lo0]
          rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide)]⟩)))))
      let rf9 := rf8.set .x14 (swarPlantardWord w zu)
      have hrf9_10 : rf9.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * idx.val) := by
        dsimp only [rf9, rf8, rf7, rf6, rf5, rf4, rf3, rf2, rf1, idx]
        repeat rw [RegFile.get_set_of_ne _ (by decide)]
        exact h10
      have a9 := c2_step_sw_stack (regs := rf9) (st := stK) (csrs := csrs) (idx := idx)
        (by decide) (c2_fd 0x130 2 ⟨.SW .x14 { base := .x10, offset := .int64 0 }⟩ (by decide))
        (by rw [hrf9_10]; simp)
      rw [RegFile.get_set_same _ (by decide)] at a9
      let stK' := c2StackSet stK idx (swarPlantardWord w zu)
      let nextA : BitVec 32 := 0x09e0#32 + BitVec.ofNat 32 (4 * (base + (k + 1)))
      have a10 := c2_step_imm (d := ⟨rf9, mkCore2Mem stK', csrs⟩) (rd := .x10) (v := nextA)
        (by decide) (c2_fd 0x132 2 ⟨.ADDI .x10 .x10 (.int64 4)⟩ (by decide))
        (Or.inl ⟨.x10, 4, rfl, by rw [hrf9_10]; dsimp only [idx, nextA]; wnf_omega⟩)
      let rf10 := rf9.set .x10 nextA
      have hrf10_12 : rf10.get .x12 = endAddr := by
        dsimp only [rf10, rf9, rf8, rf7, rf6, rf5, rf4, rf3, rf2, rf1]
        repeat rw [RegFile.get_set_of_ne _ (by decide)]
        exact h12
      have hbne : (rf10.get .x10 != rf10.get .x12) = decide (k + 1 ≠ 128) := by
        rw [RegFile.get_set_same _ (by decide), hrf10_12]
        dsimp only [nextA, endAddr, polyBufAddr, base]
        by_cases he : k + 1 = 128
        · rw [he]; simp only [ne_eq, not_true_eq_false, decide_false]; cases buf <;> decide
        · have hne : (0x09e0#32 + BitVec.ofNat 32 (4 * (polyBufWordOff buf + (k + 1)))) ≠
              0x09e0#32 + BitVec.ofNat 32 (4 * polyBufWordOff buf) + 512#32 := by
            intro heq; have h1 := congrArg BitVec.toNat heq
            cases buf <;> (simp only [polyBufWordOff, BitVec.toNat_add,
              BitVec.toNat_ofNat] at h1; omega)
          simp [hne, he]
      have a11 := c2_step_branch (d := ⟨rf10, mkCore2Mem stK', csrs⟩)
        (tgt := 0x110) (taken := decide (k + 1 ≠ 128)) (by decide) (by decide) (by decide)
        (c2_fd 0x134 4 ⟨.BNE .x10 .x12 (.int64 (-36))⟩ (by decide))
        (Or.inr (Or.inl ⟨.x10, .x12, rfl, hbne⟩)) (by decide)
      have hPcIf : (if decide (k + 1 ≠ 128) = true then 0x110 else 0x134 + 4) =
          if k + 1 = 128 then 0x138 else 0x110 := by
        by_cases h : k + 1 = 128 <;> simp [h]
      rw [hPcIf] at a11
      refine ⟨_, ⟨rf10, stK', rfl, RegFile.get_set_same _ (by decide) _, hrf10_12, ?_, ?_, ?_⟩, ?_⟩
      · dsimp only [rf10, rf9, rf8, rf7, rf6, rf5, rf4, rf3, rf2, rf1]
        repeat rw [RegFile.get_set_of_ne _ (by decide)]
        exact h26
      · intro r h10r h12r h13r h14r h15r h26r
        dsimp only [rf10, rf9, rf8, rf7, rf6, rf5, rf4, rf3, rf2, rf1]
        rw [RegFile.get_set_of_ne _ h10r.symm, RegFile.get_set_of_ne _ h14r.symm,
          RegFile.get_set_of_ne _ h14r.symm, RegFile.get_set_of_ne _ h15r.symm,
          RegFile.get_set_of_ne _ h14r.symm, RegFile.get_set_of_ne _ h15r.symm,
          RegFile.get_set_of_ne _ h14r.symm, RegFile.get_set_of_ne _ h15r.symm,
          RegFile.get_set_of_ne _ h14r.symm, RegFile.get_set_of_ne _ h13r.symm]
        exact hPres r h10r h12r h13r h14r h15r h26r
      · intro i; dsimp only [stK']
        by_cases hi : i = idx
        · subst hi; simp [idx, w]
        · rw [c2StackSet_ne stK hi, hStK i]
          have hneV : i.val ≠ base + k := fun h => hi (Fin.ext h)
          by_cases h1 : base ≤ i.val ∧ i.val < base + k
          · simp [h1, show i.val < base + (k + 1) by omega]
          · simp [h1, show ¬ (base ≤ i.val ∧ i.val < base + (k + 1)) by omega]
      · simpa [c2ScalePolyIterLeak, idx, List.append_assoc] using
          ((((((((((a0.trans a1).trans a2).trans a3).trans a4).trans a5).trans a6).trans a7).trans
            a8).trans a9).trans a10).trans a11
  rcases hInvF with ⟨rfF, stF, rfl, _, _, _, hPresF, hStF⟩
  simp only [↓reduceIte] at hLoop
  have hstEq : stF = fun i : Fin 392 =>
      if base ≤ i.val ∧ i.val < base + 128 then swarPlantardWord (st i) zu else st i :=
    funext hStF
  subst hstEq
  have hRet := c2_step_jr
    (d := ⟨rfF, mkCore2Mem (fun i =>
      if base ≤ i.val ∧ i.val < base + 128 then swarPlantardWord (st i) zu else st i), csrs⟩)
    (ra := ra) (by decide) hraEven (c2_fd 0x138 4 ⟨.JALR .x0 .x1 (.int64 0)⟩ (by decide))
    ((hPresF .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx1)
  refine ⟨rfF, ?_, hPresF⟩
  simpa [c2ScalePolyLeak, List.append_assoc] using (((s0.trans s1).trans s2).trans hLoop).trans hRet

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
