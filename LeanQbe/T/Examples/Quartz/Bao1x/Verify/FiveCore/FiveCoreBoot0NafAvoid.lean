/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0VerifyCal
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Certified Avoidance & Valid-Byte Bound for `Scalar::non_adjacent_form` (`FiveCoreBoot0NafAvoid`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`) proving:
1. `av_naf_valid_bytes` (`0x6001_1882`): `Boot0StepsAvoids isCryptoPcB`, zero MMIO,
   `FiveCoreRealMemInv`, `NonSramEq`, all 12 `rvCalleeSaved`, AND `NafValidBuf st'.dmem dst`
   (`∀ j < 256, out[j] ≤ 15 ∨ 241 ≤ out[j]`, discharging all 4 Straus table bounds checks!).
2. `av_naf_sound`: `AvSummarySound` wrapper for `avNafSummary`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

/-! ## 1. Store-Free Loop-Body Checker & 1-Step Odd-Digit Arithmetic -/

private def nafBody0Cfg : AvCfg :=
  { stkBytes := 0, argSize := fun t => if t == 0 then 40 else 0
  , argWritable := fun _ => false, argAlign4 := fun t => t == 0 }

private def nafBody0Init (pos : Nat) : AvState :=
  ⟨0x6001_18f2#32, false,
   ((((((((((((avRegsInit 0 .unk .unk .unk).set .ra .unk).set .sp (.symCal .sp))
     |>.set .a0 (.lit 59#32)) |>.set .a2 (.symCal .a2)) |>.set .a3 (.lit (BitVec.ofNat 32 pos)))
     |>.set .a6 (.lit 251#32)) |>.set .a7 (.symCal .a7)) |>.set .s2 (.symCal .s2))
     |>.set .s3 (.symCal .s3)) |>.set .s5 (.lit 32#32)) |>.set .s6 (.lit 256#32))
     |>.set .s7 (.argPtr 0 0),
   .leaf .unk⟩

private def nafCheckBody0 (pos : Nat) (s : AvState) : Bool :=
  !s.done && (s.pc == 0x6001_193e#32) && (s.regs.get .sp == .symCal .sp) &&
  (s.regs.get .a0 == .lit 59#32) && (s.regs.get .a2 == .symCal .a2) &&
  (s.regs.get .a3 == .lit (BitVec.ofNat 32 pos)) &&
  (s.regs.get .a6 == .lit 251#32) && (s.regs.get .a7 == .symCal .a7) &&
  (s.regs.get .s2 == .symCal .s2) && (s.regs.get .s3 == .symCal .s3) &&
  (s.regs.get .s5 == .lit 32#32) && (s.regs.get .s6 == .lit 256#32) &&
  (s.regs.get .s7 == .argPtr 0 0) &&
  (s.regs.get .s8 == .symCal .s8) && (s.regs.get .s9 == .symCal .s9) &&
  (s.regs.get .s10 == .symCal .s10) && (s.regs.get .s11 == .symCal .s11)

private def nafBody0Ok (pos : Nat) : Bool :=
  match avRunUntil nafBody0Cfg [] isCryptoPcB 0x6001_193e#32 16 (nafBody0Init pos) with
  | some sf => nafCheckBody0 pos sf
  | none => false

private theorem nafBody0_slice0 :
    (List.range 64).all (fun k => nafBody0Ok k) = true := by decide

private theorem nafBody0_slice1 :
    (List.range 64).all (fun k => nafBody0Ok (64 + k)) = true := by decide

private theorem nafBody0_slice2 :
    (List.range 64).all (fun k => nafBody0Ok (128 + k)) = true := by decide

private theorem nafBody0_slice3 :
    (List.range 64).all (fun k => nafBody0Ok (192 + k)) = true := by decide

private theorem nafBody0Ok_all (pos : Nat) (h : pos < 256) : nafBody0Ok pos = true := by
  by_cases h1 : pos < 64
  · exact List.all_eq_true.mp nafBody0_slice0 pos (List.mem_range.mpr h1)
  · by_cases h2 : pos < 128
    · have := List.all_eq_true.mp nafBody0_slice1 (pos - 64) (List.mem_range.mpr (by omega))
      simpa [show 64 + (pos - 64) = pos by omega] using this
    · by_cases h3 : pos < 192
      · have := List.all_eq_true.mp nafBody0_slice2 (pos - 128) (List.mem_range.mpr (by omega))
        simpa [show 128 + (pos - 128) = pos by omega] using this
      · have := List.all_eq_true.mp nafBody0_slice3 (pos - 192) (List.mem_range.mpr (by omega))
        simpa [show 192 + (pos - 192) = pos by omega] using this

private theorem naf_odd_byte_math (a4 c : BitVec 32)
    (hA4 : a4.toNat < 32) (hC : c = 0#32 ∨ c = 1#32)
    (hOdd : ((a4 + c) &&& 1#32) ≠ 0#32) :
    let a1 := a4 + c
    let c1 := (if a1.ult a4 then 1#32 else 0#32) + 0#32
    let f1 := (if a1.ult 16#32 then 1#32 else 0#32) ^^^ 1#32
    let c2 := (if (0#32 : BitVec 32).ult c1 then 1#32 else 0#32) ||| f1
    let adj := (0#32 - c2) &&& 224#32
    let out := a1 + adj
    (c2 = 0#32 ∨ c2 = 1#32) ∧ NafValidByte (UInt8.ofBitVec (out.setWidth 8)) := by
  have hDec : ∀ (i : Fin 32) (b : Fin 2),
      let a4' := BitVec.ofNat 32 i.val
      let c' := BitVec.ofNat 32 b.val
      let a1 := a4' + c'
      ((a1 &&& 1#32) != 0#32) = true →
      let c1 := (if a1.ult a4' then 1#32 else 0#32) + 0#32
      let f1 := (if a1.ult 16#32 then 1#32 else 0#32) ^^^ 1#32
      let c2 := (if (0#32 : BitVec 32).ult c1 then 1#32 else 0#32) ||| f1
      let adj := (0#32 - c2) &&& 224#32
      let out := a1 + adj
      ((c2 == 0#32) || (c2 == 1#32)) &&
        ((UInt8.ofBitVec (out.setWidth 8)).toNat ≤ 15 ||
          241 ≤ (UInt8.ofBitVec (out.setWidth 8)).toNat) := by decide
  have hA4Eq : a4 = BitVec.ofNat 32 a4.toNat :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a4.isLt])
  have hCEq : ∃ b : Fin 2, c = BitVec.ofNat 32 b.val := by
    rcases hC with rfl | rfl; exact ⟨⟨0, by decide⟩, rfl⟩; exact ⟨⟨1, by decide⟩, rfl⟩
  rcases hCEq with ⟨b, rfl⟩
  have hR := hDec ⟨a4.toNat, hA4⟩ b (by rw [← hA4Eq]; exact bne_iff_ne.mpr hOdd)
  rw [← hA4Eq] at hR
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hR
  exact hR

/-! ## 2. Strong-Induction NAF Loop Avoidance (`0x6001_18f2 → 0x6001_1982`) -/

private theorem naf_loop_decodes :
    boot0FetchDecode 0x6001_193e#32 = some (2, ⟨.ANDI .a4 .a4 (.int64 31)⟩) ∧
    boot0FetchDecode 0x6001_1940#32 = some (4, ⟨.ADD .a1 .a4 .a2⟩) ∧
    boot0FetchDecode 0x6001_1944#32 = some (4, ⟨.ANDI .a5 .a1 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6001_1948#32 = some (2, ⟨.BNE .a5 .x0 (.int64 10)⟩) ∧
    boot0FetchDecode 0x6001_194a#32 = some (2, ⟨.ADDI .a3 .a3 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6001_194c#32 = some (4, ⟨.BNE .a3 .s6 (.int64 (-90))⟩) ∧
    boot0FetchDecode 0x6001_1950#32 = some (2, ⟨.JAL .x0 (.int64 50)⟩) ∧
    boot0FetchDecode 0x6001_1952#32 = some (4, ⟨.SLTU .a2 .a1 .a4⟩) ∧
    boot0FetchDecode 0x6001_1956#32 = some (2, ⟨.ADD .a2 .a2 .a7⟩) ∧
    boot0FetchDecode 0x6001_1958#32 = some (4, ⟨.SLTIU .a4 .a1 (.int64 16)⟩) ∧
    boot0FetchDecode 0x6001_195c#32 = some (4, ⟨.XORI .a4 .a4 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6001_1960#32 = some (4, ⟨.SLTU .a2 .x0 .a2⟩) ∧
    boot0FetchDecode 0x6001_1964#32 = some (2, ⟨.OR .a2 .a2 .a4⟩) ∧
    boot0FetchDecode 0x6001_1966#32 = some (4, ⟨.SUB .a4 .x0 .a2⟩) ∧
    boot0FetchDecode 0x6001_196a#32 = some (4, ⟨.ANDI .a4 .a4 (.int64 224)⟩) ∧
    boot0FetchDecode 0x6001_196e#32 = some (2, ⟨.ADD .a1 .a1 .a4⟩) ∧
    boot0FetchDecode 0x6001_1970#32 = some (4, ⟨.ADD .a4 .s2 .a3⟩) ∧
    boot0FetchDecode 0x6001_1974#32 = some (4, ⟨.SB .a1 ⟨.a4, .int64 0⟩⟩) ∧
    boot0FetchDecode 0x6001_1978#32 = some (4, ⟨.ADDI .a1 .a3 (.int64 5)⟩) ∧
    boot0FetchDecode 0x6001_197c#32 = some (2, ⟨.ADDI .a7 .x0 (.int64 0)⟩) ∧
    boot0FetchDecode 0x6001_197e#32 = some (4, ⟨.BLTU .a3 .a6 (.int64 (-142))⟩) ∧
    boot0FetchDecode 0x6001_18f0#32 = some (2, ⟨.ADD .a3 .x0 .a1⟩) :=
  ⟨boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)⟩

private theorem naf_loop_body0 (env : MmioEnv 32) {x : BitVec 32}
    (spF dst ra : BitVec 32) (pos : Nat) (s : MmioState 32)
    (hSpFAl : spF.toNat % 4 = 0) (hSpFSram : InSramSpan spF 336) (hRaAl : ra.toNat % 2 = 0)
    (hPos : pos < 256) (hInvS : FiveCoreRealMemInv x s.mach.data.dmem)
    (hBuf : NafValidBuf s.mach.data.dmem spF)
    (hPcS : s.mach.pc = pc64 0x6001_18f2#32) (hSpS : s.mach.data.regs.get .sp = spF)
    (hA0S : s.mach.data.regs.get .a0 = 59#32)
    (hA3S : s.mach.data.regs.get .a3 = BitVec.ofNat 32 pos)
    (hA6S : s.mach.data.regs.get .a6 = 251#32) (hA7S : s.mach.data.regs.get .a7 = 0#32)
    (hS2S : s.mach.data.regs.get .s2 = spF) (hS3S : s.mach.data.regs.get .s3 = dst)
    (hS5S : s.mach.data.regs.get .s5 = 32#32) (hS6S : s.mach.data.regs.get .s6 = 256#32)
    (hS7S : s.mach.data.regs.get .s7 = spF + 256#32) :
    ∃ n0 st0, Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n0 s st0 ∧
      st0.mmioLog = s.mmioLog ∧ FiveCoreRealMemInv x st0.mach.data.dmem ∧
      NonSramEq s.mach.data.dmem st0.mach.data.dmem ∧
      (∀ a : BitVec 32, st0.mach.data.dmem.get? a = s.mach.data.dmem.get? a) ∧
      NafValidBuf st0.mach.data.dmem spF ∧
      st0.mach.pc = pc64 0x6001_193e#32 ∧ st0.mach.data.regs.get .sp = spF ∧
      st0.mach.data.regs.get .a0 = 59#32 ∧
      st0.mach.data.regs.get .a2 = s.mach.data.regs.get .a2 ∧
      st0.mach.data.regs.get .a3 = BitVec.ofNat 32 pos ∧
      st0.mach.data.regs.get .a6 = 251#32 ∧ st0.mach.data.regs.get .a7 = 0#32 ∧
      st0.mach.data.regs.get .s2 = spF ∧ st0.mach.data.regs.get .s3 = dst ∧
      st0.mach.data.regs.get .s5 = 32#32 ∧ st0.mach.data.regs.get .s6 = 256#32 ∧
      st0.mach.data.regs.get .s7 = spF + 256#32 ∧
      (∀ r ∈ [Reg.s8, .s9, .s10, .s11],
        st0.mach.data.regs.get r = s.mach.data.regs.get r) := by
  have hSpFNw : spF.toNat + 336 < 2 ^ 32 := Nat.lt_of_le_of_lt hSpFSram.2 vc_sram_top_lt
  let eB : AvEnv :=
    { spBase := spF, stkBytes := 0, ra := ra, rf0 := s.mach.data.regs
    , argBase := fun t => if t == 0 then spF + 256#32 else 0#32
    , argSize := nafBody0Cfg.argSize, argWritable := nafBody0Cfg.argWritable
    , argAlign4 := nafBody0Cfg.argAlign4 }
  have hEB : AvEnvValid eB := by
    refine ⟨hSpFAl, (by change 0 % 4 = 0; decide), (by change 0 ≤ 16384; decide),
      ⟨hSpFSram.1, by change spF.toNat + 0 ≤ SRAM_TOP.toNat; have := hSpFSram.2; omega⟩,
      hRaAl, fun tag hTag hP => ?_⟩
    match tag, hTag with
    | 0, _ =>
      have hTo : (spF + 256#32).toNat = spF.toNat + 256 := vc_bv32_add_ofNat (by omega)
      dsimp only [eB, nafBody0Cfg]
      simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
      exact ⟨fun _ => by omega,
        Or.inl ⟨by have := hSpFSram.1; omega, by have := hSpFSram.2; omega⟩⟩
    | 1, _ | 2, _ | 3, _ => simp [eB, nafBody0Cfg] at hP
  have hMB0 : AvStateMatches eB (nafBody0Init pos) s := by
    have hG : ∀ r : Reg, (nafBody0Init pos).regs.get r = match r with
      | .x0 => .lit 0#32 | .x2 => .symCal .sp | .x10 => .lit 59#32 | .x12 => .symCal .a2
      | .x13 => .lit (BitVec.ofNat 32 pos) | .x16 => .lit 251#32 | .x17 => .symCal .a7
      | .x18 => .symCal .s2 | .x19 => .symCal .s3 | .x21 => .lit 32#32
      | .x22 => .lit 256#32 | .x23 => .argPtr 0 0 | .x8 => .symCal .s0
      | .x9 => .symCal .s1 | .x20 => .symCal .s4 | .x24 => .symCal .s8
      | .x25 => .symCal .s9 | .x26 => .symCal .s10 | .x27 => .symCal .s11
      | _ => .unk := by intro r; cases r <;> rfl
    refine ⟨hPcS, fun r => ?_, fun _ _ h => absurd rfl h⟩
    rw [hG r]; cases r with
    | x0 => exact regFile_get_x0 _ | x10 => exact hA0S | x13 => exact hA3S
    | x16 => exact hA6S | x21 => exact hS5S | x22 => exact hS6S
    | x23 =>
      refine ⟨by decide, Nat.zero_le _, ?_⟩
      dsimp only [eB]; simp only [beq_self_eq_true, ↓reduceIte]; rw [hS7S, BitVec.add_zero]
    | x2 | x8 | x9 | x12 | x17 | x18 | x19 | x20 | x24 | x25 | x26 | x27 => rfl
    | _ => trivial
  have hPosOk := nafBody0Ok_all pos hPos
  unfold nafBody0Ok at hPosOk
  cases hRun0 : avRunUntil nafBody0Cfg [] isCryptoPcB 0x6001_193e#32 16 (nafBody0Init pos) with
  | none => rw [hRun0] at hPosOk; cases hPosOk
  | some sB =>
    rw [hRun0] at hPosOk
    obtain ⟨n0, st0, hB0, hL0, hInv0, hNs0, hPres0, hM0, _⟩ :=
      avRunUntil_sound env hEB (fun _ h => by cases h) 16 hInvS hMB0 hRun0
    have hD0 : ∀ a : BitVec 32, st0.mach.data.dmem.get? a = s.mach.data.dmem.get? a :=
      fun a => hPres0 a (by dsimp only [eB]; omega) (fun _ _ hw => by cases hw)
    have hBuf0 : NafValidBuf st0.mach.data.dmem spF := fun j hj => by rw [hD0]; exact hBuf j hj
    unfold nafCheckBody0 at hPosOk
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hPosOk
    rcases hPosOk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0D, h0Pc⟩, h0Sp⟩, h0A0⟩, h0A2⟩, h0A3⟩, h0A6⟩, h0A7⟩,
      h0S2⟩, h0S3⟩, h0S5⟩, h0S6⟩, h0S7⟩, h0S8⟩, h0S9⟩, h0S10⟩, h0S11⟩
    refine ⟨n0, st0, hB0, hL0, hInv0, hNs0, hD0, hBuf0,
      by have h := hM0.1; rw [h0D, h0Pc] at h; exact h,
      by have h := hM0.2.1 .sp; rw [h0Sp] at h; exact h.trans hSpS,
      by have h := hM0.2.1 .a0; rw [h0A0] at h; exact h,
      by have h := hM0.2.1 .a2; rw [h0A2] at h; exact h,
      by have h := hM0.2.1 .a3; rw [h0A3] at h; exact h,
      by have h := hM0.2.1 .a6; rw [h0A6] at h; exact h,
      by have h := hM0.2.1 .a7; rw [h0A7] at h; exact h.trans hA7S,
      by have h := hM0.2.1 .s2; rw [h0S2] at h; exact h.trans hS2S,
      by have h := hM0.2.1 .s3; rw [h0S3] at h; exact h.trans hS3S,
      by have h := hM0.2.1 .s5; rw [h0S5] at h; exact h,
      by have h := hM0.2.1 .s6; rw [h0S6] at h; exact h,
      by have h := hM0.2.1 .s7; rw [h0S7] at h; simpa [eB] using h.2.2,
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · have h := hM0.2.1 .s8; rw [h0S8] at h; exact h
        · have h := hM0.2.1 .s9; rw [h0S9] at h; exact h
        · have h := hM0.2.1 .s10; rw [h0S10] at h; exact h
        · have h := hM0.2.1 .s11; rw [h0S11] at h; exact h⟩

private theorem naf_loop_avoid (env : MmioEnv 32) {x : BitVec 32}
    (spF dst ra : BitVec 32)
    (hSpFAl : spF.toNat % 4 = 0) (hSpFSram : InSramSpan spF 336) (hRaAl : ra.toNat % 2 = 0) :
    ∀ (rem pos : Nat) (s : MmioState 32),
      pos < 256 → 256 - pos ≤ rem →
      FiveCoreRealMemInv x s.mach.data.dmem → NafValidBuf s.mach.data.dmem spF →
      s.mach.pc = pc64 0x6001_18f2#32 → s.mach.data.regs.get .sp = spF →
      s.mach.data.regs.get .a0 = 59#32 →
      (s.mach.data.regs.get .a2 = 0#32 ∨ s.mach.data.regs.get .a2 = 1#32) →
      s.mach.data.regs.get .a3 = BitVec.ofNat 32 pos →
      s.mach.data.regs.get .a6 = 251#32 → s.mach.data.regs.get .a7 = 0#32 →
      s.mach.data.regs.get .s2 = spF → s.mach.data.regs.get .s3 = dst →
      s.mach.data.regs.get .s5 = 32#32 → s.mach.data.regs.get .s6 = 256#32 →
      s.mach.data.regs.get .s7 = spF + 256#32 →
      ∃ n s', Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n s s' ∧
        s'.mmioLog = s.mmioLog ∧ FiveCoreRealMemInv x s'.mach.data.dmem ∧
        NonSramEq s.mach.data.dmem s'.mach.data.dmem ∧
        NafValidBuf s'.mach.data.dmem spF ∧
        s'.mach.pc = pc64 0x6001_1982#32 ∧ s'.mach.data.regs.get .sp = spF ∧
        s'.mach.data.regs.get .s3 = dst ∧
        (∀ r ∈ [Reg.s8, .s9, .s10, .s11], s'.mach.data.regs.get r = s.mach.data.regs.get r) ∧
        (∀ a : BitVec 32, (a.toNat < spF.toNat ∨ spF.toNat + 256 ≤ a.toNat) →
          s'.mach.data.dmem.get? a = s.mach.data.dmem.get? a) := by
  have hSpFNw : spF.toNat + 336 < 2 ^ 32 := Nat.lt_of_le_of_lt hSpFSram.2 vc_sram_top_lt
  obtain ⟨hd3e, hd40, hd44, hd48, hd4a, hd4c, hd50, hd52, hd56, hd58, hd5c, hd60, hd64, hd66,
    hd6a, hd6e, hd70, hd74, hd78, hd7c, hd7e, hdF0⟩ := naf_loop_decodes
  intro rem; induction rem with
  | zero => intro pos _ hLt hLe; omega
  | succ rem' ih =>
    intro pos s hPos hRem hInvS hBuf hPcS hSpS hA0S hA2S hA3S hA6S hA7S
      hS2S hS3S hS5S hS6S hS7S
    obtain ⟨n0, st0, hB0, hL0, hInv0, hNs0, hD0, hBuf0, hPc0, hSp0, hA0_0, hA2_0, hA3_0, hA6_0,
      hA7_0, hS2_0, hS3_0, hS5_0, hS6_0, hS7_0, hS8_11⟩ :=
      naf_loop_body0 env spF dst ra pos s hSpFAl hSpFSram hRaAl hPos hInvS hBuf hPcS hSpS
        hA0S hA3S hA6S hA7S hS2S hS3S hS5S hS6S hS7S
    obtain ⟨t1, ht1, hl1, hp1, hd1, hr1⟩ :=
      vc_step_alu env hPc0 hd3e (Or.inr (Or.inl ⟨.a4, 31, rfl, rfl⟩))
    obtain ⟨t2, ht2, hl2, hp2, hd2, hr2⟩ :=
      vc_step_alu env hp1 hd40 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.a4, .a2, rfl, rfl⟩)))))
    obtain ⟨t3, ht3, hl3, hp3, hd3, hr3⟩ :=
      vc_step_alu env hp2 hd44 (Or.inr (Or.inl ⟨.a1, 1, rfl, rfl⟩))
    let a4v := st0.mach.data.regs.get .a4 &&& 31#32
    let c0 := s.mach.data.regs.get .a2
    have hA4vLt : a4v.toNat < 32 := by
      dsimp only [a4v]; rw [BitVec.toNat_and]
      change (st0.mach.data.regs.get .a4).toNat &&& (2 ^ 5 - 1) < 32
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    have hA4_1 : t1.mach.data.regs.get .a4 = a4v := by
      rw [hr1, regFile_get_set_same _ (by decide)]; rfl
    have hA1_2 : t2.mach.data.regs.get .a1 = a4v + c0 := by
      rw [hr2, regFile_get_set_same _ (by decide), hA4_1, hr1,
        regFile_get_set_of_ne _ (by decide), hA2_0]
    have hA5_3 : t3.mach.data.regs.get .a5 = ((a4v + c0) &&& 1#32) := by
      rw [hr3, regFile_get_set_same _ (by decide), hA1_2]; rfl
    let isOdd := ((a4v + c0) &&& 1#32) != 0#32
    obtain ⟨t4, ht4, hl4, hp4, hd4, hr4⟩ := vc_step_br env hp3 hd48 (cond := isOdd)
      (by cases isOdd <;> decide)
      (Or.inr (Or.inl ⟨.a5, .x0, rfl, by rw [hA5_3, regFile_get_x0]⟩))
    have hB4 := vc_b_tr hB0 (vc_b_tr (vc_boot0_step_avoids hPc0 (by decide) ht1)
      (vc_b_tr (vc_boot0_step_avoids hp1 (by decide) ht2)
        (vc_b_tr (vc_boot0_step_avoids hp2 (by decide) ht3)
          (vc_boot0_step_avoids hp3 (by decide) ht4))))
    have hReg4 : ∀ r, r ≠ .a4 → r ≠ .a1 → r ≠ .a5 →
        t4.mach.data.regs.get r = st0.mach.data.regs.get r := fun r h1 h2 h3 => by
      rw [hr4, hr3, regFile_get_set_of_ne _ h3.symm, hr2, regFile_get_set_of_ne _ h2.symm,
          hr1, regFile_get_set_of_ne _ h1.symm]
    have hD4 : t4.mach.data.dmem = st0.mach.data.dmem := by rw [hd4, hd3, hd2, hd1]
    have hL4 : t4.mmioLog = s.mmioLog := by rw [hl4, hl3, hl2, hl1, hL0]
    cases hOdd : isOdd with
    | false =>
      have hP4' : t4.mach.pc = pc64 0x6001_194a#32 := by rw [hOdd] at hp4; exact hp4
      obtain ⟨t5, ht5, hl5, hp5, hd5, hr5⟩ :=
        vc_step_alu env hP4' hd4a (Or.inl ⟨.a3, 1, rfl, rfl⟩)
      have hA3_5 : t5.mach.data.regs.get .a3 = BitVec.ofNat 32 (pos + 1) := by
        rw [hr5, regFile_get_set_same _ (by decide),
          hReg4 .a3 (by decide) (by decide) (by decide),
            hA3_0, show (1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 1 from rfl,
              ← BitVec.ofNat_add]
      have hS6_5 : t5.mach.data.regs.get .s6 = 256#32 := by
        rw [hr5, regFile_get_set_of_ne _ (by decide),
          hReg4 .s6 (by decide) (by decide) (by decide), hS6_0]
      have hNe5 : (t5.mach.data.regs.get .a3 != t5.mach.data.regs.get .s6) =
        decide (pos + 1 < 256) := by
        rw [hA3_5, hS6_5]
        by_cases hLt : pos + 1 < 256
        · rw [decide_eq_true hLt, bne_iff_ne]; intro hE; have hN := congrArg BitVec.toNat hE
          simp only [BitVec.toNat_ofNat] at hN; omega
        · rw [decide_eq_false hLt, show pos + 1 = 256 by omega]; rfl
      obtain ⟨t6, ht6, hl6, hp6, hd6, hr6⟩ :=
        vc_step_br env hp5 hd4c (cond := decide (pos + 1 < 256))
        (by cases h : decide (pos + 1 < 256) <;> decide) (Or.inr (Or.inl ⟨.a3, .s6, rfl, hNe5⟩))
      have hB6 := vc_b_tr hB4 (vc_b_tr (vc_boot0_step_avoids hP4' (by decide) ht5)
        (vc_boot0_step_avoids hp5 (by decide) ht6))
      have hReg6 : ∀ r, r ≠ .a4 → r ≠ .a1 → r ≠ .a5 → r ≠ .a3 →
          t6.mach.data.regs.get r = st0.mach.data.regs.get r := fun r h1 h2 h3 h4 => by
        rw [hr6, hr5, regFile_get_set_of_ne _ h4.symm, hReg4 r h1 h2 h3]
      by_cases hLt : pos + 1 < 256
      · have hP6' : t6.mach.pc = pc64 0x6001_18f2#32 := by
          rw [decide_eq_true hLt] at hp6; exact hp6
        obtain ⟨nR, sE, hBR, lR, hInvE, hNsE, hBufE, pcE, hSpE, hS3E, hS8E, hOutE⟩ :=
          ih (pos + 1) t6 hLt (by omega) (by rw [hd6, hd5, hD4]; exact hInv0)
            (by rw [hd6, hd5, hD4]; exact hBuf0) hP6'
            (by rw [hReg6 .sp (by decide) (by decide) (by decide) (by decide), hSp0])
            (by rw [hReg6 .a0 (by decide) (by decide) (by decide) (by decide), hA0_0])
            (by rw [hReg6 .a2 (by decide) (by decide) (by decide) (by decide), hA2_0]; exact hA2S)
            (by rw [hr6]; exact hA3_5)
            (by rw [hReg6 .a6 (by decide) (by decide) (by decide) (by decide), hA6_0])
            (by rw [hReg6 .a7 (by decide) (by decide) (by decide) (by decide), hA7_0])
            (by rw [hReg6 .s2 (by decide) (by decide) (by decide) (by decide), hS2_0])
            (by rw [hReg6 .s3 (by decide) (by decide) (by decide) (by decide), hS3_0])
            (by rw [hReg6 .s5 (by decide) (by decide) (by decide) (by decide), hS5_0])
            (by rw [hReg6 .s6 (by decide) (by decide) (by decide) (by decide), hS6_0])
            (by rw [hReg6 .s7 (by decide) (by decide) (by decide) (by decide), hS7_0])
        exact ⟨_, sE, vc_b_tr hB6 hBR, lR.trans (by rw [hl6, hl5, hL4]), hInvE,
          nonSramEq_trans hNs0 (by rw [hd6, hd5, hD4] at hNsE; exact hNsE), hBufE, pcE, hSpE,
            hS3E,
          fun r hr =>
            (hS8E r hr).trans ((hReg6 r (by simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide)
            (by simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide)
            (by simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide)
            (by simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide)).trans (hS8_11 r hr)),
          fun a hO => (hOutE a hO).trans (by rw [hd6, hd5, hD4]; exact hD0 a)⟩
      · have hP6' : t6.mach.pc = pc64 0x6001_1950#32 := by
          rw [decide_eq_false hLt] at hp6; exact hp6
        have hSt7 := boot0Step_jal (env := env) (st := t6) hP6' hd50 (tgt := 0x6001_1982#32)
          (by decide) (by decide)
        refine ⟨_, _, vc_b_tr hB6 (vc_boot0_step_avoids hP6' (by decide) hSt7),
          by rw [hl6, hl5, hL4], by rw [hd6, hd5, hD4]; exact hInv0,
          by rw [hd6, hd5, hD4]; exact hNs0,
          by rw [hd6, hd5, hD4]; exact hBuf0, rfl,
          by rw [regFile_set_x0, hReg6 .sp (by decide) (by decide) (by decide) (by decide), hSp0],
          by rw [regFile_set_x0, hReg6 .s3 (by decide) (by decide) (by decide) (by decide),
            hS3_0],
          fun r hr => by
            rw [regFile_set_x0, hReg6 r (by simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide)
              (by simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide)
              (by simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide)
              (by simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide), hS8_11 r hr],
          fun a _ => by rw [hd6, hd5, hD4]; exact hD0 a⟩
    | true =>
      have hP4' : t4.mach.pc = pc64 0x6001_1952#32 := by rw [hOdd] at hp4; exact hp4
      obtain ⟨hC2Ok, hByteOk⟩ := naf_odd_byte_math a4v c0 hA4vLt hA2S (bne_iff_ne.mp hOdd)
      obtain ⟨u1, hu1, ul1, up1, ud1, ur1⟩ :=
        vc_step_alu env hP4' hd52
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.a1, .a4, rfl, rfl⟩)))))))
      obtain ⟨u2, hu2, ul2, up2, ud2, ur2⟩ :=
        vc_step_alu env up1 hd56 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.a2, .a7, rfl, rfl⟩)))))
      obtain ⟨u3, hu3, ul3, up3, ud3, ur3⟩ :=
        vc_step_alu env up2 hd58 (Or.inr (Or.inr (Or.inr (Or.inl ⟨.a1, 16, rfl, rfl⟩))))
      obtain ⟨u4, hu4, ul4, up4, ud4, ur4⟩ :=
        vc_step_alu env up3 hd5c (Or.inr (Or.inr (Or.inl ⟨.a4, 1, rfl, rfl⟩)))
      obtain ⟨u5, hu5, ul5, up5, ud5, ur5⟩ :=
        vc_step_alu env up4 hd60
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x0, .a2, rfl, rfl⟩)))))))
      obtain ⟨u6, hu6, ul6, up6, ud6, ur6⟩ :=
        vc_step_alu env up5 hd64
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.a2, .a4, rfl, rfl⟩)))))))
      obtain ⟨u7, hu7, ul7, up7, ud7, ur7⟩ :=
        vc_step_alu env up6 hd66 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x0, .a2, rfl,
        rfl⟩))))))
      obtain ⟨u8, hu8, ul8, up8, ud8, ur8⟩ :=
        vc_step_alu env up7 hd6a (Or.inr (Or.inl ⟨.a4, 224, rfl, rfl⟩))
      obtain ⟨u9, hu9, ul9, up9, ud9, ur9⟩ :=
        vc_step_alu env up8 hd6e (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.a1, .a4, rfl, rfl⟩)))))
      obtain ⟨u10, hu10, ul10, up10, ud10, ur10⟩ :=
        vc_step_alu env up9 hd70 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.s2, .a3, rfl, rfl⟩)))))
      have hA1_u1 : u1.mach.data.regs.get .a1 = a4v + c0 := by
        rw [ur1, regFile_get_set_of_ne _ (by decide), hr4, hr3,
          regFile_get_set_of_ne _ (by decide), hA1_2]
      have hA2_u1 : u1.mach.data.regs.get .a2 = (if (a4v + c0).ult a4v then 1#32 else 0#32) := by
        rw [ur1, regFile_get_set_same _ (by decide), hr4, hr3,
          regFile_get_set_of_ne _ (by decide), hA1_2,
            regFile_get_set_of_ne _ (by decide), hr2, regFile_get_set_of_ne _ (by decide), hA4_1]
      have hA2_u2 : u2.mach.data.regs.get .a2 =
        (if (a4v + c0).ult a4v then 1#32 else 0#32) + 0#32 := by
        rw [ur2, regFile_get_set_same _ (by decide), hA2_u1, ur1,
          regFile_get_set_of_ne _ (by decide),
            hReg4 .a7 (by decide) (by decide) (by decide), hA7_0]
      have hA4_u4 : u4.mach.data.regs.get .a4 =
        ((if (a4v + c0).ult 16#32 then 1#32 else 0#32) ^^^ 1#32) := by
        rw [ur4, regFile_get_set_same _ (by decide), ur3, regFile_get_set_same _ (by decide),
            ur2, regFile_get_set_of_ne _ (by decide), hA1_u1]; rfl
      have hA2_u6 : u6.mach.data.regs.get .a2 =
          ((if (0#32 : BitVec 32).ult ((if (a4v + c0).ult a4v then 1#32 else 0#32) +
            0#32) then 1#32 else 0#32) |||
           ((if (a4v + c0).ult 16#32 then 1#32 else 0#32) ^^^ 1#32)) := by
        rw [ur6, regFile_get_set_same _ (by decide), ur5, regFile_get_set_same _ (by decide),
          regFile_get_x0,
            regFile_get_set_of_ne _ (by decide), hA4_u4, ur4, regFile_get_set_of_ne _ (by decide),
            ur3, regFile_get_set_of_ne _ (by decide), hA2_u2]
      have hA1_u9 : u9.mach.data.regs.get .a1 =
          (a4v + c0) + ((0#32 - u6.mach.data.regs.get .a2) &&& 224#32) := by
        rw [ur9, regFile_get_set_same _ (by decide), ur8, regFile_get_set_same _ (by decide),
            ur7, regFile_get_set_same _ (by decide), regFile_get_x0,
            regFile_get_set_of_ne _ (by decide), regFile_get_set_of_ne _ (by decide),
            ur6, regFile_get_set_of_ne _ (by decide), ur5, regFile_get_set_of_ne _ (by decide),
            ur4, regFile_get_set_of_ne _ (by decide), ur3, regFile_get_set_of_ne _ (by decide),
            ur2, regFile_get_set_of_ne _ (by decide), hA1_u1]; rfl
      have hA4_u10 : u10.mach.data.regs.get .a4 = spF + BitVec.ofNat 32 pos := by
        rw [ur10, regFile_get_set_same _ (by decide),
            ur9, regFile_get_set_of_ne _ (by decide), regFile_get_set_of_ne _ (by decide),
            ur8, regFile_get_set_of_ne _ (by decide), regFile_get_set_of_ne _ (by decide),
            ur7, regFile_get_set_of_ne _ (by decide), regFile_get_set_of_ne _ (by decide),
            ur6, regFile_get_set_of_ne _ (by decide), regFile_get_set_of_ne _ (by decide),
            ur5, regFile_get_set_of_ne _ (by decide), regFile_get_set_of_ne _ (by decide),
            ur4, regFile_get_set_of_ne _ (by decide), regFile_get_set_of_ne _ (by decide),
            ur3, regFile_get_set_of_ne _ (by decide), regFile_get_set_of_ne _ (by decide),
            ur2, regFile_get_set_of_ne _ (by decide), regFile_get_set_of_ne _ (by decide),
            ur1, regFile_get_set_of_ne _ (by decide), regFile_get_set_of_ne _ (by decide),
            hReg4 .s2 (by decide) (by decide) (by decide),
              hReg4 .a3 (by decide) (by decide) (by decide),
            hS2_0, hA3_0]
      have hDU10 : u10.mach.data.dmem = st0.mach.data.dmem := by
        rw [ud10, ud9, ud8, ud7, ud6, ud5, ud4, ud3, ud2, ud1, hD4]
      have hPosSpan : InSramSpan (spF + BitVec.ofNat 32 pos) 1 :=
        ⟨by rw [vc_bv32_add_ofNat (by omega)]; have := hSpFSram.1; omega,
         by rw [vc_bv32_add_ofNat (by omega)]; have := hSpFSram.2; omega⟩
      obtain ⟨rawP, hRawP⟩ := vc_loadInt_sram (hDU10.symm ▸ hInv0.2.1) hPosSpan
      obtain ⟨u11, hu11, ul11, up11, ur11, ud11⟩ := vc_step_sb env up10 hd74
        (by
          rw [hA4_u10, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
          BitVec.add_zero]; exact hRawP)
      have hDU11' : u11.mach.data.dmem =
          Mem.storeInt st0.mach.data.dmem (spF + BitVec.ofNat 32 pos) 1
            ((u9.mach.data.regs.get .a1).setWidth 8).toInt := by
        rw [ud11, hDU10, hA4_u10, ur10, regFile_get_set_of_ne _ (by decide),
            show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
      obtain ⟨hInv11, hNs11⟩ :=
        vc_storeInt_inv hInv0 hPosSpan (v := ((u9.mach.data.regs.get .a1).setWidth 8).toInt)
      rw [← hDU11'] at hInv11 hNs11
      have hBuf11 : NafValidBuf u11.mach.data.dmem spF := fun j hj => by
        rw [hDU11']
        by_cases hje : j = pos
        · subst hje
          rw [vc_storeInt_byte_eq (by rw [vc_bv32_add_ofNat (by omega)]; omega)]
          exact ⟨_, rfl, by rw [hA1_u9, hA2_u6]; exact hByteOk⟩
        · rw [vc_storeInt_get?_out (by rw [vc_bv32_add_ofNat (by omega)]; omega)
            (by rw [vc_bv32_add_ofNat (by omega), vc_bv32_add_ofNat (by omega)]; omega)]
          exact hBuf0 j hj
      have hOut11 : ∀ a : BitVec 32, (a.toNat < spF.toNat ∨ spF.toNat + 256 ≤ a.toNat) →
          u11.mach.data.dmem.get? a = s.mach.data.dmem.get? a := fun a hO => by
        rw [hDU11', vc_storeInt_get?_out (by rw [vc_bv32_add_ofNat (by omega)]; omega)
          (by rw [vc_bv32_add_ofNat (by omega)]; omega)]; exact hD0 a
      obtain ⟨u12, hu12, ul12, up12, ud12, ur12⟩ :=
        vc_step_alu env up11 hd78 (Or.inl ⟨.a3, 5, rfl, rfl⟩)
      obtain ⟨u13, hu13, ul13, up13, ud13, ur13⟩ :=
        vc_step_alu env up12 hd7c (Or.inl ⟨.x0, 0, rfl, rfl⟩)
      have hReg13 : ∀ r, r ≠ .a4 → r ≠ .a1 → r ≠ .a5 → r ≠ .a2 → r ≠ .a7 →
          u13.mach.data.regs.get r = st0.mach.data.regs.get r := fun r h1 h2 h3 h4 h5 => by
        rw [ur13, regFile_get_set_of_ne _ h5.symm, ur12, regFile_get_set_of_ne _ h2.symm, ur11,
            ur10, regFile_get_set_of_ne _ h1.symm, ur9, regFile_get_set_of_ne _ h2.symm,
            ur8, regFile_get_set_of_ne _ h1.symm, ur7, regFile_get_set_of_ne _ h1.symm,
            ur6, regFile_get_set_of_ne _ h4.symm, ur5, regFile_get_set_of_ne _ h4.symm,
            ur4, regFile_get_set_of_ne _ h1.symm, ur3, regFile_get_set_of_ne _ h1.symm,
            ur2, regFile_get_set_of_ne _ h4.symm, ur1, regFile_get_set_of_ne _ h4.symm,
            hReg4 r h1 h2 h3]
      have hA2_13 : u13.mach.data.regs.get .a2 = 0#32 ∨ u13.mach.data.regs.get .a2 = 1#32 := by
        rw [ur13, regFile_get_set_of_ne _ (by decide), ur12, regFile_get_set_of_ne _ (by decide),
            ur11, ur10, regFile_get_set_of_ne _ (by decide), ur9,
              regFile_get_set_of_ne _ (by decide),
            ur8, regFile_get_set_of_ne _ (by decide), ur7, regFile_get_set_of_ne _ (by decide),
              hA2_u6]
        exact hC2Ok
      have hA1_13 : u13.mach.data.regs.get .a1 = BitVec.ofNat 32 (pos + 5) := by
        rw [ur13, regFile_get_set_of_ne _ (by decide), ur12, regFile_get_set_same _ (by decide),
            ur11, ur10, regFile_get_set_of_ne _ (by decide), ur9,
              regFile_get_set_of_ne _ (by decide),
            ur8, regFile_get_set_of_ne _ (by decide), ur7, regFile_get_set_of_ne _ (by decide),
            ur6, regFile_get_set_of_ne _ (by decide), ur5, regFile_get_set_of_ne _ (by decide),
            ur4, regFile_get_set_of_ne _ (by decide), ur3, regFile_get_set_of_ne _ (by decide),
            ur2, regFile_get_set_of_ne _ (by decide), ur1, regFile_get_set_of_ne _ (by decide),
            hReg4 .a3 (by decide) (by decide) (by decide), hA3_0,
            show (5 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 5 from rfl,
              ← BitVec.ofNat_add]
      have hUlt13 : (u13.mach.data.regs.get .a3).ult (u13.mach.data.regs.get .a6) =
        decide (pos < 251) := by
        rw [hReg13 .a3 (by decide) (by decide) (by decide) (by decide) (by decide),
            hReg13 .a6 (by decide) (by decide) (by decide) (by decide) (by decide),
            hA3_0, hA6_0, BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        simp only [decide_eq_decide]; omega
      obtain ⟨u14, hu14, ul14, up14, ud14, ur14⟩ := vc_step_br env up13 hd7e
        (cond := decide (pos < 251))
        (by cases h : decide (pos < 251) <;> decide) (Or.inr (Or.inr ⟨.a3, .a6, rfl, hUlt13⟩))
      have hBU1 : Boot0StepsAvoids env (fun p => isCryptoPcB p = true) 7 t4 u7 :=
        vc_b_tr (vc_boot0_step_avoids hP4' (by decide) hu1)
         (vc_b_tr (vc_boot0_step_avoids up1 (by decide) hu2)
          (vc_b_tr (vc_boot0_step_avoids up2 (by decide) hu3)
           (vc_b_tr (vc_boot0_step_avoids up3 (by decide) hu4)
            (vc_b_tr (vc_boot0_step_avoids up4 (by decide) hu5)
             (vc_b_tr (vc_boot0_step_avoids up5 (by decide) hu6)
                      (vc_boot0_step_avoids up6 (by decide) hu7))))))
      have hBU2 : Boot0StepsAvoids env (fun p => isCryptoPcB p = true) 7 u7 u14 :=
        vc_b_tr (vc_boot0_step_avoids up7 (by decide) hu8)
         (vc_b_tr (vc_boot0_step_avoids up8 (by decide) hu9)
          (vc_b_tr (vc_boot0_step_avoids up9 (by decide) hu10)
           (vc_b_tr (vc_boot0_step_avoids up10 (by decide) hu11)
            (vc_b_tr (vc_boot0_step_avoids up11 (by decide) hu12)
             (vc_b_tr (vc_boot0_step_avoids up12 (by decide) hu13)
                      (vc_boot0_step_avoids up13 (by decide) hu14))))))
      have hBU := vc_b_tr (vc_b_tr hB4 hBU1) hBU2
      have hLU : u14.mmioLog = s.mmioLog := by
        rw [ul14, ul13, ul12, ul11, ul10, ul9, ul8, ul7, ul6, ul5, ul4, ul3, ul2, ul1, hL4]
      have hDU14 : u14.mach.data.dmem = u11.mach.data.dmem := by rw [ud14, ud13, ud12]
      by_cases hLt251 : pos < 251
      · have hP14' : u14.mach.pc = pc64 0x6001_18f0#32 := by
          rw [decide_eq_true hLt251] at up14; exact up14
        obtain ⟨u15, hu15, ul15, up15, ud15, ur15⟩ := vc_step_alu env hP14' hdF0
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x0, .a1, rfl, rfl⟩)))))
        have hReg15 : ∀ r, r ≠ .a4 → r ≠ .a1 → r ≠ .a5 → r ≠ .a2 → r ≠ .a7 → r ≠ .a3 →
            u15.mach.data.regs.get r = st0.mach.data.regs.get r := fun r h1 h2 h3 h4 h5 h6 => by
          rw [ur15, regFile_get_set_of_ne _ h6.symm, ur14, hReg13 r h1 h2 h3 h4 h5]
        obtain ⟨nR, sE, hBR, lR, hInvE, hNsE, hBufE, pcE, hSpE, hS3E, hS8E, hOutE⟩ :=
          ih (pos + 5) u15 (by omega) (by omega) (by rw [ud15, hDU14]; exact hInv11)
            (by rw [ud15, hDU14]; exact hBuf11) up15
            (by
              rw [hReg15 .sp (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide), hSp0])
            (by
              rw [hReg15 .a0 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide), hA0_0])
            (by rw [ur15, regFile_get_set_of_ne _ (by decide), ur14]; exact hA2_13)
            (by
              rw [ur15, regFile_get_set_same _ (by decide), regFile_get_x0, BitVec.zero_add,
              ur14, hA1_13])
            (by
              rw [hReg15 .a6 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide), hA6_0])
            (by
              rw [ur15, regFile_get_set_of_ne _ (by decide), ur14, ur13,
              regFile_get_set_same _ (by decide), regFile_get_x0]; rfl)
            (by
              rw [hReg15 .s2 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide), hS2_0])
            (by
              rw [hReg15 .s3 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide), hS3_0])
            (by
              rw [hReg15 .s5 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide), hS5_0])
            (by
              rw [hReg15 .s6 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide), hS6_0])
            (by
              rw [hReg15 .s7 (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide), hS7_0])
        exact ⟨_, sE, vc_b_tr (vc_b_tr hBU (vc_boot0_step_avoids hP14' (by decide) hu15)) hBR,
          lR.trans (ul15.trans hLU), hInvE,
          nonSramEq_trans hNs0 (nonSramEq_trans hNs11 (by rw [ud15, hDU14] at hNsE; exact hNsE)),
          hBufE, pcE, hSpE, hS3E,
          fun r hr =>
            (hS8E r hr).trans
            ((hReg15 r (by simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide)
            (by simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide)
            (by simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide)
            (by simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide)
            (by simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide)
            (by simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide)).trans (hS8_11 r hr)),
          fun a hO => (hOutE a hO).trans (by rw [ud15, hDU14]; exact hOut11 a hO)⟩
      · have hP14' : u14.mach.pc = pc64 0x6001_1982#32 := by
          rw [decide_eq_false hLt251] at up14; exact up14
        exact ⟨_, u14, hBU, hLU, hDU14.symm ▸ hInv11,
          nonSramEq_trans hNs0 (hDU14.symm ▸ hNs11), hDU14.symm ▸ hBuf11, hP14',
          by rw [ur14, hReg13 .sp (by decide) (by decide) (by decide) (by decide) (by decide),
            hSp0],
          by rw [ur14, hReg13 .s3 (by decide) (by decide) (by decide) (by decide) (by decide),
            hS3_0],
          fun r hr => by
            rw [ur14, hReg13 r (by simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide)
              (by simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide)
              (by simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide)
              (by simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide)
              (by simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide), hS8_11 r hr],
          fun a hO => by rw [hDU14]; exact hOut11 a hO⟩

/-! ## 3. Full `non_adjacent_form` Avoidance & Valid-Byte Postcondition -/

private def nafPro1Init : AvState := avInitOfSummary avNafSummary

private def nafCheckPro1 (s : AvState) : Bool :=
  !s.done && (s.pc == 0x6001_3dfc#32) && (s.regs.get .sp == .spOff 16) &&
  (s.regs.get .ra == .lit 0x6001_18c2#32) &&
  (s.regs.get .a0 == .spOff 16) && (s.regs.get .a1 == .lit 0#32) &&
  (s.regs.get .a2 == .lit 256#32) &&
  (s.regs.get .s2 == .spOff 16) && (s.regs.get .s3 == .argPtr 0 0) &&
  (s.regs.get .s4 == .argPtr 1 0) && (s.regs.get .s6 == .lit 256#32) &&
  (s.regs.get .s8 == .symCal .s8) && (s.regs.get .s9 == .symCal .s9) &&
  (s.regs.get .s10 == .symCal .s10) && (s.regs.get .s11 == .symCal .s11) &&
  (s.stk.get 6 79 == .symCal .s7) && (s.stk.get 6 80 == .symCal .s6) &&
  (s.stk.get 6 81 == .symCal .s5) && (s.stk.get 6 82 == .symCal .s4) &&
  (s.stk.get 6 83 == .symCal .s3) && (s.stk.get 6 84 == .symCal .s2) &&
  (s.stk.get 6 85 == .symCal .s1) && (s.stk.get 6 86 == .symCal .s0) &&
  (s.stk.get 6 87 == .symRa)

private def nafMidCfg : AvCfg :=
  { stkBytes := 0, argSize := fun t => if t == 0 then 336 else if t == 1 then 32 else 0
  , argWritable := fun _ => false, argAlign4 := fun t => t == 0 || t == 1 }

private def nafEpi1Cfg : AvCfg :=
  { stkBytes := 0, argSize := fun t => if t == 0 then 256 else if t == 1 then 256 else 0
  , argWritable := fun _ => false, argAlign4 := fun t => t == 0 || t == 1 }

private def nafEpi1Init : AvState :=
  ⟨0x6001_1982#32, false,
   (((avRegsInit 0 .unk .unk .unk).set .ra .unk).set .sp (.argPtr 1 0)).set .s3 (.argPtr 0 0),
   .leaf .unk⟩

private def nafCheckEpi1 (s : AvState) : Bool :=
  !s.done && (s.pc == 0x6001_3df4#32) && (s.regs.get .sp == .argPtr 1 0) &&
  (s.regs.get .ra == .lit 0x6001_1992#32) &&
  (s.regs.get .a0 == .argPtr 0 0) && (s.regs.get .a1 == .argPtr 1 0) &&
  (s.regs.get .a2 == .lit 256#32) &&
  (s.regs.get .s8 == .symCal .s8) && (s.regs.get .s9 == .symCal .s9) &&
  (s.regs.get .s10 == .symCal .s10) && (s.regs.get .s11 == .symCal .s11)

private def nafEpi2Cfg : AvCfg :=
  { stkBytes := 352, argSize := fun _ => 0, argWritable := fun _ => false
  , argAlign4 := fun _ => false }

private def nafEpi2Init : AvState :=
  ⟨0x6001_1992#32, false,
   ((((((((((avRegsInit 16 .unk .unk .unk).set .ra .unk).set .s0 .unk).set .s1 .unk).set .s2 .unk)
     |>.set .s3 .unk).set .s4 .unk).set .s5 .unk).set .s6 .unk).set .s7 .unk),
   ((((((((((Tree4.leaf AvVal.unk).set 6 79 (.symCal .s7)).set 6 80 (.symCal .s6))
     |>.set 6 81 (.symCal .s5)) |>.set 6 82 (.symCal .s4)) |>.set 6 83 (.symCal .s3))
     |>.set 6 84 (.symCal .s2)) |>.set 6 85 (.symCal .s1)) |>.set 6 86 (.symCal .s0))
     |>.set 6 87 .symRa)⟩

private def nafSavedSlots : List (Nat × Reg) :=
  [(79, .s7), (80, .s6), (81, .s5), (82, .s4), (83, .s3), (84, .s2), (85, .s1), (86, .s0)]

private theorem av_naf_epilogue (env : MmioEnv 32) {x : BitVec 32}
    (st4 : MmioState 32) (spBase dst ra : BitVec 32) (rf0 : RegFile 32)
    (hInv4 : FiveCoreRealMemInv x st4.mach.data.dmem)
    (hSpAl : spBase.toNat % 4 = 0) (hSpSram : InSramSpan spBase 352)
    (hRaAl : ra.toNat % 2 = 0)
    (hDstAl : dst.toNat % 4 = 0) (hDstSram : InSramSpan dst 256)
    (hDstDisj : SpansDisj dst 256 spBase 352)
    (hBuf4 : NafValidBuf st4.mach.data.dmem (spBase + 16#32))
    (hPc4 : st4.mach.pc = pc64 0x6001_1982#32)
    (hSp4 : st4.mach.data.regs.get .sp = spBase + 16#32)
    (hS3_4 : st4.mach.data.regs.get .s3 = dst)
    (hS8_4 : ∀ r ∈ [Reg.s8, .s9, .s10, .s11], st4.mach.data.regs.get r = rf0.get r)
    (hSavedRa : Mem.loadInt st4.mach.data.dmem (spBase + BitVec.ofNat 32 (4 * 87)) 4 =
      some (ra.toNat : Int))
    (hSavedCal : ∀ p ∈ nafSavedSlots,
      Mem.loadInt st4.mach.data.dmem (spBase + BitVec.ofNat 32 (4 * p.1)) 4 =
        some ((rf0.get p.2).toNat : Int)) :
    ∃ (n : Nat) (st' : MmioState 32),
      Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n st4 st' ∧
      st'.mmioLog = st4.mmioLog ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st4.mach.data.dmem st'.mach.data.dmem ∧
      st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 352#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = rf0.get r) ∧
      NafValidBuf st'.mach.data.dmem dst ∧
      (∀ a : BitVec 32, (a.toNat < spBase.toNat ∨ spBase.toNat + 352 ≤ a.toNat) →
        (a.toNat < dst.toNat ∨ dst.toNat + 256 ≤ a.toNat) →
        st'.mach.data.dmem.get? a = st4.mach.data.dmem.get? a) := by
  let spF := spBase + 16#32
  have hSpNw : spBase.toNat + 352 < 2 ^ 32 := Nat.lt_of_le_of_lt hSpSram.2 vc_sram_top_lt
  have hSpFTo : spF.toNat = spBase.toNat + 16 := vc_bv32_add_ofNat (by omega)
  let eE1 : AvEnv :=
    { spBase := spF, stkBytes := 0, ra := ra, rf0 := st4.mach.data.regs
    , argBase := fun t => if t == 0 then dst else if t == 1 then spF else 0#32
    , argSize := nafEpi1Cfg.argSize, argWritable := nafEpi1Cfg.argWritable
    , argAlign4 := nafEpi1Cfg.argAlign4 }
  have hEE1 : AvEnvValid eE1 := by
    refine ⟨by change spF.toNat % 4 = 0; omega, (by change 0 % 4 = 0; decide),
      (by change 0 ≤ 16384; decide),
      ⟨by change SRAM_BASE.toNat ≤ spF.toNat; have := hSpSram.1; omega,
       by change spF.toNat + 0 ≤ SRAM_TOP.toNat; have := hSpSram.2; omega⟩,
      hRaAl, fun tag hTag hP => ?_⟩
    match tag, hTag with
    | 0, _ =>
      dsimp only [eE1, nafEpi1Cfg]; simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
      exact ⟨fun _ => hDstAl, Or.inl hDstSram⟩
    | 1, _ =>
      dsimp only [eE1, nafEpi1Cfg]
      simp only [show (1 == 0) = false from rfl, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
      exact ⟨fun _ => by omega,
        Or.inl ⟨by have := hSpSram.1; omega, by have := hSpSram.2; omega⟩⟩
    | 2, _ | 3, _ => simp [eE1, nafEpi1Cfg] at hP
  have hME1 : AvStateMatches eE1 nafEpi1Init st4 := by
    have hG : ∀ r : Reg, nafEpi1Init.regs.get r = match r with
      | .x0 => .lit 0#32 | .x2 => .argPtr 1 0 | .x19 => .argPtr 0 0
      | .x8 => .symCal .s0 | .x9 => .symCal .s1 | .x18 => .symCal .s2
      | .x20 => .symCal .s4 | .x21 => .symCal .s5 | .x22 => .symCal .s6
      | .x23 => .symCal .s7 | .x24 => .symCal .s8 | .x25 => .symCal .s9
      | .x26 => .symCal .s10 | .x27 => .symCal .s11 | _ => .unk := by intro r; cases r <;> rfl
    refine ⟨hPc4, fun r => ?_, fun _ _ h => absurd rfl h⟩
    rw [hG r]; cases r with
    | x0 => exact regFile_get_x0 _
    | x2 =>
      refine ⟨by decide, Nat.zero_le _, ?_⟩
      dsimp only [eE1]
      simp only [show (1 == 0) = false from rfl, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
      rw [hSp4, BitVec.add_zero]
    | x19 =>
      refine ⟨by decide, Nat.zero_le _, ?_⟩
      dsimp only [eE1]; simp only [beq_self_eq_true, ↓reduceIte]; rw [hS3_4, BitVec.add_zero]
    | x8 | x9 | x18 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 => rfl
    | _ => trivial
  have hE1Dec : (avRun nafEpi1Cfg [] isCryptoPcB 5 nafEpi1Init).map nafCheckEpi1 =
      some true := by decide
  cases hE1 : avRun nafEpi1Cfg [] isCryptoPcB 5 nafEpi1Init with
  | none => rw [hE1] at hE1Dec; cases hE1Dec
  | some sE1 =>
    rw [hE1] at hE1Dec; simp only [Option.map_some, Option.some.injEq] at hE1Dec
    obtain ⟨n5, st5, hB5, hL5, hInv5, hNs5, hPres5, hM5⟩ :=
      avRun_sound env hEE1 (fun _ h => by cases h) 5 hInv4 hME1 hE1
    have hD5 : ∀ a : BitVec 32, st5.mach.data.dmem.get? a = st4.mach.data.dmem.get? a :=
      fun a => hPres5 a (by dsimp only [eE1]; omega) (fun _ _ hw => by cases hw)
    unfold nafCheckEpi1 at hE1Dec
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hE1Dec
    rcases hE1Dec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hE1D, hE1Pc⟩, hE1Sp⟩, hE1Ra⟩, hE1A0⟩, hE1A1⟩, hE1A2⟩,
      hE1S8⟩, hE1S9⟩, hE1S10⟩, hE1S11⟩
    obtain ⟨n6, st6, hB6, hL6, hInv6, hNs6, hPc6, hSp6, hCal6, hCp6, hOut6⟩ :=
      vc_memcpy_aligned_exact env 256 (Or.inr rfl) st5 spBase dst spF 0x6001_1992#32 hInv5
        (by have h := hM5.1; rw [hE1D, hE1Pc] at h; exact h)
        (by have h := hM5.2.1 .sp; rw [hE1Sp] at h; simpa [eE1, spF] using h.2.2)
        hSpAl ⟨hSpSram.1, by have := hSpSram.2; omega⟩
        (by have h := hM5.2.1 .a0; rw [hE1A0] at h; simpa [eE1] using h.2.2)
        (by have h := hM5.2.1 .a1; rw [hE1A1] at h; simpa [eE1] using h.2.2)
        (by have h := hM5.2.1 .a2; rw [hE1A2] at h; exact h)
        (by have h := hM5.2.1 .ra; rw [hE1Ra] at h; exact h) (by decide)
        hDstAl hDstSram (by rcases hDstDisj with h | h; exact Or.inl h; exact Or.inr (by omega))
        (by rcases hDstDisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
        (Or.inr (by omega)) (by omega)
        (Or.inl ⟨by have := hSpSram.1; omega, by have := hSpSram.2; omega⟩)
    let eE2 : AvEnv :=
      { spBase := spBase, stkBytes := 352, ra := ra, rf0 := rf0
      , argBase := fun _ => 0#32, argSize := nafEpi2Cfg.argSize
      , argWritable := nafEpi2Cfg.argWritable, argAlign4 := nafEpi2Cfg.argAlign4 }
    have hEE2 : AvEnvValid eE2 :=
      ⟨hSpAl, (by change 352 % 4 = 0; decide), (by change 352 ≤ 16384; decide),
       hSpSram, hRaAl, fun _ _ hP => by simp [eE2, nafEpi2Cfg] at hP⟩
    have hS8_6 : ∀ r ∈ [Reg.s8, .s9, .s10, .s11],
        st6.mach.data.regs.get r = rf0.get r := fun r hr => by
      have hIn : r ∈ rvCalleeSaved := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> simp [rvCalleeSaved]
      rw [hCal6 r hIn]
      have h5r : st5.mach.data.regs.get r = st4.mach.data.regs.get r := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · have h := hM5.2.1 .s8; rw [hE1S8] at h; exact h
        · have h := hM5.2.1 .s9; rw [hE1S9] at h; exact h
        · have h := hM5.2.1 .s10; rw [hE1S10] at h; exact h
        · have h := hM5.2.1 .s11; rw [hE1S11] at h; exact h
      rw [h5r, hS8_4 r hr]
    have hSlotLoad : ∀ slot : Nat, 79 ≤ slot → slot ≤ 87 →
        Mem.loadInt st6.mach.data.dmem (spBase + BitVec.ofNat 32 (4 * slot)) 4 =
        Mem.loadInt st4.mach.data.dmem (spBase + BitVec.ofNat 32 (4 * slot)) 4 :=
      fun slot hs1 hs2 => by
        rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def]; congr 1
        rw [LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]; congr 1
        apply List.map_congr_left; intro i hi
        have hi4 : i < 4 := List.mem_range.mp hi
        have hA : (spBase + BitVec.ofNat 32 (4 * slot) + BitVec.ofNat 32 i).toNat =
            spBase.toNat + 4 * slot + i := by
          rw [vc_bv32_add_ofNat (by rw [vc_bv32_add_ofNat (by omega)]; omega),
              vc_bv32_add_ofNat (by omega)]
        exact (hOut6 _ (by omega) (by rcases hDstDisj with h | h <;> omega)).trans (hD5 _)
    have hME2 : AvStateMatches eE2 nafEpi2Init st6 := by
      have hG : ∀ r : Reg, nafEpi2Init.regs.get r = match r with
        | .x0 => .lit 0#32 | .x2 => .spOff 16
        | .x24 => .symCal .s8 | .x25 => .symCal .s9 | .x26 => .symCal .s10
        | .x27 => .symCal .s11 | _ => .unk := by intro r; cases r <;> rfl
      refine ⟨hPc6, fun r => ?_, fun idx hIdx hNotUnk => ?_⟩
      · rw [hG r]; cases r with
        | x0 => exact regFile_get_x0 _
        | x2 => exact ⟨by change 16 ≤ 352; decide, hSp6⟩
        | x24 => exact hS8_6 .s8 (by simp) | x25 => exact hS8_6 .s9 (by simp)
        | x26 => exact hS8_6 .s10 (by simp) | x27 => exact hS8_6 .s11 (by simp)
        | _ => trivial
      · have hIdxLt : idx < 4 ^ 6 := by change 4 * idx + 4 ≤ 352 at hIdx; omega
        by_cases hIn : 79 ≤ idx ∧ idx ≤ 87
        · have hDec : idx = 87 ∨ idx = 86 ∨ idx = 85 ∨ idx = 84 ∨ idx = 83 ∨
              idx = 82 ∨ idx = 81 ∨ idx = 80 ∨ idx = 79 := by omega
          rcases hDec with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · rw [show nafEpi2Init.stk.get 6 87 = .symRa by decide]
            exact ⟨ra, (hSlotLoad 87 (by decide) (by decide)).trans hSavedRa, rfl⟩
          · rw [show nafEpi2Init.stk.get 6 86 = .symCal .s0 by decide]
            exact ⟨rf0.get .s0, (hSlotLoad 86 (by decide) (by decide)).trans
              (hSavedCal (86, .s0) (by simp [nafSavedSlots])), rfl⟩
          · rw [show nafEpi2Init.stk.get 6 85 = .symCal .s1 by decide]
            exact ⟨rf0.get .s1, (hSlotLoad 85 (by decide) (by decide)).trans
              (hSavedCal (85, .s1) (by simp [nafSavedSlots])), rfl⟩
          · rw [show nafEpi2Init.stk.get 6 84 = .symCal .s2 by decide]
            exact ⟨rf0.get .s2, (hSlotLoad 84 (by decide) (by decide)).trans
              (hSavedCal (84, .s2) (by simp [nafSavedSlots])), rfl⟩
          · rw [show nafEpi2Init.stk.get 6 83 = .symCal .s3 by decide]
            exact ⟨rf0.get .s3, (hSlotLoad 83 (by decide) (by decide)).trans
              (hSavedCal (83, .s3) (by simp [nafSavedSlots])), rfl⟩
          · rw [show nafEpi2Init.stk.get 6 82 = .symCal .s4 by decide]
            exact ⟨rf0.get .s4, (hSlotLoad 82 (by decide) (by decide)).trans
              (hSavedCal (82, .s4) (by simp [nafSavedSlots])), rfl⟩
          · rw [show nafEpi2Init.stk.get 6 81 = .symCal .s5 by decide]
            exact ⟨rf0.get .s5, (hSlotLoad 81 (by decide) (by decide)).trans
              (hSavedCal (81, .s5) (by simp [nafSavedSlots])), rfl⟩
          · rw [show nafEpi2Init.stk.get 6 80 = .symCal .s6 by decide]
            exact ⟨rf0.get .s6, (hSlotLoad 80 (by decide) (by decide)).trans
              (hSavedCal (80, .s6) (by simp [nafSavedSlots])), rfl⟩
          · rw [show nafEpi2Init.stk.get 6 79 = .symCal .s7 by decide]
            exact ⟨rf0.get .s7, (hSlotLoad 79 (by decide) (by decide)).trans
              (hSavedCal (79, .s7) (by simp [nafSavedSlots])), rfl⟩
        · have hUnk : nafEpi2Init.stk.get 6 idx = .unk := by
            unfold nafEpi2Init; dsimp only
            rw [Tree4.get_set_ne 6 _ _ _ _ (by decide) hIdxLt (by omega),
                Tree4.get_set_ne 6 _ _ _ _ (by decide) hIdxLt (by omega),
                Tree4.get_set_ne 6 _ _ _ _ (by decide) hIdxLt (by omega),
                Tree4.get_set_ne 6 _ _ _ _ (by decide) hIdxLt (by omega),
                Tree4.get_set_ne 6 _ _ _ _ (by decide) hIdxLt (by omega),
                Tree4.get_set_ne 6 _ _ _ _ (by decide) hIdxLt (by omega),
                Tree4.get_set_ne 6 _ _ _ _ (by decide) hIdxLt (by omega),
                Tree4.get_set_ne 6 _ _ _ _ (by decide) hIdxLt (by omega),
                Tree4.get_set_ne 6 _ _ _ _ (by decide) hIdxLt (by omega),
                vc_tree4_get_leaf]
          exact absurd hUnk hNotUnk
    have hE2Dec : (avRun nafEpi2Cfg [] isCryptoPcB 11 nafEpi2Init).map (avCheckReturn 352) =
        some true := by decide
    cases hE2 : avRun nafEpi2Cfg [] isCryptoPcB 11 nafEpi2Init with
    | none => rw [hE2] at hE2Dec; cases hE2Dec
    | some sE2 =>
      rw [hE2] at hE2Dec; simp only [Option.map_some, Option.some.injEq] at hE2Dec
      obtain ⟨n7, st7, hB7, hL7, hInv7, hNs7, hPres7, hM7⟩ :=
        avRun_sound env hEE2 (fun _ h => by cases h) 11 hInv6 hME2 hE2
      unfold avCheckReturn at hE2Dec; simp only [Bool.and_eq_true, beq_iff_eq] at hE2Dec
      rcases hE2Dec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFD, hFSp⟩, hFS0⟩, hFS1⟩, hFS2⟩, hFS3⟩, hFS4⟩, hFS5⟩,
        hFS6⟩, hFS7⟩, hFS8⟩, hFS9⟩, hFS10⟩, hFS11⟩
      refine ⟨_, st7, vc_b_tr hB5 (vc_b_tr hB6 hB7), hL7.trans (hL6.trans hL5), hInv7,
        nonSramEq_trans hNs5 (nonSramEq_trans hNs6 hNs7),
        by have h := hM7.1; rw [hFD] at h; exact h,
        by have h := hM7.2.1 .sp; rw [hFSp] at h; exact h.2, ?_, ?_, ?_⟩
      · intro r hr
        simp only [rvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | (have h := hM7.2.1 .s0; rw [hFS0] at h; exact h)
          | (have h := hM7.2.1 .s1; rw [hFS1] at h; exact h)
          | (have h := hM7.2.1 .s2; rw [hFS2] at h; exact h)
          | (have h := hM7.2.1 .s3; rw [hFS3] at h; exact h)
          | (have h := hM7.2.1 .s4; rw [hFS4] at h; exact h)
          | (have h := hM7.2.1 .s5; rw [hFS5] at h; exact h)
          | (have h := hM7.2.1 .s6; rw [hFS6] at h; exact h)
          | (have h := hM7.2.1 .s7; rw [hFS7] at h; exact h)
          | (have h := hM7.2.1 .s8; rw [hFS8] at h; exact h)
          | (have h := hM7.2.1 .s9; rw [hFS9] at h; exact h)
          | (have h := hM7.2.1 .s10; rw [hFS10] at h; exact h)
          | (have h := hM7.2.1 .s11; rw [hFS11] at h; exact h)
      · intro j hj
        have hDstNw : dst.toNat + 256 < 2 ^ 32 := Nat.lt_of_le_of_lt hDstSram.2 vc_sram_top_lt
        have hOutSp : (dst + BitVec.ofNat 32 j).toNat < spBase.toNat ∨
            spBase.toNat + 352 ≤ (dst + BitVec.ofNat 32 j).toNat := by
          rw [vc_bv32_add_ofNat (by omega)]; rcases hDstDisj with h | h <;> omega
        rw [hPres7 _ hOutSp (fun _ _ hw => by cases hw), hCp6 j hj, hD5]
        exact hBuf4 j hj
      · intro a hOutSp hOutDst
        exact (hPres7 a hOutSp (fun _ _ hw => by cases hw)).trans
          ((hOut6 a (by omega) hOutDst).trans (hD5 a))

public theorem av_naf_valid_bytes (env : MmioEnv 32) {x : BitVec 32}
    (st : MmioState 32) (spBase dst src ra : BitVec 32)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6001_1882#32)
    (hSp : st.mach.data.regs.get .sp = spBase + 352#32)
    (hSpAl : spBase.toNat % 4 = 0) (hSpSram : InSramSpan spBase 352)
    (hA0 : st.mach.data.regs.get .a0 = dst) (hA1 : st.mach.data.regs.get .a1 = src)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hDstAl : dst.toNat % 4 = 0) (hDstSram : InSramSpan dst 256)
    (hDstDisj : SpansDisj dst 256 spBase 352)
    (hSrcAl : src.toNat % 4 = 0) (hSrcOk : InSramSpan src 32 ∨ InBoot0RomSpan src 32) :
    ∃ (n : Nat) (st' : MmioState 32),
      Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n st st' ∧
      st'.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      st'.mach.pc = pc64 ra ∧ st'.mach.data.regs.get .sp = spBase + 352#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      NafValidBuf st'.mach.data.dmem dst ∧
      (∀ a : BitVec 32, (a.toNat < spBase.toNat ∨ spBase.toNat + 352 ≤ a.toNat) →
        (a.toNat < dst.toNat ∨ dst.toNat + 256 ≤ a.toNat) →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) := by
  let spF := spBase + 16#32
  have hSpNw : spBase.toNat + 352 < 2 ^ 32 := Nat.lt_of_le_of_lt hSpSram.2 vc_sram_top_lt
  have hSpFTo : spF.toNat = spBase.toNat + 16 := vc_bv32_add_ofNat (by omega)
  let e : AvEnv :=
    { spBase := spBase, stkBytes := 352, ra := ra, rf0 := st.mach.data.regs
    , argBase := fun t => if t == 0 then dst else if t == 1 then src else 0#32
    , argSize := (avCfgOfSummary avNafSummary).argSize
    , argWritable := (avCfgOfSummary avNafSummary).argWritable
    , argAlign4 := (avCfgOfSummary avNafSummary).argAlign4 }
  have hE : AvEnvValid e := by
    refine ⟨hSpAl, (by change 352 % 4 = 0; decide), (by change 352 ≤ 16384; decide),
      hSpSram, hRaAl, fun tag hTag hPos => ?_⟩
    match tag, hTag with
    | 0, _ => exact ⟨fun _ => hDstAl, hDstSram, hDstDisj⟩
    | 1, _ => exact ⟨fun _ => hSrcAl, hSrcOk⟩
    | 2, _ | 3, _ => simp [e, avCfgOfSummary, avNafSummary] at hPos
  have hM0 : AvStateMatches e nafPro1Init st := by
    refine ⟨hPc, fun r => ?_, fun _ _ h => absurd rfl h⟩
    cases r with
    | x0 => exact regFile_get_x0 _ | x1 => exact hRa | x2 => exact ⟨Nat.le_refl _, hSp⟩
    | x8 | x9 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 => rfl
    | x10 =>
      refine ⟨by decide, Nat.zero_le _, ?_⟩
      dsimp only [e]; simp only [beq_self_eq_true, ↓reduceIte]; rw [hA0, BitVec.add_zero]
    | x11 =>
      refine ⟨by decide, Nat.zero_le _, ?_⟩
      dsimp only [e]
      simp only [show (1 == 0) = false from rfl, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
      rw [hA1, BitVec.add_zero]
    | _ => trivial
  have hP1Dec : (avRun (avCfgOfSummary avNafSummary) [] isCryptoPcB 19 nafPro1Init).map
      nafCheckPro1 = some true := by decide
  cases hP1 : avRun (avCfgOfSummary avNafSummary) [] isCryptoPcB 19 nafPro1Init with
  | none => rw [hP1] at hP1Dec; cases hP1Dec
  | some sP1 =>
    rw [hP1] at hP1Dec; simp only [Option.map_some, Option.some.injEq] at hP1Dec
    obtain ⟨n1, st1, hB1, hL1, hInv1, hNs1, hPres1, hM1⟩ :=
      avRun_sound env hE (fun _ h => by cases h) 19 hInv hM0 hP1
    unfold nafCheckPro1 at hP1Dec
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hP1Dec
    rcases hP1Dec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP1D, hP1Pc⟩, hP1Sp⟩, hP1Ra⟩, hP1A0⟩, hP1A1⟩, hP1A2⟩,
      hP1S2⟩, hP1S3⟩, hP1S4⟩, hP1S6⟩, hP1S8⟩, hP1S9⟩, hP1S10⟩, hP1S11⟩,
      hK79⟩, hK80⟩, hK81⟩, hK82⟩, hK83⟩, hK84⟩, hK85⟩, hK86⟩, hK87⟩
    obtain ⟨n2, st2, hB2, hL2, hInv2, hNs2, hPc2, hSp2, hCal2, hZ2, hOut2⟩ :=
      vc_memset_zero_256 env st1 spF spF 0x6001_18c2#32 hInv1
        (by have h := hM1.1; rw [hP1D, hP1Pc] at h; exact h)
        (by have h := hM1.2.1 .sp; rw [hP1Sp] at h; exact h.2)
        (by omega) ⟨by have := hSpSram.1; omega, by have := hSpSram.2; omega⟩
        (by have h := hM1.2.1 .a0; rw [hP1A0] at h; exact h.2)
        (by have h := hM1.2.1 .a1; rw [hP1A1] at h; exact h)
        (by have h := hM1.2.1 .a2; rw [hP1A2] at h; exact h)
        (by have h := hM1.2.1 .ra; rw [hP1Ra] at h; exact h) (by decide)
        (by omega) ⟨by have := hSpSram.1; omega, by have := hSpSram.2; omega⟩
    have hsw1 : boot0FetchDecode 0x6001_18c2#32 = some (4, ⟨.SW .x0 ⟨.sp, .int64 288⟩⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have hsw2 : boot0FetchDecode 0x6001_18c6#32 = some (4, ⟨.SW .x0 ⟨.sp, .int64 292⟩⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    have hSp288 : InSramSpan (spF + 288#32) 4 :=
      ⟨by rw [vc_bv32_add_ofNat (by omega)]; have := hSpSram.1; omega,
       by rw [vc_bv32_add_ofNat (by omega)]; have := hSpSram.2; omega⟩
    have hSp292 : InSramSpan (spF + 292#32) 4 :=
      ⟨by rw [vc_bv32_add_ofNat (by omega)]; have := hSpSram.1; omega,
       by rw [vc_bv32_add_ofNat (by omega)]; have := hSpSram.2; omega⟩
    obtain ⟨rawA, hRawA⟩ := vc_loadInt_sram hInv2.2.1 hSp288
    obtain ⟨st2a, hSt2a, hL2a, hPc2a, hR2a, hD2a⟩ := vc_step_sw env hPc2 hsw1
      (by
        rw [hSp2]; exact vc_isAligned32 (by
        change (spF + 288#32).toNat % 4 =
        0; rw [vc_bv32_add_ofNat (by omega)]; omega))
      (by rw [hSp2]; exact hRawA)
    have hD2a' : st2a.mach.data.dmem = Mem.storeInt st2.mach.data.dmem (spF + 288#32) 4 0 := by
      rw [hD2a, hSp2, regFile_get_x0]; rfl
    obtain ⟨hInv2a, hNs2a⟩ := vc_storeInt_inv hInv2 hSp288 (v := 0)
    rw [← hD2a'] at hInv2a hNs2a
    obtain ⟨rawB, hRawB⟩ := vc_loadInt_sram hInv2a.2.1 hSp292
    obtain ⟨st2b, hSt2b, hL2b, hPc2b, hR2b, hD2b⟩ := vc_step_sw env hPc2a hsw2
      (by
        rw [hR2a,
        hSp2]; exact vc_isAligned32 (by
        change (spF + 292#32).toNat % 4 =
        0; rw [vc_bv32_add_ofNat (by omega)]; omega))
      (by rw [hR2a, hSp2]; exact hRawB)
    have hD2b' : st2b.mach.data.dmem = Mem.storeInt st2a.mach.data.dmem (spF + 292#32) 4 0 := by
      rw [hD2b, hR2a, hSp2, regFile_get_x0]; rfl
    obtain ⟨hInv2b, hNs2b⟩ := vc_storeInt_inv hInv2a hSp292 (v := 0)
    rw [← hD2b'] at hInv2b hNs2b
    let eZ : AvEnv :=
      { spBase := spBase, stkBytes := 0, ra := ra, rf0 := st2b.mach.data.regs
      , argBase := fun t => if t == 0 then spF else if t == 1 then src else 0#32
      , argSize := nafMidCfg.argSize, argWritable := nafMidCfg.argWritable
      , argAlign4 := nafMidCfg.argAlign4 }
    have hEZ : AvEnvValid eZ := by
      refine ⟨hSpAl, (by change 0 % 4 = 0; decide), (by change 0 ≤ 16384; decide),
        ⟨hSpSram.1, by change spBase.toNat + 0 ≤ SRAM_TOP.toNat; have := hSpSram.2; omega⟩,
        hRaAl, fun tag hTag hPos => ?_⟩
      match tag, hTag with
      | 0, _ =>
        dsimp only [eZ, nafMidCfg]; simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
        exact ⟨fun _ => by omega, Or.inl ⟨by have := hSpSram.1; omega, by have := hSpSram.2; omega⟩⟩
      | 1, _ =>
        dsimp only [eZ, nafMidCfg]
        simp only [show (1 == 0) = false from rfl, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
        exact ⟨fun _ => hSrcAl, hSrcOk⟩
      | 2, _ | 3, _ => simp [eZ, nafMidCfg] at hPos
    let sZ1 : AvState :=
      ⟨0x6001_18ca#32, false,
       ((avRegsInit 0 .unk .unk .unk).set .ra .unk).set .sp (.argPtr 0 0) |>.set .s4 (.argPtr 1 0),
       .leaf .unk⟩
    have hMZ1 : AvStateMatches eZ sZ1 st2b := by
      have hG : ∀ r : Reg, sZ1.regs.get r = match r with
        | .x0 => .lit 0#32 | .x2 => .argPtr 0 0 | .x20 => .argPtr 1 0
        | .x8 => .symCal .s0 | .x9 => .symCal .s1 | .x18 => .symCal .s2 | .x19 => .symCal .s3
        | .x21 => .symCal .s5 | .x22 => .symCal .s6 | .x23 => .symCal .s7 | .x24 => .symCal .s8
        | .x25 => .symCal .s9 | .x26 => .symCal .s10 | .x27 => .symCal .s11 | _ => .unk := by
        intro r; cases r <;> rfl
      refine ⟨hPc2b, fun r => ?_, fun _ _ h => absurd rfl h⟩
      rw [hG r]; cases r with
      | x0 => exact regFile_get_x0 _
      | x2 =>
        refine ⟨by decide, Nat.zero_le _, ?_⟩
        dsimp only [eZ]; simp only [beq_self_eq_true, ↓reduceIte]; rw [hR2b, hR2a, hSp2,
          BitVec.add_zero]
      | x20 =>
        refine ⟨by decide, Nat.zero_le _, ?_⟩
        dsimp only [eZ]
        simp only [show (1 == 0) = false from rfl, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
        rw [hR2b, hR2a, hCal2 .s4 (by simp [rvCalleeSaved])]; have h := hM1.2.1 .s4; rw [hP1S4] at h
        simpa [e] using h.2.2
      | x8 | x9 | x18 | x19 | x21 | x22 | x23 | x24 | x25 | x26 | x27 => rfl
      | _ => trivial
    have hZ1Dec : (avRun nafMidCfg [] isCryptoPcB 7 sZ1).map (fun s =>
      !s.done && (s.pc == 0x6001_3df4#32) && (s.regs.get .sp == .argPtr 0 0) &&
      (s.regs.get .ra == .lit 0x6001_18e2#32) && (s.regs.get .a0 == .argPtr 0 256) &&
      (s.regs.get .a1 == .argPtr 1 0) && (s.regs.get .a2 == .lit 32#32) &&
      (s.regs.get .s5 == .lit 32#32) && (s.regs.get .s7 == .argPtr 0 256) &&
      (s.regs.get .s2 == .symCal .s2) && (s.regs.get .s3 == .symCal .s3) &&
      (s.regs.get .s6 == .symCal .s6) && (s.regs.get .s8 == .symCal .s8) &&
      (s.regs.get .s9 == .symCal .s9) && (s.regs.get .s10 == .symCal .s10) &&
      (s.regs.get .s11 == .symCal .s11)) = some true := by decide
    cases hZ1 : avRun nafMidCfg [] isCryptoPcB 7 sZ1 with
    | none => rw [hZ1] at hZ1Dec; cases hZ1Dec
    | some sZ1f =>
      rw [hZ1] at hZ1Dec; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
        Bool.not_eq_true', beq_iff_eq] at hZ1Dec
      obtain ⟨n3a, st3a, hB3a, hL3a, hInv3a, hNs3a, hPres3a, hM3a⟩ :=
        avRun_sound env hEZ (fun _ h => by cases h) 7 hInv2b hMZ1 hZ1
      rcases hZ1Dec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hZ1D, hZ1Pc⟩, hZ1Sp⟩, hZ1Ra⟩, hZ1A0⟩, hZ1A1⟩, hZ1A2⟩,
        hZ1S5⟩, hZ1S7⟩, hZ1S2⟩, hZ1S3⟩, hZ1S6⟩, hZ1S8⟩, hZ1S9⟩, hZ1S10⟩, hZ1S11⟩
      obtain ⟨n3b, st3b, hB3b, hL3b, hInv3b, hNs3b, hPc3b, hSp3b, hCal3b, hOut3b⟩ :=
        av_memcpy_aligned_sound env st3a spBase 0x6001_18e2#32 (some (spF + 256#32, 32)) hInv3a
          (by have h := hM3a.1; rw [hZ1D, hZ1Pc] at h; exact h)
          (by have h := hM3a.2.1 .sp; rw [hZ1Sp] at h
              change st3a.mach.data.regs.get .sp = spBase + 16#32
              simpa [eZ, spF] using h.2.2)
          hSpAl (by decide) ⟨hSpSram.1,
            by change spBase.toNat + 16 ≤ SRAM_TOP.toNat; have := hSpSram.2; omega⟩
          (by have h := hM3a.2.1 .ra; rw [hZ1Ra] at h; exact h) (by decide)
          (by
            simp only [avMemcpyAlSummary, ↓reduceIte]
            have hA0' : st3a.mach.data.regs.get .a0 = spF + 256#32 := by
              have h := hM3a.2.1 .a0; rw [hZ1A0] at h; simpa [eZ] using h.2.2
            have hA1' : st3a.mach.data.regs.get .a1 = src := by
              have h := hM3a.2.1 .a1; rw [hZ1A1] at h; simpa [eZ] using h.2.2
            have hA2' : st3a.mach.data.regs.get .a2 = 32#32 := by
              have h := hM3a.2.1 .a2; rw [hZ1A2] at h; exact h
            have h256To : (spF + 256#32).toNat = spBase.toNat + 272 := by
              rw [vc_bv32_add_ofNat (by omega)]; omega
            exact ⟨32, by decide, by decide, hA2', by rw [hA0'], by rw [hA0']; omega,
              by rw [hA0']; exact ⟨by have := hSpSram.1; omega, by have := hSpSram.2; omega⟩,
              by rw [hA0']; exact Or.inr (by omega), by rw [hA1']; exact hSrcAl,
                by rw [hA1']; exact hSrcOk⟩)
      change st3b.mach.data.regs.get .sp = spF at hSp3b
      let eZ2 : AvEnv := { eZ with spBase := spF, rf0 := st3b.mach.data.regs }
      have hEZ2 : AvEnvValid eZ2 := by
        refine ⟨by change spF.toNat % 4 = 0; omega, (by change 0 % 4 = 0; decide),
          (by change 0 ≤ 16384; decide),
          ⟨by change SRAM_BASE.toNat ≤ spF.toNat; have := hSpSram.1; omega,
           by change spF.toNat + 0 ≤ SRAM_TOP.toNat; have := hSpSram.2; omega⟩,
          hRaAl, hEZ.2.2.2.2.2⟩
      let sZ2 : AvState :=
        ⟨0x6001_18e2#32, false, (avRegsInit 0 .unk .unk .unk).set .ra .unk, .leaf .unk⟩
      have hMZ2 : AvStateMatches eZ2 sZ2 st3b := by
        have hG : ∀ r : Reg, sZ2.regs.get r = match r with
          | .x0 => .lit 0#32 | .x2 => .spOff 0
          | .x8 => .symCal .s0 | .x9 => .symCal .s1 | .x18 => .symCal .s2 | .x19 => .symCal .s3
          | .x20 => .symCal .s4 | .x21 => .symCal .s5 | .x22 => .symCal .s6 | .x23 => .symCal .s7
          | .x24 => .symCal .s8 | .x25 => .symCal .s9 | .x26 => .symCal .s10 | .x27 => .symCal .s11
          | _ => .unk := by intro r; cases r <;> rfl
        refine ⟨hPc3b, fun r => ?_, fun _ _ h => absurd rfl h⟩
        rw [hG r]; cases r with
        | x0 => exact regFile_get_x0 _
        | x2 => exact ⟨Nat.le_refl _, by dsimp only [eZ2]; rw [hSp3b, BitVec.add_zero]⟩
        | x8 | x9 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 => rfl
        | _ => trivial
      have hZ2Dec : (avRun nafMidCfg [] isCryptoPcB 6 sZ2).map (fun s =>
        !s.done && (s.pc == 0x6001_18f2#32) && (s.regs.get .sp == .spOff 0) &&
        (s.regs.get .a0 == .lit 59#32) && (s.regs.get .a2 == .lit 0#32) &&
        (s.regs.get .a3 == .lit 0#32) && (s.regs.get .a6 == .lit 251#32) &&
        (s.regs.get .a7 == .lit 0#32) &&
        (s.regs.get .s2 == .symCal .s2) && (s.regs.get .s3 == .symCal .s3) &&
        (s.regs.get .s5 == .symCal .s5) && (s.regs.get .s6 == .symCal .s6) &&
        (s.regs.get .s7 == .symCal .s7) && (s.regs.get .s8 == .symCal .s8) &&
        (s.regs.get .s9 == .symCal .s9) && (s.regs.get .s10 == .symCal .s10) &&
        (s.regs.get .s11 == .symCal .s11)) = some true := by decide
      cases hZ2Run : avRun nafMidCfg [] isCryptoPcB 6 sZ2 with
      | none => rw [hZ2Run] at hZ2Dec; cases hZ2Dec
      | some sZ2f =>
        rw [hZ2Run] at hZ2Dec; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
          Bool.not_eq_true', beq_iff_eq] at hZ2Dec
        obtain ⟨n3c, st3c, hB3c, hL3c, hInv3c, hNs3c, hPres3c, hM3c⟩ :=
          avRun_sound env hEZ2 (fun _ h => by cases h) 6 hInv3b hMZ2 hZ2Run
        rcases hZ2Dec with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hZ2D, hZ2Pc⟩, hZ2Sp⟩, hZ2A0⟩, hZ2A2⟩, hZ2A3⟩,
          hZ2A6⟩, hZ2A7⟩, hZ2S2⟩, hZ2S3⟩, hZ2S5⟩, hZ2S6⟩, hZ2S7⟩, hZ2S8⟩, hZ2S9⟩, hZ2S10⟩, hZ2S11⟩
        have hPresPro : ∀ a : BitVec 32,
            (a.toNat < spBase.toNat ∨ (spBase.toNat + 16 ≤ a.toNat ∧ a.toNat < spBase.toNat + 272) ∨
             spBase.toNat + 312 ≤ a.toNat) →
            st3c.mach.data.dmem.get? a = st2.mach.data.dmem.get? a := fun a hA => by
          have h1 := hPres3c a (by dsimp only [eZ2, eZ]; omega) (fun _ _ hw => by cases hw)
          have h2 : st3b.mach.data.dmem.get? a = st3a.mach.data.dmem.get? a :=
            hOut3b a (by change a.toNat < spBase.toNat ∨ spBase.toNat + 16 ≤ a.toNat; omega)
              (by change a.toNat < (spF + 256#32).toNat ∨ (spF + 256#32).toNat + 32 ≤ a.toNat
                  rw [vc_bv32_add_ofNat (by omega)]; omega)
          have h3 := hPres3a a (by dsimp only [eZ]; omega) (fun _ _ hw => by cases hw)
          have h4 : st2b.mach.data.dmem.get? a = st2a.mach.data.dmem.get? a := by
            rw [hD2b']; exact vc_storeInt_get?_out (by rw [vc_bv32_add_ofNat (by omega)]; omega)
              (by rw [vc_bv32_add_ofNat (by omega)]; omega)
          have h5 : st2a.mach.data.dmem.get? a = st2.mach.data.dmem.get? a := by
            rw [hD2a']; exact vc_storeInt_get?_out (by rw [vc_bv32_add_ofNat (by omega)]; omega)
              (by rw [vc_bv32_add_ofNat (by omega)]; omega)
          exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
        have hBuf3c : NafValidBuf st3c.mach.data.dmem spF := fun j hj => by
          rw [hPresPro _ (Or.inr (Or.inl (by rw [vc_bv32_add_ofNat (by omega)]; omega))), hZ2 j hj]
          exact ⟨0, rfl, Or.inl (by decide)⟩
        have hS2_3c : st3c.mach.data.regs.get .s2 = spF := by
          have h := hM3c.2.1 .s2; rw [hZ2S2] at h; dsimp only [eZ2] at h
          rw [h, hCal3b .s2 (by simp [rvCalleeSaved])]; have h1 := hM3a.2.1 .s2; rw [hZ1S2] at h1
          dsimp only [eZ] at h1; rw [h1, hR2b, hR2a, hCal2 .s2 (by simp [rvCalleeSaved])]
          have h2 := hM1.2.1 .s2; rw [hP1S2] at h2; exact h2.2
        have hS3_3c : st3c.mach.data.regs.get .s3 = dst := by
          have h := hM3c.2.1 .s3; rw [hZ2S3] at h; dsimp only [eZ2] at h
          rw [h, hCal3b .s3 (by simp [rvCalleeSaved])]; have h1 := hM3a.2.1 .s3; rw [hZ1S3] at h1
          dsimp only [eZ] at h1; rw [h1, hR2b, hR2a, hCal2 .s3 (by simp [rvCalleeSaved])]
          have h2 := hM1.2.1 .s3; rw [hP1S3] at h2; simpa [e] using h2.2.2
        have hS5_3c : st3c.mach.data.regs.get .s5 = 32#32 := by
          have h := hM3c.2.1 .s5; rw [hZ2S5] at h; dsimp only [eZ2] at h
          rw [h, hCal3b .s5 (by simp [rvCalleeSaved])]; have h1 :=
            hM3a.2.1 .s5; rw [hZ1S5] at h1; exact h1
        have hS6_3c : st3c.mach.data.regs.get .s6 = 256#32 := by
          have h := hM3c.2.1 .s6; rw [hZ2S6] at h; dsimp only [eZ2] at h
          rw [h, hCal3b .s6 (by simp [rvCalleeSaved])]; have h1 := hM3a.2.1 .s6; rw [hZ1S6] at h1
          dsimp only [eZ] at h1; rw [h1, hR2b, hR2a, hCal2 .s6 (by simp [rvCalleeSaved])]
          have h2 := hM1.2.1 .s6; rw [hP1S6] at h2; exact h2
        have hS7_3c : st3c.mach.data.regs.get .s7 = spF + 256#32 := by
          have h := hM3c.2.1 .s7; rw [hZ2S7] at h; dsimp only [eZ2] at h
          rw [h, hCal3b .s7 (by simp [rvCalleeSaved])]; have h1 := hM3a.2.1 .s7; rw [hZ1S7] at h1
          simpa [eZ] using h1.2.2
        obtain ⟨n4, st4, hB4, hL4, hInv4, hNs4, hBuf4, hPc4, hSp4, hS3_4, hS8_4, hOut4⟩ :=
          naf_loop_avoid env spF dst ra (by omega)
            ⟨by have := hSpSram.1; omega, by have := hSpSram.2; omega⟩ hRaAl
            256 0 st3c (by decide) (by decide) hInv3c hBuf3c
            (by have h := hM3c.1; rw [hZ2D, hZ2Pc] at h; exact h)
            (by have h := hM3c.2.1 .sp; rw [hZ2Sp] at h; simpa [eZ2] using h.2)
            (by have h := hM3c.2.1 .a0; rw [hZ2A0] at h; exact h)
            (Or.inl (by have h := hM3c.2.1 .a2; rw [hZ2A2] at h; exact h))
            (by have h := hM3c.2.1 .a3; rw [hZ2A3] at h; exact h)
            (by have h := hM3c.2.1 .a6; rw [hZ2A6] at h; exact h)
            (by have h := hM3c.2.1 .a7; rw [hZ2A7] at h; exact h)
            hS2_3c hS3_3c hS5_3c hS6_3c hS7_3c
        have hS8_4' : ∀ r ∈ [Reg.s8, .s9, .s10, .s11],
            st4.mach.data.regs.get r = st.mach.data.regs.get r := fun r hr => by
          have hIn : r ∈ rvCalleeSaved := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl <;> simp [rvCalleeSaved]
          rw [hS8_4 r hr]
          have h3cr : st3c.mach.data.regs.get r = st3b.mach.data.regs.get r := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl
            · have h := hM3c.2.1 .s8; rw [hZ2S8] at h; exact h
            · have h := hM3c.2.1 .s9; rw [hZ2S9] at h; exact h
            · have h := hM3c.2.1 .s10; rw [hZ2S10] at h; exact h
            · have h := hM3c.2.1 .s11; rw [hZ2S11] at h; exact h
          rw [h3cr, hCal3b r hIn]
          have h3ar : st3a.mach.data.regs.get r = st2b.mach.data.regs.get r := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl
            · have h := hM3a.2.1 .s8; rw [hZ1S8] at h; exact h
            · have h := hM3a.2.1 .s9; rw [hZ1S9] at h; exact h
            · have h := hM3a.2.1 .s10; rw [hZ1S10] at h; exact h
            · have h := hM3a.2.1 .s11; rw [hZ1S11] at h; exact h
          rw [h3ar, hR2b, hR2a, hCal2 r hIn]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · have h := hM1.2.1 .s8; rw [hP1S8] at h; exact h
          · have h := hM1.2.1 .s9; rw [hP1S9] at h; exact h
          · have h := hM1.2.1 .s10; rw [hP1S10] at h; exact h
          · have h := hM1.2.1 .s11; rw [hP1S11] at h; exact h
        have hSavedEq4 : ∀ a : BitVec 32,
            (a.toNat < spBase.toNat ∨ spBase.toNat + 316 ≤ a.toNat) →
            st4.mach.data.dmem.get? a = st1.mach.data.dmem.get? a := fun a hSpA =>
          (hOut4 a (by omega)).trans ((hPresPro a (by omega)).trans (hOut2 a (by omega)))
        have hSlotLoad4 : ∀ slot : Nat, 79 ≤ slot → slot ≤ 87 →
            Mem.loadInt st4.mach.data.dmem (spBase + BitVec.ofNat 32 (4 * slot)) 4 =
            Mem.loadInt st1.mach.data.dmem (spBase + BitVec.ofNat 32 (4 * slot)) 4 :=
          fun slot hs1 hs2 => by
            rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def]; congr 1
            rw [LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]; congr 1
            apply List.map_congr_left; intro i hi
            have hi4 : i < 4 := List.mem_range.mp hi
            apply hSavedEq4
            rw [vc_bv32_add_ofNat (by rw [vc_bv32_add_ofNat (by omega)]; omega),
                vc_bv32_add_ofNat (by omega)]; omega
        have hSlot4 : ∀ (k : Nat) (v : AvVal), 79 ≤ k → k ≤ 87 →
            (v = .symRa ∨ ∃ r, v = .symCal r) → sP1.stk.get 6 k = v →
            ∃ w : BitVec 32,
              Mem.loadInt st4.mach.data.dmem (spBase + BitVec.ofNat 32 (4 * k)) 4 =
                some (w.toNat : Int) ∧ v.Matches e w := fun k v hk1 hk2 hv hP1k => by
          have hNz : sP1.stk.get 6 k ≠ .unk := by
            rw [hP1k]; rcases hv with rfl | ⟨_, rfl⟩ <;> (intro h; cases h)
          obtain ⟨w, hLd, hW⟩ := hM1.2.2 k (by change 4 * k + 4 ≤ 352; omega) hNz
          rw [hP1k] at hW
          exact ⟨w, (hSlotLoad4 k hk1 hk2).trans hLd, hW⟩
        have hSavedRa4 : Mem.loadInt st4.mach.data.dmem (spBase + BitVec.ofNat 32 (4 * 87)) 4 =
            some (ra.toNat : Int) := by
          obtain ⟨w, hLd, hW⟩ := hSlot4 87 .symRa (by decide) (by decide) (Or.inl rfl) hK87
          rw [show w = ra from hW] at hLd; exact hLd
        have hSavedCal4 : ∀ p ∈ nafSavedSlots,
            Mem.loadInt st4.mach.data.dmem (spBase + BitVec.ofNat 32 (4 * p.1)) 4 =
              some ((st.mach.data.regs.get p.2).toNat : Int) := by
          intro p hp
          simp only [nafSavedSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first
            | (obtain ⟨w, hLd,
                hW⟩ :=
                hSlot4 79 (.symCal .s7) (by decide) (by decide) (Or.inr ⟨_,
                rfl⟩) hK79; rw [show w = st.mach.data.regs.get .s7 from hW] at hLd; exact hLd)
            | (obtain ⟨w, hLd,
                hW⟩ :=
                hSlot4 80 (.symCal .s6) (by decide) (by decide) (Or.inr ⟨_,
                rfl⟩) hK80; rw [show w = st.mach.data.regs.get .s6 from hW] at hLd; exact hLd)
            | (obtain ⟨w, hLd,
                hW⟩ :=
                hSlot4 81 (.symCal .s5) (by decide) (by decide) (Or.inr ⟨_,
                rfl⟩) hK81; rw [show w = st.mach.data.regs.get .s5 from hW] at hLd; exact hLd)
            | (obtain ⟨w, hLd,
                hW⟩ :=
                hSlot4 82 (.symCal .s4) (by decide) (by decide) (Or.inr ⟨_,
                rfl⟩) hK82; rw [show w = st.mach.data.regs.get .s4 from hW] at hLd; exact hLd)
            | (obtain ⟨w, hLd,
                hW⟩ :=
                hSlot4 83 (.symCal .s3) (by decide) (by decide) (Or.inr ⟨_,
                rfl⟩) hK83; rw [show w = st.mach.data.regs.get .s3 from hW] at hLd; exact hLd)
            | (obtain ⟨w, hLd,
                hW⟩ :=
                hSlot4 84 (.symCal .s2) (by decide) (by decide) (Or.inr ⟨_,
                rfl⟩) hK84; rw [show w = st.mach.data.regs.get .s2 from hW] at hLd; exact hLd)
            | (obtain ⟨w, hLd,
                hW⟩ :=
                hSlot4 85 (.symCal .s1) (by decide) (by decide) (Or.inr ⟨_,
                rfl⟩) hK85; rw [show w = st.mach.data.regs.get .s1 from hW] at hLd; exact hLd)
            | (obtain ⟨w, hLd,
                hW⟩ :=
                hSlot4 86 (.symCal .s0) (by decide) (by decide) (Or.inr ⟨_,
                rfl⟩) hK86; rw [show w = st.mach.data.regs.get .s0 from hW] at hLd; exact hLd)
        obtain ⟨nEp, st7, hBEp, hLEp, hInv7, hNsEp, hPc7, hSp7, hCal7, hBuf7, hOutEp⟩ :=
          av_naf_epilogue env st4 spBase dst ra st.mach.data.regs hInv4 hSpAl hSpSram hRaAl
            hDstAl hDstSram hDstDisj hBuf4 hPc4 hSp4 hS3_4 hS8_4' hSavedRa4 hSavedCal4
        have hBAll := vc_b_tr (vc_b_tr (vc_b_tr (vc_b_tr (vc_b_tr (vc_b_tr (vc_b_tr
          (vc_b_tr hB1 hB2) (vc_boot0_step_avoids hPc2 (by decide) hSt2a))
          (vc_boot0_step_avoids hPc2a (by decide) hSt2b)) hB3a) hB3b) hB3c) hB4) hBEp
        refine ⟨_, st7, hBAll,
          hLEp.trans (hL4.trans (hL3c.trans (hL3b.trans (hL3a.trans
            (hL2b.trans (hL2a.trans (hL2.trans hL1))))))),
          hInv7,
          nonSramEq_trans hNs1 (nonSramEq_trans hNs2 (nonSramEq_trans hNs2a
            (nonSramEq_trans hNs2b (nonSramEq_trans hNs3a (nonSramEq_trans hNs3b
              (nonSramEq_trans hNs3c (nonSramEq_trans hNs4 hNsEp))))))),
          hPc7, hSp7, hCal7, hBuf7, fun a hOutSp hOutDst => ?_⟩
        have hOutArg : ∀ tag < 4, e.argWritable tag = true → 0 < e.argSize tag →
            a.toNat < (e.argBase tag).toNat ∨
            (e.argBase tag).toNat + e.argSize tag ≤ a.toNat := by
          intro tag hTag hWr _
          match tag, hTag with
          | 0, _ => exact hOutDst
          | 1, _ | 2, _ | 3, _ => simp [e, avCfgOfSummary, avNafSummary] at hWr
        exact (hOutEp a hOutSp hOutDst).trans
          ((hSavedEq4 a (by omega)).trans (hPres1 a hOutSp hOutArg))

public theorem av_naf_sound (env : MmioEnv 32) {x : BitVec 32} :
    AvSummarySound env x (fun p => isCryptoPcB p = true) avNafSummary := by
  intro st spBase ra dstOpt hInv hPc hSp hSpAl _ hSpSram hRa hRaAl hArgs
  simp only [avNafSummary, Bool.false_eq_true, ↓reduceIte] at hArgs hPc hSp hSpSram ⊢
  rcases hArgs with ⟨⟨hDstAl, hDstSram, hDstDisj⟩, ⟨hSrcAl, hSrcOk⟩, _, hDstEq⟩
  subst hDstEq
  obtain ⟨n, st', hB, hL, hInv', hNs, hPc', hSp', hCal, _, hPres⟩ :=
    av_naf_valid_bytes env st spBase (st.mach.data.regs.get .a0) (st.mach.data.regs.get .a1) ra
      hInv hPc hSp hSpAl hSpSram rfl rfl hRa hRaAl hDstAl hDstSram hDstDisj hSrcAl hSrcOk
  exact ⟨n, st', hB, hL, hInv', hNs, hPc', hSp', hCal, hPres⟩

/-! ## 4. Tier-0 Axiom Hygiene Guards (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.av_naf_valid_bytes'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms av_naf_valid_bytes

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.av_naf_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms av_naf_sound

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
