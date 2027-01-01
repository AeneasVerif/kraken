/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0ValCommon
import LeanQbe.T.OpsLemmas

/-!
# `die_no_std` Inline Trap Sled Proof (`FiveCoreBoot0DieSled`)

Proves `val_die_5d48_noRev_b66a`: starting from `st` at `0x6000_5d48` (`rust_entry`'s inline
`die_no_std` handler) under any `env` with `EnvNonDigestEq env fiveCoreBaseEnv` and
`FiveCoreRealMemInv x st.mach.data.dmem`, execution runs through:
- all `7` M0 zeroing loops (`0x6000_5d74..0x6000_5de4`) and the 2 MiB SRAM zeroing loop
  (`0x6000_5df6`, `524,288` iterations) in `O(1)` via `die_zero_loop_{m0,sram}_sound`,
- `31` `c.li 0` register clears (`0x6000_5e00..0x6000_5e3c`) + `csrrw x0, mscratch, x0`
  (`0x6000_5e3e`),
- `256` UART `'X'` prints (`0x6000_5e42..0x6000_5e5c`, `1,283` steps),
- and traps permanently at `0x6000_5e60` (`c.j .` self-loop), NEVER visiting `0x6000_b66a`!

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero overrides).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

private def dieSetupCache : FCache :=
  fCachePopTree valNoRetAvoid
    (.node
      (.leaf [(0x60005d48, 1), (0x60005d6a, 3), (0x60005d7e, 2), (0x60005d90, 3), (0x60005da6, 2)])
      (.leaf [(0x60005db8, 2), (0x60005dca, 2), (0x60005ddc, 2), (0x60005dee, 2),
              (0x60005e00, 16), (0x60005e20, 15), (0x60005e42, 8)]))
    (.leaf none)

private theorem dieSetupCache_valid : FCacheValid valNoRetAvoid dieSetupCache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def dieEmpty (pc : Nat) : FState :=
  { pc := pc, dt := 0, regs := FR32.empty, sramLo := .leaf FUnk, sramHi := .leaf FUnk }

private theorem die_empty_matches {st : MmioState 32} {pc : Nat}
    (hLt : pc < FUnk) (hPc : st.mach.pc = pc64 (BitVec.ofNat 32 pc)) :
    FStateMatches st.tick (dieEmpty pc) st := by
  refine ⟨hLt, hPc, (Nat.add_zero _).symm, fun r hlt => ?_,
    fun _ _ h => by simp [dieEmpty, Tree4.get] at h,
    fun _ _ h => by simp [dieEmpty, Tree4.get] at h⟩
  dsimp only [dieEmpty] at hlt
  cases r <;> first | exact regFile_get_x0 _ | (exfalso; revert hlt; decide)

private theorem die_pc64_nxt (pc0 : BitVec 32) (sz : Nat) :
    Int64.ofBitVec (BitVec.zeroExtend 64
      (BitVec.setWidth 32 (pc64 pc0).toBitVec + BitVec.ofNat 32 sz)) =
    pc64 (pc0 + BitVec.ofNat 32 sz) := by
  have h1 : BitVec.setWidth 32 (pc64 pc0).toBitVec = pc0 := by
    apply BitVec.eq_of_toNat_eq; unfold pc64 BitVec.zeroExtend; simp
  rw [h1]; rfl

private theorem die_eval_req (env : MmioEnv 32) (orig : MachineState 32) (tick : Nat)
    (log : List (MmioEvent 32)) (uCause : Nat)
    {acc : Std.Rco (Kraken.AddressBound 32) → (Unit → Effects 32) → Effects 32}
    (hAcc : acc = Kraken.Effects.require_read_access ∨ acc = Kraken.Effects.require_write_access)
    (addr bytes : BitVec 32) (ok : Unit → Effects 32) :
    evalEffectsMmio .M env orig tick log (Kraken.require_access acc addr bytes ok) uCause =
      evalEffectsMmio .M env orig tick log (ok ()) uCause := by
  unfold Kraken.require_access
  by_cases h : addr.toNat + bytes.toNat ≤ 4294967296 <;>
    rcases hAcc with rfl | rfl <;> simp [h, evalEffectsMmio]

private theorem die_isAligned_w32 {a : BitVec 32} (h : a.toNat % 4 = 0) :
    isAligned .W32 a = true := by
  unfold isAligned; simp only [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat]; simp [Nat.shiftRight_zero, h]

private theorem die_loadInt4_sram {dmem : Mem 32} (hSr : SramMapped dmem)
    {addr : BitVec 32} (hSram : 0x6100_0000 ≤ addr.toNat ∧ addr.toNat + 4 ≤ 0x6120_0000) :
    ∃ raw : Int, Mem.loadInt dmem addr 4 = some raw := by
  have hB : ∀ i < 4, ∃ b, dmem.get? (addr + BitVec.ofNat 32 i) = some b := fun i hi => by
    have hTo : (addr + BitVec.ofNat 32 i).toNat = addr.toNat + i :=
      bv32_add_ofNat_toNat (by omega)
    have hBase : SRAM_BASE.toNat = 0x6100_0000 := by decide
    have hTop : SRAM_TOP.toNat = 0x6120_0000 := by decide
    exact hSr _ (by omega) (by omega)
  obtain ⟨b0, hb0⟩ := hB 0 (by decide)
  obtain ⟨b1, hb1⟩ := hB 1 (by decide)
  obtain ⟨b2, hb2⟩ := hB 2 (by decide)
  obtain ⟨b3, hb3⟩ := hB 3 (by decide)
  rw [BitVec.add_zero] at hb0
  refine ⟨Int.ofBytes [b0, b1, b2, b3], ?_⟩
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, BitVec.add_zero, List.mapM_cons, List.mapM_nil, id_eq, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, hb0, hb1, hb2, hb3]; rfl

private theorem die_zero_iter (env : MmioEnv 32) {x : BitVec 32} (pc0 : BitVec 32)
    (hDec1 : boot0FetchDecode pc0 = some (4, ⟨.SW .x0 ⟨.ra, .int64 0⟩⟩))
    (hDec2 : boot0FetchDecode (pc0 + 4#32) = some (2, ⟨.ADDI .ra .ra (.int64 4)⟩))
    (hDec3 : boot0FetchDecode (pc0 + 6#32) = some (4, ⟨.BNE .ra .sp (.int64 (-6))⟩))
    (hPcAl : pc0.toNat % 2 = 0)
    (hNe0 : pc0 ≠ 0x6000_b66a#32) (hNe1 : pc0 + 4#32 ≠ 0x6000_b66a#32)
    (hNe2 : pc0 + 6#32 ≠ 0x6000_b66a#32)
    {st : MmioState 32} (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 pc0)
    (hAl : (st.mach.data.regs.get .ra).toNat % 4 = 0)
    (hTarget : boot0Aperture (st.mach.data.regs.get .ra) = .m0 ∨
      (0x6100_0000 ≤ (st.mach.data.regs.get .ra).toNat ∧
       (st.mach.data.regs.get .ra).toNat + 4 ≤ 0x6120_0000)) :
    ∃ st3, Boot0StepsAvoids env (fun p => p ≠ 0x6000_b66a#32) 3 st st3 ∧
      FiveCoreRealMemInv x st3.mach.data.dmem ∧
      st3.mach.data.regs.get .ra = st.mach.data.regs.get .ra + 4#32 ∧
      st3.mach.data.regs.get .sp = st.mach.data.regs.get .sp ∧
      st3.mach.pc = pc64 (if st.mach.data.regs.get .ra + 4#32 ≠ st.mach.data.regs.get .sp
                          then pc0 else pc0 + 10#32) := by
  let addr := st.mach.data.regs.get .ra
  have hAlBv : isAligned .W32 addr = true := die_isAligned_w32 hAl
  have hStep1Ex : ∃ st1, Boot0Step env st st1 ∧ FiveCoreRealMemInv x st1.mach.data.dmem ∧
      st1.mach.pc = pc64 (pc0 + 4#32) ∧ st1.mach.data.regs = st.mach.data.regs := by
    rcases hTarget with hM0 | hSr
    · have hNone : Mem.loadInt st.mach.data.dmem addr 4 = none :=
        hInv.1.1 addr (Or.inl hM0) 4 (by decide)
      let st1 : MmioState 32 :=
        { mach :=
          ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
            pc64 (pc0 + 4#32)⟩
          mmioLog := .write addr 0#32 32 :: st.mmioLog
          tick := st.tick + 1 }
      refine ⟨st1, boot0Step_of_eval hPc hDec1 (fun uCause => ?_), hInv, rfl, rfl⟩
      unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
        MachineData.store
      dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, st1]
      rw [regFile_get_x0, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        hAlBv]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [die_eval_req _ _ _ _ _ (Or.inr rfl), hNone]
      dsimp only [evalEffectsMmio, MemWidth.bytes, MemWidth.bits, BitVec.ofBytes, BitVec.toBytes]
      rw [Int.toBytes_length, BitVec.ofInt_ofBytes_toBytes 32 4 rfl, die_pc64_nxt]; rfl
    · obtain ⟨raw, hLoad⟩ := die_loadInt4_sram hInv.2.1 hSr
      let d1 := Mem.storeInt st.mach.data.dmem addr 4 0
      have hSB : SRAM_BASE.toNat = 0x6100_0000 := by decide
      have hST : SRAM_TOP.toNat = 0x6120_0000 := by decide
      have hSpan : InSramSpan addr 4 := ⟨by dsimp only [addr]; omega, by dsimp only [addr]; omega⟩
      have hInv1 : FiveCoreRealMemInv x d1 :=
        nonSramEq_preserves_realMemInv (nonSramEq_storeInt_sram hSpan 0)
          (sram_storeInt_preserves_layout hInv.1 hSpan 0)
          (sram_storeInt_preserves_sramMapped hInv.2.1 addr 4 (by decide) 0) hInv
      let st1 : MmioState 32 :=
        { mach := ⟨{ st.mach.data with
            dmem := d1
            csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
            pc64 (pc0 + 4#32)⟩
          mmioLog := st.mmioLog
          tick := st.tick + 1 }
      refine ⟨st1, boot0Step_of_eval hPc hDec1 (fun uCause => ?_), hInv1, rfl, rfl⟩
      unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
        MachineData.store
      dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, st1]
      rw [regFile_get_x0, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero,
        hAlBv]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [die_eval_req _ _ _ _ _ (Or.inr rfl), hLoad]
      dsimp only [evalEffectsMmio, MemWidth.bytes, MemWidth.bits, d1]
      rw [die_pc64_nxt]; rfl
  obtain ⟨st1, hS1, hInv1, hPc1, hRg1⟩ := hStep1Ex
  let ra' := addr + 4#32
  let st2 : MmioState 32 :=
    { mach := ⟨{ st1.mach.data with
        regs := st1.mach.data.regs.set .ra ra'
        csrs := { st1.mach.data.csrs with mip := env.extMip st1.tick } },
        pc64 (pc0 + 6#32)⟩
      mmioLog := st1.mmioLog
      tick := st1.tick + 1 }
  have hS2 : Boot0Step env st1 st2 := by
    refine boot0Step_of_eval hPc1 hDec2 (fun uCause => ?_)
    unfold execDecoded Instr.interp Operation.interp ConstExpr.interp! MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, st2, ra']
    rw [hRg1, die_pc64_nxt, show pc0 + 4#32 + 2#32 = pc0 + 6#32 by rw [BitVec.add_assoc]; rfl]; rfl
  let nxtPc : BitVec 32 := if ra' ≠ st.mach.data.regs.get .sp then pc0 else pc0 + 10#32
  let st3 : MmioState 32 :=
    { mach :=
      ⟨{ st2.mach.data with csrs := { st2.mach.data.csrs with mip := env.extMip st2.tick } },
        pc64 nxtPc⟩
      mmioLog := st2.mmioLog
      tick := st2.tick + 1 }
  have hS3 : Boot0Step env st2 st3 := by
    refine boot0Step_of_eval rfl hDec3 (fun uCause => ?_)
    unfold execDecoded Instr.interp Operation.interp ConstExpr.interp! ConstExpr.evalBranchTarget
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, Config.ialign, bao1xCfg, st3, nxtPc]
    have hRa2 : st2.mach.data.regs.get .ra = ra' := regFile_get_set_eq _ .ra (by decide) ra'
    have hSp2 : st2.mach.data.regs.get .sp = st.mach.data.regs.get .sp := by
      dsimp only [st2]; rw [regFile_get_set_ne _ .ra .sp (by decide), hRg1]
    rw [hRa2, hSp2]
    by_cases hNe : ra' ≠ st.mach.data.regs.get .sp
    · have hb : (ra' != st.mach.data.regs.get .sp) = true := bne_iff_ne.mpr hNe
      simp only [hb, ↓reduceIte]
      rw [ite_eq_left hNe]
      have hTgt : BitVec.setWidth 32 (pc64 (pc0 + 6#32) + -6).toBitVec = pc0 := by
        apply BitVec.eq_of_toNat_eq
        have hAdd : (pc64 (pc0 + 6#32) + -6 : Int64).toBitVec =
            (pc0 + 6#32).zeroExtend 64 + (-6 : Int64).toBitVec := rfl
        have hM6 : (-6 : Int64).toBitVec.toNat = 2 ^ 64 - 6 := by decide
        have hP6 := (pc0 + 6#32).isLt
        have hP0 := pc0.isLt
        rw [hAdd, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth,
          hM6,
            Nat.mod_eq_of_lt (by omega : (pc0 + 6#32).toNat < 2 ^ 64)]
        have h6 : (pc0 + 6#32).toNat = (pc0.toNat + 6) % 2 ^ 32 := by
          rw [BitVec.toNat_add]; rfl
        rw [h6]; omega
      rw [hTgt]
      simp only [hPcAl, ↓reduceIte]; rfl
    · have hb : (ra' != st.mach.data.regs.get .sp) = false := by
        cases hc : (ra' != st.mach.data.regs.get .sp); rfl; exact absurd (bne_iff_ne.mp hc) hNe
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right hNe, die_pc64_nxt,
        show pc0 + 6#32 + 4#32 = pc0 + 10#32 by rw [BitVec.add_assoc]; rfl]; rfl
  have hAv : Boot0StepsAvoids env (fun p => p ≠ 0x6000_b66a#32) 3 st st3 := by
    refine ⟨.step hS1 (.step hS2 (.step hS3 (.refl (cfg := bao1xCfg) _))), fun j hj sj hSj => ?_⟩
    cases j with
    | zero =>
      rw [MmioByteSteps.deterministic hSj (.refl (cfg := bao1xCfg) _)]
      unfold pc32; rw [hPc, pc32_pc64]; exact hNe0
    | succ j1 =>
      cases j1 with
      | zero =>
        rw [MmioByteSteps.deterministic hSj (.step hS1 (.refl (cfg := bao1xCfg) _))]
        unfold pc32; rw [hPc1, pc32_pc64]; exact hNe1
      | succ j2 =>
        cases j2 with
        | zero =>
          rw [MmioByteSteps.deterministic hSj (.step hS1 (.step hS2 (.refl (cfg := bao1xCfg) _)))]
          unfold pc32; dsimp only [st2]; rw [pc32_pc64]; exact hNe2
        | succ _ => omega
  exact ⟨st3, hAv, hInv1, regFile_get_set_eq _ .ra (by decide) ra',
    by dsimp only [st3, st2]; rw [regFile_get_set_ne _ .ra .sp (by decide), hRg1], rfl⟩

private theorem die_zero_loop_sound (env : MmioEnv 32) {x : BitVec 32} (pc0 : BitVec 32)
    (hDec1 : boot0FetchDecode pc0 = some (4, ⟨.SW .x0 ⟨.ra, .int64 0⟩⟩))
    (hDec2 : boot0FetchDecode (pc0 + 4#32) = some (2, ⟨.ADDI .ra .ra (.int64 4)⟩))
    (hDec3 : boot0FetchDecode (pc0 + 6#32) = some (4, ⟨.BNE .ra .sp (.int64 (-6))⟩))
    (hPcAl : pc0.toNat % 2 = 0)
    (hNe0 : pc0 ≠ 0x6000_b66a#32) (hNe1 : pc0 + 4#32 ≠ 0x6000_b66a#32)
    (hNe2 : pc0 + 6#32 ≠ 0x6000_b66a#32) :
    ∀ (n : Nat) (base : BitVec 32) {st : MmioState 32},
      n ≥ 1 → base.toNat % 4 = 0 → base.toNat + 4 * n < 2 ^ 32 →
      (∀ i < n, boot0Aperture (base + BitVec.ofNat 32 (4 * i)) = .m0 ∨
        (0x6100_0000 ≤ (base + BitVec.ofNat 32 (4 * i)).toNat ∧
         (base + BitVec.ofNat 32 (4 * i)).toNat + 4 ≤ 0x6120_0000)) →
      FiveCoreRealMemInv x st.mach.data.dmem →
      st.mach.pc = pc64 pc0 →
      st.mach.data.regs.get .ra = base →
      st.mach.data.regs.get .sp = base + BitVec.ofNat 32 (4 * n) →
      ∃ st', Boot0StepsAvoids env (fun p => p ≠ 0x6000_b66a#32) (3 * n) st st' ∧
        FiveCoreRealMemInv x st'.mach.data.dmem ∧
        st'.mach.pc = pc64 (pc0 + 10#32)
  | 0, _, _, hn, _, _, _, _, _, _, _ => by omega
  | 1, base, st, _, hAl, hNW, hTgt, hInv, hPc, hRa, hSp => by
    have hT0 := hTgt 0 (by decide)
    rw [BitVec.add_zero] at hT0
    obtain ⟨st3, hAv, hInv3, _, _, hPc3⟩ :=
      die_zero_iter env pc0 hDec1 hDec2 hDec3 hPcAl hNe0 hNe1 hNe2 hInv hPc (by rw [hRa]; exact hAl)
        (by rw [hRa]; exact hT0)
    rw [hRa, hSp, show (4 * 1 : Nat) = 4 by decide, show BitVec.ofNat 32 4 = 4#32 from rfl] at hPc3
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hPc3
    exact ⟨st3, hAv, hInv3, hPc3⟩
  | n + 2, base, st, _, hAl, hNW, hTgt, hInv, hPc, hRa, hSp => by
    have hT0 := hTgt 0 (by omega)
    rw [BitVec.add_zero] at hT0
    obtain ⟨st3, hAv, hInv3, hRa3, hSp3, hPc3⟩ :=
      die_zero_iter env pc0 hDec1 hDec2 hDec3 hPcAl hNe0 hNe1 hNe2 hInv hPc (by rw [hRa]; exact hAl)
        (by rw [hRa]; exact hT0)
    have hNeEnd : base + 4#32 ≠ base + BitVec.ofNat 32 (4 * (n + 2)) := by
      intro hE
      have hN := congrArg BitVec.toNat hE
      have hL : (base + 4#32).toNat = base.toNat + 4 := bv32_add_ofNat_toNat (by omega)
      have hR : (base + BitVec.ofNat 32 (4 * (n + 2))).toNat = base.toNat + 4 * (n + 2) :=
        bv32_add_ofNat_toNat (by omega)
      omega
    rw [hRa, hSp, ite_eq_left hNeEnd] at hPc3
    have hBase'To : (base + 4#32).toNat = base.toNat + 4 := bv32_add_ofNat_toNat (by omega)
    have h4To : (4#32 : BitVec 32).toNat = 4 := by decide
    have hSp' : st3.mach.data.regs.get .sp = (base + 4#32) + BitVec.ofNat 32 (4 * (n + 1)) := by
      rw [hSp3, hSp, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      rw [bv32_add_ofNat_toNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        h4To]; omega
    obtain ⟨stEnd, hAvRest, hInvEnd, hPcEnd⟩ :=
      die_zero_loop_sound env pc0 hDec1 hDec2 hDec3 hPcAl hNe0 hNe1 hNe2 (n + 1) (base +
        4#32) (by omega)
        (by rw [hBase'To]; omega) (by rw [hBase'To]; omega)
        (fun i hi => by
          have h := hTgt (i + 1) (by omega)
          have hEqA : (base + 4#32) + BitVec.ofNat 32 (4 * i) =
            base + BitVec.ofNat 32 (4 * (i + 1)) := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
            rw [bv32_add_ofNat_toNat (by omega), h4To, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)]; omega
          rw [hEqA]; exact h)
        hInv3 hPc3 (by rw [hRa3, hRa]) hSp'
    have hAll := boot0StepsAvoids_trans hAv hAvRest
    rw [show 3 + 3 * (n + 1) = 3 * (n + 2) by omega] at hAll
    exact ⟨stEnd, hAll, hInvEnd, hPcEnd⟩

private theorem die_step_csrrw_5e3e (env : MmioEnv 32) {x : BitVec 32} {st : MmioState 32}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem) (hPc : st.mach.pc = pc64 0x6000_5e3e#32) :
    ∃ st', Boot0StepsAvoids env (fun p => p ≠ 0x6000_b66a#32) 1 st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧ st'.mach.pc = pc64 0x6000_5e42#32 := by
  have hDec : boot0FetchDecode 0x6000_5e3e#32 = some (4, ⟨.CSRRW .x0 .x0 0x340#12⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  let stIn : MachineState 32 :=
    ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }, st.mach.pc⟩
  let st' : MmioState 32 :=
    { mach := ⟨{ stIn.data with
        csrs := stIn.data.csrs.write 0x340#12 0#32 },
        pc64 0x6000_5e42#32⟩
      mmioLog := st.mmioLog
      tick := st.tick + 1 }
  have hS : Boot0Step env st st' := by
    refine boot0Step_of_eval hPc hDec (fun uCause => ?_)
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, st', stIn]
    rw [regFile_get_x0, regFile_set_x0, die_pc64_nxt]; rfl
  exact ⟨st', ⟨.step hS (.refl (cfg := bao1xCfg) _), fun j hj sj hSj => by
    cases j with
    | zero =>
        rw [MmioByteSteps.deterministic hSj (.refl (cfg := bao1xCfg) _)]; unfold pc32; rw [hPc,
        pc32_pc64]; decide
    | succ _ => omega⟩, hInv, rfl⟩

private theorem die_trap_5e60 (env : MmioEnv 32) :
    ∀ (m : Nat) {st s2 : MmioState 32},
      st.mach.pc = pc64 0x6000_5e60#32 → Boot0Steps env m st s2 → s2.mach.pc = pc64 0x6000_5e60#32
  | 0, _, _, hPc, hS => by
    rw [MmioByteSteps.deterministic hS (.refl (cfg := bao1xCfg) _)]; exact hPc
  | m + 1, st, s2, hPc, hS => by
    have hDec : boot0FetchDecode 0x6000_5e60#32 = some (2, ⟨.JAL .x0 (.int64 0)⟩) :=
      boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
    let st1 : MmioState 32 :=
      { mach := ⟨{ st.mach.data with
          csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
          pc64 0x6000_5e60#32⟩
        mmioLog := st.mmioLog
        tick := st.tick + 1 }
    have hStep : Boot0Step env st st1 := by
      refine boot0Step_of_eval hPc hDec (fun uCause => ?_)
      unfold execDecoded Instr.interp Operation.interp ConstExpr.interp! MachineData.setReg
      dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, st1]
      rw [regFile_set_x0]
      have h1 : BitVec.setWidth 32 (pc64 0x6000_5e60#32).toBitVec = 0x6000_5e60#32 := by
        apply BitVec.eq_of_toNat_eq; unfold pc64 BitVec.zeroExtend; simp
      rw [h1]; rfl
    match hS with
    | .step h1 hRest =>
      rw [MmioByteStep.deterministic h1 hStep] at hRest
      exact die_trap_5e60 env m rfl hRest

private theorem die_run_setup (env : MmioEnv 32) {x : BitVec 32} {pc0 pc1 raV spV fuel n : Nat}
    {st : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv) (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hLt : pc0 < FUnk) (hPc : st.mach.pc = pc64 (BitVec.ofNat 32 pc0))
    (hRun : ((fRun dieSetupCache x (p2FMmio none) fuel n (dieEmpty pc0)).map fun s =>
      (s.pc == pc1) && (s.regs.get 1 == raV) && (s.regs.get 2 == spV)) = some true)
    (hRaLt : raV < FUnk) (hSpLt : spV < FUnk) :
    ∃ st', Boot0StepsAvoids env (fun p => p ≠ 0x6000_b66a#32) n st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      st'.mach.pc = pc64 (BitVec.ofNat 32 pc1) ∧
      st'.mach.data.regs.get .ra = BitVec.ofNat 32 raV ∧
      st'.mach.data.regs.get .sp = BitVec.ofNat 32 spV := by
  cases hR : fRun dieSetupCache x (p2FMmio none) fuel n (dieEmpty pc0) with
  | none => rw [hR] at hRun; cases hRun
  | some s =>
    rw [hR] at hRun; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
      beq_iff_eq] at hRun
    obtain ⟨st', hB, hInv', _, _, _, hM'⟩ :=
      fRun_sound env fuel n dieSetupCache_valid (p2FMmio_none_agrees env st.tick hNd) hInv
        (die_empty_matches hLt hPc) hR
    refine ⟨st', ⟨hB.1, fun j hj sj hSj => by
      have hAv := hB.2 j hj sj hSj; unfold valNoRetAvoid at hAv
      simp only [Bool.and_eq_true, bne_iff_ne] at hAv; exact hAv.2⟩, hInv',
      by rw [hM'.2.1, hRun.1.1],
      by have h :=
        hM'.2.2.2.1 .ra (by change s.regs.get 1 < FUnk; rw [hRun.1.2]; exact hRaLt); change _ =
        BitVec.ofNat 32 (s.regs.get 1) at h; rw [hRun.1.2] at h; exact h,
      by have h :=
        hM'.2.2.2.1 .sp (by change s.regs.get 2 < FUnk; rw [hRun.2]; exact hSpLt); change _ =
        BitVec.ofNat 32 (s.regs.get 2) at h; rw [hRun.2] at h; exact h⟩

private theorem die_run_pc (env : MmioEnv 32) {x : BitVec 32} {pc0 pc1 fuel n : Nat}
    {st : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv) (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hLt : pc0 < FUnk) (hPc : st.mach.pc = pc64 (BitVec.ofNat 32 pc0))
    (hRun : ((fRun dieSetupCache x (p2FMmio none) fuel n (dieEmpty pc0)).map fun s => s.pc == pc1) =
      some true) :
    ∃ st', Boot0StepsAvoids env (fun p => p ≠ 0x6000_b66a#32) n st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      st'.mach.pc = pc64 (BitVec.ofNat 32 pc1) := by
  cases hR : fRun dieSetupCache x (p2FMmio none) fuel n (dieEmpty pc0) with
  | none => rw [hR] at hRun; cases hRun
  | some s =>
    rw [hR] at hRun; simp only [Option.map_some, Option.some.injEq, beq_iff_eq] at hRun
    obtain ⟨st', hB, hInv', _, _, _, hM'⟩ :=
      fRun_sound env fuel n dieSetupCache_valid (p2FMmio_none_agrees env st.tick hNd) hInv
        (die_empty_matches hLt hPc) hR
    exact ⟨st', ⟨hB.1, fun j hj sj hSj => by
      have hAv := hB.2 j hj sj hSj; unfold valNoRetAvoid at hAv
      simp only [Bool.and_eq_true, bne_iff_ne] at hAv; exact hAv.2⟩, hInv', by rw [hM'.2.1, hRun]⟩

private theorem die_m0_range {base : BitVec 32} {n : Nat}
    (hLo : 0x4000_0000 ≤ base.toNat) (hHi : base.toNat + 4 * n ≤ 0x6000_0000) :
    ∀ i < n, boot0Aperture (base + BitVec.ofNat 32 (4 * i)) = .m0 ∨
      (0x6100_0000 ≤ (base + BitVec.ofNat 32 (4 * i)).toNat ∧
       (base + BitVec.ofNat 32 (4 * i)).toNat + 4 ≤ 0x6120_0000) := fun i hi => by
  left
  have hTo : (base + BitVec.ofNat 32 (4 * i)).toNat = base.toNat + 4 * i :=
    bv32_add_ofNat_toNat (by omega)
  unfold boot0Aperture
  have hDiv : (base + BitVec.ofNat 32 (4 * i)).toNat / 2 ^ 28 = 4 ∨
      (base + BitVec.ofNat 32 (4 * i)).toNat / 2 ^ 28 = 5 := by omega
  have hExt : ((base + BitVec.ofNat 32 (4 * i)).extractLsb' 28 4).toNat =
      (base + BitVec.ofNat 32 (4 * i)).toNat / 2 ^ 28 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  rcases hDiv with h4 | h5
  · have hEq : (base + BitVec.ofNat 32 (4 * i)).extractLsb' 28 4 = 0x4#4 :=
      BitVec.eq_of_toNat_eq (by rw [hExt, h4]; decide)
    rw [hEq]; rfl
  · have hEq : (base + BitVec.ofNat 32 (4 * i)).extractLsb' 28 4 = 0x5#4 :=
      BitVec.eq_of_toNat_eq (by rw [hExt, h5]; decide)
    rw [hEq]; rfl

private theorem die_s0
  (x : BitVec 32)
  : ((fRun dieSetupCache x (p2FMmio none) 4 4 (dieEmpty 0x6000_5d48)).map fun s =>
  (s.pc == 0x6000_5d74) && (s.regs.get 1 == 0x4006_5000) &&
  (s.regs.get 2 == 0x4006_5020)) = some true := rfl
private theorem die_s1
  (x : BitVec 32)
  : ((fRun dieSetupCache x (p2FMmio none) 3 2 (dieEmpty 0x6000_5d7e)).map fun s =>
  (s.pc == 0x6000_5d86) && (s.regs.get 1 == 0x5030_0000) &&
  (s.regs.get 2 == 0x5030_4000)) = some true := rfl
private theorem die_s2
  (x : BitVec 32)
  : ((fRun dieSetupCache x (p2FMmio none) 3 3 (dieEmpty 0x6000_5d90)).map fun s =>
  (s.pc == 0x6000_5d9c) && (s.regs.get 1 == 0x4002_0000) &&
  (s.regs.get 2 == 0x4002_2700)) = some true := rfl
private theorem die_s3
  (x : BitVec 32)
  : ((fRun dieSetupCache x (p2FMmio none) 3 2 (dieEmpty 0x6000_5da6)).map fun s =>
  (s.pc == 0x6000_5dae) && (s.regs.get 1 == 0x4002_8000) &&
  (s.regs.get 2 == 0x4003_0000)) = some true := rfl
private theorem die_s4
  (x : BitVec 32)
  : ((fRun dieSetupCache x (p2FMmio none) 3 2 (dieEmpty 0x6000_5db8)).map fun s =>
  (s.pc == 0x6000_5dc0) && (s.regs.get 1 == 0x5000_0000) &&
  (s.regs.get 2 == 0x5004_0000)) = some true := rfl
private theorem die_s5
  (x : BitVec 32)
  : ((fRun dieSetupCache x (p2FMmio none) 3 2 (dieEmpty 0x6000_5dca)).map fun s =>
  (s.pc == 0x6000_5dd2) && (s.regs.get 1 == 0x5020_0000) &&
  (s.regs.get 2 == 0x5021_0000)) = some true := rfl
private theorem die_s6
  (x : BitVec 32)
  : ((fRun dieSetupCache x (p2FMmio none) 3 2 (dieEmpty 0x6000_5ddc)).map fun s =>
  (s.pc == 0x6000_5de4) && (s.regs.get 1 == 0x5012_5000) &&
  (s.regs.get 2 == 0x5012_9000)) = some true := rfl
private theorem die_s7
  (x : BitVec 32)
  : ((fRun dieSetupCache x (p2FMmio none) 3 2 (dieEmpty 0x6000_5dee)).map fun s =>
  (s.pc == 0x6000_5df6) && (s.regs.get 1 == 0x6100_0000) &&
  (s.regs.get 2 == 0x6120_0000)) = some true := rfl
private theorem die_clr
  (x : BitVec 32)
  : ((fRun dieSetupCache x (p2FMmio none) 6 31 (dieEmpty 0x6000_5e00)).map fun s => s.pc ==
  0x6000_5e3e) = some true := rfl
private theorem die_uart
  (x : BitVec 32)
  : ((fRun dieSetupCache x (p2FMmio none) 12 1283 (dieEmpty 0x6000_5e42)).map fun s => s.pc ==
  0x6000_5e60) = some true := rfl

public section

/-- **Permanent `die_no_std` Trap Sled Closure (`0x6000_5d48 → 0x6000_5e60`, `<= std3`):**
Proves that once execution reaches `0x6000_5d48` under any `env` with `EnvNonDigestEq env
fiveCoreBaseEnv`
and `FiveCoreRealMemInv x stDie.dmem`, NO step `m ≥ 0` ever visits `0x6000_b66a`! -/
theorem val_die_5d48_noRev_b66a (env : MmioEnv 32) {x : BitVec 32} {stDie : MmioState 32}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x stDie.mach.data.dmem)
    (hPc : stDie.mach.pc = pc64 0x6000_5d48#32) :
    ∀ m, ∀ s2, Boot0Steps env m stDie s2 → s2.mach.pc ≠ pc64 0x6000_b66a#32 := by
  obtain ⟨st0, hS0, hI0, hP0, hRa0, hSp0⟩ :=
    die_run_setup env hNd hInv (by decide) hPc (die_s0 x) (by decide) (by decide)
  obtain ⟨st1, hL0, hI1, hP1⟩ := die_zero_loop_sound env 0x6000_5d74#32
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) 8 0x4006_5000#32 (by decide) (by decide)
      (by decide)
    (die_m0_range (by decide) (by decide)) hI0 hP0 hRa0 (by rw [hSp0]; decide)
  obtain ⟨st2, hS1, hI2, hP2, hRa1, hSp1⟩ :=
    die_run_setup env hNd hI1 (by decide) hP1 (die_s1 x) (by decide) (by decide)
  obtain ⟨st3, hL1, hI3, hP3⟩ := die_zero_loop_sound env 0x6000_5d86#32
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) 4096 0x5030_0000#32 (by decide) (by decide)
      (by decide)
    (die_m0_range (by decide) (by decide)) hI2 hP2 hRa1 (by rw [hSp1]; decide)
  obtain ⟨st4, hS2, hI4, hP4, hRa2, hSp2⟩ :=
    die_run_setup env hNd hI3 (by decide) hP3 (die_s2 x) (by decide) (by decide)
  obtain ⟨st5, hL2, hI5, hP5⟩ := die_zero_loop_sound env 0x6000_5d9c#32
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) 2496 0x4002_0000#32 (by decide) (by decide)
      (by decide)
    (die_m0_range (by decide) (by decide)) hI4 hP4 hRa2 (by rw [hSp2]; decide)
  obtain ⟨st6, hS3, hI6, hP6, hRa3, hSp3⟩ :=
    die_run_setup env hNd hI5 (by decide) hP5 (die_s3 x) (by decide) (by decide)
  obtain ⟨st7, hL3, hI7, hP7⟩ := die_zero_loop_sound env 0x6000_5dae#32
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) 8192 0x4002_8000#32 (by decide) (by decide)
      (by decide)
    (die_m0_range (by decide) (by decide)) hI6 hP6 hRa3 (by rw [hSp3]; decide)
  obtain ⟨st8, hS4, hI8, hP8, hRa4, hSp4⟩ :=
    die_run_setup env hNd hI7 (by decide) hP7 (die_s4 x) (by decide) (by decide)
  obtain ⟨st9, hL4, hI9, hP9⟩ := die_zero_loop_sound env 0x6000_5dc0#32
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) 65536 0x5000_0000#32 (by decide) (by decide)
      (by decide)
    (die_m0_range (by decide) (by decide)) hI8 hP8 hRa4 (by rw [hSp4]; decide)
  obtain ⟨st10, hS5, hI10, hP10, hRa5, hSp5⟩ :=
    die_run_setup env hNd hI9 (by decide) hP9 (die_s5 x) (by decide) (by decide)
  obtain ⟨st11, hL5, hI11, hP11⟩ := die_zero_loop_sound env 0x6000_5dd2#32
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) 16384 0x5020_0000#32 (by decide) (by decide)
      (by decide)
    (die_m0_range (by decide) (by decide)) hI10 hP10 hRa5 (by rw [hSp5]; decide)
  obtain ⟨st12, hS6, hI12, hP12, hRa6, hSp6⟩ :=
    die_run_setup env hNd hI11 (by decide) hP11 (die_s6 x) (by decide) (by decide)
  obtain ⟨st13, hL6, hI13, hP13⟩ := die_zero_loop_sound env 0x6000_5de4#32
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) 4096 0x5012_5000#32 (by decide) (by decide)
      (by decide)
    (die_m0_range (by decide) (by decide)) hI12 hP12 hRa6 (by rw [hSp6]; decide)
  obtain ⟨st14, hS7, hI14, hP14, hRa7, hSp7⟩ :=
    die_run_setup env hNd hI13 (by decide) hP13 (die_s7 x) (by decide) (by decide)
  obtain ⟨st15, hL7, hI15, hP15⟩ := die_zero_loop_sound env 0x6000_5df6#32
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) 524288 0x6100_0000#32 (by decide) (by decide)
      (by decide)
    (fun i hi => Or.inr (by
      have hSr0 : (0x6100_0000#32 : BitVec 32).toNat = 0x6100_0000 := by decide
      have hTo : (0x6100_0000#32 + BitVec.ofNat 32 (4 * i)).toNat = 0x6100_0000 + 4 * i :=
        bv32_add_ofNat_toNat (by omega)
      omega))
    hI14 hP14 hRa7 (by rw [hSp7]; decide)
  obtain ⟨st16, hClr, hI16, hP16⟩ := die_run_pc env hNd hI15 (by decide) hP15 (die_clr x)
  obtain ⟨st17, hCsr, hI17, hP17⟩ := die_step_csrrw_5e3e env hI16 hP16
  obtain ⟨stTrap, hUart, _, hPTrap⟩ := die_run_pc env hNd hI17 (by decide) hP17 (die_uart x)
  have hAll := boot0StepsAvoids_trans hS0 (boot0StepsAvoids_trans hL0 (boot0StepsAvoids_trans hS1
    (boot0StepsAvoids_trans hL1 (boot0StepsAvoids_trans hS2 (boot0StepsAvoids_trans hL2
    (boot0StepsAvoids_trans hS3 (boot0StepsAvoids_trans hL3 (boot0StepsAvoids_trans hS4
    (boot0StepsAvoids_trans hL4 (boot0StepsAvoids_trans hS5 (boot0StepsAvoids_trans hL5
    (boot0StepsAvoids_trans hS6 (boot0StepsAvoids_trans hL6 (boot0StepsAvoids_trans hS7
    (boot0StepsAvoids_trans hL7
      (boot0StepsAvoids_trans hClr (boot0StepsAvoids_trans hCsr hUart)))))))))))))))))
  obtain ⟨nTot,
    hAll'⟩ : ∃ nTot, Boot0StepsAvoids env (fun p => p ≠ 0x6000_b66a#32) nTot stDie stTrap :=
    ⟨_, hAll⟩
  intro m s2 hS2 hPc2
  by_cases hLt : m < nTot
  · exact hAll'.2 m hLt s2 hS2 (by unfold pc32; rw [hPc2, pc32_pc64])
  · have hTrapEq :=
      die_trap_5e60 env (m - nTot) hPTrap (boot0Steps_suffix_of_le hAll'.1 hS2 (by omega))
    rw [hPc2] at hTrapEq; revert hTrapEq; decide

end -- public section

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.val_die_5d48_noRev_b66a'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms val_die_5d48_noRev_b66a

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
