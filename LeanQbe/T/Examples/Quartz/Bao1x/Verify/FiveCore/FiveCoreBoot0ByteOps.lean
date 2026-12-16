/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0FastProt
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Sub-Word SRAM Byte Helpers & `Sc1Memcpy` Loop Driver (`FiveCoreBoot0ByteOps`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`, zero `maxRecDepth`/`maxHeartbeats`):
1. `f_step_sb_sram_byte`: 1-step `SB` into SRAM (`0x6100_0000..0x6120_0000`) recording the exact
   written byte in `dmem` and preserving all other addresses (even when the enclosing word is
   `FUnk`).
2. `f_step_lbu_sram_byte`: 1-step `LBU` from SRAM reading a known byte from `dmem` into `rd`
   (even when the enclosing word is `FUnk`).
3. `f_sramHi_word_of_4bytes` / `f_sramLo_word_of_4bytes`: 0-step promotion of 4 known consecutive
   bytes into a concrete 32-bit `FSram` word.
4. `fSc1MemcpyIter` & `fSc1MemcpyIter_sound`: `k`-iteration write-protected `Sc1Memcpy` driver
   alternating `f_memcpy_rom_to_mmio_pres (n := 128)` (`640` steps) + `fRunProt 6 54` (`54` steps)
   for `694 * k` steps while preserving `[pLo, pHi)` in SRAM.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

/-! ## 1. `Sc1Memcpy` Pure Executable Driver (`@[expose] public`) -/

@[expose] public section

/-- Run `k` iterations of `Sc1Memcpy` (`640`-step ROM→COMBOHASH memcpy + `54`-step glue = `694 * k`
steps) while preserving SRAM bytes in `[pLo, pHi)`. -/
def fSc1MemcpyIter (cache : FCache) (seed : BitVec 32) (fMmio : Nat → Nat → Nat → Nat)
    (pLo pHi : Nat) : Nat → FState → Option FState
  | 0, s => some s
  | k + 1, s =>
    if s.pc == 0x6001_3eb4 && s.regs.get 31 == 0x4002_0400 && s.regs.get 13 == 0x4002_0600 then
      let src := s.regs.get 12
      if src % 4 == 0 && 0x6000_0000 ≤ src && src + 512 ≤ 0x6000_0000 + 93296 then
        let s1 : FState :=
          { s with
            pc := 0x6001_3ec2
            dt := s.dt + 640
            regs := ((s.regs.set 12 (src + 512)).set 31 0x4002_0600).set 15 FUnk }
        match fRunProt cache seed fMmio pLo pHi false 6 54 s1 [] with
        | none => none
        | some (s2, _) => fSc1MemcpyIter cache seed fMmio pLo pHi k s2
      else none
    else none

end -- @[expose] public section

/-! ## 2. Private Byte/Memory Arithmetic Helpers (`<= std3`) -/

private theorem bo_bv32_add_nat {a b : Nat} (ha : a < FUnk) (hb : b < FUnk) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 ((a + b) % FUnk) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact (Nat.mod_mod _ _).symm

private theorem bo_bv32_ofNat_toNat (x : BitVec 32) : BitVec.ofNat 32 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem bo_eval_require_access {env : MmioEnv 32} {s0 : MachineState 32}
    {t uCause : Nat} {log : List (MmioEvent 32)}
    {req : Std.Rco (Kraken.AddressBound 32) → (Unit → Effects 32) → Effects 32}
    {a1 b1 : BitVec 32} {k : Unit → Effects 32}
    (hReq : req = Kraken.Effects.require_read_access ∨ req = Kraken.Effects.require_write_access) :
    evalEffectsMmio PrivMode.M env s0 t log (Kraken.require_access req a1 b1 k) uCause =
    evalEffectsMmio PrivMode.M env s0 t log (k ()) uCause := by
  unfold Kraken.require_access; dsimp only
  split <;> (rcases hReq with rfl | rfl <;> rfl)

private theorem bo_loadInt1_of_get? {dmem : Mem 32} {addr : BitVec 32} {b : UInt8}
    (hG : dmem.get? addr = some b) : Mem.loadInt dmem addr 1 = some (b.toNat : Int) := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, hG,
    List.mapM_cons, List.mapM_nil, id_eq, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some, Option.map_some, Int.ofBytes, List.foldr_cons,
    List.foldr_nil, Int.zero_mul, Int.zero_add]

private theorem bo_toBytes1 (v : Int) :
    Int.toBytes 1 v = [UInt8.ofNat (v.emod 256).toNat] := by
  simp only [Int.toBytes, List.cons.injEq, and_true]
  rfl

private theorem bo_storeInt1_get?_same (dmem : Mem 32) (addr : BitVec 32) (v : Int) :
    (Mem.storeInt dmem addr 1 v).get? addr = some (UInt8.ofNat (v.emod 256).toNat) := by
  rw [LeanQbe.T.mem_storeInt_def, bo_toBytes1]
  have h1 := storeBytes_get?_inside (m := dmem) (a := addr) (bs := [UInt8.ofNat (v.emod 256).toNat])
    (i := 0) (by simp) (by simp)
  simpa using h1

private theorem bo_storeInt1_get?_ne (dmem : Mem 32) (addr a : BitVec 32) (v : Int)
    (hNe : a ≠ addr) : (Mem.storeInt dmem addr 1 v).get? a = dmem.get? a := by
  rw [LeanQbe.T.mem_storeInt_def, bo_toBytes1]
  exact storeBytes_get?_outside (by simp) (fun j hj hEq => by
    simp only [List.length_cons, List.length_nil] at hj
    have hj0 : j = 0 := by omega
    subst hj0; simp only [BitVec.add_zero] at hEq
    exact hNe hEq)

private theorem bo_nonSramEq_of_sram_byte {dmem : Mem 32} {addr : BitVec 32} {v : Int}
    (hSram : 0x6100_0000 ≤ addr.toNat ∧ addr.toNat < 0x6120_0000) :
    NonSramEq dmem (Mem.storeInt dmem addr 1 v) := by
  intro a hOut
  apply bo_storeInt1_get?_ne
  intro hEq; subst hEq
  have hL : SRAM_BASE.toNat = 0x6100_0000 := by decide
  have hU : SRAM_TOP.toNat = 0x6120_0000 := by decide
  exact hOut ⟨by omega, by omega⟩

private theorem bo_loadInt4_of_4bytes {dmem : Mem 32} {base : BitVec 32} {b0 b1 b2 b3 : UInt8}
    (h0 : dmem.get? (base + BitVec.ofNat 32 0) = some b0)
    (h1 : dmem.get? (base + BitVec.ofNat 32 1) = some b1)
    (h2 : dmem.get? (base + BitVec.ofNat 32 2) = some b2)
    (h3 : dmem.get? (base + BitVec.ofNat 32 3) = some b3) :
    Mem.loadInt dmem base 4 =
      some ((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) : Nat) : Int) := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  change (([0, 1, 2,
    3].map fun j => dmem.get? (base + BitVec.ofNat 32 j)).mapM id).map Int.ofBytes = _
  simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, List.mapM_cons, List.mapM_nil, id_eq,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.some.injEq,
    Int.ofBytes, List.foldr_cons, List.foldr_nil]
  omega

private theorem bo_realMemInv_storeInt1 {x : BitVec 32} {dmem : Mem 32} {addr : BitVec 32} {v : Int}
    (hInv : FiveCoreRealMemInv x dmem)
    (hSram : 0x6100_0000 ≤ addr.toNat ∧ addr.toNat < 0x6120_0000) :
    FiveCoreRealMemInv x (Mem.storeInt dmem addr 1 v) := by
  have hSpan : InSramSpan addr 1 := by
    have hL : SRAM_BASE.toNat = 0x6100_0000 := by decide
    have hU : SRAM_TOP.toNat = 0x6120_0000 := by decide
    exact ⟨by omega, by omega⟩
  exact nonSramEq_preserves_realMemInv (nonSramEq_storeInt_sram hSpan v)
    (sram_storeInt_preserves_layout hInv.1 hSpan v)
    (sram_storeInt_preserves_sramMapped hInv.2.1 addr 1 (by decide) v) hInv

private theorem bo_loadInt4_storeInt1_ne_word {dmem : Mem 32} {base addr : BitVec 32} {v : Int}
    (hBase : base.toNat + 4 ≤ 2 ^ 32)
    (hDisj : addr.toNat < base.toNat ∨ base.toNat + 4 ≤ addr.toNat) :
    Mem.loadInt (Mem.storeInt dmem addr 1 v) base 4 = Mem.loadInt dmem base 4 := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def,
      LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]
  have hB : ∀ j < 4, (Mem.storeInt dmem addr 1 v).get? (base + BitVec.ofNat 32 j) =
      dmem.get? (base + BitVec.ofNat 32 j) := by
    intro j hj
    apply bo_storeInt1_get?_ne
    intro hEq
    have hN := congrArg BitVec.toNat hEq
    rw [bv32_add_ofNat_toNat (by omega)] at hN
    omega
  change (([0, 1, 2, 3].map fun j => (Mem.storeInt dmem addr 1 v).get? _).mapM id).map Int.ofBytes =
    (([0, 1, 2, 3].map fun j => dmem.get? _).mapM id).map Int.ofBytes
  simp only [List.map_cons, List.map_nil,
    hB 0 (by decide), hB 1 (by decide), hB 2 (by decide), hB 3 (by decide)]

/-! ## 3. Public Sub-Word SRAM Helpers & `Sc1Memcpy` Soundness (`<= std3`) -/

public section

/-- **1-step `SB` into SRAM (`<= std3`)**: records the exact written byte at `addr` in `dmem`
and preserves every other address (in particular, all bytes outside `addr` and all non-overlapping
`FSram` words), marking the enclosing 32-bit word in `FSram` as `FUnk`. -/
theorem f_step_sb_sram_byte (env : MmioEnv 32) {t0 sz : Nat} {x : BitVec 32}
    {avoidP : BitVec 32 → Prop} (pc0 : BitVec 32) (rs2 rs1 : Reg) (imm : Int64)
    {fs : FState} {st : MmioState 32}
    (hDec : boot0FetchDecode pc0 = some (sz, ⟨.SB rs2 ⟨rs1, .int64 imm⟩⟩))
    (hAv : avoidP pc0)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : FStateMatches t0 fs st)
    (hPc : fs.pc = pc0.toNat)
    (hBaseLt : fs.regs.get rs1.toFin.val < FUnk)
    (hValLt : fs.regs.get rs2.toFin.val < FUnk)
    (hSram : 0x6100_0000 ≤ (fs.regs.get rs1.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk ∧
      (fs.regs.get rs1.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk < 0x6120_0000) :
    let addr := (fs.regs.get rs1.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk
    ∃ st', Boot0StepsAvoids env avoidP 1 st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      st'.mach.data.dmem.get? (BitVec.ofNat 32 addr) =
        some (UInt8.ofNat (fs.regs.get rs2.toFin.val % 256)) ∧
      (∀ a : BitVec 32, a ≠ BitVec.ofNat 32 addr →
        st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) ∧
      FStateMatches t0
        { fs with
          pc := (pc0.toNat + sz) % FUnk
          dt := fs.dt + 1
          sramLo := if addr < 0x6101_0000 then fs.sramLo.set 7 ((addr - 0x6100_0000) / 4) FUnk
                    else fs.sramLo
          sramHi := if 0x611f_c000 ≤ addr then fs.sramHi.set 6 ((addr - 0x611f_c000) / 4) FUnk
                    else fs.sramHi } st' := by
  intro addr
  have hAddrLt : addr < FUnk := Nat.mod_lt _ (by decide)
  have hAddrNat : (BitVec.ofNat 32 addr).toNat = addr := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAddrLt]
  have hPcEq : st.mach.pc = pc64 pc0 := by
    rw [hM.2.1, hPc, bo_bv32_ofNat_toNat]
  have hBaseEq : st.mach.data.regs.get rs1 = BitVec.ofNat 32 (fs.regs.get rs1.toFin.val) :=
    hM.2.2.2.1 rs1 hBaseLt
  have hValEq : st.mach.data.regs.get rs2 = BitVec.ofNat 32 (fs.regs.get rs2.toFin.val) :=
    hM.2.2.2.1 rs2 hValLt
  have hAddrBv : BitVec.ofNat 32 (fs.regs.get rs1.toFin.val) + imm.toBitVec.setWidth 32 =
      BitVec.ofNat 32 addr :=
    (congrArg (BitVec.ofNat 32 (fs.regs.get rs1.toFin.val) + ·) (bo_bv32_ofNat_toNat _)).symm.trans
      (bo_bv32_add_nat hBaseLt (BitVec.isLt _))
  have hL : SRAM_BASE.toNat = 0x6100_0000 := by decide
  have hU : SRAM_TOP.toNat = 0x6120_0000 := by decide
  obtain ⟨bOld, hbOld⟩ := hInv.2.1 (BitVec.ofNat 32 addr)
    (by rw [hL, hAddrNat]; exact hSram.1) (by rw [hU, hAddrNat]; exact hSram.2)
  have hLoad1 := bo_loadInt1_of_get? hbOld
  let vByte : Int := ((BitVec.ofNat 32 (fs.regs.get rs2.toFin.val)).setWidth 8).toInt
  let dmem' : Mem 32 := Mem.storeInt st.mach.data.dmem (BitVec.ofNat 32 addr) 1 vByte
  let st' : MmioState 32 :=
    { mach := ⟨{ st.mach.data with
        dmem := dmem'
        csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
        pc64 (BitVec.ofNat 32 ((pc0.toNat + sz) % FUnk))⟩
      mmioLog := st.mmioLog
      tick := st.tick + 1 }
  have hStep : Boot0Step env st st' := by
    refine boot0Step_of_eval hPcEq hDec (fun uCause => ?_)
    unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
      MachineData.store
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, st']
    rw [hBaseEq, hValEq, hAddrBv, show isAligned .W8 (BitVec.ofNat 32 addr) = true from rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [bo_eval_require_access (Or.inr rfl), hLoad1]
    dsimp only [evalEffectsMmio, MemWidth.bytes]
    have hPcNxt : Int64.ofBitVec (BitVec.zeroExtend 64
        (BitVec.setWidth 32 (pc64 pc0).toBitVec + BitVec.ofNat 32 sz)) =
        pc64 (BitVec.ofNat 32 ((pc0.toNat + sz) % FUnk)) := by
      have h1 : BitVec.setWidth 32 (pc64 pc0).toBitVec = pc0 := by
        apply BitVec.eq_of_toNat_eq; unfold pc64 BitVec.zeroExtend; simp
      rw [h1]; unfold pc64; congr 1; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide) : (pc0.toNat + sz) % FUnk < 2 ^ 32)]
      change (pc0.toNat + sz % 2 ^ 32) % 2 ^ 32 = (pc0.toNat + sz) % 2 ^ 32
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hPcNxt]
  have hSteps : Boot0Steps env 1 st st' := .step hStep (.refl (cfg := bao1xCfg) _)
  have hAv1 : Boot0StepsAvoids env avoidP 1 st st' := by
    refine ⟨hSteps, fun j hj sj hSj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    rw [MmioByteSteps.deterministic hSj (.refl (cfg := bao1xCfg) _)]
    unfold pc32; rw [hPcEq, pc32_pc64]; exact hAv
  have hByteEq : UInt8.ofNat (vByte.emod 256).toNat =
      UInt8.ofNat (fs.regs.get rs2.toFin.val % 256) := by
    congr 1
    dsimp only [vByte]
    let b8 := (BitVec.ofNat 32 (fs.regs.get rs2.toFin.val)).setWidth 8
    have hMod : b8.toNat = fs.regs.get rs2.toFin.val % 256 := by
      dsimp only [b8]; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hValLt]
    have hLt256 : b8.toNat < 256 := b8.isLt
    have hToInt : b8.toInt = if 2 * b8.toNat < 256 then (b8.toNat : Int) else
      (b8.toNat : Int) - 256 := by
      exact BitVec.toInt_eq_toNat_cond b8
    change (b8.toInt % 256).toNat = fs.regs.get rs2.toFin.val % 256
    rw [hToInt, ← hMod]
    by_cases hC : 2 * b8.toNat < 256
    · rw [ite_eq_left hC]; omega
    · rw [ite_eq_right hC]; omega
  refine ⟨st', hAv1,
    bo_realMemInv_storeInt1 hInv (by rw [hAddrNat]; exact hSram),
    bo_nonSramEq_of_sram_byte (by rw [hAddrNat]; exact hSram),
    boot0NoBioMmio_refl _, IrqCsrsEq.refl _,
    by dsimp only [st', dmem']; rw [bo_storeInt1_get?_same, hByteEq],
    fun a hNe => by dsimp only [st', dmem']; exact bo_storeInt1_get?_ne _ _ a _ hNe,
    Nat.mod_lt _ (by decide), rfl, by dsimp only [st']; rw [hM.2.2.1]; omega,
    hM.2.2.2.1, ?_, ?_⟩
  · intro i hi hlt
    dsimp only [st', dmem']
    have hBase4 : (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * i)).toNat = 0x6100_0000 + 4 * i := by
      have hB : RX_SRAM_LO_BASE.toNat = 0x6100_0000 := by decide
      rw [bv32_add_ofNat_toNat (by change i < 16384 at hi; omega)]; omega
    by_cases hInLo : addr < 0x6101_0000
    · simp only [hInLo, ↓reduceIte] at hlt ⊢
      by_cases hSame : (addr - 0x6100_0000) / 4 = i
      · subst hSame; rw [Tree4.get_set_same] at hlt; omega
      · rw [Tree4.get_set_ne 7 _ _ i _ (by change _ < 16384; omega) hi hSame] at hlt ⊢
        rw [bo_loadInt4_storeInt1_ne_word (by omega) (by rw [hAddrNat, hBase4]; omega)]
        exact hM.2.2.2.2.1 i hi hlt
    · simp only [hInLo, ↓reduceIte] at hlt ⊢
      rw [bo_loadInt4_storeInt1_ne_word (by omega) (by
        rw [hAddrNat,
        hBase4]; change i < 16384 at hi; omega)]
      exact hM.2.2.2.2.1 i hi hlt
  · intro i hi hlt
    dsimp only [st', dmem']
    have hBase4 : (RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * i)).toNat = 0x611f_c000 + 4 * i := by
      have hB : RX_SRAM_HI_BASE.toNat = 0x611f_c000 := by decide
      rw [bv32_add_ofNat_toNat (by change i < 4096 at hi; omega)]; omega
    by_cases hInHi : 0x611f_c000 ≤ addr
    · simp only [hInHi, ↓reduceIte] at hlt ⊢
      by_cases hSame : (addr - 0x611f_c000) / 4 = i
      · subst hSame; rw [Tree4.get_set_same] at hlt; omega
      · rw [Tree4.get_set_ne 6 _ _ i _ (by change _ < 4096; omega) hi hSame] at hlt ⊢
        rw [bo_loadInt4_storeInt1_ne_word (by omega) (by rw [hAddrNat, hBase4]; omega)]
        exact hM.2.2.2.2.2 i hi hlt
    · simp only [hInHi, ↓reduceIte] at hlt ⊢
      rw [bo_loadInt4_storeInt1_ne_word (by omega) (by rw [hAddrNat, hBase4]; omega)]
      exact hM.2.2.2.2.2 i hi hlt

/-- **1-step `LBU` from SRAM (`<= std3`)**: loads a single known byte `b` from `dmem` into `rd`
even when the enclosing 32-bit `FSram` word is `FUnk`, preserving `dmem` identically. -/
theorem f_step_lbu_sram_byte (env : MmioEnv 32) {t0 sz : Nat} {x : BitVec 32}
    {avoidP : BitVec 32 → Prop} (pc0 : BitVec 32) (rd rs1 : Reg) (imm : Int64) (b : UInt8)
    {fs : FState} {st : MmioState 32}
    (hDec : boot0FetchDecode pc0 = some (sz, ⟨.LBU rd ⟨rs1, .int64 imm⟩⟩))
    (hAv : avoidP pc0)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : FStateMatches t0 fs st)
    (hPc : fs.pc = pc0.toNat)
    (hBaseLt : fs.regs.get rs1.toFin.val < FUnk)
    (hByte : st.mach.data.dmem.get?
      (BitVec.ofNat 32 ((fs.regs.get rs1.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk)) =
        some b) :
    ∃ st', Boot0StepsAvoids env avoidP 1 st st' ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      FStateMatches t0
        { fs with
          pc := (pc0.toNat + sz) % FUnk
          dt := fs.dt + 1
          regs := fs.regs.set rd.toFin.val b.toNat } st' := by
  let addr := (fs.regs.get rs1.toFin.val + (imm.toBitVec.setWidth 32).toNat) % FUnk
  have hPcEq : st.mach.pc = pc64 pc0 := by rw [hM.2.1, hPc, bo_bv32_ofNat_toNat]
  have hBaseEq : st.mach.data.regs.get rs1 = BitVec.ofNat 32 (fs.regs.get rs1.toFin.val) :=
    hM.2.2.2.1 rs1 hBaseLt
  have hAddrBv : BitVec.ofNat 32 (fs.regs.get rs1.toFin.val) + imm.toBitVec.setWidth 32 =
      BitVec.ofNat 32 addr :=
    (congrArg (BitVec.ofNat 32 (fs.regs.get rs1.toFin.val) + ·) (bo_bv32_ofNat_toNat _)).symm.trans
      (bo_bv32_add_nat hBaseLt (BitVec.isLt _))
  have hLoad1 := bo_loadInt1_of_get? hByte
  have hBV : (BitVec.ofInt 8 (b.toNat : Int)).zeroExtend 32 = BitVec.ofNat 32 b.toNat := by
    apply BitVec.eq_of_toNat_eq
    have hb256 : b.toNat < 256 := b.toBitVec.isLt
    unfold BitVec.zeroExtend
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have hE : ((b.toNat : Int) % ((2 ^ 8 : Nat) : Int)).toNat = b.toNat := by omega
    rw [hE, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]
  let st' : MmioState 32 :=
    { mach := ⟨{ st.mach.data with
        regs := st.mach.data.regs.set rd (BitVec.ofNat 32 b.toNat)
        csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
        pc64 (BitVec.ofNat 32 ((pc0.toNat + sz) % FUnk))⟩
      mmioLog := st.mmioLog
      tick := st.tick + 1 }
  have hStep : Boot0Step env st st' := by
    refine boot0Step_of_eval hPcEq hDec (fun uCause => ?_)
    unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
      MachineData.load MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, st']
    rw [hBaseEq, hAddrBv, show isAligned .W8 (BitVec.ofNat 32 addr) = true from rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [bo_eval_require_access (Or.inl rfl), hLoad1]
    dsimp only [evalEffectsMmio, MemWidth.bytes]
    have hPcNxt : Int64.ofBitVec (BitVec.zeroExtend 64
        (BitVec.setWidth 32 (pc64 pc0).toBitVec + BitVec.ofNat 32 sz)) =
        pc64 (BitVec.ofNat 32 ((pc0.toNat + sz) % FUnk)) := by
      have h1 : BitVec.setWidth 32 (pc64 pc0).toBitVec = pc0 := by
        apply BitVec.eq_of_toNat_eq; unfold pc64 BitVec.zeroExtend; simp
      rw [h1]; unfold pc64; congr 1; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide) : (pc0.toNat + sz) % FUnk < 2 ^ 32)]
      change (pc0.toNat + sz % 2 ^ 32) % 2 ^ 32 = (pc0.toNat + sz) % 2 ^ 32
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hBV, hPcNxt]
  have hSteps : Boot0Steps env 1 st st' := .step hStep (.refl (cfg := bao1xCfg) _)
  have hAv1 : Boot0StepsAvoids env avoidP 1 st st' := by
    refine ⟨hSteps, fun j hj sj hSj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    rw [MmioByteSteps.deterministic hSj (.refl (cfg := bao1xCfg) _)]
    unfold pc32; rw [hPcEq, pc32_pc64]; exact hAv
  refine ⟨st', hAv1, rfl, hInv, nonSramEq_refl _, boot0NoBioMmio_refl _, IrqCsrsEq.refl _,
    Nat.mod_lt _ (by decide), rfl, by dsimp only [st']; rw [hM.2.2.1]; omega, ?_,
    hM.2.2.2.2.1, hM.2.2.2.2.2⟩
  intro r hlt
  rw [fr32_get_set _ rd.toFin.val r.toFin.val b.toNat rd.toFin.isLt r.toFin.isLt] at hlt ⊢
  by_cases h0 : r.toFin.val = 0
  · have hrx : r = .x0 := Reg.toFin_inj.mp (Fin.ext h0); subst hrx
    simp only [h0, ↓reduceIte]; exact regFile_get_x0 _
  · simp only [h0, ↓reduceIte] at hlt ⊢
    by_cases hEq : r.toFin.val = rd.toFin.val
    · have hrx : r = rd := Reg.toFin_inj.mp (Fin.ext hEq); subst hrx
      simp only [↓reduceIte]; dsimp only [st']
      exact regFile_get_set_same _ (fun h => h0 (by subst h; rfl)) _
    · simp only [hEq, ↓reduceIte] at hlt ⊢; dsimp only [st']
      rw [regFile_get_set_of_ne _ (fun h => hEq (by subst h; rfl))]
      exact hM.2.2.2.1 r hlt

/-- **0-step `sramHi` word promotion (`<= std3`)**: promotes 4 known consecutive bytes at aligned
`RX_SRAM_HI_BASE + 4 * wIdx` into a concrete `FSram` word in `FStateMatches`. -/
theorem f_sramHi_word_of_4bytes {t0 wIdx : Nat} {fs : FState} {st : MmioState 32}
    {b0 b1 b2 b3 : UInt8}
    (hM : FStateMatches t0 fs st) (hw : wIdx < 4096)
    (h0 : st.mach.data.dmem.get? (RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * wIdx)) = some b0)
    (h1 : st.mach.data.dmem.get? (RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * wIdx + 1)) = some b1)
    (h2 : st.mach.data.dmem.get? (RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * wIdx + 2)) = some b2)
    (h3 : st.mach.data.dmem.get? (RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * wIdx + 3)) = some b3) :
    FStateMatches t0
      { fs with
        sramHi := fs.sramHi.set 6 wIdx (b0.toNat +
        256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) } st := by
  refine ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1, ?_⟩
  intro i hi hlt
  by_cases hEq : wIdx = i
  · subst hEq; rw [Tree4.get_set_same]
    have hA : ∀ j < 4, RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * wIdx) + BitVec.ofNat 32 j =
        RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * wIdx + j) := by
      intro j hj; apply BitVec.eq_of_toNat_eq
      have hB : RX_SRAM_HI_BASE.toNat = 0x611f_c000 := by decide
      rw [bv32_add_ofNat_toNat (by rw [bv32_add_ofNat_toNat (by omega)]; omega),
          bv32_add_ofNat_toNat (by omega), bv32_add_ofNat_toNat (by omega)]; omega
    exact bo_loadInt4_of_4bytes (by rw [hA 0 (by decide)]; exact h0)
      (by rw [hA 1 (by decide)]; exact h1) (by rw [hA 2 (by decide)]; exact h2)
      (by rw [hA 3 (by decide)]; exact h3)
  · rw [Tree4.get_set_ne 6 _ wIdx i _ (by change wIdx < 4096; exact hw) hi hEq] at hlt ⊢
    exact hM.2.2.2.2.2 i hi hlt

/-- **0-step `sramLo` word promotion (`<= std3`)**: promotes 4 known consecutive bytes at aligned
`RX_SRAM_LO_BASE + 4 * wIdx` into a concrete `FSram` word in `FStateMatches`. -/
theorem f_sramLo_word_of_4bytes {t0 wIdx : Nat} {fs : FState} {st : MmioState 32}
    {b0 b1 b2 b3 : UInt8}
    (hM : FStateMatches t0 fs st) (hw : wIdx < 16384)
    (h0 : st.mach.data.dmem.get? (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * wIdx)) = some b0)
    (h1 : st.mach.data.dmem.get? (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * wIdx + 1)) = some b1)
    (h2 : st.mach.data.dmem.get? (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * wIdx + 2)) = some b2)
    (h3 : st.mach.data.dmem.get? (RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * wIdx + 3)) = some b3) :
    FStateMatches t0
      { fs with
        sramLo := fs.sramLo.set 7 wIdx (b0.toNat +
        256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) } st := by
  refine ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, ?_, hM.2.2.2.2.2⟩
  intro i hi hlt
  by_cases hEq : wIdx = i
  · subst hEq; rw [Tree4.get_set_same]
    have hA : ∀ j < 4, RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * wIdx) + BitVec.ofNat 32 j =
        RX_SRAM_LO_BASE + BitVec.ofNat 32 (4 * wIdx + j) := by
      intro j hj; apply BitVec.eq_of_toNat_eq
      have hB : RX_SRAM_LO_BASE.toNat = 0x6100_0000 := by decide
      rw [bv32_add_ofNat_toNat (by rw [bv32_add_ofNat_toNat (by omega)]; omega),
          bv32_add_ofNat_toNat (by omega), bv32_add_ofNat_toNat (by omega)]; omega
    exact bo_loadInt4_of_4bytes (by rw [hA 0 (by decide)]; exact h0)
      (by rw [hA 1 (by decide)]; exact h1) (by rw [hA 2 (by decide)]; exact h2)
      (by rw [hA 3 (by decide)]; exact h3)
  · rw [Tree4.get_set_ne 7 _ wIdx i _ (by change wIdx < 16384; exact hw) hi hEq] at hlt ⊢
    exact hM.2.2.2.2.1 i hi hlt

/-- **Soundness of `fSc1MemcpyIter` (`694 * k` steps, write-protected over `[pLo, pHi)`, `<=
std3`):**
Collapses all `180` identical iterations (`124,920` steps) of `Sc1Memcpy` in `3` small calls! -/
theorem fSc1MemcpyIter_sound (env : MmioEnv 32) {t0 pLo pHi : Nat} {x : BitVec 32}
    {cache : FCache} {fMmio : Nat → Nat → Nat → Nat} {avoidB : BitVec 32 → Bool}
    (hCache : FCacheValid avoidB cache)
    (hEnv : RxEnvAgrees t0 env (fMmioToRx fMmio))
    (hAv0 : avoidB 0x6001_3eb4#32 = true) (hAv1 : avoidB 0x6001_3eb6#32 = true)
    (hAv2 : avoidB 0x6001_3eba#32 = true) (hAv3 : avoidB 0x6001_3ebc#32 = true)
    (hAv4 : avoidB 0x6001_3ebe#32 = true) :
    ∀ (k : Nat) {s s' : FState} {st : MmioState 32},
      FiveCoreRealMemInv x st.mach.data.dmem →
      FStateMatches t0 s st →
      fSc1MemcpyIter cache x fMmio pLo pHi k s = some s' →
      ∃ st', Boot0StepsAvoids env (fun p => avoidB p = true) (694 * k) st st' ∧
        FiveCoreRealMemInv x st'.mach.data.dmem ∧
        NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        Boot0NoBioMmio st st' ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        FStateMatches t0 s' st' ∧
        (∀ a : BitVec 32, pLo ≤ a.toNat → a.toNat < pHi →
          st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a)
  | 0, s, s', st, hInv, hM, hRun => by
    unfold fSc1MemcpyIter at hRun; injection hRun with hEq; subst hEq
    exact ⟨st, ⟨.refl (cfg := bao1xCfg) _, fun _ hj => by omega⟩, hInv, nonSramEq_refl _,
      boot0NoBioMmio_refl _, IrqCsrsEq.refl _, hM, fun _ _ _ => rfl⟩
  | k + 1, s, s', st, hInv, hM, hRun => by
    unfold fSc1MemcpyIter at hRun; dsimp only at hRun
    split at hRun
    · rename_i hHdr; simp only [Bool.and_eq_true, beq_iff_eq] at hHdr
      split at hRun
      · rename_i hSrc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSrc
        have hDstUnm : ∀ i < 128, realUnmappedAddrB (BitVec.ofNat 32 (0x4002_0400 + 4 * i)) = true ∧
            isBioM0AddrB (BitVec.ofNat 32 (0x4002_0400 + 4 * i)) = false := fun i hi => by
          have hLt : 0x4002_0400 + 4 * i < 2 ^ 32 := by omega
          have hN : (BitVec.ofNat 32 (0x4002_0400 + 4 * i)).toNat = 0x4002_0400 + 4 * i := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
          constructor
          · unfold realUnmappedAddrB; simp [hN]; omega
          · unfold isBioM0AddrB; simp [hN]; omega
        obtain ⟨st1, hB1, hDm1, hInv1, hNs1, hNb1, hIrq1, hM1⟩ :=
          f_memcpy_rom_to_mmio_pres env (avoidP := fun p => avoidB p = true)
            (s.regs.get 12) 0x4002_0400 128 (by decide)
            hSrc.1.1 ⟨hSrc.1.2, hSrc.2⟩ (by decide) (by decide) hDstUnm
            hAv0 hAv1 hAv2 hAv3 hAv4 hInv hM hHdr.1.1 rfl hHdr.1.2 hHdr.2
        cases hG : fRunProt cache x fMmio pLo pHi false 6 54
            { s with
              pc := 0x6001_3ec2, dt := s.dt + 640,
              regs :=
                ((s.regs.set 12 (s.regs.get 12 + 512)).set 31 0x4002_0600).set 15 FUnk } [] with
        | none => rw [hG] at hRun; cases hRun
        | some p2 =>
          rcases p2 with ⟨s2, acc2⟩; rw [hG] at hRun
          obtain ⟨st2, _, _, hB2, hInv2, hNs2, hNb2, hIrq2, hM2, hPres2, _, _, _⟩ :=
            fRunProt_sound env 6 54 hCache hEnv hInv1 hM1 hG
          obtain ⟨st3, hB3, hInv3, hNs3, hNb3, hIrq3, hM3, hPres3⟩ :=
            fSc1MemcpyIter_sound env hCache hEnv hAv0 hAv1 hAv2 hAv3 hAv4 k hInv2 hM2 hRun
          have hB12 := boot0StepsAvoids_trans hB1 hB2
          have hB123 := boot0StepsAvoids_trans hB12 hB3
          rw [show 5 * 128 + 54 + 694 * k = 694 * (k + 1) by omega] at hB123
          refine ⟨st3, hB123, hInv3,
            nonSramEq_trans hNs1 (nonSramEq_trans hNs2 hNs3),
            boot0NoBioMmio_trans_steps hB1.1 (boot0Steps_trans hB2.1 hB3.1) hNb1
              (boot0NoBioMmio_trans_steps hB2.1 hB3.1 hNb2 hNb3),
            hIrq1.trans (hIrq2.trans hIrq3), hM3,
            fun a ha1 ha2 => (hPres3 a ha1 ha2).trans ((hPres2 a ha1 ha2).trans (by rw [hDm1]))⟩
      · cases hRun
    · cases hRun

end -- public section

/-! ## 4. Tier-0 Axiom Hygiene Guard (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.f_step_sb_sram_byte'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms f_step_sb_sram_byte

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.f_step_lbu_sram_byte'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms f_step_lbu_sram_byte

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.fSc1MemcpyIter_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fSc1MemcpyIter_sound

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
