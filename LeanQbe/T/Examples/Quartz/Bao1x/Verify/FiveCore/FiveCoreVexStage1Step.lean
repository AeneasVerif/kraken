/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ProofKit

/-!
# VexRiscv Stage-1 Fetch/Decode, Steppers, & `load_verify` Proof (`FiveCoreVexStage1Step`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreVexStage1Step`)

Strictly Tier-0 (`<= std3`, zero `sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`),
proving end-to-end safety, constructive reachability, and M0 `p_axi_*` hardware pin grounding
of `vexStage1Bytes` (`46` RV32IM instructions + `25` BIO firmware `.rodata` words at
`BOOT1_START = 0x6002_0000`) over the conservative asynchronous AMBA bus (`AmbaBusStep`):

1. **Exact Single-Instruction Fetch/Decode & Steppers (`vexStage1_fetchDecode_at`):**
   Universal fetch/decode & `Kraken.RISCV.stepB` reduction for all `46` instructions in
   `vexStage1Bytes`, plus forward & deterministic backward (`FiveCoreStep`) steppers.
2. **`load_verify` Subroutine Safety (`vexStage1_load_verify_safety`):**
   Under arbitrary `FiveCoreSteps` interleavings, arbitrary power-on `initRams`, arbitrary
   `imemLatch`, and arbitrary `AmbaBusStep` delays/reordering, returning from `load_verify`
   proves every loaded word matches `.rodata`, other cores' IMEMs are untouched, and ZERO
   pending IMEM writes remain in `bus.wq`.
3. **Full End-to-End `vexStage1Bytes` Safety (`fiveCore_vexStage1_safety`,
   `fiveCore_vexStage1_done_correct`):**
   Parameterized over ANY `x : BitVec 32`, ANY arbitrary `initRams`, ANY `initLatch`, ANY
   `initPclkSnap`, and ANY `BioInv` satisfying `BioPipelineContract x BioInv`: every reachable
   state at `VEX_DONE_PC` satisfies `a0 = fiveCoreSpec x`, `memLoadU32 dmem
   FIVE_CORE_RESULT_ADDR (fiveCoreSpec x)`, and `FiveCoreMemLayout dmem x`.
4. **Constructive Reachability (`fiveCore_vexStage1_reaches_done`) & M0 Pin Bridge
   (`fiveCore_vexStage1_m0_pins_bridge`):**
   Given `BioProgressWitness x`, constructs an explicit `FiveCoreSteps` run from
   `VEX_STAGE1_ENTRY_PC` to `VEX_DONE_PC` for arbitrary `x`, `initRams`, `imemLatch`, and
   `pclkSnap`; proves all `29` touched BIO M0 addresses satisfy `InM0Addr`, 4-byte alignment,
   and `ValidRiscvWriteLane _ 0xF#4`, and bridges directly to `SocStepView` `qCramAxiSoc`
   `p_axi_*` write/read round-trips.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

/-! ## 0. Public Interface & Specification Predicates (`BioPipelineContract`) -/

@[expose] public section

/-- All 4 BIO IMEMs contain the exact `25` words of `bioProg0..3Words` starting at word `0`. -/
def ImemsLoadedWithFiveCoreProgs (imems : Vec4 Imem) : Prop :=
  ∀ (cid : CoreId) (i : Nat) (hi : i < (bioProgWords cid).length),
    (imems.get cid).readWord (BitVec.ofNat 10 i) = (bioProgWords cid)[i]

/-- Post-`finishRestart` 4-IMEM-loaded, all-enabled BIO state handed from `vexStage1Bytes`
Phase 2/3 into the 4-core cooperative BIO pipeline (`BioPipelineContract.init_ok`). -/
def BioLoadedReadyState (bio : BioSystem) : Prop :=
  bio.coreEnabled = Vec4.replicate true ∧
  bio.cores = Vec4.replicate ({} : BioCoreState).reset ∧
  bio.shared.fifos = Vec4.replicate {} ∧
  bio.shared.eventBits = 0#24 ∧
  bio.shared.fifoEvents = {} ∧
  bio.shared.extMem = {} ∧
  bio.shared.filter = {} ∧
  bio.shared.irqCfg = {} ∧
  bio.shared.gpio.out = 0#32 ∧
  bio.shared.gpio.dir = 0#32 ∧
  bio.shared.gpio.outSnapped = 0#32 ∧
  bio.shared.gpio.dirSnapped = 0#32 ∧
  bio.shared.gpio.outInvert = 0#32 ∧
  bio.shared.gpio.oeInvert = 0#32 ∧
  bio.shared.gpio.inInvert = 0#32 ∧
  bio.shared.gpio.snapOut = false ∧
  bio.shared.gpio.snapIn = false ∧
  ImemsLoadedWithFiveCoreProgs bio.shared.imems

/-- Non-host BIO event allowed when all cores are out of reset (`coreStep`/`quantumTick`/
`pinChange`, excluding `dmaReqSet` and `host`). Defined without pattern matching to avoid
public `.eq_def` bloat. -/
def IsActiveEnvBioEvent (ev : BioEvent) : Prop :=
  ∃ b : AmbaBusState, IsEnvBioEvent b ev

/-- Abstract 4-core BIO pipeline contract parameterized cleanly over any `BioInv : Bool →
BioSystem → Prop` (zero import dependency on Wave 2A; Wave 3A instantiates directly with
`FiveCoreBioInv`). -/
structure BioPipelineContract (x : BitVec 32) (BioInv : Bool → BioSystem → Prop) : Prop where
  /-- Holds for every post-reset 4-IMEM-loaded all-enabled `BioSystem` (`seeded = false`). -/
  init_ok : ∀ bio, BioLoadedReadyState bio → BioInv false bio
  /-- Preserved by every non-host BIO environment step (both pre-seed and post-seed). -/
  env_preserved : ∀ seeded bio ev, BioInv seeded bio → IsActiveEnvBioEvent ev →
    BioInv seeded (stepSystem bio ev).1
  /-- Before host pushes seed `x`, DONE (`event[0]`) is low and FIFO 0 is empty. -/
  pre_seed_no_done : ∀ bio, BioInv false bio →
    bio.shared.eventBits.getLsbD 0 = false ∧
    (bio.shared.fifos.get ⟨0, by decide⟩).entries.length = 0
  /-- Host pushing seed `x` into FIFO 0 transitions `BioInv false` to `BioInv true`. -/
  push_seed : ∀ bio, BioInv false bio →
    BioInv true (applyHostAction bio (.pushFifo ⟨0, by decide⟩ x))
  /-- Once seeded and DONE (`event[0] = 1`), FIFO 0 holds `[fiveCoreSpec x]` and
      `hostPeekFifo bio 0 = fiveCoreSpec x` (preserving `lastRead` latched by Core 0). -/
  done_implies_result : ∀ bio, BioInv true bio →
    bio.shared.eventBits.getLsbD 0 = true →
    (bio.shared.fifos.get ⟨0, by decide⟩).entries = [fiveCoreSpec x] ∧
    hostPeekFifo bio ⟨0, by decide⟩ = fiveCoreSpec x
  /-- Once seeded and DONE (`event[0] = 1`), DONE stays asserted across non-host BIO steps. -/
  done_mono : ∀ bio ev, BioInv true bio → IsActiveEnvBioEvent ev →
    bio.shared.eventBits.getLsbD 0 = true →
    (stepSystem bio ev).1.shared.eventBits.getLsbD 0 = true

/-- Abstract BIO liveness/progress witness consumed by constructive reachability
(`fiveCore_vexStage1_reaches_done`; supplied directly by Wave 2A). -/
structure BioProgressWitness (x : BitVec 32) : Prop where
  /-- From any `BioLoadedReadyState bio1`, non-host BIO traces `evsReady` and `evsDone` reach
      Core 0 READY (`event[1] = 1`, FIFO 0 writable) and, after host pushes `x`, Core 3 DONE
      (`event[0] = 1`, FIFO 0 entries `[fiveCoreSpec x]`). -/
  pipeline_runs : ∀ bio1, BioLoadedReadyState bio1 →
    ∃ (evsReady evsDone : List BioEvent),
      (∀ ev ∈ evsReady, IsActiveEnvBioEvent ev) ∧
      (∀ ev ∈ evsDone, IsActiveEnvBioEvent ev) ∧
      let bio2 := runTrace bio1 evsReady
      bio2.shared.eventBits.getLsbD 1 = true ∧
      (bio2.shared.fifos.get ⟨0, by decide⟩).writable = true ∧
      let bio3 := applyHostAction bio2 (.pushFifo ⟨0, by decide⟩ x)
      let bio4 := runTrace bio3 evsDone
      bio4.shared.eventBits.getLsbD 0 = true ∧
      (bio4.shared.fifos.get ⟨0, by decide⟩).entries = [fiveCoreSpec x]

/-- Multi-step `FiveCoreSteps` restricted to steps executed before arriving at `retPc`
(subroutine execution trace stopping at first return to `ra = retPc`). -/
inductive LoadVerifyRun (env : MmioEnv 32) (retPc : BitVec 32) :
    FiveCoreState → FiveCoreState → Prop where
  | refl (st : FiveCoreState) : LoadVerifyRun env retPc st st
  | step {s0 s1 s2 : FiveCoreState}
      (hNotRet : s0.1.mach.pc ≠ pc64 retPc)
      (hStep   : FiveCoreStep env s0 s1)
      (hRest   : LoadVerifyRun env retPc s1 s2) :
      LoadVerifyRun env retPc s0 s2

/-- Complete list of all `29` physical BIO M0 addresses touched by `vexStage1Bytes`:
`4` main-bank SFRs (`CTRL`, `TXF0`, `RXF0`, `EVENT_STATUS`) plus all `25` BIO IMEM words. -/
def vexStage1BioM0Addrs : List (BitVec 32) :=
  [HW_BIO_SFR_CTRL, HW_BIO_SFR_TXF0, HW_BIO_SFR_RXF0, HW_BIO_SFR_EVENT_STATUS] ++
  ((List.range 7).map fun i => imemWordAddr ⟨0, by decide⟩ (BitVec.ofNat 10 i)) ++
  ((List.range 4).map fun i => imemWordAddr ⟨1, by decide⟩ (BitVec.ofNat 10 i)) ++
  ((List.range 6).map fun i => imemWordAddr ⟨2, by decide⟩ (BitVec.ofNat 10 i)) ++
  ((List.range 8).map fun i => imemWordAddr ⟨3, by decide⟩ (BitVec.ofNat 10 i))

/-- PC of Stage-1 code instruction index `i` (`0 ≤ i < 47`) inside `vexStage1Bytes`
(`VEX_STAGE1_CODE_PC = 0x6002_0300`, right after the `768`-byte `SignatureInFlash` header). -/
def vexStage1Pc (i : Nat) : BitVec 32 :=
  VEX_STAGE1_CODE_PC + BitVec.ofNat 32 (4 * i)

end

/-! ## 1. Exact Fetch-Decode & Single-Instruction Steppers on `vexStage1Bytes` -/

private theorem pc64_toUInt64_toNat_local (a : BitVec 32) :
    (pc64 a).toUInt64.toNat = a.toNat := by
  unfold pc64
  change ((Int64.ofBitVec (a.zeroExtend 64)).toBitVec).toNat = a.toNat
  rw [Int64.toBitVec_ofBitVec]
  change (a.setWidth 64).toNat = a.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide))

public theorem vexStage1Pc_toNat (i : Nat) (hi : i < 47) :
    (vexStage1Pc i).toNat = VEX_STAGE1_CODE_PC.toNat + 4 * i := by
  unfold vexStage1Pc
  have hB : VEX_STAGE1_CODE_PC.toNat = 0x6002_0300 := by decide
  exact bv32_add_ofNat_toNat (by omega)

private theorem readU32LE_eq_kraken (ba : ByteArray) (off : Nat) :
    FiveCore.readU32LE ba off = Kraken.RISCV.readU32LE ba off := by
  have hByte : ∀ k : Nat,
      (if h : off + k < ba.size then (ba.get (off + k) h).toBitVec else 0#8) =
      (Kraken.RISCV.byteAt ba (off + k)).toBitVec := fun k => by
    unfold Kraken.RISCV.byteAt
    split <;> rfl
  unfold FiveCore.readU32LE Kraken.RISCV.readU32LE
  dsimp only
  rw [hByte 3, hByte 2, hByte 1, hByte 0]
  rfl

private theorem vexStage1CodeWords_len : vexStage1CodeWords.length = 47 := rfl
public theorem vexStage1ExpectedInstrs_len : vexStage1ExpectedInstrs.length = 47 := rfl

private theorem vexStage1Words_getElem_code (i : Nat) (hi : i < 47) :
    vexStage1Words[192 + i]'(by
      have h := vexStage1_partition_and_rodata_exact.2.2.1; omega) =
    vexStage1CodeWords[i]'(by rw [vexStage1CodeWords_len]; exact hi) := by
  unfold vexStage1Words
  have hHdr : vexStage1SigHeaderWords.length = 192 := vexStage1SigHeaderWords_length
  have hHC : 192 + i < (vexStage1SigHeaderWords ++ vexStage1CodeWords).length := by
    rw [List.length_append, hHdr, vexStage1CodeWords_len]; omega
  rw [List.getElem_append_left hHC, List.getElem_append_right (by omega)]
  simp [hHdr]

private theorem vexStage1_decode32_at (i : Nat) (hi : i < 47) :
    decode32 .RV32 (vexStage1CodeWords[i]'(by rw [vexStage1CodeWords_len]; exact hi)) =
      some (vexStage1ExpectedInstrs[i]'(by rw [vexStage1ExpectedInstrs_len]; exact hi)) := by
  have hAll : ∀ j : Fin 47,
      decode32 .RV32 (vexStage1CodeWords[j.val]'(by rw [vexStage1CodeWords_len]; exact j.isLt)) =
      some (vexStage1ExpectedInstrs[j.val]'(by rw [vexStage1ExpectedInstrs_len]; exact j.isLt)) :=
    by decide
  exact hAll ⟨i, hi⟩

/-- **Exact Entry Trampoline Fetch-Decode (`0x6002_0000: jal x0, +0x300`):**
Word `0` of the `768`-byte `SignatureInFlash` header at `BOOT1_START = 0x6002_0000` decodes to
`jal x0, +0x300` jumping directly to `VEX_STAGE1_CODE_PC = 0x6002_0300`. -/
public theorem vexStage1_fetchDecode_trampoline :
    pcInImage BOOT1_START vexStage1Bytes.size (pc64 VEX_STAGE1_ENTRY_PC) ∧
    fetchDecode bao1xCfg vexStage1Bytes BOOT1_START (pc64 VEX_STAGE1_ENTRY_PC) =
      some (4, ⟨.JAL .x0 (.int64 0x300)⟩) := by
  have hSz : vexStage1Bytes.size = 1056 := vexStage1_partition_and_rodata_exact.2.2.2.1
  have hB : BOOT1_START.toNat = 0x6002_0000 := by decide
  have hPcNat : (pc64 VEX_STAGE1_ENTRY_PC).toUInt64.toNat = BOOT1_START.toNat := by
    rw [pc64_toUInt64_toNat_local]; rfl
  have hIn : pcInImage BOOT1_START vexStage1Bytes.size (pc64 VEX_STAGE1_ENTRY_PC) := by
    unfold pcInImage; rw [hPcNat, hSz]; omega
  have hAl : (pc64 VEX_STAGE1_ENTRY_PC).toUInt64.toNat % bao1xCfg.ialign = 0 := by
    rw [hPcNat, hB]; decide
  have hSub : (pc64 VEX_STAGE1_ENTRY_PC).toUInt64.toNat - BOOT1_START.toNat = 0 := by
    rw [hPcNat]; omega
  have h4 : (pc64 VEX_STAGE1_ENTRY_PC).toUInt64.toNat - BOOT1_START.toNat + 4 ≤
      vexStage1Bytes.size := by rw [hSub, hSz]; omega
  have hWord : Kraken.RISCV.readU32LE vexStage1Bytes
      ((pc64 VEX_STAGE1_ENTRY_PC).toUInt64.toNat - BOOT1_START.toNat) = 0x3000_006f#32 := by
    rw [hSub, ← readU32LE_eq_kraken]; exact vexStage1_sigHeader_valid.1
  have hDec : decode32 bao1xCfg.xlen
      (Kraken.RISCV.readU32LE vexStage1Bytes
        ((pc64 VEX_STAGE1_ENTRY_PC).toUInt64.toNat - BOOT1_START.toNat)) =
      some ⟨.JAL .x0 (.int64 0x300)⟩ := by
    rw [hWord]; decide
  exact ⟨hIn, fetchDecode_of_fetch32 hIn hAl h4 hDec⟩

/-- **Universal Fetch-Decode Theorem for All `47` Stage-1 Code Instructions in `vexStage1Bytes`:**
Every instruction index `i < 47` at `vexStage1Pc i = VEX_STAGE1_CODE_PC + 4*i` (`0x6002_0300 + 4*i`)
lies inside `vexStage1Bytes` and decodes via
`Kraken.RISCV.fetchDecode bao1xCfg vexStage1Bytes BOOT1_START` to
`some (4, vexStage1ExpectedInstrs[i])`. -/
public theorem vexStage1_fetchDecode_at (i : Nat) (hi : i < 47) :
    pcInImage BOOT1_START vexStage1Bytes.size (pc64 (vexStage1Pc i)) ∧
    fetchDecode bao1xCfg vexStage1Bytes BOOT1_START (pc64 (vexStage1Pc i)) =
      some (4, vexStage1ExpectedInstrs[i]'(by rw [vexStage1ExpectedInstrs_len]; exact hi)) := by
  have hSz : vexStage1Bytes.size = 1056 := vexStage1_partition_and_rodata_exact.2.2.2.1
  have hB : BOOT1_START.toNat = 0x6002_0000 := by decide
  have hC : VEX_STAGE1_CODE_PC.toNat = 0x6002_0300 := by decide
  have hPcNat : (pc64 (vexStage1Pc i)).toUInt64.toNat = BOOT1_START.toNat + 4 * (192 + i) := by
    rw [pc64_toUInt64_toNat_local, vexStage1Pc_toNat i hi]; omega
  have hIn : pcInImage BOOT1_START vexStage1Bytes.size (pc64 (vexStage1Pc i)) := by
    unfold pcInImage; rw [hPcNat, hSz]; omega
  have hAl : (pc64 (vexStage1Pc i)).toUInt64.toNat % bao1xCfg.ialign = 0 := by
    rw [hPcNat]; change (BOOT1_START.toNat + 4 * (192 + i)) % 2 = 0; omega
  have hSub : (pc64 (vexStage1Pc i)).toUInt64.toNat - BOOT1_START.toNat = 4 * (192 + i) := by
    rw [hPcNat]; omega
  have h4 : (pc64 (vexStage1Pc i)).toUInt64.toNat - BOOT1_START.toNat + 4 ≤
      vexStage1Bytes.size := by
    rw [hSub, hSz]; omega
  have hWord : Kraken.RISCV.readU32LE vexStage1Bytes
      ((pc64 (vexStage1Pc i)).toUInt64.toNat - BOOT1_START.toNat) =
      vexStage1CodeWords[i]'(by rw [vexStage1CodeWords_len]; exact hi) := by
    rw [hSub, ← readU32LE_eq_kraken]
    have hW := vexStage1_partition_and_rodata_exact.2.2.2.2.1 (192 + i)
      (by have := vexStage1_partition_and_rodata_exact.2.2.1; omega)
    rw [hW, vexStage1Words_getElem_code i hi]
  have hDec : decode32 bao1xCfg.xlen
      (Kraken.RISCV.readU32LE vexStage1Bytes
        ((pc64 (vexStage1Pc i)).toUInt64.toNat - BOOT1_START.toNat)) =
      some (vexStage1ExpectedInstrs[i]'(by rw [vexStage1ExpectedInstrs_len]; exact hi)) := by
    rw [hWord]; exact vexStage1_decode32_at i hi
  exact ⟨hIn, fetchDecode_of_fetch32 hIn hAl h4 hDec⟩

private theorem stepB_of_fetchDecode_local (cfg : Config) (img : ByteArray)
    (baseAddr : BitVec cfg.bits) {st : MachineState cfg.bits} {sz : Nat} {ins : Instr}
    (hDec : fetchDecode cfg img baseAddr st.pc = some (sz, ins)) :
    stepB cfg img baseAddr st .done = execDecoded cfg st sz ins .done := by
  unfold fetchDecode at hDec
  unfold stepB
  dsimp only at hDec ⊢
  split at hDec
  · rename_i hIn; simp only [hIn, ↓reduceIte]
    split at hDec
    · rename_i hAl; simp only [hAl, ↓reduceIte]
      split at hDec
      · rename_i h2; simp only [h2, ↓reduceIte]
        split at hDec
        · rename_i h32; simp only [h32, ↓reduceIte]
          split at hDec
          · rename_i h4; simp only [h4, ↓reduceIte]
            cases hExt : cfg.hasExt32 <;> simp only [hExt] at hDec ⊢
            · cases hd : decode32 cfg.xlen
                  (Kraken.RISCV.readU32LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) with
              | none => rw [hd] at hDec; cases hDec
              | some ins' =>
                rw [hd] at hDec; injection hDec with hp; injection hp with hsz hi
                subst hsz; subst hi; rfl
            · cases hd : decode32With cfg
                  (Kraken.RISCV.readU32LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) with
              | none => rw [hd] at hDec; cases hDec
              | some ins' =>
                rw [hd] at hDec; injection hDec with hp; injection hp with hsz hi
                subst hsz; subst hi; rfl
          · cases hDec
        · rename_i h16; simp only [h16]
          split at hDec
          · rename_i hC; simp only [hC, ↓reduceIte]
            cases hd : decode16 cfg.xlen
                (Kraken.RISCV.readU16LE img (st.pc.toUInt64.toNat - baseAddr.toNat)) with
            | none => rw [hd] at hDec; cases hDec
            | some ins' =>
              rw [hd] at hDec; injection hDec with hp; injection hp with hsz hi
              subst hsz; subst hi; rfl
          · cases hDec
      · cases hDec
    · cases hDec
  · cases hDec

/-- Exact `Kraken.RISCV.stepB` reduction at the entry trampoline `0x6002_0000`. -/
public theorem vexStage1_stepB_trampoline (d : MachineData 32) :
    stepB bao1xCfg vexStage1Bytes BOOT1_START ⟨d, pc64 VEX_STAGE1_ENTRY_PC⟩ .done =
      execDecoded bao1xCfg ⟨d, pc64 VEX_STAGE1_ENTRY_PC⟩ 4 ⟨.JAL .x0 (.int64 0x300)⟩ .done :=
  stepB_of_fetchDecode_local bao1xCfg vexStage1Bytes BOOT1_START vexStage1_fetchDecode_trampoline.2

/-- Exact `Kraken.RISCV.stepB` reduction at every instruction index `i < 47` of `vexStage1Bytes`. -/
public theorem vexStage1_stepB_at (i : Nat) (hi : i < 47) (d : MachineData 32) :
    stepB bao1xCfg vexStage1Bytes BOOT1_START ⟨d, pc64 (vexStage1Pc i)⟩ .done =
      execDecoded bao1xCfg ⟨d, pc64 (vexStage1Pc i)⟩ 4
        (vexStage1ExpectedInstrs[i]'(by rw [vexStage1ExpectedInstrs_len]; exact hi)) .done :=
  stepB_of_fetchDecode_local bao1xCfg vexStage1Bytes BOOT1_START (vexStage1_fetchDecode_at i hi).2

/-- Entry trampoline PC `0x6002_0000` is strictly outside `bao1x-boot0.img` ROM. -/
public theorem vexStage1_trampoline_not_in_boot0 :
    ¬ pcInImage BOOT0_START bao1xBoot0Bytes.size (pc64 VEX_STAGE1_ENTRY_PC) := by
  intro hIn
  have hDisj := vexStage1_partition_and_rodata_exact.1
  have hSz : bao1xBoot0Bytes.size = bao1xBoot0Size := bao1xBoot0Bytes_size
  have hPcNat : (pc64 VEX_STAGE1_ENTRY_PC).toUInt64.toNat = BOOT1_START.toNat := by
    rw [pc64_toUInt64_toNat_local]; rfl
  unfold pcInImage at hIn; rw [hSz, hPcNat] at hIn; omega

/-- Single-step execution of the `SignatureInFlash` entry trampoline `0x6002_0000: jal x0, +0x300`
landing directly at `VEX_STAGE1_CODE_PC = 0x6002_0300` (`vexStage1Pc 0`). -/
public theorem stage1Step_trampoline {env : MmioEnv 32} {st : MmioState 32}
    (hPc : st.mach.pc = pc64 VEX_STAGE1_ENTRY_PC) :
    MmioByteStep bao1xCfg vexStage1Bytes BOOT1_START env st
      (mkNextState env st st.mach.data.regs st.mach.data.dmem VEX_STAGE1_CODE_PC st.mmioLog) := by
  refine ⟨by rw [hPc]; exact vexStage1_fetchDecode_trampoline.1, ?_⟩
  dsimp only
  rw [hPc, vexStage1_stepB_trampoline]
  unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget MachineData.setReg
  dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg]
  have hTgt : VEX_STAGE1_ENTRY_PC + (0x300 : Int64).toBitVec.setWidth 32 =
      VEX_STAGE1_CODE_PC := by decide
  have hAl : VEX_STAGE1_CODE_PC.toNat % 2 = 0 := by decide
  rw [pc32_pc64, pc64_add_int64_setWidth32, hTgt]
  simp only [hAl, ↓reduceIte, pc64, regFile_set_x0]
  rfl

/-- Every instruction PC inside `vexStage1Bytes` is strictly outside `bao1x-boot0.img` ROM, so
`FiveCoreStep.vexBoot0` can NEVER fire during Stage-1 execution. -/
public theorem vexStage1_not_in_boot0 (i : Nat) (hi : i < 47) :
    ¬ pcInImage BOOT0_START bao1xBoot0Bytes.size (pc64 (vexStage1Pc i)) := by
  intro hIn
  have hDisj := vexStage1_partition_and_rodata_exact.1
  have hSz : bao1xBoot0Bytes.size = bao1xBoot0Size := bao1xBoot0Bytes_size
  have hC : VEX_STAGE1_CODE_PC.toNat = BOOT1_START.toNat + 0x300 := by decide
  have hPcNat : (pc64 (vexStage1Pc i)).toUInt64.toNat = BOOT1_START.toNat + 0x300 + 4 * i := by
    rw [pc64_toUInt64_toNat_local, vexStage1Pc_toNat i hi, hC]
  unfold pcInImage at hIn
  rw [hSz, hPcNat] at hIn
  omega

private theorem stage1Step_of_eval {env : MmioEnv 32} {st : MmioState 32}
    {i : Nat} (hi : i < 47) {ins : Instr}
    (hIns : vexStage1ExpectedInstrs[i]'(by rw [vexStage1ExpectedInstrs_len]; exact hi) = ins)
    {mach' : MachineState 32} {log' : List (MmioEvent 32)}
    (hPc : st.mach.pc = pc64 (vexStage1Pc i))
    (hEval : ∀ uCause, evalEffectsMmio bao1xCfg.priv env
      ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
       pc64 (vexStage1Pc i)⟩ st.tick st.mmioLog
      (execDecoded bao1xCfg
        ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
         pc64 (vexStage1Pc i)⟩ 4 ins .done) uCause = some (mach', log')) :
    MmioByteStep bao1xCfg vexStage1Bytes BOOT1_START env st
      { mach := mach', mmioLog := log', tick := st.tick + 1 } := by
  refine ⟨by rw [hPc]; exact (vexStage1_fetchDecode_at i hi).1, ?_⟩
  dsimp only
  rw [hPc, vexStage1_stepB_at i hi, hIns, hEval]

/-! ### Generic Single-Instruction Forward Steppers on `vexStage1Bytes` -/

public theorem stage1Step_lui {env : MmioEnv 32} {st : MmioState 32}
    {i : Nat} (hi : i < 47) {rd : Reg} {imm : Int64}
    (hPc : st.mach.pc = pc64 (vexStage1Pc i))
    (hIns : vexStage1ExpectedInstrs[i]'(by rw [vexStage1ExpectedInstrs_len]; exact hi) =
      ⟨.LUI rd (.int64 imm)⟩) :
    MmioByteStep bao1xCfg vexStage1Bytes BOOT1_START env st
      (mkNextState env st
        (st.mach.data.regs.set rd ((imm.toBitVec.setWidth 32) <<< 12))
        st.mach.data.dmem (vexStage1Pc i + 4#32) st.mmioLog) :=
  stage1Step_of_eval hi hIns hPc (fun _ => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
    rw [bv32_signExtend_self, pc64_add_nat])

public theorem stage1Step_addi {env : MmioEnv 32} {st : MmioState 32}
    {i : Nat} (hi : i < 47) {rd rs1 : Reg} {imm : Int64}
    (hPc : st.mach.pc = pc64 (vexStage1Pc i))
    (hIns : vexStage1ExpectedInstrs[i]'(by rw [vexStage1ExpectedInstrs_len]; exact hi) =
      ⟨.ADDI rd rs1 (.int64 imm)⟩) :
    MmioByteStep bao1xCfg vexStage1Bytes BOOT1_START env st
      (mkNextState env st
        (st.mach.data.regs.set rd (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32))
        st.mach.data.dmem (vexStage1Pc i + 4#32) st.mmioLog) :=
  stage1Step_of_eval hi hIns hPc (fun _ => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
    rw [pc64_add_nat])

public theorem stage1Step_andi {env : MmioEnv 32} {st : MmioState 32}
    {i : Nat} (hi : i < 47) {rd rs1 : Reg} {imm : Int64}
    (hPc : st.mach.pc = pc64 (vexStage1Pc i))
    (hIns : vexStage1ExpectedInstrs[i]'(by rw [vexStage1ExpectedInstrs_len]; exact hi) =
      ⟨.ANDI rd rs1 (.int64 imm)⟩) :
    MmioByteStep bao1xCfg vexStage1Bytes BOOT1_START env st
      (mkNextState env st
        (st.mach.data.regs.set rd (st.mach.data.regs.get rs1 &&& imm.toBitVec.setWidth 32))
        st.mach.data.dmem (vexStage1Pc i + 4#32) st.mmioLog) :=
  stage1Step_of_eval hi hIns hPc (fun _ => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
    rw [pc64_add_nat])

public theorem stage1Step_br {env : MmioEnv 32} {st : MmioState 32}
    {i : Nat} (hi : i < 47) (k : BrKind) {r1 r2 : Reg} {imm : Int64}
    (hPc : st.mach.pc = pc64 (vexStage1Pc i))
    (hIns : vexStage1ExpectedInstrs[i]'(by rw [vexStage1ExpectedInstrs_len]; exact hi) =
      ⟨k.toOp r1 r2 imm⟩)
    (hAl : k.eval (st.mach.data.regs.get r1) (st.mach.data.regs.get r2) = true →
      (vexStage1Pc i + imm.toBitVec.setWidth 32).toNat % 2 = 0) :
    MmioByteStep bao1xCfg vexStage1Bytes BOOT1_START env st
      (mkNextState env st st.mach.data.regs st.mach.data.dmem
        (if k.eval (st.mach.data.regs.get r1) (st.mach.data.regs.get r2)
         then vexStage1Pc i + imm.toBitVec.setWidth 32
         else vexStage1Pc i + 4#32) st.mmioLog) :=
  stage1Step_of_eval hi hIns hPc (fun _ => by
    cases k <;> (
      dsimp only [BrKind.eval] at hAl
      unfold BrKind.toOp BrKind.eval execDecoded Instr.interp Operation.interp
        ConstExpr.evalBranchTarget
      dsimp only [evalEffectsMmio, Config.bits, Config.ialign, bao1xCfg]
      split
      · rename_i hT; rw [pc64_add_int64]; simp only [hAl hT, ↓reduceIte, evalEffectsMmio, pc64]
      · simp only [evalEffectsMmio, pc64_add_nat]))

public theorem stage1Step_jal {env : MmioEnv 32} {st : MmioState 32}
    {i : Nat} (hi : i < 47) {rd : Reg} {imm : Int64}
    (hPc : st.mach.pc = pc64 (vexStage1Pc i))
    (hIns : vexStage1ExpectedInstrs[i]'(by rw [vexStage1ExpectedInstrs_len]; exact hi) =
      ⟨.JAL rd (.int64 imm)⟩)
    (hAl : (vexStage1Pc i + imm.toBitVec.setWidth 32).toNat % 2 = 0) :
    MmioByteStep bao1xCfg vexStage1Bytes BOOT1_START env st
      (mkNextState env st
        (st.mach.data.regs.set rd (vexStage1Pc i + 4#32))
        st.mach.data.dmem (vexStage1Pc i + imm.toBitVec.setWidth 32) st.mmioLog) :=
  stage1Step_of_eval hi hIns hPc (fun _ => by
    unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg]
    rw [pc64_add_nat, pc32_pc64, pc64_add_int64_setWidth32]; simp only [hAl, ↓reduceIte]; rfl)

public theorem stage1Step_jalr {env : MmioEnv 32} {st : MmioState 32}
    {i : Nat} (hi : i < 47) {rd rs1 : Reg} {imm : Int64} {v1 : BitVec 32}
    (hPc : st.mach.pc = pc64 (vexStage1Pc i))
    (hIns : vexStage1ExpectedInstrs[i]'(by rw [vexStage1ExpectedInstrs_len]; exact hi) =
      ⟨.JALR rd rs1 (.int64 imm)⟩)
    (h1 : st.mach.data.regs.get rs1 = v1)
    (hAl : ((v1 + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat % 2 = 0) :
    MmioByteStep bao1xCfg vexStage1Bytes BOOT1_START env st
      (mkNextState env st
        (st.mach.data.regs.set rd (vexStage1Pc i + 4#32))
        st.mach.data.dmem ((v1 + imm.toBitVec.setWidth 32) &&& ~~~1#32) st.mmioLog) :=
  stage1Step_of_eval hi hIns hPc (fun _ => by
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    have hTgt : (Int64.ofBitVec
        (((v1 + imm.toBitVec.setWidth 32) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 =
        (v1 + imm.toBitVec.setWidth 32) &&& ~~~1#32 := pc32_pc64 _
    have hLnk : (Int64.ofBitVec ((vexStage1Pc i + 4#32).zeroExtend 64)).toBitVec.setWidth 32 =
        vexStage1Pc i + 4#32 := pc32_pc64 _
    simp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Config.ialign, Xlen.bits,
      bao1xCfg, h1, pc32_pc64, hTgt, hLnk, hAl, ↓reduceIte]; rfl)

public theorem stage1Step_mem_lw {env : MmioEnv 32} {st : MmioState 32}
    {i : Nat} (hi : i < 47) {rd breg : Reg} {imm : Int64} {addr val : BitVec 32}
    (hPc : st.mach.pc = pc64 (vexStage1Pc i))
    (hIns : vexStage1ExpectedInstrs[i]'(by rw [vexStage1ExpectedInstrs_len]; exact hi) =
      ⟨.LW rd { base := breg, offset := .int64 imm }⟩)
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hAl : isAligned .W32 addr = true)
    (hLoad : Mem.loadInt st.mach.data.dmem addr 4 = some (val.toNat : Int)) :
    MmioByteStep bao1xCfg vexStage1Bytes BOOT1_START env st
      (mkNextState env st (st.mach.data.regs.set rd val) st.mach.data.dmem
        (vexStage1Pc i + 4#32) st.mmioLog) :=
  stage1Step_of_eval hi hIns hPc (fun _ => by
    unfold execDecoded Instr.interp Operation.interp MachineData.load MachineData.setReg
      MemExpr.eval
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
      MemWidth.bytes]
    simp only [hAddr, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [require_access_evalMmio _ _ _ _ _ .require_read_access (fun _ _ => rfl), hLoad]
    dsimp only [evalEffectsMmio]
    rw [pc64_add_nat, bv32_ofInt_natCast, bv32_signExtend_self])

public theorem stage1Step_mem_sw {env : MmioEnv 32} {st : MmioState 32}
    {i : Nat} (hi : i < 47) {rs2 breg : Reg} {imm : Int64} {addr : BitVec 32} {r0 : Int}
    (hPc : st.mach.pc = pc64 (vexStage1Pc i))
    (hIns : vexStage1ExpectedInstrs[i]'(by rw [vexStage1ExpectedInstrs_len]; exact hi) =
      ⟨.SW rs2 { base := breg, offset := .int64 imm }⟩)
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hAl : isAligned .W32 addr = true)
    (hLoad : Mem.loadInt st.mach.data.dmem addr 4 = some r0) :
    MmioByteStep bao1xCfg vexStage1Bytes BOOT1_START env st
      (mkNextState env st st.mach.data.regs
        (Mem.storeInt st.mach.data.dmem addr 4 (st.mach.data.regs.get rs2).toInt)
        (vexStage1Pc i + 4#32) st.mmioLog) :=
  stage1Step_of_eval hi hIns hPc (fun _ => by
    unfold execDecoded Instr.interp Operation.interp MachineData.store MemExpr.eval
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
      MemWidth.bytes]
    simp only [hAddr, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [require_access_evalMmio _ _ _ _ _ .require_write_access (fun _ _ => rfl), hLoad]
    dsimp only [evalEffectsMmio]; rw [pc64_add_nat, bv32_setWidth_self])

public theorem stage1Step_mmio_lw {env : MmioEnv 32} {st : MmioState 32}
    {i : Nat} (hi : i < 47) {rd breg : Reg} {imm : Int64} {addr : BitVec 32}
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 (vexStage1Pc i))
    (hIns : vexStage1ExpectedInstrs[i]'(by rw [vexStage1ExpectedInstrs_len]; exact hi) =
      ⟨.LW rd { base := breg, offset := .int64 imm }⟩)
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hAl : isAligned .W32 addr = true)
    (hBio : IsBioM0Addr addr) :
    let rv := env.mmioRead st.tick addr 32
    MmioByteStep bao1xCfg vexStage1Bytes BOOT1_START env st
      (mkNextState env st (st.mach.data.regs.set rd rv) st.mach.data.dmem
        (vexStage1Pc i + 4#32) (.read addr rv 32 :: st.mmioLog)) :=
  stage1Step_of_eval hi hIns hPc (fun _ => by
    have hNone := hLayout.1 addr (Or.inl (bioM0Addr_in_m0 addr hBio).1) 4 (by decide)
    unfold execDecoded Instr.interp Operation.interp MachineData.load MachineData.setReg
      MemExpr.eval
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
      MemWidth.bytes]
    simp only [hAddr, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [require_access_evalMmio _ _ _ _ _ .require_read_access (fun _ _ => rfl), hNone]
    dsimp only [evalEffectsMmio, MemWidth.bits, BitVec.ofBytes, BitVec.toBytes]
    rw [pc64_add_nat, bv32_zeroExtend_self, BitVec.ofInt_ofBytes_toBytes 32 4 rfl,
      bv32_signExtend_self])

public theorem stage1Step_mmio_sw {env : MmioEnv 32} {st : MmioState 32}
    {i : Nat} (hi : i < 47) {rs2 breg : Reg} {imm : Int64} {addr : BitVec 32}
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 (vexStage1Pc i))
    (hIns : vexStage1ExpectedInstrs[i]'(by rw [vexStage1ExpectedInstrs_len]; exact hi) =
      ⟨.SW rs2 { base := breg, offset := .int64 imm }⟩)
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hAl : isAligned .W32 addr = true)
    (hBio : IsBioM0Addr addr) :
    let wv := st.mach.data.regs.get rs2
    MmioByteStep bao1xCfg vexStage1Bytes BOOT1_START env st
      (mkNextState env st st.mach.data.regs st.mach.data.dmem
        (vexStage1Pc i + 4#32) (.write addr wv 32 :: st.mmioLog)) :=
  stage1Step_of_eval hi hIns hPc (fun _ => by
    have hNone := hLayout.1 addr (Or.inl (bioM0Addr_in_m0 addr hBio).1) 4 (by decide)
    unfold execDecoded Instr.interp Operation.interp MachineData.store MemExpr.eval
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg,
      MemWidth.bytes]
    simp only [hAddr, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [require_access_evalMmio _ _ _ _ _ .require_write_access (fun _ _ => rfl), hNone]
    dsimp only [evalEffectsMmio, MemWidth.bits, BitVec.ofBytes, BitVec.toBytes]
    rw [pc64_add_nat, bv32_setWidth_self, Int.toBytes_length,
      BitVec.ofInt_ofBytes_toBytes 32 4 rfl])

/-! ### Generic `FiveCoreStep` Inversion Lemmas (Deterministic Backward Elimination) -/

private theorem list_append_self_nil {α : Type} {pfx l : List α} (h : l = pfx ++ l) :
    pfx = [] := by
  have hLen := congrArg List.length h
  rw [List.length_append] at hLen
  exact List.eq_nil_of_length_eq_zero (by omega)

private theorem list_cons_eq_append_self {α : Type} {x : α} {pfx l : List α}
    (h : x :: l = pfx ++ l) : pfx = [x] := by
  have hLen := congrArg List.length h
  rw [List.length_cons, List.length_append] at hLen
  match pfx with
  | [] => simp at hLen
  | [y] =>
    simp only [List.singleton_append, List.cons.injEq] at h
    exact congrArg (fun z => [z]) h.1.symm
  | _ :: _ :: _ => simp at hLen; omega

private theorem sync_nil_eq {s s' : AmbaBusState × BioSystem}
    (h : SyncMmioEventsToBus [] s s') : s' = s := by
  cases h; rfl

private theorem sync_single_bioWrite {addr val : BitVec 32} {s s' : AmbaBusState × BioSystem}
    (hBio : IsBioM0Addr addr) (hAl : (addr &&& 3#32) = 0#32)
    (h : SyncMmioEventsToBus [.write addr val 32] s s') :
    AmbaBusStep s (.store { addr := addr, data := val, strb := 0xF#4 }) s' := by
  cases h with
  | nonBio hNot _ => exact absurd hBio hNot
  | bioWrite _ hStep hRest =>
    have hEq := sync_nil_eq hRest
    have hStrb : strbOfBits addr 32 = 0xF#4 := by
      unfold strbOfBits; simp [hAl]
    rw [hStrb] at hStep
    rw [hEq]
    exact hStep

private theorem sync_single_bioRead {addr val : BitVec 32} {s s' : AmbaBusState × BioSystem}
    (hBio : IsBioM0Addr addr)
    (h : SyncMmioEventsToBus [.read addr val 32] s s') :
    AmbaBusStep s (.load addr 32 val true) s' := by
  cases h with
  | nonBio hNot _ => exact absurd hBio hNot
  | bioRead _ hStep hRest =>
    have hEq := sync_nil_eq hRest
    rw [hEq]
    exact hStep

/-- Deterministic elimination of any `FiveCoreStep` from the Stage-1 entry trampoline
`0x6002_0000`: either a silent `.busTau` or the exact `jal x0, +0x300` jump to `0x6002_0300`. -/
public theorem fiveCoreStep_elim_trampoline {env : MmioEnv 32}
    {vex vex' : MmioState 32} {bus bus' : AmbaBusState} {bio bio' : BioSystem}
    (hPc : vex.mach.pc = pc64 VEX_STAGE1_ENTRY_PC)
    (hStep : FiveCoreStep env (vex, bus, bio) (vex', bus', bio')) :
    (vex' = vex ∧ AmbaBusStep (bus, bio) .tau (bus', bio')) ∨
    (vex'.mach.pc = pc64 VEX_STAGE1_CODE_PC ∧ vex'.mach.data.regs = vex.mach.data.regs ∧
     vex'.mach.data.dmem = vex.mach.data.dmem ∧ vex'.mmioLog = vex.mmioLog ∧
     bus' = bus ∧ bio' = bio) := by
  cases hStep with
  | busTau hBus => exact Or.inl ⟨rfl, hBus⟩
  | vexBoot0 _ hBoot _ _ =>
    exact absurd (by rw [← hPc]; exact hBoot.1) vexStage1_trampoline_not_in_boot0
  | vexStage1 _ hSt1 hLog hSync =>
    have hEq := MmioByteStep.deterministic hSt1 (stage1Step_trampoline hPc)
    subst hEq
    dsimp only [mkNextState] at hLog
    have hpfx : _ = [] := list_append_self_nil hLog
    rw [hpfx] at hSync
    have hBusEq := sync_nil_eq hSync
    injection hBusEq with hB hBio
    exact Or.inr ⟨rfl, rfl, rfl, rfl, hB, hBio⟩

public theorem fiveCoreStep_elim_noMmio {env : MmioEnv 32}
    {vex vex' : MmioState 32} {bus bus' : AmbaBusState} {bio bio' : BioSystem}
    {i : Nat} (hi : i < 47)
    (hPc : vex.mach.pc = pc64 (vexStage1Pc i))
    {regs' : RegFile 32} {dmem' : Mem 32} {pc' : BitVec 32}
    (hFwd : ∀ envStep : MmioEnv 32,
      MmioByteStep bao1xCfg vexStage1Bytes BOOT1_START envStep vex
        (mkNextState envStep vex regs' dmem' pc' vex.mmioLog))
    (hStep : FiveCoreStep env (vex, bus, bio) (vex', bus', bio')) :
    (vex' = vex ∧ AmbaBusStep (bus, bio) .tau (bus', bio')) ∨
    (vex'.mach.pc = pc64 pc' ∧ vex'.mach.data.regs = regs' ∧
     vex'.mach.data.dmem = dmem' ∧ vex'.mmioLog = vex.mmioLog ∧
     bus' = bus ∧ bio' = bio) := by
  cases hStep with
  | busTau hBus => exact Or.inl ⟨rfl, hBus⟩
  | vexBoot0 _ hBoot _ _ =>
    exact absurd (by rw [← hPc]; exact hBoot.1) (vexStage1_not_in_boot0 i hi)
  | vexStage1 _ hSt1 hLog hSync =>
    have hEq := MmioByteStep.deterministic hSt1 (hFwd _)
    subst hEq
    dsimp only [mkNextState] at hLog
    have hpfx : _ = [] := list_append_self_nil hLog
    rw [hpfx] at hSync
    have hBusEq := sync_nil_eq hSync
    injection hBusEq with hB hBio
    exact Or.inr ⟨rfl, rfl, rfl, rfl, hB, hBio⟩

public theorem fiveCoreStep_elim_bioRead {env : MmioEnv 32}
    {vex vex' : MmioState 32} {bus bus' : AmbaBusState} {bio bio' : BioSystem}
    {i : Nat} (hi : i < 47)
    (hPc : vex.mach.pc = pc64 (vexStage1Pc i))
    {rd : Reg} {addr : BitVec 32} (hBio : IsBioM0Addr addr)
    (hFwd : ∀ envStep : MmioEnv 32,
      let rv := envStep.mmioRead vex.tick addr 32
      MmioByteStep bao1xCfg vexStage1Bytes BOOT1_START envStep vex
        (mkNextState envStep vex (vex.mach.data.regs.set rd rv) vex.mach.data.dmem
          (vexStage1Pc i + 4#32) (.read addr rv 32 :: vex.mmioLog)))
    (hStep : FiveCoreStep env (vex, bus, bio) (vex', bus', bio')) :
    (vex' = vex ∧ AmbaBusStep (bus, bio) .tau (bus', bio')) ∨
    (∃ rv : BitVec 32,
      vex'.mach.pc = pc64 (vexStage1Pc i + 4#32) ∧
      vex'.mach.data.regs = vex.mach.data.regs.set rd rv ∧
      vex'.mach.data.dmem = vex.mach.data.dmem ∧
      vex'.mmioLog = .read addr rv 32 :: vex.mmioLog ∧
      AmbaBusStep (bus, bio) (.load addr 32 rv true) (bus', bio')) := by
  cases hStep with
  | busTau hBus => exact Or.inl ⟨rfl, hBus⟩
  | vexBoot0 _ hBoot _ _ =>
    exact absurd (by rw [← hPc]; exact hBoot.1) (vexStage1_not_in_boot0 i hi)
  | vexStage1 _ hSt1 hLog hSync =>
    have hEq := MmioByteStep.deterministic hSt1 (hFwd _)
    subst hEq
    dsimp only [mkNextState] at hLog
    have hpfx := list_cons_eq_append_self hLog
    rw [hpfx] at hSync
    exact Or.inr ⟨_, rfl, rfl, rfl, rfl, sync_single_bioRead hBio hSync⟩

public theorem fiveCoreStep_elim_bioWrite {env : MmioEnv 32}
    {vex vex' : MmioState 32} {bus bus' : AmbaBusState} {bio bio' : BioSystem}
    {i : Nat} (hi : i < 47)
    (hPc : vex.mach.pc = pc64 (vexStage1Pc i))
    {addr wv : BitVec 32} (hBio : IsBioM0Addr addr) (hAl : (addr &&& 3#32) = 0#32)
    (hFwd : ∀ envStep : MmioEnv 32,
      MmioByteStep bao1xCfg vexStage1Bytes BOOT1_START envStep vex
        (mkNextState envStep vex vex.mach.data.regs vex.mach.data.dmem
          (vexStage1Pc i + 4#32) (.write addr wv 32 :: vex.mmioLog)))
    (hStep : FiveCoreStep env (vex, bus, bio) (vex', bus', bio')) :
    (vex' = vex ∧ AmbaBusStep (bus, bio) .tau (bus', bio')) ∨
    (vex'.mach.pc = pc64 (vexStage1Pc i + 4#32) ∧
     vex'.mach.data.regs = vex.mach.data.regs ∧
     vex'.mach.data.dmem = vex.mach.data.dmem ∧
     vex'.mmioLog = .write addr wv 32 :: vex.mmioLog ∧
     AmbaBusStep (bus, bio) (.store { addr := addr, data := wv, strb := 0xF#4 }) (bus', bio')) := by
  cases hStep with
  | busTau hBus => exact Or.inl ⟨rfl, hBus⟩
  | vexBoot0 _ hBoot _ _ =>
    exact absurd (by rw [← hPc]; exact hBoot.1) (vexStage1_not_in_boot0 i hi)
  | vexStage1 _ hSt1 hLog hSync =>
    have hEq := MmioByteStep.deterministic hSt1 (hFwd _)
    subst hEq
    dsimp only [mkNextState] at hLog
    have hpfx := list_cons_eq_append_self hLog
    rw [hpfx] at hSync
    exact Or.inr ⟨rfl, rfl, rfl, rfl, sync_single_bioWrite hBio hAl hSync⟩

/-! ## 2. `load_verify` Subroutine Safety & Exact Verification (`vexStage1_load_verify_safety`) -/

@[expose] public def wCtrl0 : BusOp :=
  .write { addr := HW_BIO_SFR_CTRL, data := 0#32, strb := 0xF#4 }

@[expose] public def OnlyCtrl0Wq (wq : List (Nat × BusOp)) : Prop :=
  ∀ e ∈ wq, e.2 = wCtrl0

@[expose] public def DonePrefix (cid : CoreId) (words : List (BitVec 32)) (k : Nat)
    (bio : BioSystem) : Prop :=
  ∀ (j : Nat) (hj : j < k) (hw : j < words.length),
    (bio.shared.imems.get cid).readWord (BitVec.ofNat 10 j) = words[j]

private theorem imemWordAddr_toNat_eq (cid : CoreId) (word : BitVec 10) :
    (imemWordAddr cid word).toNat = 0x5012_5000 + 0x1000 * cid.val + 4 * word.toNat := by
  unfold imemWordAddr HW_BIO_IMEM_BASE
  have hc := cid.isLt; have hw := word.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
    BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  have hm : word.toNat % 2 ^ 32 = word.toNat := Nat.mod_eq_of_lt (by omega)
  rw [hm]; omega

private theorem imemWordAddr_eq_base_add (cid : CoreId) {k : Nat} (hk : k < 1024) :
    imemWordAddr cid (BitVec.ofNat 10 k) = HW_BIO_IMEM_BASE cid + BitVec.ofNat 32 (4 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [imemWordAddr_toNat_eq]
  unfold HW_BIO_IMEM_BASE
  have hc := cid.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem imemWordAddr_add4 (cid : CoreId) {k : Nat} (hk : k < 1024) :
    imemWordAddr cid (BitVec.ofNat 10 k) + 4#32 =
      HW_BIO_IMEM_BASE cid + BitVec.ofNat 32 (4 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, imemWordAddr_toNat_eq]
  unfold HW_BIO_IMEM_BASE
  have hc := cid.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem isAligned_w32_of_and3 {a : BitVec 32} (h : (a &&& 3#32) = 0#32) :
    isAligned .W32 a = true := by
  apply isAligned_w32_of_mod4
  have hNat := congrArg BitVec.toNat h
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at hNat
  have hAnd : a.toNat &&& 3 = a.toNat % 4 := by
    rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [show (3 : Nat) % 2 ^ 32 = 3 from rfl, hAnd] at hNat
  exact hNat

private theorem bv32_and_not3_of_aligned {a : BitVec 32} (h : (a &&& 3#32) = 0#32) :
    (a &&& ~~~3#32) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases h01 : i < 2
  · have hz := congrArg (fun x => x.getLsbD i) h
    have h3 : (3#32).getLsbD i = true := by
      match i, h01 with | 0, _ | 1, _ => decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, h3, Bool.and_true] at hz
    rw [hz, h3]; rfl
  · have h3 : (3#32).getLsbD i = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hp : 4 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ i); omega
      have hd : 3 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      simp [show 3 % 2 ^ 32 = 3 from rfl, hd]
    simp only [hi, decide_true, h3, Bool.not_false, Bool.and_true]

private theorem imemWordAddr_ne_sfrCtrl_local (cid : CoreId) (word : BitVec 10) :
    (HW_BIO_SFR_CTRL &&& ~~~3#32) ≠ (imemWordAddr cid word &&& ~~~3#32) := by
  have hAl := (imemWordAddr_props cid word).2.1
  rw [bv32_and_not3_of_aligned hAl]
  intro hEq
  have h1 : (HW_BIO_SFR_CTRL &&& ~~~3#32).toNat = 0x5012_4000 := by decide
  have h2 := imemWordAddr_toNat_eq cid word
  have hNat := congrArg BitVec.toNat hEq
  omega

private theorem isWriteToAddr_imem_self (cid : CoreId) (word : BitVec 10) (n : Nat)
    (d : BitVec 32) :
    isWriteToAddr (imemWordAddr cid word)
      (n, .write { addr := imemWordAddr cid word, data := d, strb := 0xF#4 }) = true := by
  simp [isWriteToAddr]

private theorem isWriteToAddr_imem_wCtrl0 (cid : CoreId) (word : BitVec 10) (n : Nat) :
    isWriteToAddr (imemWordAddr cid word) (n, wCtrl0) = false := by
  unfold isWriteToAddr wCtrl0
  exact beq_false_of_ne (imemWordAddr_ne_sfrCtrl_local cid word)

private theorem onlyCtrl0Wq_countP_imem {wq : List (Nat × BusOp)} (h : OnlyCtrl0Wq wq)
    (cid : CoreId) (word : BitVec 10) :
    wq.countP (isWriteToAddr (imemWordAddr cid word)) = 0 := by
  rw [List.countP_eq_zero]
  intro e he
  rcases e with ⟨n, op⟩
  have hOp : op = wCtrl0 := h (n, op) he
  subst hOp
  rw [isWriteToAddr_imem_wCtrl0]
  decide

private theorem onlyCtrl0Wq_of_countP_zero {wq : List (Nat × BusOp)}
    {cid : CoreId} {word : BitVec 10} {target : BitVec 32}
    (hMem : ∀ e ∈ wq,
      e.2 = .write { addr := imemWordAddr cid word, data := target, strb := 0xF#4 } ∨
      e.2 = wCtrl0)
    (hZero : wq.countP (isWriteToAddr (imemWordAddr cid word)) = 0) :
    OnlyCtrl0Wq wq := by
  intro e he
  have hF := List.countP_eq_zero.mp hZero e he
  rcases hMem e he with hIm | hC
  · exfalso
    rcases e with ⟨n, op⟩
    dsimp only at hIm; subst hIm
    exact hF (isWriteToAddr_imem_self cid word n target)
  · exact hC

public theorem hostReadEvents_zero_of_reset {bio : BioSystem}
    (hEv : bio.shared.eventBits = 0#24) (hFe : bio.shared.fifoEvents = {}) :
    hostReadEvents bio = 0#32 := by
  unfold hostReadEvents BioSharedState.aggregatedEvents evalFifoEventBits
  rw [hEv, hFe]
  dsimp only
  simp only [BitVec.getLsbD_zero, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rfl

public theorem hostReadEvents_getLsbD_lt24 (bio : BioSystem) {i : Nat} (hi : i < 24) :
    (hostReadEvents bio).getLsbD i = bio.shared.eventBits.getLsbD i := by
  unfold hostReadEvents BioSharedState.aggregatedEvents
  rw [BitVec.getLsbD_append]
  simp [hi]

public theorem mem_of_mem_eraseIdx_local {α : Type} :
    ∀ (l : List α) (i : Nat) (x : α), x ∈ l.eraseIdx i → x ∈ l
  | [], _, _, hx => hx
  | _ :: xs, 0, _, hx => List.mem_cons_of_mem _ hx
  | y :: xs, i + 1, x, hx => by
    simp only [List.eraseIdx_cons_succ, List.mem_cons] at hx ⊢
    rcases hx with rfl | hmem
    · exact Or.inl rfl
    · exact Or.inr (mem_of_mem_eraseIdx_local xs i x hmem)

private theorem countP_eraseIdx_of_true_local {α : Type} (p : α → Bool) :
    ∀ (l : List α) (i : Nat) (hi : i < l.length),
      p l[i] = true → (l.eraseIdx i).countP p + 1 = l.countP p
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, _, hp => by
    simp only [List.eraseIdx_cons_zero, List.countP_cons]; have hx : p x = true := hp; simp [hx]
  | x :: xs, i + 1, hi, hp => by
    have ih := countP_eraseIdx_of_true_local p xs i (Nat.lt_of_succ_lt_succ hi) hp
    simp only [List.eraseIdx_cons_succ, List.countP_cons]; cases p x <;> simp <;> omega

private theorem countP_eraseIdx_of_false_local {α : Type} (p : α → Bool) :
    ∀ (l : List α) (i : Nat) (hi : i < l.length),
      p l[i] = false → (l.eraseIdx i).countP p = l.countP p
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, _, hp => by
    simp only [List.eraseIdx_cons_zero, List.countP_cons]; have hx : p x = false := hp; simp [hx]
  | x :: xs, i + 1, hi, hp => by
    have ih := countP_eraseIdx_of_false_local p xs i (Nat.lt_of_succ_lt_succ hi) hp
    simp only [List.eraseIdx_cons_succ, List.countP_cons, ih]

/-- Shared static frame of `BioSystem` preserved by every non-host BIO step and `SFR_CTRL := 0`
while all 4 BIO cores are disabled. -/
@[expose] public def BioDisabledFrame (bio0 bio : BioSystem) : Prop :=
  (∀ c : CoreId, bio.coreEnabled.get c = false) ∧
  bio.cores = bio0.cores ∧
  bio.shared.fifos = bio0.shared.fifos ∧
  bio.shared.eventBits = bio0.shared.eventBits ∧
  bio.shared.fifoEvents = bio0.shared.fifoEvents ∧
  bio.shared.extMem = bio0.shared.extMem ∧
  bio.shared.filter = bio0.shared.filter ∧
  bio.shared.irqCfg = bio0.shared.irqCfg ∧
  bio.shared.gpio.out = bio0.shared.gpio.out ∧
  bio.shared.gpio.dir = bio0.shared.gpio.dir ∧
  bio.shared.gpio.outInvert = bio0.shared.gpio.outInvert ∧
  bio.shared.gpio.oeInvert = bio0.shared.gpio.oeInvert ∧
  bio.shared.gpio.inInvert = bio0.shared.gpio.inInvert ∧
  bio.shared.gpio.snapOut = bio0.shared.gpio.snapOut ∧
  bio.shared.gpio.snapIn = bio0.shared.gpio.snapIn ∧
  (bio0.shared.gpio.snapOut = false →
    bio.shared.gpio.outSnapped = bio0.shared.gpio.outSnapped ∧
    bio.shared.gpio.dirSnapped = bio0.shared.gpio.dirSnapped)

public theorem bioDisabledFrame_refl {bio0 : BioSystem}
    (hDis : ∀ c : CoreId, bio0.coreEnabled.get c = false) :
    BioDisabledFrame bio0 bio0 :=
  ⟨hDis, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ => ⟨rfl, rfl⟩⟩

private theorem releaseQuantumCore_disabled (sys : BioSystem) (mask : BitVec 4)
    (clkCounts : Vec4 (BitVec 30)) (c : CoreId)
    (hDis : ∀ j : CoreId, sys.coreEnabled.get j = false) :
    let s' := releaseQuantumCore sys mask clkCounts c
    s'.coreEnabled = sys.coreEnabled ∧ s'.cores = sys.cores ∧ s'.shared = sys.shared := by
  unfold releaseQuantumCore
  cases hm : mask.getLsbD c.val
  · simp
  · simp [hDis c]

public theorem bioStep_disabled_preserves {b : AmbaBusState} {bio0 bio : BioSystem}
    {ev : BioEvent} (hFrame : BioDisabledFrame bio0 bio) (hEnv : IsEnvBioEvent b ev) :
    let bio' := (stepSystem bio ev).1
    BioDisabledFrame bio0 bio' ∧ bio'.shared.imems = bio.shared.imems := by
  rcases hFrame with ⟨hDis, hC, hF, hEv, hFe, hExt, hFlt, hIrq,
    hGo, hGd, hGoi, hGoei, hGii, hGso, hGsi, hGsn⟩
  cases ev with
  | coreStep cid clk =>
    have hSys : (stepSystem bio (.coreStep cid clk)).1 = bio := by simp [stepSystem, hDis cid]
    rw [hSys]
    exact ⟨⟨hDis, hC, hF, hEv, hFe, hExt, hFlt, hIrq,
      hGo, hGd, hGoi, hGoei, hGii, hGso, hGsi, hGsn⟩, rfl⟩
  | quantumTick mask clkCounts =>
    let g' := updateGpioSnap bio.shared.gpio mask
    let s0 : BioSystem := { bio with shared := { bio.shared with gpio := g' } }
    have hAll0 : ∀ j, s0.coreEnabled.get j = false := hDis
    have r0 := releaseQuantumCore_disabled s0 mask clkCounts ⟨0, by decide⟩ hAll0
    have r1 := releaseQuantumCore_disabled _ mask clkCounts ⟨1, by decide⟩
      (fun j => by rw [r0.1]; exact hAll0 j)
    have r2 := releaseQuantumCore_disabled _ mask clkCounts ⟨2, by decide⟩
      (fun j => by rw [r1.1, r0.1]; exact hAll0 j)
    have r3 := releaseQuantumCore_disabled _ mask clkCounts ⟨3, by decide⟩
      (fun j => by rw [r2.1, r1.1, r0.1]; exact hAll0 j)
    have hEnEq : (stepSystem bio (.quantumTick mask clkCounts)).1.coreEnabled = bio.coreEnabled :=
      r3.1.trans (r2.1.trans (r1.1.trans r0.1))
    have hCorEq : (stepSystem bio (.quantumTick mask clkCounts)).1.cores = bio.cores :=
      r3.2.1.trans (r2.2.1.trans (r1.2.1.trans r0.2.1))
    have hShEq : (stepSystem bio (.quantumTick mask clkCounts)).1.shared = s0.shared :=
      r3.2.2.trans (r2.2.2.trans (r1.2.2.trans r0.2.2))
    have hGpioEq : g'.out = bio.shared.gpio.out ∧ g'.dir = bio.shared.gpio.dir ∧
        g'.outInvert = bio.shared.gpio.outInvert ∧ g'.oeInvert = bio.shared.gpio.oeInvert ∧
        g'.inInvert = bio.shared.gpio.inInvert ∧ g'.snapOut = bio.shared.gpio.snapOut ∧
        g'.snapIn = bio.shared.gpio.snapIn ∧
        (bio.shared.gpio.snapOut = false →
          g'.outSnapped = bio.shared.gpio.outSnapped ∧
          g'.dirSnapped = bio.shared.gpio.dirSnapped) := by
      unfold g' updateGpioSnap
      dsimp only
      by_cases h1 : (bio.shared.gpio.snapOut && mask.getLsbD bio.shared.gpio.snapOutWhich.val) =
          true
      · rw [ite_eq_left h1]
        by_cases h2 : mask.getLsbD bio.shared.gpio.snapInWhich.val = true
        · rw [ite_eq_left h2]
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hFls => ?_⟩
          simp [hFls] at h1
        · rw [ite_eq_right h2]
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hFls => ?_⟩
          simp [hFls] at h1
      · rw [ite_eq_right h1]
        by_cases h2 : mask.getLsbD bio.shared.gpio.snapInWhich.val = true
        · rw [ite_eq_left h2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
        · rw [ite_eq_right h2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
    refine ⟨⟨fun c => by rw [hEnEq]; exact hDis c, by rw [hCorEq]; exact hC,
      by rw [hShEq]; exact hF, by rw [hShEq]; exact hEv, by rw [hShEq]; exact hFe,
      by rw [hShEq]; exact hExt, by rw [hShEq]; exact hFlt, by rw [hShEq]; exact hIrq,
      by rw [hShEq]; exact hGpioEq.1.trans hGo,
      by rw [hShEq]; exact hGpioEq.2.1.trans hGd,
      by rw [hShEq]; exact hGpioEq.2.2.1.trans hGoi,
      by rw [hShEq]; exact hGpioEq.2.2.2.1.trans hGoei,
      by rw [hShEq]; exact hGpioEq.2.2.2.2.1.trans hGii,
      by rw [hShEq]; exact hGpioEq.2.2.2.2.2.1.trans hGso,
      by rw [hShEq]; exact hGpioEq.2.2.2.2.2.2.1.trans hGsi,
      fun hSn => by
        rw [hShEq]
        have hCur := hGso.trans hSn
        have hp := hGpioEq.2.2.2.2.2.2.2 hCur
        exact ⟨hp.1.trans (hGsn hSn).1, hp.2.trans (hGsn hSn).2⟩⟩,
      by rw [hShEq]⟩
  | pinChange rawPins =>
    exact ⟨⟨hDis, hC, hF, hEv, hFe, hExt, hFlt, hIrq,
      hGo, hGd, hGoi, hGoei, hGii, hGso, hGsi, hGsn⟩, rfl⟩
  | dmaReqSet _ | host _ => exact False.elim hEnv

public theorem applyHostAction_ctrl0_preserves {bio0 bio : BioSystem}
    (hFrame : BioDisabledFrame bio0 bio) :
    let bio' := applyHostAction bio (.setCoreCtrl 0#4 0#4)
    BioDisabledFrame bio0 bio' ∧ bio'.shared.imems = bio.shared.imems := by
  rcases hFrame with ⟨_, hC, hF, hEv, hFe, hExt, hFlt, hIrq,
    hGo, hGd, hGoi, hGoei, hGii, hGso, hGsi, hGsn⟩
  have hEn' : ∀ c : CoreId, (applyHostAction bio (.setCoreCtrl 0#4 0#4)).coreEnabled.get c =
      false := fun ⟨n, hn⟩ => by match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  have hCorEq : (applyHostAction bio (.setCoreCtrl 0#4 0#4)).cores = bio.cores := by
    cases h : bio.cores; simp [applyHostAction, Vec4.get, h]
  have hFifEq : (applyHostAction bio (.setCoreCtrl 0#4 0#4)).shared.fifos = bio.shared.fifos := by
    cases h : bio.shared.fifos; simp [applyHostAction, Vec4.get, h]
  exact ⟨⟨hEn', hCorEq.trans hC, hFifEq.trans hF, hEv, hFe, hExt, hFlt, hIrq,
    hGo, hGd, hGoi, hGoei, hGii, hGso, hGsi, hGsn⟩, rfl⟩

public theorem onlyCtrl0_tau_step {b0 b1 : AmbaBusState} {bio0 bio bio1 : BioSystem}
    (hFrame : BioDisabledFrame bio0 bio)
    (hRst : b0.restartActive = 0#4) (hTaint : b0.cfgTainted = false) (hWq : OnlyCtrl0Wq b0.wq)
    (hStep : AmbaBusStep (b0, bio) .tau (b1, bio1)) :
    BioDisabledFrame bio0 bio1 ∧
    b1.restartActive = 0#4 ∧
    b1.cfgTainted = false ∧
    OnlyCtrl0Wq b1.wq ∧
    b1.imemLatch = b0.imemLatch ∧
    bio1.shared.imems = bio.shared.imems ∧
    (bio0.shared.eventBits = 0#24 ∧ bio0.shared.fifoEvents = {} ∧
      (b0.pclkSnap.eventStatus &&& 3#32) = 0#32 →
      (b1.pclkSnap.eventStatus &&& 3#32) = 0#32) := by
  cases hStep with
  | applyRestartReset _ _ mask hNz hSub =>
    exact False.elim (applyRestartReset_absurd_of_zero hNz (hRst ▸ hSub))
  | finishRestart _ _ hAct => exact absurd hRst hAct
  | refreshPclkSnap _ _ snap' hSnap =>
    have hRel := hSnap.resolve_left (by simp [hTaint])
    refine ⟨hFrame, hRst, hTaint, hWq, rfl, rfl, fun ⟨hEv0, hFe0, _⟩ => ?_⟩
    have hFe := hFrame.2.2.2.2.1.trans hFe0
    have hZ := hostReadEvents_zero_of_reset (hFrame.2.2.2.1.trans hEv0) hFe
    rw [hRel.2.2.2 hFe, hZ]; rfl
  | bioStep _ _ ev hEnv =>
    have hEnv' := hEnv.resolve_left (by simp [hTaint])
    have ⟨hF', hIm'⟩ := bioStep_disabled_preserves hFrame hEnv'
    exact ⟨hF', hRst, hTaint, hWq, rfl, hIm', fun h => h.2.2⟩
  | commitOp _ _ _ i imemLatch' restartActive' _ hSem =>
    have hMem := hWq b0.wq[i] (List.getElem_mem i.isLt)
    have hWq' : OnlyCtrl0Wq (b0.wq.eraseIdx i.val) :=
      fun e he => hWq e (mem_of_mem_eraseIdx_local b0.wq i.val e he)
    have hMod : isModeledBusOp (b0.wq[i]).2 = true := by rw [hMem]; decide
    have hTaint' : (b0.cfgTainted || !isModeledBusOp (b0.wq[i]).2) = false := by
      rw [hTaint, hMod]; rfl
    unfold CommitOpSem at hSem
    rw [hMem] at hSem
    unfold wCtrl0 at hSem
    have hAl : (HW_BIO_SFR_CTRL &&& 3#32) = 0#32 := by decide
    have hDec : decodeBioWriteAddr HW_BIO_SFR_CTRL 0#32 = some (.setCoreCtrl 0#4 0#4) := rfl
    have hE15 : ((0#4 : BitVec 4) &&& ~~~0#4) = 0#4 := rfl
    simp only [hTaint, Bool.false_eq_true, hAl, hDec, hRst, hE15, and_self, ↓reduceIte] at hSem
    rcases hSem with ⟨hBio1, hL', hR'⟩
    subst hBio1
    have ⟨hF', hIm'⟩ := applyHostAction_ctrl0_preserves hFrame
    exact ⟨hF', hR', hTaint', hWq', hL', hIm', fun h => h.2.2⟩

private theorem imemVerify_tau_step {cid : CoreId} {words : List (BitVec 32)}
    {k : Nat} (hk : k < words.length) (hLen : words.length ≤ 1024)
    {old : BitVec 32} {b0 b1 : AmbaBusState} {bio0 bio bio1 : BioSystem}
    (hFrame : BioDisabledFrame bio0 bio)
    (hOther : ∀ c' : CoreId, c' ≠ cid → bio.shared.imems.get c' = bio0.shared.imems.get c')
    (hDone : DonePrefix cid words k bio)
    (hInv : ImemVerifyPhaseInv cid (BitVec.ofNat 10 k) old words[k] b0 bio)
    (hStep : AmbaBusStep (b0, bio) .tau (b1, bio1)) :
    BioDisabledFrame bio0 bio1 ∧
    (∀ c' : CoreId, c' ≠ cid → bio1.shared.imems.get c' = bio0.shared.imems.get c') ∧
    DonePrefix cid words k bio1 ∧
    ImemVerifyPhaseInv cid (BitVec.ofNat 10 k) old words[k] b1 bio1 ∧
    (b1.wq.countP (isWriteToAddr (imemWordAddr cid (BitVec.ofNat 10 k))) = 1 →
      b0.wq.countP (isWriteToAddr (imemWordAddr cid (BitVec.ofNat 10 k))) = 1 ∧
      b1.imemLatch = b0.imemLatch) ∧
    (b0.wq.countP (isWriteToAddr (imemWordAddr cid (BitVec.ofNat 10 k))) = 0 →
      b1.wq.countP (isWriteToAddr (imemWordAddr cid (BitVec.ofNat 10 k))) = 0 ∧
      (bio1.shared.imems.get cid).readWord (BitVec.ofNat 10 k) = words[k]) ∧
    (bio0.shared.eventBits = 0#24 ∧ bio0.shared.fifoEvents = {} ∧
      (b0.pclkSnap.eventStatus &&& 3#32) = 0#32 →
      (b1.pclkSnap.eventStatus &&& 3#32) = 0#32) := by
  rcases hInv with ⟨hDis, hRst, hTaint, hWq, hState⟩
  cases hStep with
  | applyRestartReset _ _ mask hNz hSub =>
    exact False.elim (applyRestartReset_absurd_of_zero hNz (hRst ▸ hSub))
  | finishRestart _ _ hAct => exact absurd hRst hAct
  | refreshPclkSnap _ _ snap' hSnap =>
    have hRel := hSnap.resolve_left (by simp [hTaint])
    refine ⟨hFrame, hOther, hDone, ⟨hDis, hRst, hTaint, hWq, hState⟩,
      fun h1 => ⟨h1, rfl⟩,
      fun h0 => ⟨h0, by
        rcases hState with ⟨_, hT⟩ | ⟨h1, _⟩
        · exact hT
        · omega⟩,
      fun ⟨hEv0, hFe0, _⟩ => ?_⟩
    have hFe := hFrame.2.2.2.2.1.trans hFe0
    have hZ := hostReadEvents_zero_of_reset (hFrame.2.2.2.1.trans hEv0) hFe
    rw [hRel.2.2.2 hFe, hZ]; rfl
  | bioStep _ _ ev hEnv =>
    have hEnv' := hEnv.resolve_left (by simp [hTaint])
    have ⟨hF', hIm'⟩ := bioStep_disabled_preserves hFrame hEnv'
    refine ⟨hF', fun c' hc' => by rw [hIm']; exact hOther c' hc',
      fun j hj hw => by rw [hIm']; exact hDone j hj hw,
      ⟨hF'.1, hRst, hTaint, hWq, by rw [hIm']; exact hState⟩,
      fun h1 => ⟨h1, rfl⟩,
      fun h0 => ⟨h0, by
        rw [hIm']
        rcases hState with ⟨_, hT⟩ | ⟨h1, _⟩
        · exact hT
        · omega⟩,
      fun h => h.2.2⟩
  | commitOp _ _ _ i imemLatch' restartActive' _ hSem =>
    have hEntry := hWq b0.wq[i] (List.getElem_mem i.isLt)
    have hWq' : ∀ e ∈ b0.wq.eraseIdx i.val,
        e.2 = .write { addr := imemWordAddr cid (BitVec.ofNat 10 k),
                       data := words[k], strb := 0xF#4 } ∨
        e.2 = .write { addr := HW_BIO_SFR_CTRL, data := 0#32, strb := 0xF#4 } :=
      fun e he => hWq e (mem_of_mem_eraseIdx_local b0.wq i.val e he)
    rcases hEntry with hIm | hCtrl
    · have hIsTrue : isWriteToAddr (imemWordAddr cid (BitVec.ofNat 10 k)) b0.wq[i] = true := by
        unfold isWriteToAddr; rw [hIm]; simp
      have hDrop := countP_eraseIdx_of_true_local
        (isWriteToAddr (imemWordAddr cid (BitVec.ofNat 10 k))) b0.wq i.val i.isLt hIsTrue
      have hCntLe1 : b0.wq.countP (isWriteToAddr (imemWordAddr cid (BitVec.ofNat 10 k))) ≤ 1 := by
        rcases hState with ⟨h0, _⟩ | ⟨h1, _⟩ <;> omega
      have hZero : (b0.wq.eraseIdx i.val).countP
          (isWriteToAddr (imemWordAddr cid (BitVec.ofNat 10 k))) = 0 := by omega
      have hPortLe : b0.wq.countP (isWriteToImemPort cid) ≤ 1 :=
        Nat.le_trans (countP_isWriteToImemPort_le_isWriteToAddr hWq) hCntLe1
      have hAl := (imemWordAddr_props cid (BitVec.ofNat 10 k)).2.1
      have hDec := decodeBioWriteAddr_imemWordAddr cid (BitVec.ofNat 10 k) words[k]
      have hMod : isModeledBusOp (b0.wq[i]).2 = true := by
        rw [hIm]; dsimp only [isModeledBusOp]; simp [hAl, hDec]
      have hTaint' : (b0.cfgTainted || !isModeledBusOp (b0.wq[i]).2) = false := by
        rw [hTaint, hMod]; rfl
      unfold CommitOpSem at hSem; rw [hIm] at hSem
      simp only [hTaint, Bool.false_eq_true, hAl, hDec, hPortLe, and_self, ↓reduceIte] at hSem
      rcases hSem with ⟨hBio1, hRst'⟩
      subst hBio1
      have hDisCid : bio.coreEnabled.get cid = false := hDis cid
      have hFrame' : BioDisabledFrame bio0
          (applyHostAction bio (.writeImem cid (BitVec.ofNat 10 k) words[k])) := by
        simp only [applyHostAction, hDisCid, Bool.false_eq_true, ↓reduceIte]
        exact hFrame
      have hOther' : ∀ c' : CoreId, c' ≠ cid →
          (applyHostAction bio (.writeImem cid (BitVec.ofNat 10 k) words[k])).shared.imems.get c' =
            bio0.shared.imems.get c' := by
        intro c' hc'
        simp only [applyHostAction, hDisCid, Bool.false_eq_true, ↓reduceIte]
        rw [Vec4.get_set_of_ne _ hc'.symm]
        exact hOther c' hc'
      have hDone' : DonePrefix cid words k
          (applyHostAction bio (.writeImem cid (BitVec.ofNat 10 k) words[k])) := by
        intro j hj hw
        simp only [applyHostAction, hDisCid, Bool.false_eq_true, ↓reduceIte, Vec4.get_set_same]
        have hNeWord : BitVec.ofNat 10 k ≠ BitVec.ofNat 10 j := by
          intro hEq
          have hNat := congrArg BitVec.toNat hEq
          simp only [BitVec.toNat_ofNat] at hNat
          omega
        rw [WordMem.readWord_writeWord_ne _ hNeWord]
        exact hDone j hj hw
      have hRamT : ((applyHostAction bio
          (.writeImem cid (BitVec.ofNat 10 k) words[k])).shared.imems.get cid).readWord
          (BitVec.ofNat 10 k) = words[k] := by
        simp only [applyHostAction, hDisCid, Bool.false_eq_true, ↓reduceIte,
          Vec4.get_set_same, WordMem.readWord_writeWord_same]
      refine ⟨hFrame', hOther', hDone',
        ⟨hFrame'.1, hRst'.trans hRst, hTaint', hWq', Or.inl ⟨hZero, hRamT⟩⟩,
        fun h1 => by
          change (b0.wq.eraseIdx i.val).countP
            (isWriteToAddr (imemWordAddr cid (BitVec.ofNat 10 k))) = 1 at h1; omega,
        fun _ => ⟨hZero, hRamT⟩, fun h => h.2.2⟩
    · have hIsFalse : isWriteToAddr (imemWordAddr cid (BitVec.ofNat 10 k)) b0.wq[i] = false := by
        unfold isWriteToAddr; rw [hCtrl]
        exact beq_false_of_ne (imemWordAddr_ne_sfrCtrl_local cid (BitVec.ofNat 10 k))
      have hCntEq := countP_eraseIdx_of_false_local
        (isWriteToAddr (imemWordAddr cid (BitVec.ofNat 10 k))) b0.wq i.val i.isLt hIsFalse
      have hMod : isModeledBusOp (b0.wq[i]).2 = true := by rw [hCtrl]; decide
      have hTaint' : (b0.cfgTainted || !isModeledBusOp (b0.wq[i]).2) = false := by
        rw [hTaint, hMod]; rfl
      unfold CommitOpSem at hSem; rw [hCtrl] at hSem
      have hCtrlAl : (HW_BIO_SFR_CTRL &&& 3#32) = 0#32 := by decide
      have hCtrlDec : decodeBioWriteAddr HW_BIO_SFR_CTRL 0#32 = some (.setCoreCtrl 0#4 0#4) := rfl
      have hE15 : ((0#4 : BitVec 4) &&& ~~~0#4) = 0#4 := rfl
      simp only [hTaint, Bool.false_eq_true, hCtrlAl, hCtrlDec, hRst, hE15,
        and_self, ↓reduceIte] at hSem
      rcases hSem with ⟨hBio1, hL', hR'⟩
      subst hBio1
      have ⟨hF', hIm'⟩ := applyHostAction_ctrl0_preserves hFrame
      refine ⟨hF', fun c' hc' => by rw [hIm']; exact hOther c' hc',
        fun j hj hw => by rw [hIm']; exact hDone j hj hw,
        ⟨hF'.1, hR', hTaint', hWq', by
          change (b0.wq.eraseIdx i.val).countP
              (isWriteToAddr (imemWordAddr cid (BitVec.ofNat 10 k))) = 0 ∧ _ ∨
            (b0.wq.eraseIdx i.val).countP
              (isWriteToAddr (imemWordAddr cid (BitVec.ofNat 10 k))) = 1 ∧ _
          rw [hCntEq, hIm']; exact hState⟩,
        fun h1 => ⟨by
          change (b0.wq.eraseIdx i.val).countP
            (isWriteToAddr (imemWordAddr cid (BitVec.ofNat 10 k))) = 1 at h1; omega, hL'⟩,
        fun h0 => ⟨by rw [hCntEq]; exact h0, by
          rw [hIm']
          rcases hState with ⟨_, hT⟩ | ⟨h1, _⟩
          · exact hT
          · omega⟩,
        fun h => h.2.2⟩

@[expose] public def LoadVerifyFrame (cid : CoreId) (retPc : BitVec 32)
    (dmem0 : Mem 32) (s0v s1v : BitVec 32) (bus0 : AmbaBusState) (bio0 : BioSystem)
    (fc : FiveCoreState) : Prop :=
  let (vex, bus, bio) := fc
  vex.mach.data.dmem = dmem0 ∧
  vex.mach.data.regs.get .s0 = s0v ∧
  vex.mach.data.regs.get .s1 = s1v ∧
  vex.mach.data.regs.get .ra = retPc ∧
  BioDisabledFrame bio0 bio ∧
  bus.restartActive = 0#4 ∧
  bus.cfgTainted = false ∧
  (∀ c' : CoreId, c' ≠ cid → bio.shared.imems.get c' = bio0.shared.imems.get c') ∧
  (bio0.shared.eventBits = 0#24 ∧ bio0.shared.fifoEvents = {} ∧
    (bus0.pclkSnap.eventStatus &&& 3#32) = 0#32 →
    (bus.pclkSnap.eventStatus &&& 3#32) = 0#32)

@[expose] public def LoadVerifyPcState (cid : CoreId) (words : List (BitVec 32))
    (srcBase retPc : BitVec 32) (fc : FiveCoreState) : Prop :=
  let (vex, bus, bio) := fc
  let r := vex.mach.data.regs
  (∃ (k : Nat) (_hk : k < words.length),
    vex.mach.pc = pc64 (vexStage1Pc 34) ∧
    r.get .a0 = imemWordAddr cid (BitVec.ofNat 10 k) ∧
    r.get .a1 = srcBase + BitVec.ofNat 32 (4 * k) ∧
    r.get .a2 = BitVec.ofNat 32 (words.length - k) ∧
    DonePrefix cid words k bio ∧ OnlyCtrl0Wq bus.wq) ∨
  (∃ (k : Nat) (hk : k < words.length),
    vex.mach.pc = pc64 (vexStage1Pc 35) ∧
    r.get .a0 = imemWordAddr cid (BitVec.ofNat 10 k) ∧
    r.get .a1 = srcBase + BitVec.ofNat 32 (4 * k) ∧
    r.get .a2 = BitVec.ofNat 32 (words.length - k) ∧
    r.get .t1 = words[k] ∧ DonePrefix cid words k bio ∧ OnlyCtrl0Wq bus.wq) ∨
  (∃ (k : Nat) (hk : k < words.length),
    vex.mach.pc = pc64 (vexStage1Pc 36) ∧
    r.get .a0 = imemWordAddr cid (BitVec.ofNat 10 k) ∧
    r.get .a1 = srcBase + BitVec.ofNat 32 (4 * k) ∧
    r.get .a2 = BitVec.ofNat 32 (words.length - k) ∧
    r.get .t1 = words[k] ∧
    bus.imemLatch = (bio.shared.imems.get cid).readWord (BitVec.ofNat 10 k) ∧
    DonePrefix cid words k bio ∧ OnlyCtrl0Wq bus.wq) ∨
  (∃ (k : Nat) (hk : k < words.length),
    vex.mach.pc = pc64 (vexStage1Pc 37) ∧
    r.get .a0 = imemWordAddr cid (BitVec.ofNat 10 k) ∧
    r.get .a1 = srcBase + BitVec.ofNat 32 (4 * k) ∧
    r.get .a2 = BitVec.ofNat 32 (words.length - k) ∧
    r.get .t1 = words[k] ∧
    r.get .t0 = (bio.shared.imems.get cid).readWord (BitVec.ofNat 10 k) ∧
    DonePrefix cid words k bio ∧ OnlyCtrl0Wq bus.wq) ∨
  (∃ (k : Nat) (hk : k < words.length),
    vex.mach.pc = pc64 (vexStage1Pc 38) ∧
    r.get .a0 = imemWordAddr cid (BitVec.ofNat 10 k) ∧
    r.get .a1 = srcBase + BitVec.ofNat 32 (4 * k) ∧
    r.get .a2 = BitVec.ofNat 32 (words.length - k) ∧
    r.get .t1 = words[k] ∧
    (bio.shared.imems.get cid).readWord (BitVec.ofNat 10 k) ≠ words[k] ∧
    DonePrefix cid words k bio ∧ OnlyCtrl0Wq bus.wq) ∨
  (∃ (k : Nat) (hk : k < words.length) (old : BitVec 32),
    vex.mach.pc = pc64 (vexStage1Pc 39) ∧
    r.get .a0 = imemWordAddr cid (BitVec.ofNat 10 k) ∧
    r.get .a1 = srcBase + BitVec.ofNat 32 (4 * k) ∧
    r.get .a2 = BitVec.ofNat 32 (words.length - k) ∧
    r.get .t1 = words[k] ∧ old ≠ words[k] ∧ DonePrefix cid words k bio ∧
    ImemVerifyPhaseInv cid (BitVec.ofNat 10 k) old words[k] bus bio) ∨
  (∃ (k : Nat) (hk : k < words.length) (old : BitVec 32),
    vex.mach.pc = pc64 (vexStage1Pc 40) ∧
    r.get .a0 = imemWordAddr cid (BitVec.ofNat 10 k) ∧
    r.get .a1 = srcBase + BitVec.ofNat 32 (4 * k) ∧
    r.get .a2 = BitVec.ofNat 32 (words.length - k) ∧
    r.get .t1 = words[k] ∧ old ≠ words[k] ∧ DonePrefix cid words k bio ∧
    ImemVerifyPhaseInv cid (BitVec.ofNat 10 k) old words[k] bus bio ∧
    (bus.wq.countP (isWriteToAddr (imemWordAddr cid (BitVec.ofNat 10 k))) = 1 →
      bus.imemLatch = old)) ∨
  (∃ (k : Nat) (hk : k < words.length) (old : BitVec 32),
    vex.mach.pc = pc64 (vexStage1Pc 41) ∧
    r.get .a0 = imemWordAddr cid (BitVec.ofNat 10 k) ∧
    r.get .a1 = srcBase + BitVec.ofNat 32 (4 * k) ∧
    r.get .a2 = BitVec.ofNat 32 (words.length - k) ∧
    r.get .t1 = words[k] ∧ old ≠ words[k] ∧ DonePrefix cid words k bio ∧
    ImemVerifyPhaseInv cid (BitVec.ofNat 10 k) old words[k] bus bio ∧
    (r.get .t0 = words[k] →
      (bio.shared.imems.get cid).readWord (BitVec.ofNat 10 k) = words[k] ∧
      bus.wq.countP (isWriteToAddr (imemWordAddr cid (BitVec.ofNat 10 k))) = 0)) ∨
  (∃ (k : Nat) (_hk : k < words.length),
    vex.mach.pc = pc64 (vexStage1Pc 42) ∧
    r.get .a0 = imemWordAddr cid (BitVec.ofNat 10 k) ∧
    r.get .a1 = srcBase + BitVec.ofNat 32 (4 * k) ∧
    r.get .a2 = BitVec.ofNat 32 (words.length - k) ∧
    DonePrefix cid words (k + 1) bio ∧ OnlyCtrl0Wq bus.wq) ∨
  (∃ (k : Nat) (_hk : k < words.length),
    vex.mach.pc = pc64 (vexStage1Pc 43) ∧
    r.get .a0 = imemWordAddr cid (BitVec.ofNat 10 k) ∧
    r.get .a1 = srcBase + BitVec.ofNat 32 (4 * (k + 1)) ∧
    r.get .a2 = BitVec.ofNat 32 (words.length - k) ∧
    DonePrefix cid words (k + 1) bio ∧ OnlyCtrl0Wq bus.wq) ∨
  (∃ (k : Nat) (_hk : k < words.length),
    vex.mach.pc = pc64 (vexStage1Pc 44) ∧
    r.get .a0 = HW_BIO_IMEM_BASE cid + BitVec.ofNat 32 (4 * (k + 1)) ∧
    r.get .a1 = srcBase + BitVec.ofNat 32 (4 * (k + 1)) ∧
    r.get .a2 = BitVec.ofNat 32 (words.length - k) ∧
    DonePrefix cid words (k + 1) bio ∧ OnlyCtrl0Wq bus.wq) ∨
  (∃ (k : Nat) (_hk : k ≤ words.length),
    vex.mach.pc = pc64 (vexStage1Pc 45) ∧
    r.get .a0 = HW_BIO_IMEM_BASE cid + BitVec.ofNat 32 (4 * k) ∧
    r.get .a1 = srcBase + BitVec.ofNat 32 (4 * k) ∧
    r.get .a2 = BitVec.ofNat 32 (words.length - k) ∧
    DonePrefix cid words k bio ∧ OnlyCtrl0Wq bus.wq) ∨
  (vex.mach.pc = pc64 (vexStage1Pc 46) ∧
    r.get .a1 = srcBase + BitVec.ofNat 32 (4 * words.length) ∧
    r.get .a2 = 0#32 ∧ DonePrefix cid words words.length bio ∧ OnlyCtrl0Wq bus.wq) ∨
  (vex.mach.pc = pc64 retPc ∧
    r.get .a1 = srcBase + BitVec.ofNat 32 (4 * words.length) ∧
    r.get .a2 = 0#32 ∧ DonePrefix cid words words.length bio ∧ OnlyCtrl0Wq bus.wq)

@[expose] public def LoadVerifyInv (cid : CoreId) (words : List (BitVec 32))
    (srcBase retPc : BitVec 32) (dmem0 : Mem 32) (s0v s1v : BitVec 32)
    (bus0 : AmbaBusState) (bio0 : BioSystem) (fc : FiveCoreState) : Prop :=
  LoadVerifyFrame cid retPc dmem0 s0v s1v bus0 bio0 fc ∧
  LoadVerifyPcState cid words srcBase retPc fc

private theorem donePrefix_succ {cid : CoreId} {words : List (BitVec 32)} {k : Nat}
    (hk : k < words.length) {bio : BioSystem}
    (hPrev : DonePrefix cid words k bio)
    (hCur : (bio.shared.imems.get cid).readWord (BitVec.ofNat 10 k) = words[k]) :
    DonePrefix cid words (k + 1) bio := by
  intro j hj hw
  by_cases hlt : j < k
  · exact hPrev j hlt hw
  · have hEq : j = k := by omega
    subst hEq; exact hCur

private theorem bv32_even_and_not1 {a : BitVec 32} (h : a.toNat % 2 = 0) :
    (a + 0#32) &&& ~~~1#32 = a := by
  rw [BitVec.add_zero]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  cases i with
  | zero =>
    have h0 : a.getLsbD 0 = false := by
      simp [BitVec.getLsbD, Nat.testBit, h]
    rw [h0]; rfl
  | succ m =>
    have h1 : (1#32).getLsbD (m + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hp : 2 ≤ 2 ^ (m + 1) := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ m + 1); omega
      have hd : 1 / 2 ^ (m + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [show 1 % 2 ^ 32 = 1 from rfl, hd]
    rw [h1]; simp [hi]

private theorem srcAddr_aligned {srcBase : BitVec 32} {k : Nat}
    (hAl : srcBase.toNat % 4 = 0) (hNW : srcBase.toNat + 4 * k < 2 ^ 32) :
    isAligned .W32 (srcBase + BitVec.ofNat 32 (4 * k)) = true := by
  apply isAligned_w32_of_mod4
  rw [bv32_add_ofNat_toNat hNW]
  omega

public theorem loadVerifyInv_step {env : MmioEnv 32}
    {cid : CoreId} {words : List (BitVec 32)} {srcBase retPc : BitVec 32}
    {dmem0 : Mem 32} {s0v s1v : BitVec 32} {bus0 : AmbaBusState} {bio0 : BioSystem}
    (hLenPos : 0 < words.length) (hLenLe : words.length ≤ 1024)
    (hLayout : Bao1xMmioMemLayout dmem0)
    (hSrcAl : srcBase.toNat % 4 = 0)
    (hSrcNW : srcBase.toNat + 4 * words.length < 2 ^ 32)
    (hSrcWords : ∀ (j : Nat) (hj : j < words.length),
      Mem.loadInt dmem0 (srcBase + BitVec.ofNat 32 (4 * j)) 4 = some (words[j].toNat : Int))
    (hRetAl : retPc.toNat % 2 = 0)
    {fc fc' : FiveCoreState}
    (hInv : LoadVerifyInv cid words srcBase retPc dmem0 s0v s1v bus0 bio0 fc)
    (hNotRet : fc.1.mach.pc ≠ pc64 retPc)
    (hStep : FiveCoreStep env fc fc') :
    LoadVerifyInv cid words srcBase retPc dmem0 s0v s1v bus0 bio0 fc' := by
  rcases fc with ⟨vex, bus, bio⟩
  rcases fc' with ⟨vex', bus', bio'⟩
  rcases hInv with ⟨⟨hDmem, hS0, hS1, hRa, hBioF, hRst, hTaint, hOther, hSnap⟩, hPcSt⟩
  have hLayoutV : Bao1xMmioMemLayout vex.mach.data.dmem := by rw [hDmem]; exact hLayout
  -- Helper: PC arithmetic for the 13 instructions of `load_verify`
  have hP33 : vexStage1Pc 34 + 4#32 = vexStage1Pc 35 := by decide
  have hP34 : vexStage1Pc 35 + 4#32 = vexStage1Pc 36 := by decide
  have hP35 : vexStage1Pc 36 + 4#32 = vexStage1Pc 37 := by decide
  have hP36f : vexStage1Pc 37 + 4#32 = vexStage1Pc 38 := by decide
  have hP36t : vexStage1Pc 37 + (20 : Int64).toBitVec.setWidth 32 = vexStage1Pc 42 := by decide
  have hP37 : vexStage1Pc 38 + 4#32 = vexStage1Pc 39 := by decide
  have hP38 : vexStage1Pc 39 + 4#32 = vexStage1Pc 40 := by decide
  have hP39 : vexStage1Pc 40 + 4#32 = vexStage1Pc 41 := by decide
  have hP40f : vexStage1Pc 41 + 4#32 = vexStage1Pc 42 := by decide
  have hP40t : vexStage1Pc 41 + (-8 : Int64).toBitVec.setWidth 32 = vexStage1Pc 39 := by decide
  have hP41 : vexStage1Pc 42 + 4#32 = vexStage1Pc 43 := by decide
  have hP42 : vexStage1Pc 43 + 4#32 = vexStage1Pc 44 := by decide
  have hP43 : vexStage1Pc 44 + 4#32 = vexStage1Pc 45 := by decide
  have hP44f : vexStage1Pc 45 + 4#32 = vexStage1Pc 46 := by decide
  have hP44t : vexStage1Pc 45 + (-44 : Int64).toBitVec.setWidth 32 = vexStage1Pc 34 := by decide
  rcases hPcSt with
    ⟨k, hk, hPc, hA0, hA1, hA2, hDone, hWq⟩ |
    ⟨k, hk, hPc, hA0, hA1, hA2, hT1, hDone, hWq⟩ |
    ⟨k, hk, hPc, hA0, hA1, hA2, hT1, hLatch, hDone, hWq⟩ |
    ⟨k, hk, hPc, hA0, hA1, hA2, hT1, hT0, hDone, hWq⟩ |
    ⟨k, hk, hPc, hA0, hA1, hA2, hT1, hNe, hDone, hWq⟩ |
    ⟨k, hk, old, hPc, hA0, hA1, hA2, hT1, hOldNe, hDone, hVer⟩ |
    ⟨k, hk, old, hPc, hA0, hA1, hA2, hT1, hOldNe, hDone, hVer, hL1⟩ |
    ⟨k, hk, old, hPc, hA0, hA1, hA2, hT1, hOldNe, hDone, hVer, hT0Imp⟩ |
    ⟨k, hk, hPc, hA0, hA1, hA2, hDone, hWq⟩ |
    ⟨k, hk, hPc, hA0, hA1, hA2, hDone, hWq⟩ |
    ⟨k, hk, hPc, hA0, hA1, hA2, hDone, hWq⟩ |
    ⟨k, hk, hPc, hA0, hA1, hA2, hDone, hWq⟩ |
    ⟨hPc, hA1, hA2, hDone, hWq⟩ |
    ⟨hPc, _, _, _, _⟩
  · -- PC 33 (`0x84`): `LW t1, 0(a1)`
    have hFwd := fun envS => stage1Step_mem_lw (env := envS) (i := 34) (by decide) hPc rfl
      (by rw [hA1]; exact BitVec.add_zero _)
      (srcAddr_aligned hSrcAl (by omega)) (by rw [hDmem]; exact hSrcWords k hk)
    rcases fiveCoreStep_elim_noMmio (by decide) hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · have ⟨hF', hR', hT', hWq', _, hIm', hSn'⟩ := onlyCtrl0_tau_step hBioF hRst hTaint hWq hTau
      exact ⟨⟨hDmem, hS0, hS1, hRa, hF', hR', hT',
        fun c' hc' => by rw [hIm']; exact hOther c' hc', fun h => hSn' ⟨h.1, h.2.1, hSnap h⟩⟩,
        Or.inl ⟨k, hk, hPc, hA0, hA1, hA2, fun j hj hw => by rw [hIm']; exact hDone j hj hw, hWq'⟩⟩
    · refine ⟨⟨hDm'.trans hDmem, by rw [hReg', regFile_get_set_of_ne _ (by decide), hS0],
        by rw [hReg', regFile_get_set_of_ne _ (by decide), hS1],
        by rw [hReg', regFile_get_set_of_ne _ (by decide), hRa], hBioF, hRst, hTaint, hOther,
        hSnap⟩,
        Or.inr (Or.inl ⟨k, hk, by rw [hPc', hP33],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hA0],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hA1],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hA2],
          by rw [hReg', regFile_get_set_same _ (by decide)], hDone, hWq⟩)⟩
  · -- PC 34 (`0x88`): `LW t0, 0(a0)` (pre-read #1, refreshes `imemLatch`)
    have hProps := imemWordAddr_props cid (BitVec.ofNat 10 k)
    have hFwd := fun envS => stage1Step_mmio_lw (env := envS) (i := 35) (by decide) hLayoutV hPc
      rfl (by rw [hA0]; exact BitVec.add_zero _) (isAligned_w32_of_and3 hProps.2.1) hProps.1
    rcases fiveCoreStep_elim_bioRead (by decide) hPc hProps.1 hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨rv, hPc', hReg', hDm', _, hBusRd⟩
    · have ⟨hF', hR', hT', hWq', _, hIm', hSn'⟩ := onlyCtrl0_tau_step hBioF hRst hTaint hWq hTau
      exact ⟨⟨hDmem, hS0, hS1, hRa, hF', hR', hT',
        fun c' hc' => by rw [hIm']; exact hOther c' hc', fun h => hSn' ⟨h.1, h.2.1, hSnap h⟩⟩,
        Or.inr (Or.inl ⟨k, hk, hPc, hA0, hA1, hA2, hT1,
          fun j hj hw => by rw [hIm']; exact hDone j hj hw, hWq'⟩)⟩
    · have ⟨_, _, hb', hbio'⟩ := ambaBus_load_imem_disabled hTaint (hBioF.1 cid) hBusRd
      subst hb'; subst hbio'
      exact ⟨⟨hDm'.trans hDmem, by rw [hReg', regFile_get_set_of_ne _ (by decide), hS0],
        by rw [hReg', regFile_get_set_of_ne _ (by decide), hS1],
        by rw [hReg', regFile_get_set_of_ne _ (by decide), hRa], hBioF, hRst, hTaint, hOther,
        hSnap⟩,
        Or.inr (Or.inr (Or.inl ⟨k, hk, by rw [hPc', hP34],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hA0],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hA1],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hA2],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hT1], rfl, hDone, hWq⟩))⟩
  · -- PC 35 (`0x8C`): `LW t0, 0(a0)` (pre-read #2, exact RAM word)
    have hProps := imemWordAddr_props cid (BitVec.ofNat 10 k)
    have hFwd := fun envS => stage1Step_mmio_lw (env := envS) (i := 36) (by decide) hLayoutV hPc
      rfl (by rw [hA0]; exact BitVec.add_zero _) (isAligned_w32_of_and3 hProps.2.1) hProps.1
    rcases fiveCoreStep_elim_bioRead (by decide) hPc hProps.1 hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨rv, hPc', hReg', hDm', _, hBusRd⟩
    · have ⟨hF', hR', hT', hWq', hL', hIm', hSn'⟩ := onlyCtrl0_tau_step hBioF hRst hTaint hWq hTau
      exact ⟨⟨hDmem, hS0, hS1, hRa, hF', hR', hT',
        fun c' hc' => by rw [hIm']; exact hOther c' hc', fun h => hSn' ⟨h.1, h.2.1, hSnap h⟩⟩,
        Or.inr (Or.inr (Or.inl ⟨k, hk, hPc, hA0, hA1, hA2, hT1, by rw [hL', hIm', hLatch],
          fun j hj hw => by rw [hIm']; exact hDone j hj hw, hWq'⟩))⟩
    · have ⟨_, hVal, hb', hbio'⟩ := ambaBus_load_imem_disabled hTaint (hBioF.1 cid) hBusRd
      have hRvEq : rv = (bio.shared.imems.get cid).readWord (BitVec.ofNat 10 k) := by
        rw [hLatch] at hVal; rcases hVal with h | h <;> exact h
      subst hb'; subst hbio'
      exact ⟨⟨hDm'.trans hDmem, by rw [hReg', regFile_get_set_of_ne _ (by decide), hS0],
        by rw [hReg', regFile_get_set_of_ne _ (by decide), hS1],
        by rw [hReg', regFile_get_set_of_ne _ (by decide), hRa], hBioF, hRst, hTaint, hOther,
        hSnap⟩,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, by rw [hPc', hP35],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hA0],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hA1],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hA2],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hT1],
          by rw [hReg', regFile_get_set_same _ (by decide), hRvEq], hDone, hWq⟩)))⟩
  · -- PC 36 (`0x90`): `BEQ t0, t1, +20` (-> `41` if `t0 == t1`, else `37`)
    have hFwd := fun envS => stage1Step_br (env := envS) (i := 37) (by decide) .beq hPc rfl
      (fun _ => by rw [hP36t]; decide)
    rcases fiveCoreStep_elim_noMmio (by decide) hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · have ⟨hF', hR', hT', hWq', _, hIm', hSn'⟩ := onlyCtrl0_tau_step hBioF hRst hTaint hWq hTau
      exact ⟨⟨hDmem, hS0, hS1, hRa, hF', hR', hT',
        fun c' hc' => by rw [hIm']; exact hOther c' hc', fun h => hSn' ⟨h.1, h.2.1, hSnap h⟩⟩,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, hPc, hA0, hA1, hA2, hT1, by rw [hIm', hT0],
          fun j hj hw => by rw [hIm']; exact hDone j hj hw, hWq'⟩)))⟩
    · refine ⟨⟨hDm'.trans hDmem, by rw [hReg', hS0], by rw [hReg', hS1], by rw [hReg', hRa],
        hBioF, hRst, hTaint, hOther, hSnap⟩, ?_⟩
      by_cases hEq : vex.mach.data.regs.get .t0 = vex.mach.data.regs.get .t1
      · have hCond : BrKind.beq.eval (vex.mach.data.regs.get .t0) (vex.mach.data.regs.get .t1) =
            true := beq_iff_eq.mpr hEq
        simp only [hCond, ↓reduceIte, hP36t] at hPc'
        have hCur : (bio'.shared.imems.get cid).readWord (BitVec.ofNat 10 k) = words[k] := by
          rw [← hT0, hEq, hT1]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨k, hk, hPc', by rw [hReg', hA0], by rw [hReg', hA1], by rw [hReg', hA2],
            donePrefix_succ hk hDone hCur, hWq⟩))))))))
      · have hCond : BrKind.beq.eval (vex.mach.data.regs.get .t0) (vex.mach.data.regs.get .t1) =
            false := beq_false_of_ne hEq
        simp only [hCond, Bool.false_eq_true, ↓reduceIte, hP36f] at hPc'
        have hRamNe : (bio'.shared.imems.get cid).readWord (BitVec.ofNat 10 k) ≠ words[k] := by
          rw [← hT0, ← hT1]; exact hEq
        exact Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨k, hk, hPc', by rw [hReg', hA0], by rw [hReg', hA1], by rw [hReg', hA2],
            by rw [hReg', hT1], hRamNe, hDone, hWq⟩))))
  · -- PC 37 (`0x94`): `SW t1, 0(a0)` (posts IMEM write, enters `ImemVerifyPhaseInv`)
    have hProps := imemWordAddr_props cid (BitVec.ofNat 10 k)
    have hFwd := fun envS => stage1Step_mmio_sw (env := envS) (i := 38) (by decide) hLayoutV hPc
      rfl (by rw [hA0]; exact BitVec.add_zero _) (isAligned_w32_of_and3 hProps.2.1) hProps.1
    rcases fiveCoreStep_elim_bioWrite (by decide) hPc hProps.1 hProps.2.1 hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, hBusWr⟩
    · have ⟨hF', hR', hT', hWq', _, hIm', hSn'⟩ := onlyCtrl0_tau_step hBioF hRst hTaint hWq hTau
      exact ⟨⟨hDmem, hS0, hS1, hRa, hF', hR', hT',
        fun c' hc' => by rw [hIm']; exact hOther c' hc', fun h => hSn' ⟨h.1, h.2.1, hSnap h⟩⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, hPc, hA0, hA1, hA2, hT1,
          by rw [hIm']; exact hNe, fun j hj hw => by rw [hIm']; exact hDone j hj hw, hWq'⟩))))⟩
    · cases hBusWr with
      | store _ _ _ pclkCtrlEn' _ _ =>
        have hCnt0 := onlyCtrl0Wq_countP_imem hWq cid (BitVec.ofNat 10 k)
        let bw : BusWrite :=
          { addr := imemWordAddr cid (BitVec.ofNat 10 k),
            data := vex.mach.data.regs.get .t1, strb := 0xF#4 }
        have hTaintNext : (bus.cfgTainted || storeTaintsCfg bw) = false := by
          rw [hTaint, storeTaintsCfg_aligned_full hProps.2.1]; rfl
        let bNext : AmbaBusState :=
          { bus with
            wq := bus.wq ++ [(bus.next, .write bw)]
            next := bus.next + 1
            pclkCtrlEn := pclkCtrlEn'
            cfgTainted := bus.cfgTainted || storeTaintsCfg bw }
        have hVer : ImemVerifyPhaseInv cid (BitVec.ofNat 10 k)
            ((bio.shared.imems.get cid).readWord (BitVec.ofNat 10 k)) words[k] bNext bio := by
          refine ⟨hBioF.1, hRst, hTaintNext, ?_, Or.inr ⟨?_, rfl⟩⟩
          · intro e he
            rw [List.mem_append, List.mem_singleton] at he
            rcases he with hOld | rfl
            · exact Or.inr (hWq e hOld)
            · exact Or.inl (by dsimp only [bw]; rw [hT1])
          · rw [List.countP_append, hCnt0, Nat.zero_add, List.countP_cons, List.countP_nil]
            simp only [bw, hT1, isWriteToAddr_imem_self]; rfl
        exact ⟨⟨hDm'.trans hDmem, by rw [hReg', hS0], by rw [hReg', hS1], by rw [hReg', hRa],
          hBioF, hRst, hTaintNext, hOther, hSnap⟩,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk,
            (bio.shared.imems.get cid).readWord (BitVec.ofNat 10 k),
            by rw [hPc', hP37], by rw [hReg', hA0], by rw [hReg', hA1], by rw [hReg', hA2],
            by rw [hReg', hT1], hNe, hDone, hVer⟩)))))⟩
  · -- PC 38 (`0x98`): `LW t0, 0(a0)` (verify read #1)
    have hProps := imemWordAddr_props cid (BitVec.ofNat 10 k)
    have hFwd := fun envS => stage1Step_mmio_lw (env := envS) (i := 39) (by decide) hLayoutV hPc
      rfl (by rw [hA0]; exact BitVec.add_zero _) (isAligned_w32_of_and3 hProps.2.1) hProps.1
    rcases fiveCoreStep_elim_bioRead (by decide) hPc hProps.1 hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨rv, hPc', hReg', hDm', _, hBusRd⟩
    · have ⟨hF', hOth', hD', hVer', _, _, hSn'⟩ :=
        imemVerify_tau_step hk hLenLe hBioF hOther hDone hVer hTau
      exact ⟨⟨hDmem, hS0, hS1, hRa, hF', hVer'.2.1, hVer'.2.2.1, hOth',
        fun h => hSn' ⟨h.1, h.2.1, hSnap h⟩⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨k, hk, old, hPc, hA0, hA1, hA2, hT1, hOldNe, hD', hVer'⟩)))))⟩
    · have ⟨_, _, hb', hbio'⟩ := ambaBus_load_imem_disabled hTaint (hBioF.1 cid) hBusRd
      subst hb'; subst hbio'
      refine ⟨⟨hDm'.trans hDmem, by rw [hReg', regFile_get_set_of_ne _ (by decide), hS0],
        by rw [hReg', regFile_get_set_of_ne _ (by decide), hS1],
        by rw [hReg', regFile_get_set_of_ne _ (by decide), hRa], hBioF, hRst, hTaint, hOther,
        hSnap⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, old,
          by rw [hPc', hP38],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hA0],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hA1],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hA2],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hT1],
          hOldNe, hDone, hVer, ?_⟩))))))⟩
      intro hCnt1
      dsimp only at hCnt1
      rcases hVer.2.2.2.2 with ⟨h0, _⟩ | ⟨_, hRamO⟩
      · omega
      · exact hRamO
  · -- PC 39 (`0x9C`): `LW t0, 0(a0)` (verify read #2)
    have hProps := imemWordAddr_props cid (BitVec.ofNat 10 k)
    have hFwd := fun envS => stage1Step_mmio_lw (env := envS) (i := 40) (by decide) hLayoutV hPc
      rfl (by rw [hA0]; exact BitVec.add_zero _) (isAligned_w32_of_and3 hProps.2.1) hProps.1
    rcases fiveCoreStep_elim_bioRead (by decide) hPc hProps.1 hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨rv, hPc', hReg', hDm', _, hBusRd⟩
    · have ⟨hF', hOth', hD', hVer', hCnt1P, _, hSn'⟩ :=
        imemVerify_tau_step hk hLenLe hBioF hOther hDone hVer hTau
      exact ⟨⟨hDmem, hS0, hS1, hRa, hF', hVer'.2.1, hVer'.2.2.1, hOth',
        fun h => hSn' ⟨h.1, h.2.1, hSnap h⟩⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨k, hk, old, hPc, hA0, hA1, hA2, hT1, hOldNe, hD', hVer', fun h1 => by
            have ⟨h1Pre, hLEq⟩ := hCnt1P h1; rw [hLEq]; exact hL1 h1Pre⟩))))))⟩
    · have ⟨_, hVal, hb', hbio'⟩ := ambaBus_load_imem_disabled hTaint (hBioF.1 cid) hBusRd
      subst hb'; subst hbio'
      refine ⟨⟨hDm'.trans hDmem, by rw [hReg', regFile_get_set_of_ne _ (by decide), hS0],
        by rw [hReg', regFile_get_set_of_ne _ (by decide), hS1],
        by rw [hReg', regFile_get_set_of_ne _ (by decide), hRa], hBioF, hRst, hTaint, hOther,
        hSnap⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, old,
          by rw [hPc', hP39],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hA0],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hA1],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hA2],
          by rw [hReg', regFile_get_set_of_ne _ (by decide), hT1],
          hOldNe, hDone, hVer, ?_⟩)))))))⟩
      rw [hReg', regFile_get_set_same _ (by decide)]
      intro hRvT
      rcases hVer.2.2.2.2 with ⟨hCnt0, hRamT⟩ | ⟨hCnt1, hRamO⟩
      · exact ⟨hRamT, hCnt0⟩
      · have hLOld := hL1 hCnt1
        rw [hRamO, hLOld] at hVal
        have hRvOld : rv = old := by rcases hVal with h | h <;> exact h
        exact absurd (hRvOld.symm.trans hRvT) hOldNe
  · -- PC 40 (`0xA0`): `BNE t0, t1, -8` (-> `38` if `t0 != t1`, else `41`)
    have hFwd := fun envS => stage1Step_br (env := envS) (i := 41) (by decide) .bne hPc rfl
      (fun _ => by rw [hP40t]; decide)
    rcases fiveCoreStep_elim_noMmio (by decide) hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · have ⟨hF', hOth', hD', hVer', _, hCnt0P, hSn'⟩ :=
        imemVerify_tau_step hk hLenLe hBioF hOther hDone hVer hTau
      exact ⟨⟨hDmem, hS0, hS1, hRa, hF', hVer'.2.1, hVer'.2.2.1, hOth',
        fun h => hSn' ⟨h.1, h.2.1, hSnap h⟩⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨k, hk, old, hPc, hA0, hA1, hA2, hT1, hOldNe, hD', hVer', fun hT0 => by
            have ⟨_, h0⟩ := hT0Imp hT0
            have ⟨h0', hRam'⟩ := hCnt0P h0
            exact ⟨hRam', h0'⟩⟩)))))))⟩
    · refine ⟨⟨hDm'.trans hDmem, by rw [hReg', hS0], by rw [hReg', hS1], by rw [hReg', hRa],
        hBioF, hRst, hTaint, hOther, hSnap⟩, ?_⟩
      by_cases hNe : vex.mach.data.regs.get .t0 ≠ vex.mach.data.regs.get .t1
      · have hCond : BrKind.bne.eval (vex.mach.data.regs.get .t0) (vex.mach.data.regs.get .t1) =
            true := bne_iff_ne.mpr hNe
        simp only [hCond, ↓reduceIte, hP40t] at hPc'
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨k, hk, old, hPc', by rw [hReg', hA0], by rw [hReg', hA1], by rw [hReg', hA2],
            by rw [hReg', hT1], hOldNe, hDone, hVer⟩)))))
      · have hEq : vex.mach.data.regs.get .t0 = vex.mach.data.regs.get .t1 :=
          Classical.not_not.mp hNe
        have hCond : BrKind.bne.eval (vex.mach.data.regs.get .t0) (vex.mach.data.regs.get .t1) =
            false := by unfold BrKind.eval; rw [hEq]; simp
        simp only [hCond, Bool.false_eq_true, ↓reduceIte, hP40f] at hPc'
        have ⟨hRamT, hCnt0⟩ := hT0Imp (hEq.trans hT1)
        have hWq0 : OnlyCtrl0Wq bus'.wq := onlyCtrl0Wq_of_countP_zero hVer.2.2.2.1 hCnt0
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨k, hk, hPc', by rw [hReg', hA0], by rw [hReg', hA1], by rw [hReg', hA2],
            donePrefix_succ hk hDone hRamT, hWq0⟩))))))))
  · -- PC 41 (`0xA4`): `ADDI a1, a1, 4`
    have hFwd := fun envS => stage1Step_addi (env := envS) (i := 42) (by decide) hPc rfl
    rcases fiveCoreStep_elim_noMmio (by decide) hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · have ⟨hF', hR', hT', hWq', _, hIm', hSn'⟩ := onlyCtrl0_tau_step hBioF hRst hTaint hWq hTau
      exact ⟨⟨hDmem, hS0, hS1, hRa, hF', hR', hT',
        fun c' hc' => by rw [hIm']; exact hOther c' hc', fun h => hSn' ⟨h.1, h.2.1, hSnap h⟩⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨k, hk, hPc, hA0, hA1, hA2, fun j hj hw => by rw [hIm']; exact hDone j hj hw,
            hWq'⟩))))))))⟩
    · have hA1' : vex.mach.data.regs.get .a1 + (4 : Int64).toBitVec.setWidth 32 =
          srcBase + BitVec.ofNat 32 (4 * (k + 1)) := by
        rw [hA1, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        change (4 * k % 2 ^ 32 + 4) % 2 ^ 32 = 4 * (k + 1) % 2 ^ 32; omega
      exact ⟨⟨hDm'.trans hDmem, by rw [hReg', regFile_get_set_of_ne _ (by decide), hS0],
        by rw [hReg', regFile_get_set_of_ne _ (by decide), hS1],
        by rw [hReg', regFile_get_set_of_ne _ (by decide), hRa], hBioF, hRst, hTaint, hOther,
        hSnap⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨k, hk, by rw [hPc', hP41],
            by rw [hReg', regFile_get_set_of_ne _ (by decide), hA0],
            by rw [hReg', regFile_get_set_same _ (by decide), hA1'],
            by rw [hReg', regFile_get_set_of_ne _ (by decide), hA2], hDone, hWq⟩)))))))))⟩
  · -- PC 42 (`0xA8`): `ADDI a0, a0, 4`
    have hFwd := fun envS => stage1Step_addi (env := envS) (i := 43) (by decide) hPc rfl
    rcases fiveCoreStep_elim_noMmio (by decide) hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · have ⟨hF', hR', hT', hWq', _, hIm', hSn'⟩ := onlyCtrl0_tau_step hBioF hRst hTaint hWq hTau
      exact ⟨⟨hDmem, hS0, hS1, hRa, hF', hR', hT',
        fun c' hc' => by rw [hIm']; exact hOther c' hc', fun h => hSn' ⟨h.1, h.2.1, hSnap h⟩⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨k, hk, hPc, hA0, hA1, hA2, fun j hj hw => by rw [hIm']; exact hDone j hj hw,
            hWq'⟩)))))))))⟩
    · have hA0' : vex.mach.data.regs.get .a0 + (4 : Int64).toBitVec.setWidth 32 =
          HW_BIO_IMEM_BASE cid + BitVec.ofNat 32 (4 * (k + 1)) := by
        rw [hA0]; exact imemWordAddr_add4 cid (by omega)
      exact ⟨⟨hDm'.trans hDmem, by rw [hReg', regFile_get_set_of_ne _ (by decide), hS0],
        by rw [hReg', regFile_get_set_of_ne _ (by decide), hS1],
        by rw [hReg', regFile_get_set_of_ne _ (by decide), hRa], hBioF, hRst, hTaint, hOther,
        hSnap⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨k, hk, by rw [hPc', hP42],
            by rw [hReg', regFile_get_set_same _ (by decide), hA0'],
            by rw [hReg', regFile_get_set_of_ne _ (by decide), hA1],
            by rw [hReg', regFile_get_set_of_ne _ (by decide), hA2], hDone, hWq⟩))))))))))⟩
  · -- PC 43 (`0xAC`): `ADDI a2, a2, -1`
    have hFwd := fun envS => stage1Step_addi (env := envS) (i := 44) (by decide) hPc rfl
    rcases fiveCoreStep_elim_noMmio (by decide) hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · have ⟨hF', hR', hT', hWq', _, hIm', hSn'⟩ := onlyCtrl0_tau_step hBioF hRst hTaint hWq hTau
      exact ⟨⟨hDmem, hS0, hS1, hRa, hF', hR', hT',
        fun c' hc' => by rw [hIm']; exact hOther c' hc', fun h => hSn' ⟨h.1, h.2.1, hSnap h⟩⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨k, hk, hPc, hA0, hA1, hA2, fun j hj hw => by rw [hIm']; exact hDone j hj hw,
            hWq'⟩))))))))))⟩
    · have hA2' : vex.mach.data.regs.get .a2 + (-1 : Int64).toBitVec.setWidth 32 =
          BitVec.ofNat 32 (words.length - (k + 1)) := by
        rw [hA2, show words.length - k = (words.length - (k + 1)) + 1 by omega]
        exact bv32_add_neg1_succ (words.length - (k + 1))
      exact ⟨⟨hDm'.trans hDmem, by rw [hReg', regFile_get_set_of_ne _ (by decide), hS0],
        by rw [hReg', regFile_get_set_of_ne _ (by decide), hS1],
        by rw [hReg', regFile_get_set_of_ne _ (by decide), hRa], hBioF, hRst, hTaint, hOther,
        hSnap⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨k + 1, by omega, by rw [hPc', hP43],
            by rw [hReg', regFile_get_set_of_ne _ (by decide), hA0],
            by rw [hReg', regFile_get_set_of_ne _ (by decide), hA1],
            by rw [hReg', regFile_get_set_same _ (by decide), hA2'], hDone, hWq⟩)))))))))))⟩
  · -- PC 44 (`0xB0`): `BNE a2, x0, -44` (-> `33` if `k < words.length`, else `45`)
    have hFwd := fun envS => stage1Step_br (env := envS) (i := 45) (by decide) .bne hPc rfl
      (fun _ => by rw [hP44t]; decide)
    rcases fiveCoreStep_elim_noMmio (by decide) hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · have ⟨hF', hR', hT', hWq', _, hIm', hSn'⟩ := onlyCtrl0_tau_step hBioF hRst hTaint hWq hTau
      exact ⟨⟨hDmem, hS0, hS1, hRa, hF', hR', hT',
        fun c' hc' => by rw [hIm']; exact hOther c' hc', fun h => hSn' ⟨h.1, h.2.1, hSnap h⟩⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨k, hk, hPc, hA0, hA1, hA2,
            fun j hj hw => by rw [hIm']; exact hDone j hj hw, hWq'⟩)))))))))))⟩
    · refine ⟨⟨hDm'.trans hDmem, by rw [hReg', hS0], by rw [hReg', hS1], by rw [hReg', hRa],
        hBioF, hRst, hTaint, hOther, hSnap⟩, ?_⟩
      by_cases hLt : k < words.length
      · have hCond : BrKind.bne.eval (vex.mach.data.regs.get .a2) (vex.mach.data.regs.get .x0) =
            true := by
          rw [hA2, regFile_get_x0]; unfold BrKind.eval; apply bne_iff_ne.mpr; intro hEq
          have hNat := congrArg BitVec.toNat hEq
          simp only [BitVec.toNat_ofNat] at hNat; omega
        simp only [hCond, ↓reduceIte, hP44t] at hPc'
        have hA0Im : vex'.mach.data.regs.get .a0 = imemWordAddr cid (BitVec.ofNat 10 k) := by
          rw [hReg', hA0, imemWordAddr_eq_base_add cid (by omega)]
        exact Or.inl ⟨k, hLt, hPc', hA0Im, by rw [hReg', hA1], by rw [hReg', hA2], hDone, hWq⟩
      · have hEqLen : k = words.length := by omega
        subst hEqLen
        have hCond : BrKind.bne.eval (vex.mach.data.regs.get .a2) (vex.mach.data.regs.get .x0) =
            false := by
          rw [hA2, regFile_get_x0, Nat.sub_self]; decide
        simp only [hCond, Bool.false_eq_true, ↓reduceIte, hP44f] at hPc'
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨hPc', by rw [hReg', hA1],
            by rw [hReg', hA2, Nat.sub_self], hDone, hWq⟩))))))))))))
  · -- PC 45 (`0xB4`): `JALR x0, ra, 0` (return to `retPc`)
    have hTgt : (retPc + (0 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 = retPc :=
      bv32_even_and_not1 hRetAl
    have hFwd := fun envS => stage1Step_jalr (env := envS) (i := 46) (by decide) hPc rfl hRa
      (by rw [hTgt]; exact hRetAl)
    rcases fiveCoreStep_elim_noMmio (by decide) hPc hFwd hStep with
      ⟨rfl, hTau⟩ | ⟨hPc', hReg', hDm', _, rfl, rfl⟩
    · have ⟨hF', hR', hT', hWq', _, hIm', hSn'⟩ := onlyCtrl0_tau_step hBioF hRst hTaint hWq hTau
      exact ⟨⟨hDmem, hS0, hS1, hRa, hF', hR', hT',
        fun c' hc' => by rw [hIm']; exact hOther c' hc', fun h => hSn' ⟨h.1, h.2.1, hSnap h⟩⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨hPc, hA1, hA2,
            fun j hj hw => by rw [hIm']; exact hDone j hj hw, hWq'⟩))))))))))))⟩
    · rw [regFile_set_x0] at hReg'
      rw [hTgt] at hPc'
      exact ⟨⟨hDm'.trans hDmem, by rw [hReg', hS0], by rw [hReg', hS1], by rw [hReg', hRa],
        hBioF, hRst, hTaint, hOther, hSnap⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr ⟨hPc', by rw [hReg', hA1], by rw [hReg', hA2], hDone, hWq⟩))))))))))))⟩
  · -- Return PC (`retPc`): ruled out by `hNotRet`!
    exact absurd hPc hNotRet

/-- **`load_verify` Subroutine Safety & Exact IMEM Verification (`vexStage1_load_verify_safety`):**
Starting at `VEX_LOAD_VERIFY_PC` with `a0 = imemWordAddr cid 0`, `a1 = srcBase`,
`a2 = words.length` (`0 < words.length ≤ 1024`, `words` mapped in `dmem` at `srcBase`),
all BIO cores disabled, `bus.restartActive = 0#4`, and zero pending IMEM writes in `bus.wq`:
under **ALL arbitrary interleavings** of `FiveCoreStep` (arbitrary `initRams`, arbitrary stale
`imemLatch`, arbitrary `AmbaBusStep` posting delays and cross-address reordering), whenever
`load_verify` returns to `ra = retPc`:
1. Every word `w < words.length` of `IMEM[cid]` equals `words[w]`,
2. All other cores `c' ≠ cid` keep their IMEMs untouched,
3. ZERO pending IMEM writes remain in `bus'.wq` (every entry is at most `SFR_CTRL := 0`),
4. `dmem`, `s0`, `s1`, `ra`, and `a1 = srcBase + 4 * words.length` are preserved! -/
public theorem vexStage1_load_verify_safety {env : MmioEnv 32}
    {cid : CoreId} {words : List (BitVec 32)} {srcBase retPc : BitVec 32}
    {vex0 vex' : MmioState 32} {bus0 bus' : AmbaBusState} {bio0 bio' : BioSystem}
    (hLenPos : 0 < words.length) (hLenLe : words.length ≤ 1024)
    (hLayout : Bao1xMmioMemLayout vex0.mach.data.dmem)
    (hSrcAl : srcBase.toNat % 4 = 0)
    (hSrcNW : srcBase.toNat + 4 * words.length < 2 ^ 32)
    (hSrcWords : ∀ (j : Nat) (hj : j < words.length),
      Mem.loadInt vex0.mach.data.dmem (srcBase + BitVec.ofNat 32 (4 * j)) 4 =
        some (words[j].toNat : Int))
    (hRetAl : retPc.toNat % 2 = 0)
    (hRetOut : ∀ j, 34 ≤ j → j < 47 → retPc ≠ vexStage1Pc j)
    (hPc0 : vex0.mach.pc = pc64 VEX_LOAD_VERIFY_PC)
    (hA0 : vex0.mach.data.regs.get .a0 = imemWordAddr cid 0#10)
    (hA1 : vex0.mach.data.regs.get .a1 = srcBase)
    (hA2 : vex0.mach.data.regs.get .a2 = BitVec.ofNat 32 words.length)
    (hRa0 : vex0.mach.data.regs.get .ra = retPc)
    (hDis0 : ∀ c : CoreId, bio0.coreEnabled.get c = false)
    (hRst0 : bus0.restartActive = 0#4)
    (hTaint0 : bus0.cfgTainted = false)
    (hWq0 : ∀ e ∈ bus0.wq,
      e.2 = .write { addr := HW_BIO_SFR_CTRL, data := 0#32, strb := 0xF#4 })
    (hRun : LoadVerifyRun env retPc (vex0, bus0, bio0) (vex', bus', bio'))
    (hRet : vex'.mach.pc = pc64 retPc) :
    (∀ (w : Nat) (hw : w < words.length),
      (bio'.shared.imems.get cid).readWord (BitVec.ofNat 10 w) = words[w]) ∧
    (∀ c' : CoreId, c' ≠ cid → bio'.shared.imems.get c' = bio0.shared.imems.get c') ∧
    (∀ e ∈ bus'.wq,
      e.2 = .write { addr := HW_BIO_SFR_CTRL, data := 0#32, strb := 0xF#4 }) ∧
    (∀ (c : CoreId) (word : BitVec 10),
      bus'.wq.countP (isWriteToAddr (imemWordAddr c word)) = 0) ∧
    (∀ c : CoreId, bio'.coreEnabled.get c = false) ∧
    bus'.restartActive = 0#4 ∧
    vex'.mach.data.dmem = vex0.mach.data.dmem ∧
    vex'.mach.data.regs.get .s0 = vex0.mach.data.regs.get .s0 ∧
    vex'.mach.data.regs.get .s1 = vex0.mach.data.regs.get .s1 ∧
    vex'.mach.data.regs.get .ra = retPc ∧
    vex'.mach.data.regs.get .a1 = srcBase + BitVec.ofNat 32 (4 * words.length) := by
  have hInv0 : LoadVerifyInv cid words srcBase retPc vex0.mach.data.dmem
      (vex0.mach.data.regs.get .s0) (vex0.mach.data.regs.get .s1) bus0 bio0 (vex0, bus0, bio0) :=
    ⟨⟨rfl, rfl, rfl, hRa0, bioDisabledFrame_refl hDis0, hRst0, hTaint0, fun _ _ => rfl,
      fun h => h.2.2⟩,
     Or.inl ⟨0, hLenPos, hPc0, hA0, by simpa using hA1, by simpa using hA2,
       fun _ hj _ => absurd hj (Nat.not_lt_zero _), hWq0⟩⟩
  have hPres : ∀ {s0 s1 : FiveCoreState},
      LoadVerifyRun env retPc s0 s1 →
      LoadVerifyInv cid words srcBase retPc vex0.mach.data.dmem
        (vex0.mach.data.regs.get .s0) (vex0.mach.data.regs.get .s1) bus0 bio0 s0 →
      LoadVerifyInv cid words srcBase retPc vex0.mach.data.dmem
        (vex0.mach.data.regs.get .s0) (vex0.mach.data.regs.get .s1) bus0 bio0 s1 := by
    intro s0 s1 hr
    induction hr with
    | refl _ => exact id
    | step hNR hSt _ ih =>
      intro hi
      exact ih (loadVerifyInv_step hLenPos hLenLe hLayout hSrcAl hSrcNW hSrcWords hRetAl hi hNR hSt)
  have hInv' := hPres hRun hInv0
  rcases hInv' with ⟨⟨hDm', hS0', hS1', hRa', hBioF', hRst', _, hOth', _⟩, hPcSt'⟩
  have hPcNe : ∀ j, 34 ≤ j → j < 47 → pc64 retPc ≠ pc64 (vexStage1Pc j) := fun j h1 h2 hEq =>
    hRetOut j h1 h2 (by
      have h32 := congrArg (fun p => p.toBitVec.setWidth 32) hEq
      rwa [pc32_pc64, pc32_pc64] at h32)
  rcases hPcSt' with
    ⟨_, _, hP, _⟩ | ⟨_, _, hP, _⟩ | ⟨_, _, hP, _⟩ | ⟨_, _, hP, _⟩ |
    ⟨_, _, hP, _⟩ | ⟨_, _, _, hP, _⟩ | ⟨_, _, _, hP, _⟩ | ⟨_, _, _, hP, _⟩ |
    ⟨_, _, hP, _⟩ | ⟨_, _, hP, _⟩ | ⟨_, _, hP, _⟩ | ⟨_, _, hP, _⟩ |
    ⟨hP, _⟩ | ⟨_, hA1', _, hDone', hWq'⟩
  · exact absurd (hRet.symm.trans hP) (hPcNe 34 (by omega) (by omega))
  · exact absurd (hRet.symm.trans hP) (hPcNe 35 (by omega) (by omega))
  · exact absurd (hRet.symm.trans hP) (hPcNe 36 (by omega) (by omega))
  · exact absurd (hRet.symm.trans hP) (hPcNe 37 (by omega) (by omega))
  · exact absurd (hRet.symm.trans hP) (hPcNe 38 (by omega) (by omega))
  · exact absurd (hRet.symm.trans hP) (hPcNe 39 (by omega) (by omega))
  · exact absurd (hRet.symm.trans hP) (hPcNe 40 (by omega) (by omega))
  · exact absurd (hRet.symm.trans hP) (hPcNe 41 (by omega) (by omega))
  · exact absurd (hRet.symm.trans hP) (hPcNe 42 (by omega) (by omega))
  · exact absurd (hRet.symm.trans hP) (hPcNe 43 (by omega) (by omega))
  · exact absurd (hRet.symm.trans hP) (hPcNe 44 (by omega) (by omega))
  · exact absurd (hRet.symm.trans hP) (hPcNe 45 (by omega) (by omega))
  · exact absurd (hRet.symm.trans hP) (hPcNe 46 (by omega) (by omega))
  · exact ⟨fun w hw => hDone' w hw hw, hOth', hWq',
      fun c word => onlyCtrl0Wq_countP_imem hWq' c word,
      hBioF'.1, hRst', hDm', hS0', hS1', hRa', hA1'⟩


/-! ## 2B. Constructive Single-Step Helpers & `load_verify` Reachability -/

@[expose] public def overrideBioRead (env : MmioEnv 32) (val : BitVec 32) : MmioEnv 32 :=
  { mmioRead := fun t a bits =>
      if isBioM0AddrB a then val.setWidth bits else env.mmioRead t a bits
    extMip := env.extMip }

private theorem envAgreesNonBio_overrideBioRead (env : MmioEnv 32) (val : BitVec 32) :
    EnvAgreesNonBio env (overrideBioRead env val) := by
  refine ⟨fun t a b hNotBio => ?_, rfl⟩
  have hF : isBioM0AddrB a = false := by
    cases h : isBioM0AddrB a
    · rfl
    · exact absurd ((isBioM0AddrB_eq_true a).mp h) hNotBio
  simp [overrideBioRead, hF]

public theorem overrideBioRead_bio32 (env : MmioEnv 32) (val : BitVec 32) (t : Nat)
    {a : BitVec 32} (hBio : IsBioM0Addr a) :
    (overrideBioRead env val).mmioRead t a 32 = val := by
  simp [overrideBioRead, (isBioM0AddrB_eq_true a).mpr hBio]

private theorem fiveCoreStep_of_noMmio {env : MmioEnv 32}
    {vex vex' : MmioState 32} {bus : AmbaBusState} {bio : BioSystem}
    (hStep : MmioByteStep bao1xCfg vexStage1Bytes BOOT1_START env vex vex')
    (hLog : vex'.mmioLog = vex.mmioLog) :
    FiveCoreStep env (vex, bus, bio) (vex', bus, bio) :=
  .vexStage1 ⟨fun _ _ _ _ => rfl, rfl⟩ hStep
    (show vex'.mmioLog = [] ++ vex.mmioLog from hLog) (.nil (bus, bio))

private theorem fiveCoreStep_of_bioWrite {env : MmioEnv 32}
    {vex vex' : MmioState 32} {bus bus' : AmbaBusState} {bio bio' : BioSystem}
    {addr wv : BitVec 32} (hBio : IsBioM0Addr addr) (hAl : (addr &&& 3#32) = 0#32)
    (hStep : MmioByteStep bao1xCfg vexStage1Bytes BOOT1_START env vex vex')
    (hLog : vex'.mmioLog = .write addr wv 32 :: vex.mmioLog)
    (hBus : AmbaBusStep (bus, bio) (.store { addr := addr, data := wv, strb := 0xF#4 })
      (bus', bio')) :
    FiveCoreStep env (vex, bus, bio) (vex', bus', bio') := by
  have hStrb : strbOfBits addr 32 = 0xF#4 := by unfold strbOfBits; simp [hAl]
  exact .vexStage1 ⟨fun _ _ _ _ => rfl, rfl⟩ hStep
    (show vex'.mmioLog = [.write addr wv 32] ++ vex.mmioLog from hLog)
    (.bioWrite hBio (by rw [hStrb]; exact hBus) (.nil (bus', bio')))

private theorem fiveCoreStep_of_bioRead {env : MmioEnv 32}
    {vex vex' : MmioState 32} {bus bus' : AmbaBusState} {bio bio' : BioSystem}
    {addr val : BitVec 32} (hBio : IsBioM0Addr addr)
    (hStep : MmioByteStep bao1xCfg vexStage1Bytes BOOT1_START (overrideBioRead env val) vex vex')
    (hLog : vex'.mmioLog = .read addr val 32 :: vex.mmioLog)
    (hBus : AmbaBusStep (bus, bio) (.load addr 32 val true) (bus', bio')) :
    FiveCoreStep env (vex, bus, bio) (vex', bus', bio') :=
  .vexStage1 (envAgreesNonBio_overrideBioRead env val) hStep
    (show vex'.mmioLog = [.read addr val 32] ++ vex.mmioLog from hLog)
    (.bioRead hBio hBus (.nil (bus', bio')))

private theorem isEnvBioEvent_of_active {b : AmbaBusState} {ev : BioEvent}
    (hRst : b.restartActive = 0#4) (hAct : IsActiveEnvBioEvent ev) : IsEnvBioEvent b ev := by
  rcases hAct with ⟨_, h'⟩
  cases ev with
  | coreStep _ _ => dsimp only [IsEnvBioEvent]; rw [hRst]; exact BitVec.getLsbD_zero
  | quantumTick mask _ => dsimp only [IsEnvBioEvent]; rw [hRst]; exact BitVec.and_zero
  | pinChange _ => trivial
  | dmaReqSet _ => exact h'
  | host _ => exact h'

public theorem fiveCoreSteps_of_bioTrace {env : MmioEnv 32} {vex : MmioState 32}
    {bus : AmbaBusState} (hRst : bus.restartActive = 0#4) :
    ∀ (evs : List BioEvent) (bio : BioSystem),
      (∀ ev ∈ evs, IsActiveEnvBioEvent ev) →
      FiveCoreSteps env (vex, bus, bio) (vex, bus, runTrace bio evs)
  | [], _, _ => .refl _
  | ev :: rest, bio, hAll =>
    .step (.busTau (.bioStep bus bio ev
        (Or.inr (isEnvBioEvent_of_active hRst (hAll ev (List.mem_cons_self ..))))))
      (fiveCoreSteps_of_bioTrace hRst rest _ (fun e he => hAll e (List.mem_cons_of_mem _ he)))

private theorem ambaBus_load_imem_fresh {b : AmbaBusState} {bio : BioSystem}
    {cid : CoreId} {word : BitVec 10} (hDis : bio.coreEnabled.get cid = false) :
    let fresh := (bio.shared.imems.get cid).readWord word
    AmbaBusStep (b, bio) (.load (imemWordAddr cid word) 32 fresh true)
      ({ b with imemLatch := fresh }, bio) := by
  have hProps := imemWordAddr_props cid word
  have hDec := decodeBioRead_imemWordAddr cid word
  refine .load _ _ _ _ _ _ _ _ hProps.1 ?_
  by_cases hT : b.cfgTainted = true
  · simp [LoadBioSem, hT]
  · simp [LoadBioSem, hT, hProps.2.1, hDec, hDis]

public theorem step_noMmio_ex {env : MmioEnv 32}
    {vex : MmioState 32} {bus : AmbaBusState} {bio : BioSystem}
    {regs' : RegFile 32} {dmem' : Mem 32} {pc' : BitVec 32}
    (hStep : MmioByteStep bao1xCfg vexStage1Bytes BOOT1_START env vex
      (mkNextState env vex regs' dmem' pc' vex.mmioLog)) :
    ∃ vex' : MmioState 32,
      FiveCoreStep env (vex, bus, bio) (vex', bus, bio) ∧
      vex'.mach.pc = pc64 pc' ∧ vex'.mach.data.regs = regs' ∧ vex'.mach.data.dmem = dmem' :=
  ⟨_, fiveCoreStep_of_noMmio hStep rfl, rfl, rfl, rfl⟩

public theorem step_bioWrite_ex {env : MmioEnv 32}
    {vex : MmioState 32} {bus : AmbaBusState} {bio : BioSystem}
    {addr wv pc' : BitVec 32} (hBio : IsBioM0Addr addr) (hAl : (addr &&& 3#32) = 0#32)
    (hStep : MmioByteStep bao1xCfg vexStage1Bytes BOOT1_START env vex
      (mkNextState env vex vex.mach.data.regs vex.mach.data.dmem pc'
        (.write addr wv 32 :: vex.mmioLog))) :
    ∃ (vex' : MmioState 32) (bus' : AmbaBusState),
      FiveCoreStep env (vex, bus, bio) (vex', bus', bio) ∧
      vex'.mach.pc = pc64 pc' ∧ vex'.mach.data.regs = vex.mach.data.regs ∧
      vex'.mach.data.dmem = vex.mach.data.dmem ∧
      bus'.wq = bus.wq ++ [(bus.next, .write { addr := addr, data := wv, strb := 0xF#4 })] ∧
      bus'.restartActive = bus.restartActive ∧ bus'.cfgTainted = bus.cfgTainted ∧
      bus'.pclkSnap = bus.pclkSnap ∧ bus'.imemLatch = bus.imemLatch :=
  ⟨_, _, fiveCoreStep_of_bioWrite hBio hAl hStep rfl
    (.store bus bio _ (nextPclkCtrlEn bus.pclkCtrlEn _) hBio (Or.inr (nextPclkCtrlEn_rel _ _))),
    rfl, rfl, rfl, rfl, rfl, by simp [storeTaintsCfg_aligned_full hAl], rfl, rfl⟩

public theorem step_bioRead_ex {env : MmioEnv 32}
    {vex : MmioState 32} {bus bus' : AmbaBusState} {bio bio' : BioSystem}
    {rd : Reg} {addr val pc' : BitVec 32} (hBio : IsBioM0Addr addr)
    (hStep : MmioByteStep bao1xCfg vexStage1Bytes BOOT1_START (overrideBioRead env val) vex
      (mkNextState (overrideBioRead env val) vex (vex.mach.data.regs.set rd val) vex.mach.data.dmem
        pc' (.read addr val 32 :: vex.mmioLog)))
    (hBus : AmbaBusStep (bus, bio) (.load addr 32 val true) (bus', bio')) :
    ∃ vex' : MmioState 32,
      FiveCoreStep env (vex, bus, bio) (vex', bus', bio') ∧
      vex'.mach.pc = pc64 pc' ∧ vex'.mach.data.regs = vex.mach.data.regs.set rd val ∧
      vex'.mach.data.dmem = vex.mach.data.dmem :=
  ⟨_, fiveCoreStep_of_bioRead hBio hStep rfl hBus, rfl, rfl, rfl⟩

private theorem load_verify_one_word_reaches {env : MmioEnv 32}
    {cid : CoreId} {words : List (BitVec 32)} {srcBase retPc s0v s1v : BitVec 32}
    {k : Nat} (hk : k < words.length) (hLenLe : words.length ≤ 1024)
    {vex : MmioState 32} {bus : AmbaBusState} {bio0 bio : BioSystem}
    (hLayout : Bao1xMmioMemLayout vex.mach.data.dmem)
    (hSrcAl : srcBase.toNat % 4 = 0)
    (hSrcNW : srcBase.toNat + 4 * words.length < 2 ^ 32)
    (hSrcW : Mem.loadInt vex.mach.data.dmem (srcBase + BitVec.ofNat 32 (4 * k)) 4 =
      some (words[k].toNat : Int))
    (hPc : vex.mach.pc = pc64 (vexStage1Pc 34))
    (hA0 : vex.mach.data.regs.get .a0 = imemWordAddr cid (BitVec.ofNat 10 k))
    (hA1 : vex.mach.data.regs.get .a1 = srcBase + BitVec.ofNat 32 (4 * k))
    (hA2 : vex.mach.data.regs.get .a2 = BitVec.ofNat 32 (words.length - k))
    (hS0 : vex.mach.data.regs.get .s0 = s0v)
    (hS1 : vex.mach.data.regs.get .s1 = s1v)
    (hRa : vex.mach.data.regs.get .ra = retPc)
    (hWq : bus.wq = []) (hRst : bus.restartActive = 0#4) (hTaint : bus.cfgTainted = false)
    (hBioF : BioDisabledFrame bio0 bio)
    (hDone : DonePrefix cid words k bio)
    (hOther : ∀ c' : CoreId, c' ≠ cid → bio.shared.imems.get c' = bio0.shared.imems.get c') :
    ∃ vex' bus' bio',
      FiveCoreSteps env (vex, bus, bio) (vex', bus', bio') ∧
      vex'.mach.pc = pc64 (vexStage1Pc 42) ∧
      vex'.mach.data.dmem = vex.mach.data.dmem ∧
      vex'.mach.data.regs.get .a0 = imemWordAddr cid (BitVec.ofNat 10 k) ∧
      vex'.mach.data.regs.get .a1 = srcBase + BitVec.ofNat 32 (4 * k) ∧
      vex'.mach.data.regs.get .a2 = BitVec.ofNat 32 (words.length - k) ∧
      vex'.mach.data.regs.get .s0 = s0v ∧
      vex'.mach.data.regs.get .s1 = s1v ∧
      vex'.mach.data.regs.get .ra = retPc ∧
      bus'.wq = [] ∧ bus'.restartActive = 0#4 ∧ bus'.cfgTainted = false ∧
      bus'.pclkSnap = bus.pclkSnap ∧
      BioDisabledFrame bio0 bio' ∧
      DonePrefix cid words (k + 1) bio' ∧
      (∀ c' : CoreId, c' ≠ cid → bio'.shared.imems.get c' = bio0.shared.imems.get c') := by
  let word := BitVec.ofNat 10 k
  let addr := imemWordAddr cid word
  let target := words[k]
  let cur := (bio.shared.imems.get cid).readWord word
  have hProps := imemWordAddr_props cid word
  have hP33 : vexStage1Pc 34 + 4#32 = vexStage1Pc 35 := by decide
  have hP34 : vexStage1Pc 35 + 4#32 = vexStage1Pc 36 := by decide
  have hP35 : vexStage1Pc 36 + 4#32 = vexStage1Pc 37 := by decide
  have hP36f : vexStage1Pc 37 + 4#32 = vexStage1Pc 38 := by decide
  have hP36t : vexStage1Pc 37 + (20 : Int64).toBitVec.setWidth 32 = vexStage1Pc 42 := by decide
  have hP37 : vexStage1Pc 38 + 4#32 = vexStage1Pc 39 := by decide
  have hP38 : vexStage1Pc 39 + 4#32 = vexStage1Pc 40 := by decide
  have hP39 : vexStage1Pc 40 + 4#32 = vexStage1Pc 41 := by decide
  have hP40f : vexStage1Pc 41 + 4#32 = vexStage1Pc 42 := by decide
  have hP40t : vexStage1Pc 41 + (-8 : Int64).toBitVec.setWidth 32 = vexStage1Pc 39 := by decide
  -- PC 33: `LW t1, 0(a1)`
  obtain ⟨st1, hStep33, hPc1, hReg1, hDm1⟩ := step_noMmio_ex (bus := bus) (bio := bio)
    (stage1Step_mem_lw (i := 34) (by decide) hPc rfl
      (by rw [hA1]; exact BitVec.add_zero _) (srcAddr_aligned hSrcAl (by omega)) hSrcW)
  rw [hP33] at hPc1
  -- PC 34: `LW t0, 0(a0)` (pre-read #1)
  have hM34 := stage1Step_mmio_lw (env := overrideBioRead env cur) (st := st1) (i := 35)
    (by decide) (by rw [hDm1]; exact hLayout) hPc1 rfl
    (by rw [hReg1, regFile_get_set_of_ne _ (by decide), hA0]; exact BitVec.add_zero _)
    (isAligned_w32_of_and3 hProps.2.1) hProps.1
  rw [overrideBioRead_bio32 env cur st1.tick hProps.1] at hM34
  obtain ⟨st2, hStep34, hPc2, hReg2, hDm2⟩ :=
    step_bioRead_ex hProps.1 hM34 (ambaBus_load_imem_fresh (hBioF.1 cid))
  rw [hP34] at hPc2
  -- PC 35: `LW t0, 0(a0)` (pre-read #2)
  have hM35 := stage1Step_mmio_lw (env := overrideBioRead env cur) (st := st2) (i := 36)
    (by decide) (by rw [hDm2, hDm1]; exact hLayout) hPc2 rfl
    (by
      rw [hReg2, regFile_get_set_of_ne _ (by decide), hReg1,
          regFile_get_set_of_ne _ (by decide), hA0]
      exact BitVec.add_zero _)
    (isAligned_w32_of_and3 hProps.2.1) hProps.1
  rw [overrideBioRead_bio32 env cur st2.tick hProps.1] at hM35
  obtain ⟨st3, hStep35, hPc3, hReg3, hDm3⟩ :=
    step_bioRead_ex hProps.1 hM35
      (ambaBus_load_imem_fresh (b := { bus with imemLatch := cur }) (hBioF.1 cid))
  rw [hP35] at hPc3
  have hDm3Eq : st3.mach.data.dmem = vex.mach.data.dmem := hDm3.trans (hDm2.trans hDm1)
  have hSt3T0 : st3.mach.data.regs.get .t0 = cur := by
    rw [hReg3, regFile_get_set_same _ (by decide)]
  have hSt3T1 : st3.mach.data.regs.get .t1 = target := by
    rw [hReg3, regFile_get_set_of_ne _ (by decide), hReg2, regFile_get_set_of_ne _ (by decide),
        hReg1, regFile_get_set_same _ (by decide)]
  have hSt3A0 : st3.mach.data.regs.get .a0 = addr := by
    rw [hReg3, regFile_get_set_of_ne _ (by decide), hReg2, regFile_get_set_of_ne _ (by decide),
        hReg1, regFile_get_set_of_ne _ (by decide), hA0]
  have hSt3A1 : st3.mach.data.regs.get .a1 = srcBase + BitVec.ofNat 32 (4 * k) := by
    rw [hReg3, regFile_get_set_of_ne _ (by decide), hReg2, regFile_get_set_of_ne _ (by decide),
        hReg1, regFile_get_set_of_ne _ (by decide), hA1]
  have hSt3A2 : st3.mach.data.regs.get .a2 = BitVec.ofNat 32 (words.length - k) := by
    rw [hReg3, regFile_get_set_of_ne _ (by decide), hReg2, regFile_get_set_of_ne _ (by decide),
        hReg1, regFile_get_set_of_ne _ (by decide), hA2]
  have hSt3S0 : st3.mach.data.regs.get .s0 = s0v := by
    rw [hReg3, regFile_get_set_of_ne _ (by decide), hReg2, regFile_get_set_of_ne _ (by decide),
        hReg1, regFile_get_set_of_ne _ (by decide), hS0]
  have hSt3S1 : st3.mach.data.regs.get .s1 = s1v := by
    rw [hReg3, regFile_get_set_of_ne _ (by decide), hReg2, regFile_get_set_of_ne _ (by decide),
        hReg1, regFile_get_set_of_ne _ (by decide), hS1]
  have hSt3Ra : st3.mach.data.regs.get .ra = retPc := by
    rw [hReg3, regFile_get_set_of_ne _ (by decide), hReg2, regFile_get_set_of_ne _ (by decide),
        hReg1, regFile_get_set_of_ne _ (by decide), hRa]
  let b3 : AmbaBusState := { { bus with imemLatch := cur } with imemLatch := cur }
  have hPre : FiveCoreSteps env (vex, bus, bio) (st3, b3, bio) :=
    .step hStep33 (.step hStep34 (.step hStep35 (.refl _)))
  by_cases hEq : cur = target
  · have hBr := stage1Step_br (env := env) (st := st3) (i := 37) (by decide) .beq hPc3 rfl
      (fun _ => by rw [hP36t]; decide)
    have hCond : BrKind.beq.eval (st3.mach.data.regs.get .t0) (st3.mach.data.regs.get .t1) = true :=
      by rw [hSt3T0, hSt3T1, hEq]; simp [BrKind.eval]
    simp only [hCond, ↓reduceIte, hP36t] at hBr
    obtain ⟨st4, hStep36, hPc4, hReg4, hDm4⟩ := step_noMmio_ex (bus := b3) (bio := bio) hBr
    exact ⟨st4, b3, bio, hPre.trans (.single hStep36), hPc4, hDm4.trans hDm3Eq,
      by rw [hReg4, hSt3A0], by rw [hReg4, hSt3A1], by rw [hReg4, hSt3A2],
      by rw [hReg4, hSt3S0], by rw [hReg4, hSt3S1], by rw [hReg4, hSt3Ra],
      hWq, hRst, hTaint, rfl, hBioF, donePrefix_succ hk hDone hEq, hOther⟩
  · have hBr := stage1Step_br (env := env) (st := st3) (i := 37) (by decide) .beq hPc3 rfl
      (fun _ => by rw [hP36t]; decide)
    have hCond : BrKind.beq.eval (st3.mach.data.regs.get .t0) (st3.mach.data.regs.get .t1) =
        false := by rw [hSt3T0, hSt3T1]; exact beq_false_of_ne hEq
    simp only [hCond, Bool.false_eq_true, ↓reduceIte, hP36f] at hBr
    obtain ⟨st4, hStep36, hPc4, hReg4, hDm4⟩ := step_noMmio_ex (bus := b3) (bio := bio) hBr
    have hSt4T1 : st4.mach.data.regs.get .t1 = target := by rw [hReg4, hSt3T1]
    have hM37 := stage1Step_mmio_sw (env := env) (st := st4) (i := 38) (by decide)
      (by rw [hDm4, hDm3Eq]; exact hLayout) hPc4 rfl
      (by rw [hReg4, hSt3A0]; exact BitVec.add_zero _)
      (isAligned_w32_of_and3 hProps.2.1) hProps.1
    rw [hSt4T1] at hM37
    obtain ⟨st5, b5, hStep37, hPc5, hReg5, hDm5, hB5Wq0, hB5Rst, hB5Taint, hB5Sn, _⟩ :=
      step_bioWrite_ex (bus := b3) (bio := bio) hProps.1 hProps.2.1 hM37
    rw [hP37] at hPc5
    have hB5Wq : b5.wq = [(b3.next, .write { addr := addr, data := target, strb := 0xF#4 })] := by
      rw [hB5Wq0]; dsimp only [b3]; rw [hWq]; rfl
    have hB5TaintF : b5.cfgTainted = false := hB5Taint.trans hTaint
    let bio' := applyHostAction bio (.writeImem cid word target)
    let b6 : AmbaBusState := { b5 with wq := b5.wq.eraseIdx 0 }
    have hStepCommit : FiveCoreStep env (st5, b5, bio) (st5, b6, bio') := by
      have hPos : 0 < b5.wq.length := by rw [hB5Wq]; simp
      let idx0 : Fin b5.wq.length := ⟨0, hPos⟩
      have hAt0 : (b5.wq[idx0]).2 =
          BusOp.write { addr := addr, data := target, strb := 0xF#4 } := by
        change (b5.wq[0]'hPos).2 = _; simp [hB5Wq]
      have hDec := decodeBioWriteAddr_imemWordAddr cid word target
      have hMod : isModeledBusOp (b5.wq[idx0]).2 = true := by
        rw [hAt0]; dsimp only [isModeledBusOp]; simp [addr, hProps.2.1, hDec]
      have hTaintEq : (b5.cfgTainted || !isModeledBusOp (b5.wq[idx0]).2) = b5.cfgTainted := by
        rw [hMod]; simp
      have hCntLe : b5.wq.countP (isWriteToImemPort cid) ≤ 1 :=
        Nat.le_trans List.countP_le_length (by rw [hB5Wq]; simp)
      have hCm : AmbaBusStep (b5, bio) .tau (b6, bio') := by
        have h := AmbaBusStep.commitOp b5 bio bio' idx0 b5.imemLatch b5.restartActive
          (canCommit_head b5.wq hPos) (by
            unfold CommitOpSem; rw [hAt0]
            simp [addr, hB5TaintF, hProps.2.1, hDec, hCntLe, bio'])
        rw [hTaintEq] at h
        exact h
      exact .busTau hCm
    have hDisCid : bio.coreEnabled.get cid = false := hBioF.1 cid
    have hBioF' : BioDisabledFrame bio0 bio' := by
      dsimp only [bio']; simp only [applyHostAction, hDisCid, Bool.false_eq_true, ↓reduceIte]
      exact hBioF
    have hOther' : ∀ c' : CoreId, c' ≠ cid →
        bio'.shared.imems.get c' = bio0.shared.imems.get c' := by
      intro c' hc'
      dsimp only [bio']; simp only [applyHostAction, hDisCid, Bool.false_eq_true, ↓reduceIte]
      rw [Vec4.get_set_of_ne _ hc'.symm]; exact hOther c' hc'
    have hDone' : DonePrefix cid words (k + 1) bio' := by
      apply donePrefix_succ hk
      · intro j hj hw
        dsimp only [bio']
        simp only [applyHostAction, hDisCid, Bool.false_eq_true, ↓reduceIte, Vec4.get_set_same]
        have hNeW : word ≠ BitVec.ofNat 10 j := by
          intro hW; have hN := congrArg BitVec.toNat hW
          simp only [word, BitVec.toNat_ofNat] at hN; omega
        rw [WordMem.readWord_writeWord_ne _ hNeW]; exact hDone j hj hw
      · dsimp only [bio', word, target]
        simp only [applyHostAction, hDisCid, Bool.false_eq_true, ↓reduceIte,
          Vec4.get_set_same, WordMem.readWord_writeWord_same]
    have hRamT : (bio'.shared.imems.get cid).readWord word = target := hDone' k (by omega) hk
    have hB6Wq : b6.wq = [] := by dsimp only [b6]; rw [hB5Wq]; rfl
    have hDm5Eq : st5.mach.data.dmem = vex.mach.data.dmem := hDm5.trans (hDm4.trans hDm3Eq)
    have hReg5Eq : st5.mach.data.regs = st3.mach.data.regs := hReg5.trans hReg4
    -- PC 38: `LW t0, 0(a0)` (verify read #1)
    have hM38 := stage1Step_mmio_lw (env := overrideBioRead env target) (st := st5) (i := 39)
      (by decide) (by rw [hDm5Eq]; exact hLayout) hPc5 rfl
      (by rw [hReg5Eq, hSt3A0]; exact BitVec.add_zero _)
      (isAligned_w32_of_and3 hProps.2.1) hProps.1
    rw [overrideBioRead_bio32 env target st5.tick hProps.1] at hM38
    have hLd38 := ambaBus_load_imem_fresh (b := b6) (word := word) (hBioF'.1 cid)
    dsimp only at hLd38; rw [hRamT] at hLd38
    obtain ⟨st6, hStep38, hPc6, hReg6, hDm6⟩ := step_bioRead_ex hProps.1 hM38 hLd38
    rw [hP38] at hPc6
    -- PC 39: `LW t0, 0(a0)` (verify read #2)
    have hM39 := stage1Step_mmio_lw (env := overrideBioRead env target) (st := st6) (i := 40)
      (by decide) (by rw [hDm6, hDm5Eq]; exact hLayout) hPc6 rfl
      (by rw [hReg6, regFile_get_set_of_ne _ (by decide), hReg5Eq, hSt3A0]; exact BitVec.add_zero _)
      (isAligned_w32_of_and3 hProps.2.1) hProps.1
    rw [overrideBioRead_bio32 env target st6.tick hProps.1] at hM39
    let b7 : AmbaBusState := { b6 with imemLatch := target }
    have hLd39 := ambaBus_load_imem_fresh (b := b7) (word := word) (hBioF'.1 cid)
    dsimp only at hLd39; rw [hRamT] at hLd39
    obtain ⟨st7, hStep39, hPc7, hReg7, hDm7⟩ := step_bioRead_ex hProps.1 hM39 hLd39
    rw [hP39] at hPc7
    let b8 : AmbaBusState := { b7 with imemLatch := target }
    -- PC 40: `BNE t0, t1, -8` -> NOT taken!
    have hBr40 := stage1Step_br (env := env) (st := st7) (i := 41) (by decide) .bne hPc7 rfl
      (fun _ => by rw [hP40t]; decide)
    have hSt7T0 : st7.mach.data.regs.get .t0 = target := by
      rw [hReg7, regFile_get_set_same _ (by decide)]
    have hSt7T1 : st7.mach.data.regs.get .t1 = target := by
      rw [hReg7, regFile_get_set_of_ne _ (by decide), hReg6, regFile_get_set_of_ne _ (by decide),
          hReg5Eq, hSt3T1]
    have hCond40 : BrKind.bne.eval (st7.mach.data.regs.get .t0) (st7.mach.data.regs.get .t1) =
        false := by rw [hSt7T0, hSt7T1]; simp [BrKind.eval]
    simp only [hCond40, Bool.false_eq_true, ↓reduceIte, hP40f] at hBr40
    obtain ⟨st8, hStep40, hPc8, hReg8, hDm8⟩ := step_noMmio_ex (bus := b8) (bio := bio') hBr40
    refine ⟨st8, b8, bio',
      hPre.trans (.step hStep36 (.step hStep37 (.step hStepCommit
        (.step hStep38 (.step hStep39 (.step hStep40 (.refl _))))))),
      hPc8, hDm8.trans (hDm7.trans (hDm6.trans hDm5Eq)),
      by rw [hReg8, hReg7, regFile_get_set_of_ne _ (by decide), hReg6,
             regFile_get_set_of_ne _ (by decide), hReg5Eq, hSt3A0],
      by rw [hReg8, hReg7, regFile_get_set_of_ne _ (by decide), hReg6,
             regFile_get_set_of_ne _ (by decide), hReg5Eq, hSt3A1],
      by rw [hReg8, hReg7, regFile_get_set_of_ne _ (by decide), hReg6,
             regFile_get_set_of_ne _ (by decide), hReg5Eq, hSt3A2],
      by rw [hReg8, hReg7, regFile_get_set_of_ne _ (by decide), hReg6,
             regFile_get_set_of_ne _ (by decide), hReg5Eq, hSt3S0],
      by rw [hReg8, hReg7, regFile_get_set_of_ne _ (by decide), hReg6,
             regFile_get_set_of_ne _ (by decide), hReg5Eq, hSt3S1],
      by rw [hReg8, hReg7, regFile_get_set_of_ne _ (by decide), hReg6,
             regFile_get_set_of_ne _ (by decide), hReg5Eq, hSt3Ra],
      hB6Wq, hB5Rst.trans hRst, hB5TaintF, hB5Sn, hBioF', hDone', hOther'⟩

public theorem load_verify_loop_reaches {env : MmioEnv 32}
    {cid : CoreId} {words : List (BitVec 32)} {srcBase retPc s0v s1v : BitVec 32}
    (hLenLe : words.length ≤ 1024)
    (hSrcAl : srcBase.toNat % 4 = 0)
    (hSrcNW : srcBase.toNat + 4 * words.length < 2 ^ 32)
    (hRetAl : retPc.toNat % 2 = 0) :
    ∀ (rem k : Nat) (vex : MmioState 32) (bus : AmbaBusState) (bio0 bio : BioSystem),
      0 < rem → k + rem = words.length →
      Bao1xMmioMemLayout vex.mach.data.dmem →
      (∀ (j : Nat) (hj : j < words.length),
        Mem.loadInt vex.mach.data.dmem (srcBase + BitVec.ofNat 32 (4 * j)) 4 =
          some (words[j].toNat : Int)) →
      vex.mach.pc = pc64 (vexStage1Pc 34) →
      vex.mach.data.regs.get .a0 = imemWordAddr cid (BitVec.ofNat 10 k) →
      vex.mach.data.regs.get .a1 = srcBase + BitVec.ofNat 32 (4 * k) →
      vex.mach.data.regs.get .a2 = BitVec.ofNat 32 rem →
      vex.mach.data.regs.get .s0 = s0v →
      vex.mach.data.regs.get .s1 = s1v →
      vex.mach.data.regs.get .ra = retPc →
      bus.wq = [] → bus.restartActive = 0#4 → bus.cfgTainted = false →
      BioDisabledFrame bio0 bio →
      DonePrefix cid words k bio →
      (∀ c' : CoreId, c' ≠ cid → bio.shared.imems.get c' = bio0.shared.imems.get c') →
      ∃ vex' bus' bio',
        FiveCoreSteps env (vex, bus, bio) (vex', bus', bio') ∧
        vex'.mach.pc = pc64 retPc ∧
        vex'.mach.data.dmem = vex.mach.data.dmem ∧
        vex'.mach.data.regs.get .a1 = srcBase + BitVec.ofNat 32 (4 * words.length) ∧
        vex'.mach.data.regs.get .s0 = s0v ∧
        vex'.mach.data.regs.get .s1 = s1v ∧
        bus'.wq = [] ∧ bus'.restartActive = 0#4 ∧ bus'.cfgTainted = false ∧
        bus'.pclkSnap = bus.pclkSnap ∧
        BioDisabledFrame bio0 bio' ∧
        DonePrefix cid words words.length bio' ∧
        (∀ c' : CoreId, c' ≠ cid → bio'.shared.imems.get c' = bio0.shared.imems.get c') := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ hPos; omega
  | succ m ih =>
    intro k vex bus bio0 bio _ hSum hLayout hSrcWords hPc hA0 hA1 hA2 hS0 hS1 hRa
      hWq hRst hTaint hBioF hDone hOther
    have hk : k < words.length := by omega
    have hRemEq : words.length - k = m + 1 := by omega
    obtain ⟨v41, b41, bio41, hS41, hPc41, hDm41, hA0_41, hA1_41, hA2_41, hS0_41, hS1_41, hRa_41,
      hWq41, hRst41, hTaint41, hSn41, hF41, hD41, hO41⟩ :=
      load_verify_one_word_reaches hk hLenLe hLayout hSrcAl hSrcNW (hSrcWords k hk)
        hPc hA0 hA1 (by rw [hRemEq]; exact hA2) hS0 hS1 hRa hWq hRst hTaint hBioF hDone hOther
    have hP41 : vexStage1Pc 42 + 4#32 = vexStage1Pc 43 := by decide
    have hP42 : vexStage1Pc 43 + 4#32 = vexStage1Pc 44 := by decide
    have hP43 : vexStage1Pc 44 + 4#32 = vexStage1Pc 45 := by decide
    have hP44f : vexStage1Pc 45 + 4#32 = vexStage1Pc 46 := by decide
    have hP44t : vexStage1Pc 45 + (-44 : Int64).toBitVec.setWidth 32 = vexStage1Pc 34 := by decide
    obtain ⟨v42, hSt41, hPc42, hReg42, hDm42⟩ := step_noMmio_ex (bus := b41) (bio := bio41)
      (stage1Step_addi (i := 42) (by decide) hPc41 rfl)
    rw [hP41] at hPc42
    obtain ⟨v43, hSt42, hPc43, hReg43, hDm43⟩ := step_noMmio_ex (bus := b41) (bio := bio41)
      (stage1Step_addi (i := 43) (by decide) hPc42 rfl)
    rw [hP42] at hPc43
    obtain ⟨v44, hSt43, hPc44, hReg44, hDm44⟩ := step_noMmio_ex (bus := b41) (bio := bio41)
      (stage1Step_addi (i := 44) (by decide) hPc43 rfl)
    rw [hP43] at hPc44
    have hDm44Eq : v44.mach.data.dmem = vex.mach.data.dmem :=
      hDm44.trans (hDm43.trans (hDm42.trans hDm41))
    have hA1Next : v44.mach.data.regs.get .a1 = srcBase + BitVec.ofNat 32 (4 * (k + 1)) := by
      rw [hReg44, regFile_get_set_of_ne _ (by decide), hReg43, regFile_get_set_of_ne _ (by decide),
          hReg42, regFile_get_set_same _ (by decide), hA1_41, BitVec.add_assoc]
      congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      change (4 * k % 2 ^ 32 + 4) % 2 ^ 32 = 4 * (k + 1) % 2 ^ 32; omega
    have hA0Next : v44.mach.data.regs.get .a0 =
        HW_BIO_IMEM_BASE cid + BitVec.ofNat 32 (4 * (k + 1)) := by
      rw [hReg44, regFile_get_set_of_ne _ (by decide), hReg43, regFile_get_set_same _ (by decide),
          hReg42, regFile_get_set_of_ne _ (by decide), hA0_41]
      exact imemWordAddr_add4 cid (by omega)
    have hA2Next : v44.mach.data.regs.get .a2 = BitVec.ofNat 32 m := by
      rw [hReg44, regFile_get_set_same _ (by decide), hReg43, regFile_get_set_of_ne _ (by decide),
          hReg42, regFile_get_set_of_ne _ (by decide), hA2_41, hRemEq]
      exact bv32_add_neg1_succ m
    have hS0Next : v44.mach.data.regs.get .s0 = s0v := by
      rw [hReg44, regFile_get_set_of_ne _ (by decide), hReg43, regFile_get_set_of_ne _ (by decide),
          hReg42, regFile_get_set_of_ne _ (by decide), hS0_41]
    have hS1Next : v44.mach.data.regs.get .s1 = s1v := by
      rw [hReg44, regFile_get_set_of_ne _ (by decide), hReg43, regFile_get_set_of_ne _ (by decide),
          hReg42, regFile_get_set_of_ne _ (by decide), hS1_41]
    have hRaNext : v44.mach.data.regs.get .ra = retPc := by
      rw [hReg44, regFile_get_set_of_ne _ (by decide), hReg43, regFile_get_set_of_ne _ (by decide),
          hReg42, regFile_get_set_of_ne _ (by decide), hRa_41]
    have hTo44 : FiveCoreSteps env (vex, bus, bio) (v44, b41, bio41) :=
      hS41.trans (.step hSt41 (.step hSt42 (.step hSt43 (.refl _))))
    have hBr44 := stage1Step_br (env := env) (st := v44) (i := 45) (by decide) .bne hPc44 rfl
      (fun _ => by rw [hP44t]; decide)
    cases m with
    | zero =>
      have hCond : BrKind.bne.eval (v44.mach.data.regs.get .a2) (v44.mach.data.regs.get .x0) =
          false := by rw [hA2Next, regFile_get_x0]; decide
      simp only [hCond, Bool.false_eq_true, ↓reduceIte, hP44f] at hBr44
      obtain ⟨v45, hSt44, hPc45, hReg45, hDm45⟩ := step_noMmio_ex (bus := b41) (bio := bio41) hBr44
      have hTgt : (retPc + (0 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 = retPc :=
        bv32_even_and_not1 hRetAl
      have hJalr := stage1Step_jalr (env := env) (st := v45) (i := 46) (by decide) hPc45 rfl
        (by rw [hReg45, hRaNext]) (by rw [hTgt]; exact hRetAl)
      rw [regFile_set_x0, hTgt] at hJalr
      obtain ⟨vRet, hSt45, hPcRet, hRegRet, hDmRet⟩ :=
        step_noMmio_ex (bus := b41) (bio := bio41) hJalr
      have hK1 : k + 1 = words.length := by omega
      exact ⟨vRet, b41, bio41, hTo44.trans (.step hSt44 (.step hSt45 (.refl _))), hPcRet,
        hDmRet.trans (hDm45.trans hDm44Eq),
        by rw [hRegRet, hReg45, hA1Next, hK1],
        by rw [hRegRet, hReg45, hS0Next], by rw [hRegRet, hReg45, hS1Next],
        hWq41, hRst41, hTaint41, hSn41, hF41, by rw [← hK1]; exact hD41, hO41⟩
    | succ m' =>
      have hCond : BrKind.bne.eval (v44.mach.data.regs.get .a2) (v44.mach.data.regs.get .x0) =
          true := by
        rw [hA2Next, regFile_get_x0]; unfold BrKind.eval; apply bne_iff_ne.mpr; intro hZ
        have hN := congrArg BitVec.toNat hZ; simp only [BitVec.toNat_ofNat] at hN; omega
      simp only [hCond, ↓reduceIte, hP44t] at hBr44
      obtain ⟨vLoop, hSt44, hPcL, hRegL, hDmL⟩ := step_noMmio_ex (bus := b41) (bio := bio41) hBr44
      have hDmLEq : vLoop.mach.data.dmem = vex.mach.data.dmem := hDmL.trans hDm44Eq
      have hA0Im : vLoop.mach.data.regs.get .a0 = imemWordAddr cid (BitVec.ofNat 10 (k + 1)) := by
        rw [hRegL, hA0Next, imemWordAddr_eq_base_add cid (by omega)]
      obtain ⟨vex', bus', bio', hRest, hPc', hDm', hA1', hS0', hS1', hWq', hRst', hTaint', hSn',
        hF', hD', hO'⟩ := ih (k + 1) vLoop b41 bio0 bio41 (Nat.succ_pos m') (by omega)
        (by rw [hDmLEq]; exact hLayout) (by rw [hDmLEq]; exact hSrcWords)
        hPcL hA0Im (by rw [hRegL, hA1Next]) (by rw [hRegL, hA2Next])
        (by rw [hRegL, hS0Next]) (by rw [hRegL, hS1Next]) (by rw [hRegL, hRaNext])
        hWq41 hRst41 hTaint41 hF41 hD41 hO41
      exact ⟨vex', bus', bio', hTo44.trans (.step hSt44 hRest), hPc',
        hDm'.trans hDmLEq, hA1', hS0', hS1', hWq', hRst', hTaint', hSn'.trans hSn41, hF', hD', hO'⟩


/-! ## 2C. Tier-0 Axiom Hygiene Certificates (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.vexStage1_fetchDecode_at' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.vexStage1_fetchDecode_at

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.vexStage1_load_verify_safety' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.vexStage1_load_verify_safety

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.load_verify_loop_reaches' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.load_verify_loop_reaches

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
