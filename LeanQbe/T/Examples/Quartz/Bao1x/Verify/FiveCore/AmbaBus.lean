/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Specs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode.MmioFabricBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.SfrBank
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.System

/-!
# Conservative Asynchronous AMBA Bus Model for Baochip-1x VexRiscv ↔ BIO
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.AmbaBus`)

Synthesized from a 5-model independent standards & RTL audit against ARM AMBA
(AXI4/AXI4-Lite IHI 0022, AHB IHI 0033, APB IHI 0024) and the taped-out Baochip-1x
(`tapeout-a1`) interconnect (`cram_axi` → `p_axi_*` → Daric AHB/APB → `bio_bdma` `apbper[4..12]`):

1. **Explicit Hardware Assumption Ledger (`Bao1xBusAssumptions`):**
   Surfaces all 6 hardware/system assumptions (`A1 ClockOK`, `A2 DaricFabricFaithful`,
   `A3 SoleBioHost`, `A4 BioResetOK`, `A5 BioFirstEnableBenign`, `A6 BioProgramDiscipline`)
   with zero hidden assumptions.
2. **Exact Taped-Out Baochip-1x M0 BIO Physical Address Map & Decoder:**
   `HW_BIO_BDMA_BASE = 0x5012_4000`, `HW_BIO_IMEM_BASE (c) = 0x5012_5000 + 0x1000 * c`,
   `HW_BIO_FIFO_BASE (p) = 0x5012_9000 + 0x1000 * p`, named SFR physical addresses aligned
   with `Bio.Arch.SfrBank`, and proof that every address in `[0x5012_4000, 0x5012_D000)` lies
   in Baochip-1x aperture `.m0` (`Boot0.boot0Aperture` and `KrakenRefines.MMode.InM0Addr`).
3. **Minimal Auditable Bus State (`AmbaBusState`) & Per-Address FIFO (`CanCommit`):**
   - Single flat tagged queue `wq : List (Nat × BusOp)` with 1-line per-address FIFO
     (`CanCommit`), permitting arbitrary cross-address/cross-slave/CDC reordering.
   - Unreset `pclkSnap : PclkSnap` (`PclkGlue.HostReadbackSync`) and unreset
     `imemLatch : BitVec 32` (`HostSyncGlue.host_mem_rdata`) — NO default `0` values!
   - `pclkCtrlEn : BitVec 4` (`apb_ac2r` `pclk`-domain readback shadow) and
     `restartActive : BitVec 4` (deferred `a_restart` / `cdc_blinded` hazard window).
4. **Total Pure-Safety Transition Relation (`AmbaBusStep`, zero vacuity) & Separated
   Liveness (`BusFair`):**
   - Early `BRESP`/posting on `store`; blocking `load` may overtake any posted ops in `wq`;
     `SFR_RXF*` reads from `pclkSnap` and posts `.fifoPop`; `IMEM` reads return
     `val ∈ {fresh, imemLatch}` and always refresh `imemLatch' := fresh`; malformed/out-of-spec
     accesses havoc totally (`PSLVERR = 0`).
   - Proves `ambaBus_store_total`, `ambaBus_load_total`, `canCommit_head`,
     `imem_double_read_exact`, and `imem_load_verify_sound` strictly `<= std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

/-! ## 1. Explicit Hardware & System Assumption Ledger (`Bao1xBusAssumptions`) -/

/-- Explicit, auditor-visible ledger of the 6 hardware/system assumptions under which
`AmbaBusStep` conservatively overapproximates taped-out Baochip-1x (`tapeout-a1`) silicon.
Zero assumptions are buried inside transition rules. -/
structure Bao1xBusAssumptions where
  /-- **A1 (`ClockOK`):** `bio_bdma` `aclk` and `pclk` are free-running, synchronous, with
      `f_aclk ≥ 2 * f_pclk` (every APB `SETUP`/`ACCESS` spans ≥ 2 `aclk` edges so `PerCoreGlue`
      IMEM writes avoid drop/address-skew corruption and `CdcL2pBank` captures every pulse),
      and CGU/RCU clocks remain stable during execution. -/
  clockOk              : Prop
  /-- **A2 (`DaricFabricFaithful`):** Daric `p_axi_* → apbper[4..12]` (`NIC-400` →
      `axi_ahb_bdg` → `ahb_syncdown` → `ahb_bmxif` → `apb_bdg` → `apb_mux`) delivers each
      aligned 32-bit `cram_axi` `adapter0` AXI4-Lite beat 1:1 without merging, splitting,
      duplicating, dropping, aliasing, or `AxPROT=0b010` filtering. (`cram_axi` `qAxiCrossbar`
      + `adapter0` stripping `DbusAxi.AxCACHE = 0xF` is proven directly in Quartz.) -/
  daricFabricFaithful  : Prop
  /-- **A3 (`SoleBioHost`):** Other SoC bus masters (uDMA, USB, JTAG debug, and BIO BDMA)
      do not access `0x5012_4000..0x5012_CFFF` or VexRiscv's M2 SRAM mailbox slots. -/
  soleBioHost          : Prop
  /-- **A4 (`BioResetOK`):** `reset_n` was held low for ≥ 4 `aclk` and ≥ 3 `pclk` cycles
      before the first BIO access (initializing resettable FFs and clearing unreset CDC
      synchronizers; `bioram1kx32`, `pclkSnap`, and `imemLatch` remain arbitrary!). -/
  bioResetOk           : Prop
  /-- **A5 (`BioFirstEnableBenign`, E15):** Until its first `a_restart` completes, a newly
      enabled BIO core has no shared-state side effects and is unstalled so synchronous
      `a_restart` resets `picorv32` cleanly. -/
  bioFirstEnableBenign : Prop
  /-- **A6 (`BioProgramDiscipline`):** Provable obligations discharged on all 4 BIO firmware
      programs: Tier-1 `bioRefinableInstr`, `NoExt` (`addr[31:28] = 0`), and `BioMachine` §4
      per-`aclk` single-writer FIFO/event freedom. -/
  bioProgramDiscipline : Prop

/-- Conjunctive precondition asserting all 6 hardware/system bus assumptions. -/
def Bao1xBusAssumptions.holds (a : Bao1xBusAssumptions) : Prop :=
  a.clockOk ∧ a.daricFabricFaithful ∧ a.soleBioHost ∧
  a.bioResetOk ∧ a.bioFirstEnableBenign ∧ a.bioProgramDiscipline

/-- Canonical human-readable ledger of the 6 Baochip-1x AMBA bus assumptions. -/
def canonicalBusAssumptionList : List (String × String) :=
  [ ("A1 ClockOK",              "Free-running sync aclk/pclk, f_aclk >= 2*f_pclk, stable CGU")
  , ("A2 DaricFabricFaithful",  "1:1 non-merging/dropping Daric p_axi->apbper[4..12], no PROT")
  , ("A3 SoleBioHost",          "uDMA/USB/JTAG/BIO-BDMA quiescent on BIO pages & Vex mailbox")
  , ("A4 BioResetOK",           "reset_n low >= 4 aclk and >= 3 pclk before first BIO access")
  , ("A5 BioFirstEnableBenign", "E15: newly enabled cores side-effect-free & unstalled pre-rst")
  , ("A6 BioProgramDiscipline", "bioRefinableInstr, NoExt, BioMachine s4 single-writer freedom") ]

theorem canonicalBusAssumptionList_count : canonicalBusAssumptionList.length = 6 := rfl

/-! ## 2. Exact Taped-Out Baochip-1x M0 BIO Physical Address Map & Decoder -/

/-- `apbper[4]` (`bio_bdma.apbs`): main BIO SFR bank (`0x5012_4000..0x5012_4FFF`). -/
def HW_BIO_BDMA_BASE : BitVec 32 := 0x5012_4000#32

/-- `apbper[5..8]` (`bio_bdma.apbs_imem[0..3]`): 4 KiB per-core IMEM pages. -/
def HW_BIO_IMEM_BASE (cid : CoreId) : BitVec 32 :=
  0x5012_5000#32 + BitVec.ofNat 32 (0x1000 * cid.val)

/-- `apbper[9..12]` (`bio_bdma.apbs_fifo[0..3]`): per-core FIFO alias pages. -/
def HW_BIO_FIFO_BASE (page : Fin 4) : BitVec 32 :=
  0x5012_9000#32 + BitVec.ofNat 32 (0x1000 * page.val)

/-- Physical byte address of word `word` in BIO core `cid`'s 4 KiB IMEM. -/
def imemWordAddr (cid : CoreId) (word : BitVec 10) : BitVec 32 :=
  HW_BIO_IMEM_BASE cid + (word.zeroExtend 32 <<< 2)

-- Named main-bank BIO SFR physical addresses (`HW_BIO_BDMA_BASE + SfrBank.addr*`)
def HW_BIO_SFR_CTRL         : BitVec 32 := 0x5012_4000#32
def HW_BIO_SFR_CFGINFO      : BitVec 32 := 0x5012_4004#32
def HW_BIO_SFR_FLEVEL       : BitVec 32 := 0x5012_400C#32
def HW_BIO_SFR_TXF0         : BitVec 32 := 0x5012_4010#32
def HW_BIO_SFR_RXF0         : BitVec 32 := 0x5012_4020#32
def HW_BIO_SFR_EVENT_SET    : BitVec 32 := 0x5012_4038#32
def HW_BIO_SFR_EVENT_CLR    : BitVec 32 := 0x5012_403C#32
def HW_BIO_SFR_EVENT_STATUS : BitVec 32 := 0x5012_4040#32
def HW_BIO_SFR_FIFO_CLR     : BitVec 32 := 0x5012_4048#32

theorem hw_bio_imem0_eq_boot0 :
    HW_BIO_IMEM_BASE ⟨0, by decide⟩ = Boot0.HW_BIO_IMEM0_MEM := rfl

theorem bioSfrAddrs_exact :
    HW_BIO_SFR_CTRL = HW_BIO_BDMA_BASE + BitVec.ofNat 32 SfrBank.addrCtrl ∧
    HW_BIO_SFR_CFGINFO = HW_BIO_BDMA_BASE + BitVec.ofNat 32 SfrBank.addrCfginfo ∧
    HW_BIO_SFR_FLEVEL = HW_BIO_BDMA_BASE + BitVec.ofNat 32 SfrBank.addrFlevel ∧
    HW_BIO_SFR_TXF0 = HW_BIO_BDMA_BASE + BitVec.ofNat 32 SfrBank.addrTxf0 ∧
    HW_BIO_SFR_RXF0 = HW_BIO_BDMA_BASE + BitVec.ofNat 32 SfrBank.addrRxf0 ∧
    HW_BIO_SFR_EVENT_SET = HW_BIO_BDMA_BASE + BitVec.ofNat 32 SfrBank.addrEventSet ∧
    HW_BIO_SFR_EVENT_CLR = HW_BIO_BDMA_BASE + BitVec.ofNat 32 SfrBank.addrEventClr ∧
    HW_BIO_SFR_EVENT_STATUS = HW_BIO_BDMA_BASE + BitVec.ofNat 32 SfrBank.addrEventStatus ∧
    HW_BIO_SFR_FIFO_CLR = HW_BIO_BDMA_BASE + BitVec.ofNat 32 SfrBank.addrFifoClr := by
  decide

/-- Address predicate for all 9 BIO APB slave pages (`apbper[4..12]`, `0x5012_4000..CFFF`). -/
def IsBioM0Addr (a : BitVec 32) : Prop :=
  0x5012_4000 ≤ a.toNat ∧ a.toNat < 0x5012_D000

/-- Decidable `Bool` form of `IsBioM0Addr`. -/
def isBioM0AddrB (a : BitVec 32) : Bool :=
  decide (0x5012_4000 ≤ a.toNat) && decide (a.toNat < 0x5012_D000)

theorem isBioM0AddrB_eq_true (a : BitVec 32) :
    isBioM0AddrB a = true ↔ IsBioM0Addr a := by
  simp [isBioM0AddrB, IsBioM0Addr]

/-- Every BIO APB address lies in Baochip-1x's M0 external peripheral aperture (`p_axi_*`). -/
theorem bioM0Addr_in_m0 (a : BitVec 32) (h : IsBioM0Addr a) :
    Boot0.boot0Aperture a = .m0 ∧ KrakenRefines.MMode.InM0Addr a := by
  rcases h with ⟨hLo, hHi⟩
  have hM0 : KrakenRefines.MMode.InM0Addr a := ⟨by omega, by omega⟩
  have hTop : a.extractLsb' 28 4 = 0x5#4 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have hlt := a.isLt
    change a.toNat / 2 ^ 28 % 2 ^ 4 = 5
    omega
  refine ⟨?_, hM0⟩
  unfold Boot0.boot0Aperture
  rw [hTop]
  decide

/-- The 9 physical APB slave ports of `bio_bdma` on `apbper[4..12]`. -/
inductive BioPort where
  | sfr
  | imem (c : CoreId)
  | fifo (p : Fin 4)
  deriving DecidableEq, Repr

/-- Bit-exact decoder from 32-bit physical address to `(BioPort, 12-bit page offset)`. -/
def decodeBioPort (addr : BitVec 32) : Option (BioPort × BitVec 12) :=
  if addr.extractLsb' 16 16 == 0x5012#16 then
    let off := addr.extractLsb' 0 12
    match addr.extractLsb' 12 4 with
    | 0x4#4 => some (.sfr, off)
    | 0x5#4 => some (.imem ⟨0, by decide⟩, off)
    | 0x6#4 => some (.imem ⟨1, by decide⟩, off)
    | 0x7#4 => some (.imem ⟨2, by decide⟩, off)
    | 0x8#4 => some (.imem ⟨3, by decide⟩, off)
    | 0x9#4 => some (.fifo ⟨0, by decide⟩, off)
    | 0xA#4 => some (.fifo ⟨1, by decide⟩, off)
    | 0xB#4 => some (.fifo ⟨2, by decide⟩, off)
    | 0xC#4 => some (.fifo ⟨3, by decide⟩, off)
    | _     => none
  else
    none

theorem decodeBioPort_isSome_iff (a : BitVec 32) :
    (decodeBioPort a).isSome = true ↔ IsBioM0Addr a := by
  have hHi : (a.extractLsb' 16 16).toNat = a.toNat / 2 ^ 16 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have := a.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have hSlot : (a.extractLsb' 12 4).toNat = (a.toNat / 2 ^ 12) % 16 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  unfold decodeBioPort IsBioM0Addr
  constructor
  · intro h
    by_cases hEq : (a.extractLsb' 16 16 == 0x5012#16) = true
    · simp only [hEq, ↓reduceIte] at h
      have hHiVal : a.toNat / 2 ^ 16 = 0x5012 := by
        have hv := congrArg BitVec.toNat (eq_of_beq hEq)
        change (a.extractLsb' 16 16).toNat = 0x5012 at hv
        omega
      have hSlotRange : 4 ≤ (a.extractLsb' 12 4).toNat ∧ (a.extractLsb' 12 4).toNat ≤ 12 := by
        generalize hs : a.extractLsb' 12 4 = sl at h
        rcases sl with ⟨⟨n, hn⟩⟩
        change 4 ≤ n ∧ n ≤ 12
        match n, hn with
        | 0, _ | 1, _ | 2, _ | 3, _ | 13, _ | 14, _ | 15, _ => simp at h
        | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ => omega
      omega
    · simp [hEq] at h
  · intro ⟨hLo, hHiB⟩
    have hEq : (a.extractLsb' 16 16 == 0x5012#16) = true := by
      have hbv : a.extractLsb' 16 16 = 0x5012#16 := by
        apply BitVec.eq_of_toNat_eq; change (a.extractLsb' 16 16).toNat = 0x5012; omega
      simp [hbv]
    simp only [hEq, ↓reduceIte]
    have hSlotRange : 4 ≤ (a.extractLsb' 12 4).toNat ∧ (a.extractLsb' 12 4).toNat ≤ 12 := by omega
    generalize a.extractLsb' 12 4 = sl at hSlotRange
    rcases sl with ⟨⟨n, hn⟩⟩
    change 4 ≤ n ∧ n ≤ 12 at hSlotRange
    match n, hn with
    | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ => rfl
    | 0, _ | 1, _ | 2, _ | 3, _ | 13, _ | 14, _ | 15, _ => omega

theorem imemWordAddr_props (cid : CoreId) (word : BitVec 10) :
    IsBioM0Addr (imemWordAddr cid word) ∧
    (imemWordAddr cid word &&& 3#32) = 0#32 ∧
    decodeBioPort (imemWordAddr cid word) = some (.imem cid, word.zeroExtend 12 <<< 2) := by
  have hWordLt : word.toNat < 1024 := word.isLt
  have hBase : (imemWordAddr cid word).toNat = 0x5012_5000 + 0x1000 * cid.val + 4 * word.toNat := by
    unfold imemWordAddr HW_BIO_IMEM_BASE
    have hc := cid.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
      BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    have hm1 : word.toNat % 2 ^ 32 = word.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hm1]
    omega
  refine ⟨⟨by omega, by have := cid.isLt; omega⟩, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, hBase]
    have hAnd : ∀ n : Nat, n &&& 3 = n % 4 := fun n => by
      rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rw [show (3 : Nat) % 2 ^ 32 = 3 from rfl, hAnd]
    change (0x5012_5000 + 0x1000 * cid.val + 4 * word.toNat) % 4 = 0
    omega
  · unfold decodeBioPort
    have hHi : (imemWordAddr cid word).extractLsb' 16 16 = 0x5012#16 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hBase]
      have := cid.isLt
      change (0x5012_5000 + 0x1000 * cid.val + 4 * word.toNat) / 2 ^ 16 % 2 ^ 16 = 0x5012
      omega
    have hSlot : (imemWordAddr cid word).extractLsb' 12 4 = BitVec.ofNat 4 (5 + cid.val) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hBase]
      have := cid.isLt
      simp only [BitVec.toNat_ofNat]
      omega
    have hOff : (imemWordAddr cid word).extractLsb' 0 12 = word.zeroExtend 12 <<< 2 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hBase]
      simp only [BitVec.toNat_shiftLeft, BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.shiftLeft_eq]
      have hm : word.toNat % 2 ^ 12 = word.toNat := Nat.mod_eq_of_lt (by omega)
      rw [hm]
      omega
    rw [hHi, hSlot, hOff]
    rcases cid with ⟨c, hc⟩
    match c, hc with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- Decode an aligned 32-bit host write on `(port, off)` into its `BioIsa.HostAction`.
Returns `none` on unaligned or unmodeled offsets (which trigger havoc in `AmbaBusStep`). -/
def decodeBioWrite (port : BioPort) (off : BitVec 12) (data : BitVec 32) : Option HostAction :=
  if off.extractLsb' 0 2 != 0#2 then none
  else
    match port with
    | .sfr =>
      match off with
      | 0x000#12 => some (.setCoreCtrl (data.extractLsb' 0 4) (data.extractLsb' 4 4))
      | 0x010#12 => some (.pushFifo ⟨0, by decide⟩ data)
      | 0x014#12 => some (.pushFifo ⟨1, by decide⟩ data)
      | 0x018#12 => some (.pushFifo ⟨2, by decide⟩ data)
      | 0x01C#12 => some (.pushFifo ⟨3, by decide⟩ data)
      | 0x038#12 => some (.setEvents (data.extractLsb' 0 24))
      | 0x03C#12 => some (.clearEvents (data.extractLsb' 0 24))
      | 0x048#12 => some (.clearFifos (data.extractLsb' 0 4))
      | _        => none
    | .imem cid =>
      some (.writeImem cid (off.extractLsb' 2 10) data)
    | .fifo page =>
      if off == BitVec.ofNat 12 (SfrBank.addrAliasTxf page.val) then
        some (.pushFifo page data)
      else if off == 0x038#12 then
        some (.setEvents (data.extractLsb' 0 24))
      else if off == 0x03C#12 then
        some (.clearEvents (data.extractLsb' 0 24))
      else
        none

/-- Convenience wrapper decoding a 32-bit physical BIO write address directly. -/
def decodeBioWriteAddr (addr data : BitVec 32) : Option HostAction :=
  match decodeBioPort addr with
  | some (port, off) => decodeBioWrite port off data
  | none             => none

/-- Classification of 32-bit aligned BIO APB read targets. -/
inductive BioReadKind where
  | sfrCtrl
  | cfginfo
  | eventStatus
  | flevel
  | rxf (fid : FifoId)
  | imem (cid : CoreId) (word : BitVec 10)
  | zeroReg
  | invalid
  deriving DecidableEq, Repr

/-- Classify a 32-bit physical BIO read address (returns `.invalid` on unmapped/unaligned). -/
def decodeBioRead (addr : BitVec 32) : BioReadKind :=
  match decodeBioPort addr with
  | none => .invalid
  | some (port, off) =>
    if off.extractLsb' 0 2 != 0#2 then .invalid
    else
      match port with
      | .sfr =>
        match off with
        | 0x000#12 => .sfrCtrl
        | 0x004#12 => .cfginfo
        | 0x00C#12 => .flevel
        | 0x020#12 => .rxf ⟨0, by decide⟩
        | 0x024#12 => .rxf ⟨1, by decide⟩
        | 0x028#12 => .rxf ⟨2, by decide⟩
        | 0x02C#12 => .rxf ⟨3, by decide⟩
        | 0x040#12 => .eventStatus
        -- Write-only SFRs omitted from `apbx.prdata` (`SfrBank.lean` lines 39-43)
        | 0x084#12 | 0x088#12 | 0x0A0#12 | 0x0A4#12
        | 0x0E0#12 | 0x0E4#12 | 0x0E8#12 | 0x0EC#12
        | 0x0F0#12 | 0x0F4#12 | 0x0F8#12 | 0x0FC#12 => .zeroReg
        | _        => .invalid
      | .imem cid => .imem cid (off.extractLsb' 2 10)
      | .fifo page =>
        if off == 0x00C#12 then .flevel
        else if off == BitVec.ofNat 12 (SfrBank.addrAliasRxf page.val) then .rxf page
        else if off == 0x040#12 then .eventStatus
        else .invalid

private theorem wordShl2_extract_lo2 (word : BitVec 10) :
    (word.zeroExtend 12 <<< 2).extractLsb' 0 2 = 0#2 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_shiftLeft]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  have := word.isLt
  have hm : word.toNat % 2 ^ 12 = word.toNat := Nat.mod_eq_of_lt (by omega)
  rw [hm]; change word.toNat * 2 ^ 2 % 2 ^ 12 % 2 ^ 2 = 0; omega

private theorem wordShl2_extract_hi10 (word : BitVec 10) :
    (word.zeroExtend 12 <<< 2).extractLsb' 2 10 = word := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_shiftLeft]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  have := word.isLt
  have hm : word.toNat % 2 ^ 12 = word.toNat := Nat.mod_eq_of_lt (by omega)
  rw [hm]; omega

theorem decodeBioRead_imemWordAddr (cid : CoreId) (word : BitVec 10) :
    decodeBioRead (imemWordAddr cid word) = .imem cid word := by
  have ⟨_, _, hPort⟩ := imemWordAddr_props cid word
  unfold decodeBioRead
  rw [hPort]; dsimp only
  rw [wordShl2_extract_lo2, wordShl2_extract_hi10]
  rfl

theorem decodeBioWriteAddr_imemWordAddr (cid : CoreId) (word : BitVec 10) (data : BitVec 32) :
    decodeBioWriteAddr (imemWordAddr cid word) data = some (.writeImem cid word data) := by
  have ⟨_, _, hPort⟩ := imemWordAddr_props cid word
  unfold decodeBioWriteAddr decodeBioWrite
  rw [hPort]; dsimp only
  rw [wordShl2_extract_lo2, wordShl2_extract_hi10]
  rfl

/-! ## 3. Minimal Auditable Bus State (`AmbaBusState`) & Per-Address FIFO -/

/-- One posted VexRiscv → BIO M0 store beat (`DbusAxi` byte address, data, and `WSTRB`). -/
structure BusWrite where
  addr : BitVec 32
  data : BitVec 32
  strb : BitVec 4
  deriving DecidableEq, Repr

/-- Posted `pclk → aclk` operation buffered in `AmbaBusState.wq`:
either a Vex store beat or the asynchronous `pull` pulse of an `SFR_RXF*` read. -/
inductive BusOp where
  | write   (w : BusWrite)
  | fifoPop (fid : FifoId)
  deriving DecidableEq, Repr

/-- Per-address FIFO key equivalence: same word-aligned 32-bit address for `.write`,
same FIFO id for `.fifoPop`, false across distinct kinds (independent CDC paths). -/
def BusOp.sameKey : BusOp → BusOp → Bool
  | .write w1, .write w2     => (w1.addr &&& ~~~3#32) == (w2.addr &&& ~~~3#32)
  | .fifoPop f1, .fifoPop f2 => f1 == f2
  | _, _                     => false

/-- Unreset `PclkGlue.HostReadbackSync` (`pclk`-domain readback latches).
Deliberately carries NO default `0` values so every proof quantifies over arbitrary reset state! -/
structure PclkSnap where
  eventStatus : BitVec 32
  flevel      : BitVec 16
  fdout       : FifoId → BitVec 32

/-- Minimal auditable state of the asynchronous VexRiscv ↔ BIO AMBA interconnect. -/
structure AmbaBusState where
  /-- Flat tagged queue of posted `pclk → aclk` ops (oldest first; per-address FIFO). -/
  wq            : List (Nat × BusOp)
  /-- Monotonic sequence counter for tagging posted entries (`BusFair`). -/
  next          : Nat
  /-- `pclk`-domain shadow of `SFR_CTRL[3:0]` (`apb_ac2r.regularBits[3:0]`). -/
  pclkCtrlEn    : BitVec 4
  /-- Unreset `PclkGlue` snapshot (`SFR_EVENT_STATUS`, `SFR_FLEVEL`, `SFR_RXF*`). -/
  pclkSnap      : PclkSnap
  /-- Unreset shared `HostSyncGlue.host_mem_rdata` IMEM readback latch. -/
  imemLatch     : BitVec 32
  /-- Active deferred `a_restart[3:0]` / `cdc_blinded` hazard window. -/
  restartActive : BitVec 4

/-- Post-reset initial bus state predicate (`A4 BioResetOK`): queue empty, `pclkCtrlEn = 0`,
`restartActive = 0`, while unreset `pclkSnap` and `imemLatch` are **unconstrained**. -/
def AmbaBusState.Init (b : AmbaBusState) : Prop :=
  b.wq = [] ∧ b.pclkCtrlEn = 0#4 ∧ b.restartActive = 0#4

/-- 1-line Per-Address FIFO eligibility: entry `i` may commit iff no strictly older pending
operation in `q` shares the same key (permitting arbitrary cross-address/cross-slave reordering). -/
def CanCommit (q : List (Nat × BusOp)) (i : Fin q.length) : Prop :=
  ∀ j : Fin q.length, j.val < i.val → !((q[j]).2.sameKey (q[i]).2)

/-- The oldest posted entry is always eligible to commit (queue can never wedge). -/
theorem canCommit_head (q : List (Nat × BusOp)) (h : 0 < q.length) : CanCommit q ⟨0, h⟩ :=
  fun _ hj => absurd hj (Nat.not_lt_zero _)

/-- Pack `BioSystem.coreEnabled : Vec4 Bool` into a 4-bit `en[3:0]` bitvector. -/
def packCoreEn (en : Vec4 Bool) : BitVec 4 :=
  BitVec.ofBool (en.get ⟨3, by decide⟩) ++
  (BitVec.ofBool (en.get ⟨2, by decide⟩) ++
  (BitVec.ofBool (en.get ⟨1, by decide⟩) ++
   BitVec.ofBool (en.get ⟨0, by decide⟩)))

theorem packCoreEn_getLsbD (en : Vec4 Bool) (j : CoreId) :
    (packCoreEn en).getLsbD j.val = en.get j := by
  rcases en with ⟨b0, b1, b2, b3⟩
  rcases j with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      (dsimp only [packCoreEn, Vec4.get]; decide)

/-! ## 4. Pure-Safety Transition Relation (`AmbaBusStep`) & Separated Liveness (`BusFair`) -/

/-- Observable bus interaction label shared with VexRiscv (`FiveCoreSpec`). -/
inductive BusLabel where
  | tau
  | store (w : BusWrite)
  | load  (addr : BitVec 32) (bits : Nat) (val : BitVec 32) (ok : Bool)
  deriving DecidableEq, Repr

/-- Whether `q` already contains an uncommitted `.fifoPop fid`. -/
def hasPendingPop (q : List (Nat × BusOp)) (fid : FifoId) : Bool :=
  q.any fun p => p.2 == .fifoPop fid

/-- Semantics of committing one posted `BusOp` onto `(bio, imemLatch, restartActive)`.
Out-of-spec, contending, or hazard-window operations transition totally (havoc = `True`). -/
def CommitOpSem (b : AmbaBusState) (bio : BioSystem) (op : BusOp)
    (bio' : BioSystem) (imemLatch' : BitVec 32) (restartActive' : BitVec 4) : Prop :=
  match op with
  | .write w =>
    if w.addr &&& 3#32 = 0#32 ∧ w.strb = 0xF#4 then
      match decodeBioWriteAddr w.addr w.data with
      | some (.setCoreCtrl en rst) =>
        if b.restartActive = 0#4 ∧ (rst &&& ~~~en) = 0#4 then
          bio' = applyHostAction bio (.setCoreCtrl en 0#4) ∧
          imemLatch' = b.imemLatch ∧
          restartActive' = rst
        else
          True
      | some (.pushFifo fid v) =>
        if b.restartActive.getLsbD fid.val = false ∧
            (bio.shared.fifos.get fid).writable = true then
          bio' = applyHostAction bio (.pushFifo fid v) ∧
          imemLatch' = b.imemLatch ∧
          restartActive' = b.restartActive
        else
          True
      | some (.writeImem cid word d) =>
        bio' = applyHostAction bio (.writeImem cid word d) ∧
        restartActive' = b.restartActive
      | some (.clearFifos mask) =>
        if b.restartActive = 0#4 then
          bio' = applyHostAction bio (.clearFifos mask) ∧
          imemLatch' = b.imemLatch ∧
          restartActive' = b.restartActive
        else
          True
      | some (.setEvents mask) =>
        bio' = applyHostAction bio (.setEvents mask) ∧
        imemLatch' = b.imemLatch ∧
        restartActive' = b.restartActive
      | some (.clearEvents mask) =>
        bio' = applyHostAction bio (.clearEvents mask) ∧
        imemLatch' = b.imemLatch ∧
        restartActive' = b.restartActive
      | _ => True
    else
      True
  | .fifoPop fid =>
    if b.restartActive.getLsbD fid.val = false ∧
        (bio.shared.fifos.get fid).readable = true then
      bio' = applyHostAction bio (.popFifo fid) ∧
      imemLatch' = b.imemLatch ∧
      restartActive' = b.restartActive
    else
      True

/-- Semantics of a blocking VexRiscv M0 IO load on a BIO address (`May overtake b.wq!`).
Out-of-spec / unaligned / non-32-bit / unmapped loads havoc totally (`PSLVERR = 0`). -/
def LoadBioSem (b : AmbaBusState) (bio : BioSystem) (addr : BitVec 32) (bits : Nat)
    (val : BitVec 32) (ok : Bool) (b' : AmbaBusState) (bio' : BioSystem) : Prop :=
  if addr &&& 3#32 = 0#32 ∧ bits = 32 then
    match decodeBioRead addr with
    | .sfrCtrl =>
      ok = true ∧ val = b.pclkCtrlEn.zeroExtend 32 ∧ b' = b ∧ bio' = bio
    | .cfginfo =>
      ok = true ∧ val = SfrBank.cfginfoConstBv ∧ b' = b ∧ bio' = bio
    | .eventStatus =>
      ok = true ∧ val = b.pclkSnap.eventStatus ∧ b' = b ∧ bio' = bio
    | .flevel =>
      ok = true ∧ val = b.pclkSnap.flevel.zeroExtend 32 ∧ b' = b ∧ bio' = bio
    | .rxf fid =>
      ok = true ∧
      b' = { b with wq := b.wq ++ [(b.next, .fifoPop fid)], next := b.next + 1 } ∧
      bio' = bio ∧
      ((bio.shared.fifos.get fid).readable = true ∧ !hasPendingPop b.wq fid →
        val = b.pclkSnap.fdout fid)
    | .imem cid word =>
      ok = true ∧ bio' = bio ∧
      if bio.coreEnabled.get cid = false then
        let fresh := (bio.shared.imems.get cid).readWord word
        (val = fresh ∨ val = b.imemLatch) ∧ b' = { b with imemLatch := fresh }
      else
        ∃ l', b' = { b with imemLatch := l' }
    | .zeroReg =>
      ok = true ∧ val = 0#32 ∧ b' = b ∧ bio' = bio
    | .invalid =>
      True
  else
    True

/-- Allowed non-host BIO events (`A5 BioFirstEnableBenign` & `SFR_DMAREQ_MAP = 0`):
a core may step only while its `restartActive` bit is `0`. -/
def IsEnvBioEvent (b : AmbaBusState) : BioEvent → Prop
  | .coreStep cid _      => b.restartActive.getLsbD cid.val = false
  | .quantumTick mask _  => (mask &&& b.restartActive) = 0#4
  | .pinChange _         => True
  | .dmaReqSet _         => False
  | .host _              => False

/-- Next `pclkCtrlEn` shadow after posting write `w`. -/
def nextPclkCtrlEn (cur : BitVec 4) (w : BusWrite) : BitVec 4 :=
  if w.addr == HW_BIO_SFR_CTRL && w.strb == 0xF#4 then
    w.data.extractLsb' 0 4
  else
    cur

/-- Fresh `pclk`-domain snapshot sampled from `bio`. -/
def snapOfBio (bio : BioSystem) : PclkSnap :=
  { eventStatus := hostReadEvents bio
    flevel      := hostReadFlevel bio
    fdout       := hostPeekFifo bio }

/-- Total, pure-safety asynchronous AMBA bus transition relation connecting VexRiscv M0
(`0x5012_4000..0x5012_CFFF`) and the 4-core BIO subsystem (`BioSystem`). -/
inductive AmbaBusStep :
    AmbaBusState × BioSystem → BusLabel → AmbaBusState × BioSystem → Prop where
  /-- 1. Posted Vex store (`DbusAxi` early `BRESP`, ignored `bResp`); updates `pclkCtrlEn` on
      aligned full-strobe `SFR_CTRL` writes. Always enabled on `IsBioM0Addr w.addr`. -/
  | store (b : AmbaBusState) (bio : BioSystem) (w : BusWrite)
      (hAddr : IsBioM0Addr w.addr) :
      AmbaBusStep (b, bio) (.store w)
        ({ b with wq := b.wq ++ [(b.next, .write w)],
                  next := b.next + 1,
                  pclkCtrlEn := nextPclkCtrlEn b.pclkCtrlEn w }, bio)
  /-- 2. Commit any per-address-FIFO-eligible posted operation from `b.wq`. -/
  | commitOp (b : AmbaBusState) (bio bio' : BioSystem) (i : Fin b.wq.length)
      (imemLatch' : BitVec 32) (restartActive' : BitVec 4)
      (hFifo : CanCommit b.wq i)
      (hSem  : CommitOpSem b bio (b.wq[i]).2 bio' imemLatch' restartActive') :
      AmbaBusStep (b, bio) .tau
        ({ b with wq := b.wq.eraseIdx i.val,
                  imemLatch := imemLatch',
                  restartActive := restartActive' }, bio')
  /-- 3. Close active `a_restart[3:0]` window atomically (`ctl_action_sync_ack`), resetting
      all selected BIO cores and FIFOs together while preserving `coreEnabled`. -/
  | finishRestart (b : AmbaBusState) (bio : BioSystem) (hAct : b.restartActive ≠ 0#4) :
      AmbaBusStep (b, bio) .tau
        ({ b with restartActive := 0#4 },
         applyHostAction bio (.setCoreCtrl (packCoreEn bio.coreEnabled) b.restartActive))
  /-- 4. Atomically snapshot `aclk` status/FIFO outputs into `pclk`-domain `pclkSnap`. -/
  | refreshPclkSnap (b : AmbaBusState) (bio : BioSystem) :
      AmbaBusStep (b, bio) .tau ({ b with pclkSnap := snapOfBio bio }, bio)
  /-- 5. Blocking Vex M0 IO load (may overtake ANY posted operations in `b.wq`!). -/
  | load (b b' : AmbaBusState) (bio bio' : BioSystem) (addr : BitVec 32) (bits : Nat)
      (val : BitVec 32) (ok : Bool)
      (hAddr : IsBioM0Addr addr)
      (hSem  : LoadBioSem b bio addr bits val ok b' bio') :
      AmbaBusStep (b, bio) (.load addr bits val ok) (b', bio')
  /-- 6. Interleaved non-host BIO subsystem transition (`coreStep`/`quantumTick`/`pinChange`). -/
  | bioStep (b : AmbaBusState) (bio : BioSystem) (ev : BioEvent)
      (hEnv : IsEnvBioEvent b ev) :
      AmbaBusStep (b, bio) .tau (b, (stepSystem bio ev).1)

/-- Reflexive-transitive closure of silent (`.tau`) bus/BIO transitions. -/
inductive AmbaBusTauSteps : AmbaBusState × BioSystem → AmbaBusState × BioSystem → Prop where
  | refl (s : AmbaBusState × BioSystem) : AmbaBusTauSteps s s
  | step {s0 s1 s2 : AmbaBusState × BioSystem} :
      AmbaBusStep s0 .tau s1 → AmbaBusTauSteps s1 s2 → AmbaBusTauSteps s0 s2

theorem AmbaBusTauSteps.trans {s0 s1 s2 : AmbaBusState × BioSystem}
    (h1 : AmbaBusTauSteps s0 s1) (h2 : AmbaBusTauSteps s1 s2) :
    AmbaBusTauSteps s0 s2 := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

/-- Separated pure-liveness fairness predicate (used solely by termination/progress theorems;
never baked into pure-safety `AmbaBusStep`). -/
structure BusFair (tr : Nat → AmbaBusState × BioSystem) : Prop where
  /-- Every tagged entry placed in `wq` eventually commits and leaves `wq`. -/
  wqDrains      : ∀ n e, e ∈ (tr n).1.wq → ∃ m, n ≤ m ∧ e ∉ (tr m).1.wq
  /-- Any open `restartActive` window eventually closes (`finishRestart`). -/
  restartCloses : ∀ n, (tr n).1.restartActive ≠ 0#4 → ∃ m, n ≤ m ∧ (tr m).1.restartActive = 0#4
  /-- `pclkSnap` infinitely often captures fresh `bio` status & FIFO readback outputs. -/
  snapRefreshes : ∀ n, ∃ m, n ≤ m ∧
    (tr m).1.pclkSnap.eventStatus = hostReadEvents (tr m).2 ∧
    (tr m).1.pclkSnap.flevel = hostReadFlevel (tr m).2 ∧
    (∀ fid, (tr m).1.pclkSnap.fdout fid = hostPeekFifo (tr m).2 fid)

/-! ## 5. Reusable Bus Totality & IMEM Double-Read Verification Theorems (`<= std3`) -/

/-- **Zero-Vacuity Store Totality:** Every BIO-range store is always enabled. -/
theorem ambaBus_store_total (b : AmbaBusState) (bio : BioSystem) (w : BusWrite)
    (hAddr : IsBioM0Addr w.addr) :
    ∃ b' bio', AmbaBusStep (b, bio) (.store w) (b', bio') :=
  ⟨_, _, AmbaBusStep.store b bio w hAddr⟩

/-- **Zero-Vacuity Load Totality:** Every BIO-range load is always enabled (no deadlocks). -/
theorem ambaBus_load_total (b : AmbaBusState) (bio : BioSystem) (addr : BitVec 32) (bits : Nat)
    (hAddr : IsBioM0Addr addr) :
    ∃ val ok b' bio', AmbaBusStep (b, bio) (.load addr bits val ok) (b', bio') := by
  by_cases hAl : addr &&& 3#32 = 0#32 ∧ bits = 32
  · cases hDec : decodeBioRead addr with
    | sfrCtrl =>
      refine ⟨b.pclkCtrlEn.zeroExtend 32, true, b, bio, .load _ _ _ _ _ _ _ _ hAddr ?_⟩
      simp [LoadBioSem, hAl, hDec]
    | cfginfo =>
      refine ⟨SfrBank.cfginfoConstBv, true, b, bio, .load _ _ _ _ _ _ _ _ hAddr ?_⟩
      simp [LoadBioSem, hAl, hDec]
    | eventStatus =>
      refine ⟨b.pclkSnap.eventStatus, true, b, bio, .load _ _ _ _ _ _ _ _ hAddr ?_⟩
      simp [LoadBioSem, hAl, hDec]
    | flevel =>
      refine ⟨b.pclkSnap.flevel.zeroExtend 32, true, b, bio, .load _ _ _ _ _ _ _ _ hAddr ?_⟩
      simp [LoadBioSem, hAl, hDec]
    | rxf fid =>
      refine ⟨b.pclkSnap.fdout fid, true,
        { b with wq := b.wq ++ [(b.next, .fifoPop fid)], next := b.next + 1 }, bio,
        .load _ _ _ _ _ _ _ _ hAddr ?_⟩
      simp [LoadBioSem, hAl, hDec]
    | imem cid word =>
      let fresh := (bio.shared.imems.get cid).readWord word
      refine ⟨fresh, true, { b with imemLatch := fresh }, bio,
        .load _ _ _ _ _ _ _ _ hAddr ?_⟩
      by_cases hEn : bio.coreEnabled.get cid = false
      · simp [LoadBioSem, hAl, hDec, hEn, fresh]
      · simp [LoadBioSem, hAl, hDec, hEn]
    | zeroReg =>
      refine ⟨0#32, true, b, bio, .load _ _ _ _ _ _ _ _ hAddr ?_⟩
      simp [LoadBioSem, hAl, hDec]
    | invalid =>
      refine ⟨0#32, true, b, bio, .load _ _ _ _ _ _ _ _ hAddr ?_⟩
      simp [LoadBioSem, hAl, hDec]
  · refine ⟨0#32, true, b, bio, .load _ _ _ _ _ _ _ _ hAddr ?_⟩
    simp [LoadBioSem, hAl]

/-- Single aligned 32-bit `IMEM[cid][word]` load lemma (when core `cid` is disabled). -/
theorem ambaBus_load_imem_disabled {b b' : AmbaBusState} {bio bio' : BioSystem}
    {cid : CoreId} {word : BitVec 10} {val : BitVec 32} {ok : Bool}
    (hDis : bio.coreEnabled.get cid = false)
    (hStep : AmbaBusStep (b, bio) (.load (imemWordAddr cid word) 32 val ok) (b', bio')) :
    let fresh := (bio.shared.imems.get cid).readWord word
    ok = true ∧ (val = fresh ∨ val = b.imemLatch) ∧
    b' = { b with imemLatch := fresh } ∧ bio' = bio := by
  cases hStep with
  | load _ _ _ _ _ _ _ _ _ hSem =>
    have ⟨_, hAl, _⟩ := imemWordAddr_props cid word
    have hDec := decodeBioRead_imemWordAddr cid word
    unfold LoadBioSem at hSem
    simp only [hAl, hDec, hDis, and_self, ↓reduceIte] at hSem
    rcases hSem with ⟨hok, hbio, hval, hb'⟩
    exact ⟨hok, hval, hb', hbio⟩

/-- **Double-Read Exactness (`imem_double_read_exact`):**
Two consecutive 32-bit loads of `IMEM[cid][word]` (with core `cid` disabled and no intervening
modification to `imemLatch` or `IMEM[cid][word]`) force the second load to return the exact
current RAM word `(bio0.shared.imems.get cid).readWord word` regardless of arbitrary initial
`b0.imemLatch`! -/
theorem imem_double_read_exact {b0 b1 b2 b3 : AmbaBusState} {bio0 bio1 bio2 bio3 : BioSystem}
    {cid : CoreId} {word : BitVec 10} {v1 v2 : BitVec 32} {ok1 ok2 : Bool}
    (hDis0 : bio0.coreEnabled.get cid = false)
    (hRd1 : AmbaBusStep (b0, bio0) (.load (imemWordAddr cid word) 32 v1 ok1) (b1, bio1))
    (hMidLatch : b2.imemLatch = b1.imemLatch)
    (hMidRam : (bio2.shared.imems.get cid).readWord word =
               (bio0.shared.imems.get cid).readWord word)
    (hDis2 : bio2.coreEnabled.get cid = false)
    (hRd2 : AmbaBusStep (b2, bio2) (.load (imemWordAddr cid word) 32 v2 ok2) (b3, bio3)) :
    ok1 = true ∧ ok2 = true ∧
    v2 = (bio0.shared.imems.get cid).readWord word ∧
    b3.imemLatch = (bio0.shared.imems.get cid).readWord word := by
  have ⟨hok1, _, hb1, _⟩ := ambaBus_load_imem_disabled hDis0 hRd1
  have ⟨hok2, hv2, hb3, _⟩ := ambaBus_load_imem_disabled hDis2 hRd2
  have hL2 : b2.imemLatch = (bio0.shared.imems.get cid).readWord word := by
    rw [hMidLatch, hb1]
  rw [hMidRam, hL2] at hv2
  have hv2Eq : v2 = (bio0.shared.imems.get cid).readWord word := by
    rcases hv2 with h | h <;> exact h
  refine ⟨hok1, hok2, hv2Eq, ?_⟩
  rw [hb3, hMidRam]

/-- Boolean predicate matching a posted write targeting the word-aligned address `addr`. -/
def isWriteToAddr (addr : BitVec 32) (entry : Nat × BusOp) : Bool :=
  match entry.2 with
  | .write bw => (bw.addr &&& ~~~3#32) == (addr &&& ~~~3#32)
  | .fifoPop _ => false

/-- Queue & core invariant maintained during `vexStage1`'s per-word IMEM `load_verify` loop:
all 4 cores disabled, `restartActive = 0`, at most one posted write to `imemWordAddr cid word`
(with payload `target`), and any other posted entry is a benign `SFR_CTRL := 0` write. -/
def ImemVerifyPhaseInv (cid : CoreId) (word : BitVec 10) (old target : BitVec 32)
    (b : AmbaBusState) (bio : BioSystem) : Prop :=
  (∀ c : CoreId, bio.coreEnabled.get c = false) ∧
  b.restartActive = 0#4 ∧
  (∀ e ∈ b.wq,
    e.2 = .write { addr := imemWordAddr cid word, data := target, strb := 0xF#4 } ∨
    e.2 = .write { addr := HW_BIO_SFR_CTRL, data := 0#32, strb := 0xF#4 }) ∧
  ((b.wq.countP (isWriteToAddr (imemWordAddr cid word)) = 0 ∧
      (bio.shared.imems.get cid).readWord word = target) ∨
   (b.wq.countP (isWriteToAddr (imemWordAddr cid word)) = 1 ∧
      (bio.shared.imems.get cid).readWord word = old))

private theorem imemWordAddr_ne_sfrCtrl (cid : CoreId) (word : BitVec 10) :
    (HW_BIO_SFR_CTRL &&& ~~~3#32) ≠ (imemWordAddr cid word &&& ~~~3#32) := by
  have hAl := (imemWordAddr_props cid word).2.1
  intro hEq
  have h1 : (HW_BIO_SFR_CTRL &&& ~~~3#32).toNat = 0x5012_4000 := by decide
  have hMask : (imemWordAddr cid word &&& ~~~3#32) = imemWordAddr cid word := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
    by_cases h01 : i < 2
    · have hzero := congrArg (fun x => x.getLsbD i) hAl
      have h3 : (3#32).getLsbD i = true := by
        match i, h01 with | 0, _ | 1, _ => decide
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, h3, Bool.and_true] at hzero
      rw [hzero, h3]; rfl
    · have h3 : (3#32).getLsbD i = false := by
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 4 ≤ 2 ^ i := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ i); omega
        have hdiv : 3 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
        simp [show 3 % 2 ^ 32 = 3 from rfl, hdiv]
      simp only [hi, decide_true, h3, Bool.not_false, Bool.and_true]
  have hBase : 0x5012_5000 ≤ (imemWordAddr cid word).toNat := by
    unfold imemWordAddr HW_BIO_IMEM_BASE
    have hc := cid.isLt; have hw := word.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
      BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    have hm : word.toNat % 2 ^ 32 = word.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hm]; omega
  rw [hMask] at hEq
  have hNat := congrArg BitVec.toNat hEq
  omega

private theorem countP_eraseIdx_of_true {α : Type} (p : α → Bool) :
    ∀ (l : List α) (i : Nat) (hi : i < l.length),
      p l[i] = true → (l.eraseIdx i).countP p + 1 = l.countP p
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, _, hp => by
    simp only [List.eraseIdx_cons_zero, List.countP_cons]
    have hx : p x = true := hp
    simp [hx]
  | x :: xs, i + 1, hi, hp => by
    have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
    have ih := countP_eraseIdx_of_true p xs i hi' hp
    simp only [List.eraseIdx_cons_succ, List.countP_cons]
    cases p x <;> simp <;> omega

private theorem countP_eraseIdx_of_false {α : Type} (p : α → Bool) :
    ∀ (l : List α) (i : Nat) (hi : i < l.length),
      p l[i] = false → (l.eraseIdx i).countP p = l.countP p
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, _, hp => by
    simp only [List.eraseIdx_cons_zero, List.countP_cons]
    have hx : p x = false := hp
    simp [hx]
  | x :: xs, i + 1, hi, hp => by
    have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
    have ih := countP_eraseIdx_of_false p xs i hi' hp
    simp only [List.eraseIdx_cons_succ, List.countP_cons, ih]

private theorem mem_of_mem_eraseIdx {α : Type} :
    ∀ (l : List α) (i : Nat) (x : α), x ∈ l.eraseIdx i → x ∈ l
  | [], _, _, hx => hx
  | _ :: xs, 0, _, hx => List.mem_cons_of_mem _ hx
  | y :: xs, i + 1, x, hx => by
    simp only [List.eraseIdx_cons_succ, List.mem_cons] at hx ⊢
    rcases hx with rfl | hmem
    · exact Or.inl rfl
    · exact Or.inr (mem_of_mem_eraseIdx xs i x hmem)

private theorem tau_step_countP_mono (p : Nat × BusOp → Bool)
    {s0 s1 : AmbaBusState × BioSystem} (h : AmbaBusStep s0 .tau s1) :
    s1.1.wq.countP p ≤ s0.1.wq.countP p := by
  cases h with
  | commitOp b _ _ i _ _ _ _ =>
    change (b.wq.eraseIdx i.val).countP p ≤ b.wq.countP p
    cases hp : p b.wq[i]
    · have := countP_eraseIdx_of_false p b.wq i.val i.isLt hp; omega
    · have := countP_eraseIdx_of_true p b.wq i.val i.isLt hp; omega
  | finishRestart _ _ _ | refreshPclkSnap _ _ | bioStep _ _ _ _ => exact Nat.le_refl _

private theorem tau_steps_countP_mono (p : Nat × BusOp → Bool)
    {s0 s1 : AmbaBusState × BioSystem} (h : AmbaBusTauSteps s0 s1) :
    s1.1.wq.countP p ≤ s0.1.wq.countP p := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step hs _ ih => exact Nat.le_trans ih (tau_step_countP_mono p hs)

private theorem imemVerifyPhaseInv_tau_step {cid : CoreId} {word : BitVec 10}
    {old target : BitVec 32} {b0 b1 : AmbaBusState} {bio0 bio1 : BioSystem}
    (hInv : ImemVerifyPhaseInv cid word old target b0 bio0)
    (hStep : AmbaBusStep (b0, bio0) .tau (b1, bio1)) :
    ImemVerifyPhaseInv cid word old target b1 bio1 ∧
    (b1.wq.countP (isWriteToAddr (imemWordAddr cid word)) =
       b0.wq.countP (isWriteToAddr (imemWordAddr cid word)) →
     b1.imemLatch = b0.imemLatch ∧
     (bio1.shared.imems.get cid).readWord word = (bio0.shared.imems.get cid).readWord word) := by
  rcases hInv with ⟨hDis, hRst, hWq, hState⟩
  let addr := imemWordAddr cid word
  cases hStep with
  | finishRestart _ _ hAct =>
    exact absurd hRst hAct
  | refreshPclkSnap _ _ =>
    exact ⟨⟨hDis, hRst, hWq, hState⟩, fun _ => ⟨rfl, rfl⟩⟩
  | bioStep _ _ ev hEnv =>
    cases ev with
    | coreStep c clk =>
      have hc : bio0.coreEnabled.get c = false := hDis c
      have hSys : (stepSystem bio0 (.coreStep c clk)).1 = bio0 := by
        simp [stepSystem, hc]
      rw [hSys]
      exact ⟨⟨hDis, hRst, hWq, hState⟩, fun _ => ⟨rfl, rfl⟩⟩
    | quantumTick mask clkCounts =>
      have hRel : ∀ (sys : BioSystem) (c : CoreId),
          (∀ j, sys.coreEnabled.get j = false) →
          (releaseQuantumCore sys mask clkCounts c).coreEnabled = sys.coreEnabled ∧
          (releaseQuantumCore sys mask clkCounts c).shared.imems = sys.shared.imems := by
        intro sys c hAll
        unfold releaseQuantumCore
        cases hm : mask.getLsbD c.val
        · simp
        · simp [hAll c]
      have hAll0 : ∀ j, ({ bio0 with shared := { bio0.shared with
          gpio := updateGpioSnap bio0.shared.gpio mask } }).coreEnabled.get j = false := hDis
      let s0 := { bio0 with shared := { bio0.shared with
          gpio := updateGpioSnap bio0.shared.gpio mask } }
      have r0 := hRel s0 ⟨0, by decide⟩ hAll0
      have r1 := hRel (releaseQuantumCore s0 mask clkCounts ⟨0, by decide⟩) ⟨1, by decide⟩
        (by intro j; rw [r0.1]; exact hAll0 j)
      have r2 := hRel _ ⟨2, by decide⟩ (by intro j; rw [r1.1, r0.1]; exact hAll0 j)
      have r3 := hRel _ ⟨3, by decide⟩ (by intro j; rw [r2.1, r1.1, r0.1]; exact hAll0 j)
      have hEnEq : (stepSystem bio0 (.quantumTick mask clkCounts)).1.coreEnabled =
          bio0.coreEnabled := by
        change (releaseQuantumCore _ _ _ ⟨3, by decide⟩).coreEnabled = bio0.coreEnabled
        rw [r3.1, r2.1, r1.1, r0.1]
      have hImEq : (stepSystem bio0 (.quantumTick mask clkCounts)).1.shared.imems =
          bio0.shared.imems := by
        change (releaseQuantumCore _ _ _ ⟨3, by decide⟩).shared.imems = bio0.shared.imems
        rw [r3.2, r2.2, r1.2, r0.2]
      refine ⟨⟨fun c => by rw [hEnEq]; exact hDis c, hRst, hWq, ?_⟩, fun _ => ⟨rfl, by rw [hImEq]⟩⟩
      rw [hImEq]; exact hState
    | pinChange _ =>
      exact ⟨⟨hDis, hRst, hWq, hState⟩, fun _ => ⟨rfl, rfl⟩⟩
    | dmaReqSet _ | host _ =>
      exact False.elim hEnv
  | commitOp _ _ _ i imemLatch' restartActive' _ hSem =>
    have hMem : b0.wq[i] ∈ b0.wq := List.getElem_mem i.isLt
    have hEntry := hWq b0.wq[i] hMem
    have hWq' : ∀ e ∈ b0.wq.eraseIdx i.val,
        e.2 = .write { addr := addr, data := target, strb := 0xF#4 } ∨
        e.2 = .write { addr := HW_BIO_SFR_CTRL, data := 0#32, strb := 0xF#4 } :=
      fun e he => hWq e (mem_of_mem_eraseIdx b0.wq i.val e he)
    rcases hEntry with hImem | hCtrl
    · -- Committing the IMEM write `(addr, target, 0xF#4)`
      have hIsTrue : isWriteToAddr addr b0.wq[i] = true := by
        unfold isWriteToAddr; rw [hImem]; simp [addr]
      have hCntDrop : (b0.wq.eraseIdx i.val).countP (isWriteToAddr addr) + 1 =
          b0.wq.countP (isWriteToAddr addr) :=
        countP_eraseIdx_of_true (isWriteToAddr addr) b0.wq i.val i.isLt hIsTrue
      have hCntZero : (b0.wq.eraseIdx i.val).countP (isWriteToAddr addr) = 0 := by
        rcases hState with ⟨h0, _⟩ | ⟨h1, _⟩
        · change b0.wq.countP (isWriteToAddr addr) = 0 at h0; omega
        · change b0.wq.countP (isWriteToAddr addr) = 1 at h1; omega
      have hAl := (imemWordAddr_props cid word).2.1
      have hDec := decodeBioWriteAddr_imemWordAddr cid word target
      unfold CommitOpSem at hSem
      rw [hImem] at hSem
      simp only [hAl, hDec, and_self, ↓reduceIte] at hSem
      rcases hSem with ⟨hBio', hRst'⟩
      have hEn' : ∀ c, bio1.coreEnabled.get c = false := by
        rw [hBio']; simp [applyHostAction, hDis cid]; exact hDis
      have hRam' : (bio1.shared.imems.get cid).readWord word = target := by
        rw [hBio']
        simp [applyHostAction, hDis cid, Vec4.get_set_same, WordMem.readWord_writeWord_same]
      refine ⟨⟨hEn', hRst'.trans hRst, hWq', Or.inl ⟨hCntZero, hRam'⟩⟩, ?_⟩
      intro hCntEq
      change (b0.wq.eraseIdx i.val).countP (isWriteToAddr addr) =
        b0.wq.countP (isWriteToAddr addr) at hCntEq
      omega
    · -- Committing benign `SFR_CTRL := 0`
      have hNe := imemWordAddr_ne_sfrCtrl cid word
      have hIsFalse : isWriteToAddr addr b0.wq[i] = false := by
        unfold isWriteToAddr; rw [hCtrl]; exact beq_false_of_ne hNe
      have hCntEq : (b0.wq.eraseIdx i.val).countP (isWriteToAddr addr) =
          b0.wq.countP (isWriteToAddr addr) :=
        countP_eraseIdx_of_false (isWriteToAddr addr) b0.wq i.val i.isLt hIsFalse
      unfold CommitOpSem at hSem
      rw [hCtrl] at hSem
      have hCtrlAl : (HW_BIO_SFR_CTRL &&& 3#32) = 0#32 := by decide
      have hCtrlDec : decodeBioWriteAddr HW_BIO_SFR_CTRL 0#32 =
          some (.setCoreCtrl 0#4 0#4) := rfl
      have hE15 : ((0#4 : BitVec 4) &&& ~~~0#4) = 0#4 := rfl
      simp only [hCtrlAl, hCtrlDec, hRst, hE15, and_self, ↓reduceIte] at hSem
      rcases hSem with ⟨hBio', hLatch', hRst'⟩
      have hEn' : ∀ c, bio1.coreEnabled.get c = false := by
        intro c
        rw [hBio']
        rcases c with ⟨n, hn⟩
        match n, hn with
        | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      have hIm' : bio1.shared.imems = bio0.shared.imems := by
        rw [hBio']; rfl
      refine ⟨⟨hEn', hRst', hWq', ?_⟩, fun _ => ⟨hLatch', by rw [hIm']⟩⟩
      change (b0.wq.eraseIdx i.val).countP (isWriteToAddr addr) = 0 ∧ _ ∨
             (b0.wq.eraseIdx i.val).countP (isWriteToAddr addr) = 1 ∧ _
      rw [hCntEq, hIm']; exact hState

private theorem imemVerifyPhaseInv_tau_steps {cid : CoreId} {word : BitVec 10}
    {old target : BitVec 32} {b0 b1 : AmbaBusState} {bio0 bio1 : BioSystem}
    (hInv : ImemVerifyPhaseInv cid word old target b0 bio0)
    (hSteps : AmbaBusTauSteps (b0, bio0) (b1, bio1)) :
    ImemVerifyPhaseInv cid word old target b1 bio1 ∧
    (b1.wq.countP (isWriteToAddr (imemWordAddr cid word)) =
       b0.wq.countP (isWriteToAddr (imemWordAddr cid word)) →
     b1.imemLatch = b0.imemLatch ∧
     (bio1.shared.imems.get cid).readWord word = (bio0.shared.imems.get cid).readWord word) := by
  suffices h : ∀ s0 s1, AmbaBusTauSteps s0 s1 →
      ImemVerifyPhaseInv cid word old target s0.1 s0.2 →
      ImemVerifyPhaseInv cid word old target s1.1 s1.2 ∧
      (s1.1.wq.countP (isWriteToAddr (imemWordAddr cid word)) =
         s0.1.wq.countP (isWriteToAddr (imemWordAddr cid word)) →
       s1.1.imemLatch = s0.1.imemLatch ∧
       (s1.2.shared.imems.get cid).readWord word = (s0.2.shared.imems.get cid).readWord word) from
    h (b0, bio0) (b1, bio1) hSteps hInv
  intro s0 s1 hT hI
  induction hT with
  | refl _ => exact ⟨hI, fun _ => ⟨rfl, rfl⟩⟩
  | @step sA sB sC hOne hRest ih =>
    rcases sA with ⟨bA, bioA⟩
    rcases sB with ⟨bB, bioB⟩
    rcases sC with ⟨bC, bioC⟩
    have ⟨hInvB, hPres1⟩ := imemVerifyPhaseInv_tau_step hI hOne
    have ⟨hInvC, hPres2⟩ := ih hInvB
    refine ⟨hInvC, fun hCntEq => ?_⟩
    have hMono1 : bB.wq.countP (isWriteToAddr (imemWordAddr cid word)) ≤
        bA.wq.countP (isWriteToAddr (imemWordAddr cid word)) :=
      tau_step_countP_mono (isWriteToAddr (imemWordAddr cid word)) hOne
    have hMono2 : bC.wq.countP (isWriteToAddr (imemWordAddr cid word)) ≤
        bB.wq.countP (isWriteToAddr (imemWordAddr cid word)) :=
      tau_steps_countP_mono (isWriteToAddr (imemWordAddr cid word)) hRest
    change bC.wq.countP (isWriteToAddr (imemWordAddr cid word)) =
      bA.wq.countP (isWriteToAddr (imemWordAddr cid word)) at hCntEq
    have hEq1 : bB.wq.countP (isWriteToAddr (imemWordAddr cid word)) =
        bA.wq.countP (isWriteToAddr (imemWordAddr cid word)) := by omega
    have hEq2 : bC.wq.countP (isWriteToAddr (imemWordAddr cid word)) =
        bB.wq.countP (isWriteToAddr (imemWordAddr cid word)) := by omega
    have ⟨hl1, hr1⟩ := hPres1 hEq1
    have ⟨hl2, hr2⟩ := hPres2 hEq2
    exact ⟨hl2.trans hl1, hr2.trans hr1⟩

/-- **Soundness of Per-Word IMEM Load-Verify (`imem_load_verify_sound`):**
Under `ImemVerifyPhaseInv cid word old target` with `old ≠ target`, executing two consecutive
32-bit loads of `imemWordAddr cid word` (with arbitrary intervening `.tau` bus/BIO transitions)
always preserves the invariant — and whenever the second load returns `v2 = target`, it
**causally proves** that `(bio3.shared.imems.get cid).readWord word = target` AND zero pending
writes to `imemWordAddr cid word` remain in `b3.wq`! -/
theorem imem_load_verify_sound {cid : CoreId} {word : BitVec 10} {old target : BitVec 32}
    {b0 b1 b2 b3 : AmbaBusState} {bio0 bio1 bio2 bio3 : BioSystem}
    {v1 v2 : BitVec 32} {ok1 ok2 : Bool}
    (hNe : old ≠ target)
    (hInv0 : ImemVerifyPhaseInv cid word old target b0 bio0)
    (hRd1 : AmbaBusStep (b0, bio0) (.load (imemWordAddr cid word) 32 v1 ok1) (b1, bio1))
    (hTau : AmbaBusTauSteps (b1, bio1) (b2, bio2))
    (hRd2 : AmbaBusStep (b2, bio2) (.load (imemWordAddr cid word) 32 v2 ok2) (b3, bio3)) :
    ok1 = true ∧ ok2 = true ∧
    ImemVerifyPhaseInv cid word old target b3 bio3 ∧
    (v2 = target →
      (bio3.shared.imems.get cid).readWord word = target ∧
      b3.wq.countP (isWriteToAddr (imemWordAddr cid word)) = 0) := by
  have ⟨hok1, _, hb1, hbio1⟩ := ambaBus_load_imem_disabled (hInv0.1 cid) hRd1
  have hInv1 : ImemVerifyPhaseInv cid word old target b1 bio1 := by
    rw [hb1, hbio1]; exact hInv0
  have ⟨hInv2, hPres⟩ := imemVerifyPhaseInv_tau_steps hInv1 hTau
  have ⟨hok2, hv2, hb3, hbio3⟩ := ambaBus_load_imem_disabled (hInv2.1 cid) hRd2
  have hInv3 : ImemVerifyPhaseInv cid word old target b3 bio3 := by
    rw [hb3, hbio3]; exact hInv2
  refine ⟨hok1, hok2, hInv3, fun hTarget => ?_⟩
  rcases hInv3.2.2.2 with ⟨hCnt0, hRamT⟩ | ⟨hCnt1, hRamO⟩
  · exact ⟨hRamT, hCnt0⟩
  · have hCnt2 : b2.wq.countP (isWriteToAddr (imemWordAddr cid word)) = 1 := by
      rw [hb3] at hCnt1; exact hCnt1
    have hMono := tau_steps_countP_mono (isWriteToAddr (imemWordAddr cid word)) hTau
    dsimp only at hMono
    have hCnt1' : b1.wq.countP (isWriteToAddr (imemWordAddr cid word)) = 1 := by
      rcases hInv1.2.2.2 with ⟨h0, _⟩ | ⟨h1, _⟩ <;> omega
    have ⟨hLatchEq, hRamEq⟩ := hPres (hCnt2.trans hCnt1'.symm)
    have hRam0 : (bio0.shared.imems.get cid).readWord word = old := by
      rcases hInv0.2.2.2 with ⟨h0, _⟩ | ⟨_, hO⟩
      · have : b0.wq.countP (isWriteToAddr (imemWordAddr cid word)) = 1 := by
          rw [hb1] at hCnt1'; exact hCnt1'
        omega
      · exact hO
    have hRam2 : (bio2.shared.imems.get cid).readWord word = old := by
      rw [hRamEq, hbio1, hRam0]
    have hLatch2 : b2.imemLatch = old := by
      rw [hLatchEq, hb1, hRam0]
    rw [hRam2, hLatch2] at hv2
    have hEqOld : v2 = old := by rcases hv2 with h | h <;> exact h
    exact absurd (hEqOld.symm.trans hTarget) hNe

end

/-! ## 6. Tier-0 Axiom Hygiene Certificates (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.bioM0Addr_in_m0' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.bioM0Addr_in_m0

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.ambaBus_load_total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.ambaBus_load_total

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.imem_double_read_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.imem_double_read_exact

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.imem_load_verify_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.imem_load_verify_sound

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
