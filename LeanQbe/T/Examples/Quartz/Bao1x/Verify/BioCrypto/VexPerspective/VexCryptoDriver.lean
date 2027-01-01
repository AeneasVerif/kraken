/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.BioCryptoContract
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.EndToEnd
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.EndToEnd
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.AmbaBus
public import LeanQbe.T.Examples.Crypto.Sha512.Spec

/-!
# Vex Perspective BIO Crypto Driver over Conservative `AmbaBusStep` (`VexCryptoDriver`)

Formalizes the Vex-side RV32IM BIO crypto driver protocol purely over the conservative
asynchronous AMBA bus (`FiveCore.AmbaBusState`, `FiveCore.AmbaBusStep`, `FiveCore.AmbaBusTauSteps`)
and Vex Main SRAM (`VexMainSram`), with **zero Kraken semantics** in top-level theorem types:

1. **Exact Taped-Out M0 BIO MMIO Map (`0x5012_4000..0x5012_CFFF`):**
   `HW_BIO_SFR_CTRL`, `HW_BIO_SFR_FIFO_CLR`, `HW_BIO_SFR_EVENT_CLR`, `HW_BIO_SFR_FLEVEL`,
   `txfAddr 0..3` (`0x5012_4010..401C`), `rxfAddr 0..3` (`0x5012_4020..402C`), and
   `imemWordAddr cid word` (`0x5012_5000..8FFC`), all proved `IsBioM0Addr`, `InM0Addr`,
   `.m0` aperture, and 4-byte aligned.
2. **Conservative `AmbaBusStep` Driver Primitives (Safety & Constructive Reachability):**
   - Double-read IMEM `load_verify` via `AmbaBus.imem_load_verify_sound` defeating arbitrary
     unreset `imemLatch` and arbitrary dirty power-on IMEM contents,
   - Clean `SFR_CTRL := 0`, `SFR_FIFO_CLR := 0xF`, `SFR_EVENT_CLR := 0xFFFFFF`, and atomic
     `SFR_CTRL := 0x11 / 0x77 / 0xFF` enable+restart closing `finishRestart`,
   - Single-in-flight `SFR_TXF0`/`SFR_TXF1`/`SFR_TXF2` 8-word pushes and `SFR_RXF2` 8-word +
     `SFR_RXF3` 1-word readbacks with fresh `pclkSnap` and drained `.fifoPop`.
3. **Vex-Perspective Safety & Reachability for All 6 Targets:**
   - `{1, 3, 4}`-BIO X25519: writes exact 32-byte `X25519.x25519Spec scalar u` into Vex Main SRAM,
   - `{1, 3, 4}`-BIO Ed25519 (Vex SHA-512 + clamping + BIO `[r]B` + Vex or BIO Phase-B
     `ed25519_4core_scalar_s` `S = (r + h·a) mod L`): writes exact 64-byte
     `ed25519SignRef seed msg` into Vex Main SRAM,
   - Full Main SRAM framing outside the destination buffer, zero M0 faults, zero `cfgTainted`,
     and drained bus queue (`wq = []`, `restartActive = 0#4`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.MMode
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Sha512.Spec

@[expose] public section

/-! ## 1. Exact Taped-Out M0 BIO MMIO Addresses for All 6 Crypto Targets -/

/-- Physical M0 address of `SFR_TXF{fid}` (`0x5012_4010 + 4 * fid`). -/
def txfAddr (fid : FifoId) : BitVec 32 :=
  HW_BIO_SFR_TXF0 + BitVec.ofNat 32 (4 * fid.val)

/-- Physical M0 address of `SFR_RXF{fid}` (`0x5012_4020 + 4 * fid`). -/
def rxfAddr (fid : FifoId) : BitVec 32 :=
  HW_BIO_SFR_RXF0 + BitVec.ofNat 32 (4 * fid.val)

private theorem bv32_and3_eq_zero_of_mod4 {a : BitVec 32} (h : a.toNat % 4 = 0) :
    (a &&& 3#32) = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (3#32).toNat = 2 ^ 2 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_zero]
  exact h

private theorem decodeBioPort_sfr (a : BitVec 32) (off : BitVec 12)
    (h : a.toNat = 0x5012_4000 + off.toNat) :
    decodeBioPort a = some (.sfr, off) := by
  unfold decodeBioPort
  have hHi : a.extractLsb' 16 16 = 0x5012#16 := BitVec.eq_of_toNat_eq (by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, h]
    simp only [BitVec.toNat_ofNat]
    omega)
  have hSlot : a.extractLsb' 12 4 = 0x4#4 := BitVec.eq_of_toNat_eq (by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, h]
    simp only [BitVec.toNat_ofNat]
    omega)
  have hOff : a.extractLsb' 0 12 = off := BitVec.eq_of_toNat_eq (by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, h]
    omega)
  rw [hHi, hSlot, hOff]
  rfl

private theorem decodeBioWrite_txf (fid : FifoId) (v : BitVec 32) :
    decodeBioWrite .sfr (BitVec.ofNat 12 (0x010 + 4 * fid.val)) v = some (.pushFifo fid v) := by
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp [decodeBioWrite]

theorem txfAddr_props (fid : FifoId) (v : BitVec 32) :
    IsBioM0Addr (txfAddr fid) ∧ (txfAddr fid &&& 3#32) = 0#32 ∧
    decodeBioWriteAddr (txfAddr fid) v = some (.pushFifo fid v) := by
  have hLt := fid.isLt
  have hToNat : (txfAddr fid).toNat = 0x5012_4010 + 4 * fid.val := by
    simp only [txfAddr, HW_BIO_SFR_TXF0, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨⟨by omega, by omega⟩, bv32_and3_eq_zero_of_mod4 (by omega), ?_⟩
  unfold decodeBioWriteAddr
  rw [decodeBioPort_sfr (txfAddr fid) (BitVec.ofNat 12 (0x010 + 4 * fid.val))
    (by simp only [BitVec.toNat_ofNat]; omega)]
  exact decodeBioWrite_txf fid v

theorem rxfAddr_props (fid : FifoId) :
    IsBioM0Addr (rxfAddr fid) ∧ (rxfAddr fid &&& 3#32) = 0#32 ∧
    decodeBioRead (rxfAddr fid) = .rxf fid := by
  have hLt := fid.isLt
  have hToNat : (rxfAddr fid).toNat = 0x5012_4020 + 4 * fid.val := by
    simp only [rxfAddr, HW_BIO_SFR_RXF0, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨⟨by omega, by omega⟩, bv32_and3_eq_zero_of_mod4 (by omega), ?_⟩
  unfold decodeBioRead
  rw [decodeBioPort_sfr (rxfAddr fid) (BitVec.ofNat 12 (0x020 + 4 * fid.val))
    (by simp only [BitVec.toNat_ofNat]; omega)]
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp

theorem sfrCtrl_props (mask : BitVec 4) :
    IsBioM0Addr HW_BIO_SFR_CTRL ∧ (HW_BIO_SFR_CTRL &&& 3#32) = 0#32 ∧
    decodeBioWriteAddr HW_BIO_SFR_CTRL (ctrlWordOfMask mask) = some (.setCoreCtrl mask mask) := by
  have hToNat : HW_BIO_SFR_CTRL.toNat = 0x5012_4000 := rfl
  refine ⟨⟨by omega, by omega⟩, bv32_and3_eq_zero_of_mod4 (by omega), ?_⟩
  unfold decodeBioWriteAddr
  rw [decodeBioPort_sfr HW_BIO_SFR_CTRL 0x000#12 hToNat]
  dsimp only
  unfold decodeBioWrite
  rw [show (0x000#12).extractLsb' 0 2 = 0#2 by decide]
  dsimp only
  have hExt : (ctrlWordOfMask mask).extractLsb' 8 4 = 0#4 ∧
      (ctrlWordOfMask mask).extractLsb' 0 4 = mask ∧
      (ctrlWordOfMask mask).extractLsb' 4 4 = mask := by
    refine ⟨?_, ?_, ?_⟩ <;> (
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [ctrlWordOfMask, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero,
        hi, decide_true, Bool.true_and])
    · simp only [BitVec.getLsbD_of_ge _ _ (by omega : 4 ≤ 8 + i - 4),
        BitVec.getLsbD_of_ge _ _ (by omega : 4 ≤ 8 + i), Bool.and_false, Bool.or_self]
    · simp [show i < 32 by omega, show ¬(4 ≤ i) by omega]
    · simp [show ¬(4 + i < 4) by omega, show 4 ≤ 4 + i by omega, show 4 + i - 4 = i by omega,
        show 4 + i < 32 by omega, show i < 32 by omega, hi]
  simp [hExt.1, hExt.2.1, hExt.2.2]

theorem sfrFifoClr_props :
    IsBioM0Addr HW_BIO_SFR_FIFO_CLR ∧ (HW_BIO_SFR_FIFO_CLR &&& 3#32) = 0#32 ∧
    decodeBioWriteAddr HW_BIO_SFR_FIFO_CLR 0xF#32 = some (.clearFifos 0xF#4) :=
  ⟨⟨by decide, by decide⟩, by decide, by
    simp [decodeBioWriteAddr, decodeBioPort_sfr HW_BIO_SFR_FIFO_CLR 0x048#12 rfl, decodeBioWrite]⟩

theorem sfrEventClr_props :
    IsBioM0Addr HW_BIO_SFR_EVENT_CLR ∧ (HW_BIO_SFR_EVENT_CLR &&& 3#32) = 0#32 ∧
    decodeBioWriteAddr HW_BIO_SFR_EVENT_CLR 0x00FF_FFFF#32 = some (.clearEvents 0xFF_FFFF#24) :=
  ⟨⟨by decide, by decide⟩, by decide, by
    simp [decodeBioWriteAddr, decodeBioPort_sfr HW_BIO_SFR_EVENT_CLR 0x03C#12 rfl, decodeBioWrite]⟩

/-! ## 2. Vex Main SRAM Model & Word-Range Framing -/

/-- Pure word-addressed Vex Main SRAM view (zero Kraken types). -/
abbrev VexMainSram := BitVec 32 → BitVec 32

/-- Destination buffer `[base, base + 4 * nWords)` lies word-aligned inside Baochip-1x Main SRAM
`[0x6100_0000, 0x6120_0000)`. -/
def InVexMainSram (base : BitVec 32) (nWords : Nat) : Prop :=
  Boot0.SRAM_BASE.toNat ≤ base.toNat ∧
  base.toNat + 4 * nWords ≤ Boot0.SRAM_TOP.toNat ∧
  (base &&& 3#32) = 0#32

/-- Address `a` lies strictly outside the `nWords`-word buffer starting at `base`. -/
def OutsideWordRange (base : BitVec 32) (nWords : Nat) (a : BitVec 32) : Prop :=
  ∀ i < nWords, a ≠ base + BitVec.ofNat 32 (4 * i)

/-- Write a list of 32-bit words sequentially into Vex Main SRAM starting at `base`. -/
def writeWordsToSram (sram : VexMainSram) (base : BitVec 32) : List (BitVec 32) → VexMainSram
  | [] => sram
  | w :: ws =>
    let sram1 : VexMainSram := fun a => if a == base then w else sram a
    writeWordsToSram sram1 (base + 4#32) ws

/-- Read `n` sequential 32-bit words from Vex Main SRAM starting at `base`. -/
def readWordsFromSram (sram : VexMainSram) (base : BitVec 32) : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 => sram base :: readWordsFromSram sram (base + 4#32) n

theorem writeWordsToSram_frame (sram : VexMainSram) (base : BitVec 32) (ws : List (BitVec 32))
    (a : BitVec 32) (hOut : OutsideWordRange base ws.length a) :
    writeWordsToSram sram base ws a = sram a := by
  induction ws generalizing sram base with
  | nil => rfl
  | cons w rest ih =>
    have hNe0 : a ≠ base := by simpa using hOut 0 (by simp)
    have hOut' : OutsideWordRange (base + 4#32) rest.length a := fun i hi => by
      have h1 := hOut (i + 1) (by simp; omega)
      have hAddr :
          base + BitVec.ofNat 32 (4 * (i + 1)) = (base + 4#32) + BitVec.ofNat 32 (4 * i) :=
        BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      rwa [← hAddr]
    rw [writeWordsToSram, ih _ (base + 4#32) hOut']
    simp [beq_false_of_ne hNe0]

private theorem add_ofNat_ne_self_of_no_wrap {base : BitVec 32} {k : Nat}
    (hPos : 0 < k) (hBound : base.toNat + 4 * k < 2 ^ 32) :
    base ≠ base + BitVec.ofNat 32 (4 * k) := fun hEq => by
  have hNat := congrArg BitVec.toNat hEq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hNat
  rw [Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 32), Nat.mod_eq_of_lt hBound] at hNat
  omega

theorem readWordsFromSram_writeWordsToSram (sram : VexMainSram) (base : BitVec 32)
    (ws : List (BitVec 32)) (hBound : base.toNat + 4 * ws.length < 2 ^ 32) :
    readWordsFromSram (writeWordsToSram sram base ws) base ws.length = ws := by
  induction ws generalizing sram base with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.length_cons, writeWordsToSram, readWordsFromSram] at hBound ⊢
    have hStep : (base + 4#32).toNat = base.toNat + 4 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hOut0 : OutsideWordRange (base + 4#32) rest.length base := fun i hi => by
      have hAddr :
          (base + 4#32) + BitVec.ofNat 32 (4 * i) = base + BitVec.ofNat 32 (4 * (i + 1)) :=
        BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      rw [hAddr]
      exact add_ofNat_ne_self_of_no_wrap (by omega) (by omega)
    rw [writeWordsToSram_frame _ (base + 4#32) rest base hOut0]
    simp [ih _ (base + 4#32) (by rw [hStep]; omega)]

theorem inVexMainSram_no_wrap {base : BitVec 32} {n : Nat} (h : InVexMainSram base n) :
    base.toNat + 4 * n < 2 ^ 32 := by
  have hTop : Boot0.SRAM_TOP.toNat = 0x6120_0000 := by decide
  have := h.2.1
  omega

/-! ## 3. Clean Bus Invariant & Conservative `AmbaBusStep` Primitives -/

/-- Clean bus state with empty write queue, closed restart window, and zero taint. -/
def CleanBusState (b : AmbaBusState) : Prop :=
  b.wq = [] ∧ b.restartActive = 0#4 ∧ b.cfgTainted = false

/-- Clean bus state with all 4 BIO cores disabled (ready for IMEM `load_verify`). -/
def DisabledCleanState (b : AmbaBusState) (bio : BioSystem) : Prop :=
  CleanBusState b ∧ ∀ c : CoreId, bio.coreEnabled.get c = false

/-- Clean BIO control baseline relative to an active `mask : BitVec 4`: `fifoEvents = {}`,
and every *disabled* core (`mask.getLsbD c.val = false`) is untrapped (active cores in `mask`
are reset via `BioCoreState.reset` when `SFR_CTRL` enables+restarts `mask`). -/
def BioCryptoCleanBaseFor (mask : BitVec 4) (bio : BioSystem) : Prop :=
  bio.shared.fifoEvents = {} ∧
  ∀ c : CoreId, mask.getLsbD c.val = false → (bio.cores.get c).trapped = false

/-- Clean BIO control baseline (`fifoEvents = {}`, all cores untrap-faulted on disable). -/
def BioCryptoCleanBase (bio : BioSystem) : Prop :=
  bio.shared.fifoEvents = {} ∧ ∀ c : CoreId, (bio.cores.get c).trapped = false

theorem bioCryptoCleanBaseFor_of_cleanBase (mask : BitVec 4) {bio : BioSystem}
    (h : BioCryptoCleanBase bio) : BioCryptoCleanBaseFor mask bio :=
  ⟨h.1, fun c _ => h.2 c⟩

theorem cleanBusState_of_init {b : AmbaBusState} (h : b.Init) : CleanBusState b := by
  rcases (AmbaBusState.Init.iff b).mp h with ⟨hwq, _, hrst, ht⟩
  exact ⟨hwq, hrst, ht⟩

theorem isEnvBioEvent_of_crypto {b : AmbaBusState} {ev : BioEvent}
    (hRst : b.restartActive = 0#4) (hEv : IsCryptoEnvBioEvent ev) : IsEnvBioEvent b ev := by
  cases ev with
  | coreStep _ _ => simp [IsEnvBioEvent, hRst]
  | quantumTick _ _ => simp [IsEnvBioEvent, hRst]
  | pinChange _ => trivial
  | dmaReqSet _ | host _ => exact False.elim hEv

/-! ### 3a. Single-Word & Multi-Word IMEM `load_verify` via `AmbaBus.imem_load_verify_sound` -/

/-- Exact Vex IMEM `load_verify` protocol for one word `(cid, word, target)` over `AmbaBusStep`:
1. Double-read `(cid, word)` to defeat arbitrary unreset `imemLatch`;
2. If the second read already equals `target`, skip writing;
3. Otherwise issue one aligned full-strobe `store` to `imemWordAddr cid word`, allow arbitrary
   `AmbaBusTauSteps`, and double-read-verify until the second read returns `target`
   (causally proving RAM = `target` and zero pending writes via `imem_load_verify_sound`). -/
inductive AmbaBusLoadVerifyWord (cid : CoreId) (word : BitVec 10) (target : BitVec 32) :
    AmbaBusState × BioSystem → AmbaBusState × BioSystem → Prop where
  | alreadyMatches {b0 b1 b2 : AmbaBusState} {bio0 bio1 bio2 : BioSystem}
      {v1 : BitVec 32} {ok1 ok2 : Bool}
      (hRd1 : AmbaBusStep (b0, bio0) (.load (imemWordAddr cid word) 32 v1 ok1) (b1, bio1))
      (hRd2 : AmbaBusStep (b1, bio1) (.load (imemWordAddr cid word) 32 target ok2) (b2, bio2)) :
      AmbaBusLoadVerifyWord cid word target (b0, bio0) (b2, bio2)
  | writeAndVerify {b0 b1 b2 b3 b4 b5 b6 bEnd : AmbaBusState}
      {bio0 bio1 bio2 bio3 bio4 bio5 bio6 bioEnd : BioSystem}
      {v1 v2 v3 : BitVec 32} {ok1 ok2 ok3 ok4 : Bool}
      (hRd1 : AmbaBusStep (b0, bio0) (.load (imemWordAddr cid word) 32 v1 ok1) (b1, bio1))
      (hRd2 : AmbaBusStep (b1, bio1) (.load (imemWordAddr cid word) 32 v2 ok2) (b2, bio2))
      (hDiff : v2 ≠ target)
      (hWr : AmbaBusStep (b2, bio2)
        (.store { addr := imemWordAddr cid word, data := target, strb := 0xF#4 }) (b3, bio3))
      (hTau1 : AmbaBusTauSteps (b3, bio3) (b4, bio4))
      (hRd3 : AmbaBusStep (b4, bio4) (.load (imemWordAddr cid word) 32 v3 ok3) (b5, bio5))
      (hTau2 : AmbaBusTauSteps (b5, bio5) (b6, bio6))
      (hRd4 : AmbaBusStep (b6, bio6) (.load (imemWordAddr cid word) 32 target ok4) (bEnd, bioEnd)) :
      AmbaBusLoadVerifyWord cid word target (b0, bio0) (bEnd, bioEnd)

private theorem wq_eq_nil_of_countP_zero_only_addr {wq : List (Nat × BusOp)}
    {addr : BitVec 32}
    (hOnly : ∀ e ∈ wq, ∃ d s, e.2 = .write { addr := addr, data := d, strb := s })
    (hCnt : wq.countP (isWriteToAddr addr) = 0) : wq = [] := by
  cases wq with
  | nil => rfl
  | cons hd tl =>
    obtain ⟨d, s, hhd⟩ := hOnly hd (List.mem_cons_self ..)
    have ht : isWriteToAddr addr hd = true := by
      unfold isWriteToAddr; rw [hhd]
      simp
    simp only [List.countP_cons, ht, ↓reduceIte] at hCnt
    omega

private theorem mem_eraseIdx_mem {α : Type} :
    ∀ (l : List α) (k : Nat) (x : α), x ∈ l.eraseIdx k → x ∈ l
  | [], _, _, hx => hx
  | _ :: _, 0, _, hx => List.mem_cons_of_mem _ hx
  | _ :: tl, k + 1, x, hx => by
    simp only [List.eraseIdx_cons_succ, List.mem_cons] at hx ⊢
    exact hx.elim Or.inl (fun hm => Or.inr (mem_eraseIdx_mem tl k x hm))

private theorem vec4_get_set_other {α : Type} (v : Vec4 α) {a b : CoreId}
    (hne : a ≠ b) (x : α) : (v.set b x).get a = v.get a :=
  Vec4.get_set_of_ne v (Ne.symm hne) x

private theorem imem_frame_tau_step {cid : CoreId} {word : BitVec 10} {old target : BitVec 32}
    {b0 b1 : AmbaBusState} {bio0 bio1 : BioSystem}
    (hInv : ImemVerifyPhaseInv cid word old target b0 bio0)
    (hOnly : ∀ e ∈ b0.wq,
      e.2 = .write { addr := imemWordAddr cid word, data := target, strb := 0xF#4 })
    (hStep : AmbaBusStep (b0, bio0) .tau (b1, bio1)) :
    ImemVerifyPhaseInv cid word old target b1 bio1 ∧
    (∀ e ∈ b1.wq,
      e.2 = .write { addr := imemWordAddr cid word, data := target, strb := 0xF#4 }) ∧
    (∀ c : CoreId, ∀ w : BitVec 10, (c ≠ cid ∨ w ≠ word) →
      (bio1.shared.imems.get c).readWord w = (bio0.shared.imems.get c).readWord w) ∧
    bio1.cores = bio0.cores ∧
    bio1.shared.fifos = bio0.shared.fifos ∧
    bio1.shared.eventBits = bio0.shared.eventBits ∧
    bio1.shared.fifoEvents = bio0.shared.fifoEvents := by
  rcases hInv with ⟨hDis, hRst, hTaint, hWq, hState⟩
  have hCnt : b0.wq.countP (isWriteToAddr (imemWordAddr cid word)) ≤ 1 := by
    rcases hState with ⟨h0, _⟩ | ⟨h1, _⟩ <;> omega
  cases hStep with
  | applyRestartReset _ _ mask hNz hSub =>
    exact False.elim (applyRestartReset_absurd_of_zero hNz (hRst ▸ hSub))
  | finishRestart _ _ hAct => exact absurd hRst hAct
  | refreshPclkSnap _ _ _ _ =>
    exact ⟨⟨hDis, hRst, hTaint, hWq, hState⟩, hOnly, fun _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
  | bioStep _ _ ev hEnv =>
    have hEnv' := hEnv.resolve_left (by simp [hTaint])
    cases ev with
    | coreStep c clk =>
      have hc := hDis c
      have hSys : (stepSystem bio0 (.coreStep c clk)).1 = bio0 := by simp [stepSystem, hc]
      rw [hSys]
      exact ⟨⟨hDis, hRst, hTaint, hWq, hState⟩, hOnly, fun _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
    | quantumTick mask clkCounts =>
      have hRel : ∀ (sys : BioSystem) (c : CoreId),
          (∀ j, sys.coreEnabled.get j = false) →
          (releaseQuantumCore sys mask clkCounts c).coreEnabled = sys.coreEnabled ∧
          (releaseQuantumCore sys mask clkCounts c).cores = sys.cores ∧
          (releaseQuantumCore sys mask clkCounts c).shared = sys.shared := fun sys c hAll => by
        unfold releaseQuantumCore
        cases mask.getLsbD c.val
        · exact ⟨rfl, rfl, rfl⟩
        · simp [hAll c]
      let s0 : BioSystem := { bio0 with shared := { bio0.shared with
        gpio := updateGpioSnap bio0.shared.gpio mask } }
      have r0 := hRel s0 ⟨0, by decide⟩ hDis
      have r1 := hRel _ ⟨1, by decide⟩ (fun j => r0.1 ▸ hDis j)
      have r2 := hRel _ ⟨2, by decide⟩ (fun j => r1.1 ▸ r0.1 ▸ hDis j)
      have r3 := hRel _ ⟨3, by decide⟩ (fun j => r2.1 ▸ r1.1 ▸ r0.1 ▸ hDis j)
      have hEn : (stepSystem bio0 (.quantumTick mask clkCounts)).1.coreEnabled =
          bio0.coreEnabled := by dsimp only [stepSystem]; rw [r3.1, r2.1, r1.1, r0.1]
      have hCores : (stepSystem bio0 (.quantumTick mask clkCounts)).1.cores = bio0.cores := by
        dsimp only [stepSystem]; rw [r3.2.1, r2.2.1, r1.2.1, r0.2.1]
      have hSh : (stepSystem bio0 (.quantumTick mask clkCounts)).1.shared = s0.shared := by
        dsimp only [stepSystem]; rw [r3.2.2, r2.2.2, r1.2.2, r0.2.2]
      exact ⟨⟨fun c => hEn ▸ hDis c, hRst, hTaint, hWq, hSh.symm ▸ hState⟩,
        hOnly, fun _ _ _ => by rw [hSh], hCores, by rw [hSh], by rw [hSh], by rw [hSh]⟩
    | pinChange _ =>
      exact ⟨⟨hDis, hRst, hTaint, hWq, hState⟩, hOnly, fun _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
    | dmaReqSet _ | host _ => exact False.elim hEnv'
  | commitOp _ _ _ i _ _ _ hSem =>
    have hEntry := hOnly b0.wq[i] (List.getElem_mem i.isLt)
    have hOnly' : ∀ e ∈ b0.wq.eraseIdx i.val,
        e.2 = .write { addr := imemWordAddr cid word, data := target, strb := 0xF#4 } :=
      fun e he => hOnly e (mem_eraseIdx_mem b0.wq i.val e he)
    have hPortLe : b0.wq.countP (isWriteToImemPort cid) ≤ 1 :=
      Nat.le_trans
        (countP_isWriteToImemPort_le_isWriteToAddr (fun e he => Or.inl (hOnly e he))) hCnt
    have hAl := (imemWordAddr_props cid word).2.1
    have hDec := decodeBioWriteAddr_imemWordAddr cid word target
    unfold CommitOpSem at hSem
    rw [hEntry] at hSem
    simp only [hTaint, Bool.false_eq_true, hAl, hDec, hPortLe, and_self, ↓reduceIte] at hSem
    rcases hSem with ⟨hBio1, hRst1⟩
    have hMod : isModeledBusOp (b0.wq[i]).2 = true := by
      rw [hEntry]
      dsimp only [isModeledBusOp]
      simp [hAl, hDec]
    have hIsTrue : isWriteToAddr (imemWordAddr cid word) b0.wq[i] = true := by
      unfold isWriteToAddr; rw [hEntry]
      simp
    have hDrop : ∀ (l : List (Nat × BusOp)) (k : Nat) (hk : k < l.length),
        isWriteToAddr (imemWordAddr cid word) l[k] = true →
        (l.eraseIdx k).countP (isWriteToAddr (imemWordAddr cid word)) + 1 =
          l.countP (isWriteToAddr (imemWordAddr cid word)) := by
      intro l
      induction l with
      | nil =>
        intro _ hk
        exact absurd hk (Nat.not_lt_zero _)
      | cons hd tl ihL =>
        intro k hk hp
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero] at hp
          simp only [List.eraseIdx_cons_zero, List.countP_cons, hp, ↓reduceIte]
        | succ m =>
          have h1 := ihL m (Nat.lt_of_succ_lt_succ hk) hp
          simp only [List.eraseIdx_cons_succ, List.countP_cons]
          cases isWriteToAddr (imemWordAddr cid word) hd <;> simp <;> omega
    have hCnt0 : (b0.wq.eraseIdx i.val).countP (isWriteToAddr (imemWordAddr cid word)) = 0 := by
      have := hDrop b0.wq i.val i.isLt hIsTrue
      omega
    have hEn1 : ∀ c, bio1.coreEnabled.get c = false := fun c => by
      simp [hBio1, applyHostAction, hDis cid, hDis c]
    have hRam1 : (bio1.shared.imems.get cid).readWord word = target := by
      simp [hBio1, applyHostAction, hDis cid, Vec4.get_set_same, WordMem.readWord_writeWord_same]
    refine ⟨⟨hEn1, hRst1.trans hRst, by
        change (b0.cfgTainted || !isModeledBusOp (b0.wq[i]).2) = false
        rw [hTaint, hMod]
        rfl,
        fun e he => Or.inl (hOnly' e he), Or.inl ⟨hCnt0, hRam1⟩⟩,
      hOnly', fun c w hNe => ?_,
      by simp [hBio1, applyHostAction, hDis cid], by simp [hBio1, applyHostAction, hDis cid],
      by simp [hBio1, applyHostAction, hDis cid], by simp [hBio1, applyHostAction, hDis cid]⟩
    rw [hBio1]
    simp only [applyHostAction, hDis cid, Bool.false_eq_true, ↓reduceIte]
    by_cases hEqC : c = cid
    · subst hEqC
      rw [Vec4.get_set_same, WordMem.readWord_writeWord_ne _ (fun h => hNe.elim (· rfl) (· h.symm))]
    · rw [vec4_get_set_other _ hEqC]

private theorem imem_frame_tau_steps {cid : CoreId} {word : BitVec 10} {old target : BitVec 32}
    {b0 b1 : AmbaBusState} {bio0 bio1 : BioSystem}
    (hInv : ImemVerifyPhaseInv cid word old target b0 bio0)
    (hOnly : ∀ e ∈ b0.wq,
      e.2 = .write { addr := imemWordAddr cid word, data := target, strb := 0xF#4 })
    (hTau : AmbaBusTauSteps (b0, bio0) (b1, bio1)) :
    ImemVerifyPhaseInv cid word old target b1 bio1 ∧
    (∀ e ∈ b1.wq,
      e.2 = .write { addr := imemWordAddr cid word, data := target, strb := 0xF#4 }) ∧
    (∀ c : CoreId, ∀ w : BitVec 10, (c ≠ cid ∨ w ≠ word) →
      (bio1.shared.imems.get c).readWord w = (bio0.shared.imems.get c).readWord w) ∧
    bio1.cores = bio0.cores ∧ bio1.shared.fifos = bio0.shared.fifos ∧
    bio1.shared.eventBits = bio0.shared.eventBits ∧
    bio1.shared.fifoEvents = bio0.shared.fifoEvents := by
  suffices h : ∀ s0 s1, AmbaBusTauSteps s0 s1 →
      ImemVerifyPhaseInv cid word old target s0.1 s0.2 →
      (∀ e ∈ s0.1.wq,
        e.2 = .write { addr := imemWordAddr cid word, data := target, strb := 0xF#4 }) →
      ImemVerifyPhaseInv cid word old target s1.1 s1.2 ∧
      (∀ e ∈ s1.1.wq,
        e.2 = .write { addr := imemWordAddr cid word, data := target, strb := 0xF#4 }) ∧
      (∀ c : CoreId, ∀ w : BitVec 10, (c ≠ cid ∨ w ≠ word) →
        (s1.2.shared.imems.get c).readWord w = (s0.2.shared.imems.get c).readWord w) ∧
      s1.2.cores = s0.2.cores ∧ s1.2.shared.fifos = s0.2.shared.fifos ∧
      s1.2.shared.eventBits = s0.2.shared.eventBits ∧
      s1.2.shared.fifoEvents = s0.2.shared.fifoEvents from
    h (b0, bio0) (b1, bio1) hTau hInv hOnly
  intro s0 s1 ht
  induction ht with
  | refl _ => exact fun hI hO => ⟨hI, hO, fun _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
  | step hOne _ ih =>
    intro hIA hOA
    obtain ⟨hIB, hOB, hImB, hCoB, hFiB, hEvB, hFeB⟩ := imem_frame_tau_step hIA hOA hOne
    obtain ⟨hIC, hOC, hImC, hCoC, hFiC, hEvC, hFeC⟩ := ih hIB hOB
    exact ⟨hIC, hOC, fun c w hne => (hImC c w hne).trans (hImB c w hne),
      hCoC.trans hCoB, hFiC.trans hFiB, hEvC.trans hEvB, hFeC.trans hFeB⟩

/-- **Safety of Per-Word IMEM `load_verify` (`ambaBusLoadVerifyWord_sound`):**
Directly invokes `AmbaBus.imem_double_read_exact` and `AmbaBus.imem_load_verify_sound`.
Every run from a `DisabledCleanState` writes `target` into `IMEM[cid][word]`, preserves all
other IMEM words/cores/FIFOs/events, keeps `cfgTainted = false`, and drains `wq = []`. -/
theorem ambaBusLoadVerifyWord_sound {cid : CoreId} {word : BitVec 10} {target : BitVec 32}
    {b0 bEnd : AmbaBusState} {bio0 bioEnd : BioSystem}
    (hClean : DisabledCleanState b0 bio0)
    (hRun : AmbaBusLoadVerifyWord cid word target (b0, bio0) (bEnd, bioEnd)) :
    DisabledCleanState bEnd bioEnd ∧
    (bioEnd.shared.imems.get cid).readWord word = target ∧
    (∀ c : CoreId, ∀ w : BitVec 10, (c ≠ cid ∨ w ≠ word) →
      (bioEnd.shared.imems.get c).readWord w = (bio0.shared.imems.get c).readWord w) ∧
    bioEnd.cores = bio0.cores ∧
    bioEnd.shared.fifos = bio0.shared.fifos ∧
    bioEnd.shared.eventBits = bio0.shared.eventBits ∧
    bioEnd.shared.fifoEvents = bio0.shared.fifoEvents := by
  rcases hClean with ⟨⟨hWq0, hRst0, hTaint0⟩, hDis0⟩
  cases hRun with
  | @alreadyMatches b0 b1 b2 bio0 bio1 bio2 _ _ _ hRd1 hRd2 =>
    have ⟨_, _, hb1, hbio1⟩ := ambaBus_load_imem_disabled hTaint0 (hDis0 cid) hRd1
    have hT1 : b1.cfgTainted = false := hb1.symm ▸ hTaint0
    have hD1 : bio1.coreEnabled.get cid = false := hbio1.symm ▸ hDis0 cid
    have ⟨_, _, hEq, _⟩ :=
      imem_double_read_exact hTaint0 (hDis0 cid) hRd1 rfl (by rw [hbio1]) hT1 hD1 hRd2
    have ⟨_, _, hb2, hbio2⟩ := ambaBus_load_imem_disabled hT1 hD1 hRd2
    rw [hb2, hb1, hbio2, hbio1]
    exact ⟨⟨⟨hWq0, hRst0, hTaint0⟩, hDis0⟩, hEq.symm, fun _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
  | @writeAndVerify b0 b1 b2 b3 b4 b5 b6 bEnd bio0 bio1 bio2 bio3 bio4 bio5 bio6 bioEnd
      v1 v2 v3 ok1 ok2 ok3 ok4 hRd1 hRd2 hDiff hWr hTau1 hRd3 hTau2 hRd4 =>
    have ⟨_, _, hb1, hbio1⟩ := ambaBus_load_imem_disabled hTaint0 (hDis0 cid) hRd1
    have hT1 : b1.cfgTainted = false := hb1.symm ▸ hTaint0
    have hD1 : bio1.coreEnabled.get cid = false := hbio1.symm ▸ hDis0 cid
    have ⟨_, _, hV2, _⟩ :=
      imem_double_read_exact hTaint0 (hDis0 cid) hRd1 rfl (by rw [hbio1]) hT1 hD1 hRd2
    have ⟨_, _, hb2, hbio2⟩ := ambaBus_load_imem_disabled hT1 hD1 hRd2
    have hOldNe : (bio0.shared.imems.get cid).readWord word ≠ target := hV2 ▸ hDiff
    cases hWr with
    | store _ _ _ pclk3 _ _ =>
      let bw : BusWrite := { addr := imemWordAddr cid word, data := target, strb := 0xF#4 }
      have hAl := (imemWordAddr_props cid word).2.1
      have hTaint3 : (b0.cfgTainted || storeTaintsCfg bw) = false := by
        rw [hTaint0, storeTaintsCfg_aligned_full hAl]
        rfl
      have hWq3 : b2.wq ++ [(b2.next, BusOp.write bw)] = [(b2.next, BusOp.write bw)] := by
        rw [hb2, hb1, hWq0]
        rfl
      have hOnly3 : ∀ e ∈ (b2.wq ++ [(b2.next, BusOp.write bw)]), e.2 = BusOp.write bw :=
        fun e he => by
          rw [hWq3, List.mem_singleton] at he
          rw [he]
      have hCnt3 : (b2.wq ++ [(b2.next, BusOp.write bw)]).countP
          (isWriteToAddr (imemWordAddr cid word)) = 1 := by
        rw [hWq3]
        simp [isWriteToAddr, bw]
      let b3' : AmbaBusState :=
        { b2 with
          wq := b2.wq ++ [(b2.next, BusOp.write bw)], next := b2.next + 1,
          pclkCtrlEn := pclk3, cfgTainted := b2.cfgTainted || storeTaintsCfg bw }
      have hInv3 : ImemVerifyPhaseInv cid word ((bio0.shared.imems.get cid).readWord word) target
          b3' bio2 :=
        ⟨hbio2.symm ▸ hbio1.symm ▸ hDis0, by dsimp only [b3']; rw [hb2, hb1]; exact hRst0,
         by dsimp only [b3']; rw [hb2, hb1]; exact hTaint3, fun e he => Or.inl (hOnly3 e he),
         Or.inr ⟨hCnt3, by rw [hbio2, hbio1]⟩⟩
      obtain ⟨hInv4, hOnly4, hIm4, hCo4, hFi4, hEv4, hFe4⟩ :=
        imem_frame_tau_steps hInv3 hOnly3 hTau1
      obtain ⟨_, _, hInvEnd, hPost⟩ := imem_load_verify_sound hOldNe hInv4 hRd3 hTau2 hRd4
      obtain ⟨hRamEnd, hCnt0⟩ := hPost rfl
      obtain ⟨_, _, hb5, hbio5⟩ := ambaBus_load_imem_disabled hInv4.2.2.1 (hInv4.1 cid) hRd3
      have hInv5 : ImemVerifyPhaseInv cid word ((bio0.shared.imems.get cid).readWord word) target
          b5 bio5 := by rw [hb5, hbio5]; exact hInv4
      obtain ⟨hInv6, hOnly6, hIm6, hCo6, hFi6, hEv6, hFe6⟩ :=
        imem_frame_tau_steps hInv5 (hb5.symm ▸ hOnly4) hTau2
      obtain ⟨_, _, hbEnd, hbioEnd⟩ :=
        ambaBus_load_imem_disabled hInv6.2.2.1 (hInv6.1 cid) hRd4
      have hWqEnd : bEnd.wq = [] := wq_eq_nil_of_countP_zero_only_addr
        (fun e he => ⟨target, 0xF#4, hOnly6 e (by rwa [hbEnd] at he)⟩) hCnt0
      exact ⟨⟨⟨hWqEnd, hInvEnd.2.1, hInvEnd.2.2.1⟩, hInvEnd.1⟩, hRamEnd,
        fun c w hne => by rw [hbioEnd, hIm6 c w hne, hbio5, hIm4 c w hne, hbio2, hbio1],
        by rw [hbioEnd, hCo6, hbio5, hCo4, hbio2, hbio1],
        by rw [hbioEnd, hFi6, hbio5, hFi4, hbio2, hbio1],
        by rw [hbioEnd, hEv6, hbio5, hEv4, hbio2, hbio1],
        by rw [hbioEnd, hFe6, hbio5, hFe4, hbio2, hbio1]⟩

/-- **Constructive Reachability of Per-Word IMEM `load_verify`:**
From any `DisabledCleanState` (arbitrary dirty IMEMs, arbitrary `imemLatch`, arbitrary `pclkSnap`),
there exists a valid `AmbaBusLoadVerifyWord` execution loading `target` into `IMEM[cid][word]`. -/
theorem ambaBusLoadVerifyWord_reachable (cid : CoreId) (word : BitVec 10) (target : BitVec 32)
    (b0 : AmbaBusState) (bio0 : BioSystem) (hClean : DisabledCleanState b0 bio0) :
    ∃ bEnd bioEnd, AmbaBusLoadVerifyWord cid word target (b0, bio0) (bEnd, bioEnd) := by
  rcases hClean with ⟨⟨hWq0, hRst0, hTaint0⟩, hDis0⟩
  let addr := imemWordAddr cid word
  have ⟨hM0, hAl, _⟩ := imemWordAddr_props cid word
  have hDecRd := decodeBioRead_imemWordAddr cid word
  have hDecWr := decodeBioWriteAddr_imemWordAddr cid word target
  let old := (bio0.shared.imems.get cid).readWord word
  let b1 : AmbaBusState := { b0 with imemLatch := old }
  have hRd1 : AmbaBusStep (b0, bio0) (.load addr 32 old true) (b1, bio0) := by
    refine .load _ _ _ _ _ _ _ _ hM0 ?_
    simp [LoadBioSem, addr, hTaint0, hAl, hDecRd, hDis0 cid, old, b1]
  have hRd2 : AmbaBusStep (b1, bio0) (.load addr 32 old true) (b1, bio0) := by
    refine .load _ _ _ _ _ _ _ _ hM0 ?_
    simp [LoadBioSem, addr, hTaint0, hAl, hDecRd, hDis0 cid, old, b1]
  by_cases hEq : old = target
  · exact ⟨b1, bio0, .alreadyMatches hRd1 (hEq ▸ hRd2)⟩
  · let bw : BusWrite := { addr := addr, data := target, strb := 0xF#4 }
    let b3 : AmbaBusState :=
      { b1 with wq := b1.wq ++ [(b1.next, .write bw)], next := b1.next + 1,
                pclkCtrlEn := nextPclkCtrlEn b1.pclkCtrlEn bw,
                cfgTainted := b1.cfgTainted || storeTaintsCfg bw }
    have hWr : AmbaBusStep (b1, bio0) (.store bw) (b3, bio0) :=
      .store b1 bio0 bw (nextPclkCtrlEn b1.pclkCtrlEn bw) hM0 (Or.inr (nextPclkCtrlEn_rel _ _))
    have hWq3 : b3.wq = [(b1.next, .write bw)] := by simp [b3, b1, hWq0]
    have hTaint3 : b3.cfgTainted = false := by
      simp [b3, b1, hTaint0, bw, addr, storeTaintsCfg_aligned_full hAl]
    let bio4 := applyHostAction bio0 (.writeImem cid word target)
    have hPos3 : 0 < b3.wq.length := by simp [hWq3]
    let idx0 : Fin b3.wq.length := ⟨0, hPos3⟩
    let b4 : AmbaBusState :=
      { b3 with
        wq := b3.wq.eraseIdx 0,
        cfgTainted := b3.cfgTainted || !isModeledBusOp (b3.wq[idx0]).2 }
    have hAt0 : (b3.wq[idx0]).2 = .write bw := by
      change (b3.wq[0]'hPos3).2 = .write bw
      simp [hWq3]
    have hCommit : AmbaBusStep (b3, bio0) .tau (b4, bio4) := by
      refine .commitOp b3 bio0 bio4 idx0 b3.imemLatch b3.restartActive
        (canCommit_head b3.wq _) ?_
      unfold CommitOpSem
      rw [hAt0]
      have hCnt : b3.wq.countP (isWriteToImemPort cid) ≤ 1 :=
        Nat.le_trans List.countP_le_length (by simp [hWq3])
      simp [hTaint3, bw, addr, hAl, hDecWr, hCnt, bio4]
    have hTaint4 : b4.cfgTainted = false := by
      have hMod : isModeledBusOp (b3.wq[idx0]).2 = true := by
        rw [hAt0]
        dsimp only [isModeledBusOp, bw, addr]
        simp [hAl, hDecWr]
      change (b3.cfgTainted || !isModeledBusOp (b3.wq[idx0]).2) = false
      rw [hTaint3, hMod]
      rfl
    have hDis4 : bio4.coreEnabled.get cid = false := by simp [bio4, applyHostAction, hDis0 cid]
    have hRam4 : (bio4.shared.imems.get cid).readWord word = target := by
      simp [bio4, applyHostAction, hDis0 cid, Vec4.get_set_same, WordMem.readWord_writeWord_same]
    let b5 : AmbaBusState := { b4 with imemLatch := target }
    have hRd3 : AmbaBusStep (b4, bio4) (.load addr 32 target true) (b5, bio4) :=
      .load _ _ _ _ _ _ _ _ hM0 (by simp [LoadBioSem, addr, hTaint4, hAl, hDecRd, hDis4, hRam4, b5])
    have hRd4 : AmbaBusStep (b5, bio4) (.load addr 32 target true) (b5, bio4) :=
      .load _ _ _ _ _ _ _ _ hM0 (by simp [LoadBioSem, addr, hTaint4, hAl, hDecRd, hDis4, hRam4, b5])
    exact ⟨b5, bio4, .writeAndVerify hRd1 hRd2 hEq hWr
      (.step hCommit (.refl _)) hRd3 (.refl _) hRd4⟩

/-- Sequential IMEM `load_verify` over a list of `(cid, word, target)` triples. -/
inductive AmbaBusLoadWordList :
    List (CoreId × BitVec 10 × BitVec 32) →
    AmbaBusState × BioSystem → AmbaBusState × BioSystem → Prop where
  | nil (s : AmbaBusState × BioSystem) : AmbaBusLoadWordList [] s s
  | cons {cid : CoreId} {word : BitVec 10} {target : BitVec 32}
      {rest : List (CoreId × BitVec 10 × BitVec 32)}
      {s0 s1 s2 : AmbaBusState × BioSystem}
      (hOne : AmbaBusLoadVerifyWord cid word target s0 s1)
      (hRest : AmbaBusLoadWordList rest s1 s2) :
      AmbaBusLoadWordList ((cid, word, target) :: rest) s0 s2

/-- Build sequential `(cid, wordIdx, word)` write triples starting at word index `start`. -/
def mkCoreWordWrites (cid : CoreId) (start : Nat) :
    List (BitVec 32) → List (CoreId × BitVec 10 × BitVec 32)
  | [] => []
  | w :: ws => (cid, BitVec.ofNat 10 start, w) :: mkCoreWordWrites cid (start + 1) ws

/-- Convert one `(cid, img)` pair into its sequential IMEM write list starting at word `0`. -/
def imageWriteList (cid : CoreId) (img : BioCryptoImage) : List (CoreId × BitVec 10 × BitVec 32) :=
  mkCoreWordWrites cid 0 (imemWordsOfImage img)

/-- Convert all active `(cid, img)` pairs of target `t` into one flat IMEM write list. -/
def targetImemWriteList (t : BioCryptoTarget) : List (CoreId × BitVec 10 × BitVec 32) :=
  (t.coreImagePairs.map fun p => imageWriteList p.1 p.2).flatten

/-- Phase B (`ed25519_4core_scalar_s` on core 0) IMEM write list. -/
def phaseBImemWriteList : List (CoreId × BitVec 10 × BitVec 32) :=
  imageWriteList ⟨0, by decide⟩ ed25519_4core_scalar_s

theorem ambaBusLoadWordList_split {l1 l2 : List (CoreId × BitVec 10 × BitVec 32)}
    {s0 s2 : AmbaBusState × BioSystem}
    (h : AmbaBusLoadWordList (l1 ++ l2) s0 s2) :
    ∃ s1, AmbaBusLoadWordList l1 s0 s1 ∧ AmbaBusLoadWordList l2 s1 s2 := by
  induction l1 generalizing s0 with
  | nil => exact ⟨s0, .nil s0, h⟩
  | cons hd tl ih =>
    cases h with
    | cons hOne hRest =>
      obtain ⟨sMid, h1, h2⟩ := ih hRest
      exact ⟨sMid, .cons hOne h1, h2⟩

theorem ambaBusLoadWordList_reachable (ws : List (CoreId × BitVec 10 × BitVec 32))
    (b0 : AmbaBusState) (bio0 : BioSystem) (hClean : DisabledCleanState b0 bio0) :
    ∃ bEnd bioEnd, AmbaBusLoadWordList ws (b0, bio0) (bEnd, bioEnd) := by
  induction ws generalizing b0 bio0 with
  | nil => exact ⟨b0, bio0, .nil _⟩
  | cons hd tl ih =>
    rcases hd with ⟨cid, word, target⟩
    obtain ⟨b1, bio1, hOne⟩ := ambaBusLoadVerifyWord_reachable cid word target b0 bio0 hClean
    have hClean1 := (ambaBusLoadVerifyWord_sound hClean hOne).1
    obtain ⟨b2, bio2, hRest⟩ := ih b1 bio1 hClean1
    exact ⟨b2, bio2, .cons hOne hRest⟩

theorem ambaBusLoadCoreWords_sound (cid : CoreId) (start : Nat) (ws : List (BitVec 32))
    (hBnd : start + ws.length ≤ 1024)
    {b0 bEnd : AmbaBusState} {bio0 bioEnd : BioSystem}
    (hClean : DisabledCleanState b0 bio0)
    (hRun : AmbaBusLoadWordList (mkCoreWordWrites cid start ws) (b0, bio0) (bEnd, bioEnd)) :
    DisabledCleanState bEnd bioEnd ∧
    (∀ (k : Nat) (hk : k < ws.length),
      (bioEnd.shared.imems.get cid).readWord (BitVec.ofNat 10 (start + k)) = ws[k]) ∧
    (∀ (c : CoreId) (w : BitVec 10),
      (c ≠ cid ∨ w.toNat < start ∨ start + ws.length ≤ w.toNat) →
      (bioEnd.shared.imems.get c).readWord w = (bio0.shared.imems.get c).readWord w) ∧
    bioEnd.cores = bio0.cores ∧ bioEnd.shared.fifos = bio0.shared.fifos ∧
    bioEnd.shared.eventBits = bio0.shared.eventBits ∧
    bioEnd.shared.fifoEvents = bio0.shared.fifoEvents := by
  induction ws generalizing start b0 bio0 with
  | nil =>
    cases hRun
    exact ⟨hClean, fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
  | cons w rest ih =>
    cases hRun with
    | @cons _ _ _ _ _ s1 _ hOne hRest =>
      rcases s1 with ⟨b1, bio1⟩
      obtain ⟨hClean1, hW1, hFr1, hCo1, hFi1, hEv1, hFe1⟩ :=
        ambaBusLoadVerifyWord_sound hClean hOne
      have hBnd' : start + 1 + rest.length ≤ 1024 := by
        simp at hBnd
        omega
      obtain ⟨hClean2, hW2, hFr2, hCo2, hFi2, hEv2, hFe2⟩ := ih (start + 1) hBnd' hClean1 hRest
      refine ⟨hClean2, fun k hk => ?_, fun c a hOut => ?_,
        hCo2.trans hCo1, hFi2.trans hFi1, hEv2.trans hEv1, hFe2.trans hFe1⟩
      · cases k with
        | zero =>
          have hToNat : (BitVec.ofNat 10 start).toNat = start := by
            simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          rw [Nat.add_zero, hFr2 cid (BitVec.ofNat 10 start) (Or.inr (Or.inl (by omega)))]
          exact hW1
        | succ m =>
          have hEq : start + (m + 1) = (start + 1) + m := by omega
          rw [hEq]; exact hW2 m (Nat.lt_of_succ_lt_succ hk)
      · have hOut2 : c ≠ cid ∨ a.toNat < start + 1 ∨ start + 1 + rest.length ≤ a.toNat := by
          simp only [List.length_cons] at hOut
          rcases hOut with hc | hlo | hhi
          · exact Or.inl hc
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (by omega))
        have hNe1 : c ≠ cid ∨ a ≠ BitVec.ofNat 10 start := by
          simp only [List.length_cons] at hOut
          rcases hOut with hc | hlo | hhi
          · exact Or.inl hc
          · exact Or.inr fun he => by
              have := congrArg BitVec.toNat he
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : start < 2 ^ 10)] at this
              omega
          · exact Or.inr fun he => by
              have := congrArg BitVec.toNat he
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : start < 2 ^ 10)] at this
              omega
        rw [hFr2 c a hOut2, hFr1 c a hNe1]

theorem ambaBusLoadImage_sound (cid : CoreId) (img : BioCryptoImage)
    (hLen : (imemWordsOfImage img).length ≤ 1024)
    {b0 bEnd : AmbaBusState} {bio0 bioEnd : BioSystem}
    (hClean : DisabledCleanState b0 bio0)
    (hRun : AmbaBusLoadWordList (imageWriteList cid img) (b0, bio0) (bEnd, bioEnd)) :
    DisabledCleanState bEnd bioEnd ∧
    ImemMatchesImage (bioEnd.shared.imems.get cid) img ∧
    (∀ (c : CoreId) (w : BitVec 10), c ≠ cid →
      (bioEnd.shared.imems.get c).readWord w = (bio0.shared.imems.get c).readWord w) ∧
    bioEnd.cores = bio0.cores ∧ bioEnd.shared.fifos = bio0.shared.fifos ∧
    bioEnd.shared.eventBits = bio0.shared.eventBits ∧
    bioEnd.shared.fifoEvents = bio0.shared.fifoEvents := by
  obtain ⟨hC, hW, hFr, hCo, hFi, hEv, hFe⟩ :=
    ambaBusLoadCoreWords_sound cid 0 (imemWordsOfImage img) (by omega) hClean hRun
  exact ⟨hC, fun i hi => by simpa using hW i hi, fun c w hne => hFr c w (Or.inl hne),
    hCo, hFi, hEv, hFe⟩

private theorem ambaBusLoadPairs_sound (ps : List (CoreId × BioCryptoImage))
    (hNodup : (ps.map Prod.fst).Nodup)
    (hLens : ∀ p ∈ ps, (imemWordsOfImage p.2).length ≤ 1024)
    {b0 bEnd : AmbaBusState} {bio0 bioEnd : BioSystem}
    (hClean : DisabledCleanState b0 bio0)
    (hRun : AmbaBusLoadWordList ((ps.map fun p => imageWriteList p.1 p.2).flatten)
      (b0, bio0) (bEnd, bioEnd)) :
    DisabledCleanState bEnd bioEnd ∧
    (∀ p ∈ ps, ImemMatchesImage (bioEnd.shared.imems.get p.1) p.2) ∧
    (∀ (c : CoreId) (w : BitVec 10), c ∉ ps.map Prod.fst →
      (bioEnd.shared.imems.get c).readWord w = (bio0.shared.imems.get c).readWord w) ∧
    bioEnd.cores = bio0.cores ∧ bioEnd.shared.fifos = bio0.shared.fifos ∧
    bioEnd.shared.eventBits = bio0.shared.eventBits ∧
    bioEnd.shared.fifoEvents = bio0.shared.fifoEvents := by
  induction ps generalizing b0 bio0 with
  | nil =>
    cases hRun
    exact ⟨hClean, (fun _ h => nomatch h), fun _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨cid, img⟩
    simp only [List.map_cons, List.nodup_cons, List.flatten_cons] at hNodup hRun
    obtain ⟨sMid, hHead, hTail⟩ := ambaBusLoadWordList_split hRun
    rcases sMid with ⟨b1, bio1⟩
    obtain ⟨hC1, hIm1, hFr1, hCo1, hFi1, hEv1, hFe1⟩ :=
      ambaBusLoadImage_sound cid img (hLens _ (List.mem_cons_self ..)) hClean hHead
    obtain ⟨hC2, hIm2, hFr2, hCo2, hFi2, hEv2, hFe2⟩ :=
      ih hNodup.2 (fun p hp => hLens p (List.mem_cons_of_mem _ hp)) hC1 hTail
    refine ⟨hC2, fun p hp => ?_, fun c w hNot => ?_,
      hCo2.trans hCo1, hFi2.trans hFi1, hEv2.trans hEv1, hFe2.trans hFe1⟩
    · rcases List.mem_cons.mp hp with rfl | htl
      · intro i hi
        rw [hFr2 cid (BitVec.ofNat 10 i) hNodup.1]; exact hIm1 i hi
      · exact hIm2 p htl
    · simp only [List.map_cons, List.mem_cons, not_or] at hNot
      rw [hFr2 c w hNot.2, hFr1 c w hNot.1]

private theorem filterMap_pair_map_fst {α β : Type} (f : α → Option β) (xs : List α)
    (h : ∀ x ∈ xs, (f x).isSome = true) :
    (xs.filterMap fun x => (f x).map fun y => (x, y)).map Prod.fst = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx := h x (List.mem_cons_self ..)
    cases hfx : f x with
    | none => simp [hfx] at hx
    | some y =>
      simp only [List.filterMap_cons, hfx, Option.map_some, List.map_cons]
      exact congrArg (x :: ·) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- **Target-Level IMEM `load_verify` Soundness (`ambaBusLoadTarget_sound`):**
Loading `targetImemWriteList t` establishes `TargetImemsLoaded t bioEnd.shared.imems` for ANY
of the 6 `BioCryptoTarget`s, from arbitrary dirty power-on IMEMs and arbitrary `imemLatch`. -/
theorem ambaBusLoadTarget_sound (t : BioCryptoTarget)
    {b0 bEnd : AmbaBusState} {bio0 bioEnd : BioSystem}
    (hClean : DisabledCleanState b0 bio0)
    (hRun : AmbaBusLoadWordList (targetImemWriteList t) (b0, bio0) (bEnd, bioEnd)) :
    DisabledCleanState bEnd bioEnd ∧
    TargetImemsLoaded t bioEnd.shared.imems ∧
    bioEnd.cores = bio0.cores ∧ bioEnd.shared.fifos = bio0.shared.fifos ∧
    bioEnd.shared.eventBits = bio0.shared.eventBits ∧
    bioEnd.shared.fifoEvents = bio0.shared.fifoEvents := by
  have hActMask : ∀ c ∈ t.activeCores, (t.coreImage c).isSome = true := by
    intro ⟨n, hn⟩ hc
    rw [coreImage_isSome_iff_mask]
    cases t <;> match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp [BioCryptoTarget.activeCores, BioCryptoTarget.coreMask] at hc ⊢
  have hFst : t.coreImagePairs.map Prod.fst = t.activeCores :=
    filterMap_pair_map_fst t.coreImage t.activeCores hActMask
  have hNodup : (t.coreImagePairs.map Prod.fst).Nodup := by
    rw [hFst]
    cases t <;> decide
  have hLens : ∀ p ∈ t.coreImagePairs, (imemWordsOfImage p.2).length ≤ 1024 := fun p hp =>
    (target_allImages_valid t p.2
      (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))).2.2
  obtain ⟨hC, hLoaded, _, hCo, hFi, hEv, hFe⟩ :=
    ambaBusLoadPairs_sound t.coreImagePairs hNodup hLens hClean hRun
  refine ⟨hC, fun cid img hImg => ?_, hCo, hFi, hEv, hFe⟩
  have hAct : cid ∈ t.activeCores := by
    have hMask : t.coreMask.getLsbD cid.val = true := by
      rw [← coreImage_isSome_iff_mask, hImg]
      rfl
    rcases cid with ⟨n, hn⟩
    cases t <;> match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp [BioCryptoTarget.activeCores, BioCryptoTarget.coreMask] at hMask ⊢
  exact hLoaded (cid, img) (List.mem_filterMap.mpr ⟨cid, hAct, hImg ▸ rfl⟩)

/-- **Phase-B IMEM `load_verify` Soundness (`ambaBusLoadPhaseB_sound`):**
Loading `phaseBImemWriteList` establishes `PhaseBImemLoaded bioEnd.shared.imems`. -/
theorem ambaBusLoadPhaseB_sound {b0 bEnd : AmbaBusState} {bio0 bioEnd : BioSystem}
    (hClean : DisabledCleanState b0 bio0)
    (hRun : AmbaBusLoadWordList phaseBImemWriteList (b0, bio0) (bEnd, bioEnd)) :
    DisabledCleanState bEnd bioEnd ∧
    PhaseBImemLoaded bioEnd.shared.imems ∧
    bioEnd.cores = bio0.cores ∧ bioEnd.shared.fifos = bio0.shared.fifos ∧
    bioEnd.shared.eventBits = bio0.shared.eventBits ∧
    bioEnd.shared.fifoEvents = bio0.shared.fifoEvents := by
  have hIn : ed25519_4core_scalar_s ∈ allBioCryptoImages := by
    apply List.mem_append_right
    unfold allEd25519Images
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))
  have hLen : (imemWordsOfImage ed25519_4core_scalar_s).length ≤ 1024 :=
    imemWords_length_le_1024 ed25519_4core_scalar_s hIn
  obtain ⟨hC, hIm, _, hCo, hFi, hEv, hFe⟩ :=
    ambaBusLoadImage_sound ⟨0, by decide⟩ ed25519_4core_scalar_s hLen hClean hRun
  exact ⟨hC, hIm, hCo, hFi, hEv, hFe⟩

/-! ### 3b. Control, FIFO-Clear, Event-Clear, Push, BIO-Run, and Pop Primitives -/

/-- Single aligned full-strobe write followed immediately by its commit (`wq` starts empty). -/
inductive AmbaBusWriteAndCommit (addr data : BitVec 32) :
    AmbaBusState × BioSystem → AmbaBusState × BioSystem → Prop where
  | mk {b0 b1 b2 : AmbaBusState} {bio0 bio1 bio2 : BioSystem}
      (hStore : AmbaBusStep (b0, bio0)
        (.store { addr := addr, data := data, strb := 0xF#4 }) (b1, bio1))
      (hCommit : AmbaBusStep (b1, bio1) .tau (b2, bio2))
      (hDrained : b2.wq = []) :
      AmbaBusWriteAndCommit addr data (b0, bio0) (b2, bio2)

/-- Helper: commit the sole pending write `(addr, data, 0xF#4)` from an empty initial queue. -/
private theorem sole_write_commit_eq {addr data : BitVec 32}
    {b0 b2 : AmbaBusState} {bio0 bio2 : BioSystem}
    (hClean : CleanBusState b0)
    (hAl : (addr &&& 3#32) = 0#32)
    (hMod : (decodeBioWriteAddr addr data).isSome = true)
    (hRun : AmbaBusWriteAndCommit addr data (b0, bio0) (b2, bio2)) :
    ∃ pclk' imemLatch' restartActive',
      b2.wq = [] ∧
      b2.cfgTainted = false ∧
      b2.restartActive = restartActive' ∧
      CommitOpSem { b0 with wq := [(b0.next, .write { addr := addr, data := data, strb := 0xF#4 })],
                            next := b0.next + 1, pclkCtrlEn := pclk',
                            cfgTainted := false }
        bio0 (.write { addr := addr, data := data, strb := 0xF#4 })
        bio2 imemLatch' restartActive' := by
  rcases hClean with ⟨hWq0, hRst0, hTaint0⟩
  cases hRun with
  | mk hStore hCommit hDrained =>
    cases hStore with
    | store _ _ _ pclk' _ _ =>
      let bw : BusWrite := { addr := addr, data := data, strb := 0xF#4 }
      have hWq1 : b0.wq ++ [(b0.next, BusOp.write bw)] = [(b0.next, .write bw)] := by
        rw [hWq0]; rfl
      have hTaint1 : (b0.cfgTainted || storeTaintsCfg bw) = false := by
        rw [hTaint0, storeTaintsCfg_aligned_full hAl]; rfl
      cases hCommit with
      | commitOp _ _ _ i imemL' rst' _ hSem =>
        have hi0 : i.val = 0 := by
          have hLt : i.val < 1 := by simpa [bw, hWq1] using i.isLt
          omega
        have hAt0 : ((b0.wq ++ [(b0.next, BusOp.write bw)])[i]).2 = .write bw := by simp [hWq1, hi0]
        have hModeled : isModeledBusOp ((b0.wq ++ [(b0.next, BusOp.write bw)])[i]).2 = true := by
          rw [hAt0]
          simp [isModeledBusOp, bw, hAl, hMod]
        refine ⟨pclk', imemL', rst', hDrained, ?_, rfl, ?_⟩
        · change (b0.cfgTainted || storeTaintsCfg bw ||
            !isModeledBusOp ((b0.wq ++ [(b0.next, BusOp.write bw)])[i]).2) = false
          rw [hTaint1, hModeled]
          rfl
        · rw [hAt0] at hSem
          simpa [bw, hWq1, hTaint1] using hSem
      | applyRestartReset _ _ mask hNz hSub =>
        exact False.elim (applyRestartReset_absurd_of_zero hNz (hRst0 ▸ hSub))
      | finishRestart _ _ hAct => exact absurd hRst0 hAct
      | refreshPclkSnap _ _ _ _ | bioStep _ _ _ _ => simp at hDrained

/-- Disable all 4 BIO cores (`SFR_CTRL := 0`), entering `DisabledCleanState`. -/
def AmbaBusDisableAll (s0 sEnd : AmbaBusState × BioSystem) : Prop :=
  AmbaBusWriteAndCommit HW_BIO_SFR_CTRL 0#32 s0 sEnd

private theorem ctrlWordOfMask_zero : ctrlWordOfMask 0#4 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [ctrlWordOfMask]

theorem ambaBusDisableAll_sound {b0 bEnd : AmbaBusState} {bio0 bioEnd : BioSystem}
    (hClean : CleanBusState b0)
    (hRun : AmbaBusDisableAll (b0, bio0) (bEnd, bioEnd)) :
    DisabledCleanState bEnd bioEnd ∧
    bioEnd.cores = bio0.cores ∧
    bioEnd.shared = bio0.shared := by
  obtain ⟨_, hAl, hDec0⟩ := sfrCtrl_props 0#4
  have hDec : decodeBioWriteAddr HW_BIO_SFR_CTRL 0#32 = some (.setCoreCtrl 0#4 0#4) :=
    ctrlWordOfMask_zero ▸ hDec0
  obtain ⟨_, _, _, hWq, hTaint, hRstEq, hSem⟩ :=
    sole_write_commit_eq hClean hAl (by simp [hDec]) hRun
  have hE15 : ((0#4 : BitVec 4) &&& ~~~0#4) = 0#4 := rfl
  simp only [CommitOpSem, hAl, hDec, hClean.2.1, Bool.false_eq_true, hE15, and_self,
    ↓reduceIte] at hSem
  rcases hSem with ⟨hBio, _, hRst'⟩
  refine ⟨⟨⟨hWq, hRstEq.trans hRst', hTaint⟩, fun ⟨n, hn⟩ => by
      rw [hBio]
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl⟩, ?_, ?_⟩
  · rw [hBio]
    rcases bio0 with ⟨⟨_, _, _, _⟩, _, _, _⟩
    rfl
  · rw [hBio]
    rcases bio0 with ⟨_, _, _, ⟨⟨_, _, _, _⟩, _, _, _, _, _, _, _⟩⟩
    rfl

private theorem mk_write_commit_reachable (addr data : BitVec 32)
    (b0 : AmbaBusState) (bio0 bio2 : BioSystem) (rst' : BitVec 4)
    (hWq0 : b0.wq = []) (hM0 : IsBioM0Addr addr)
    (hCommit :
      let bw : BusWrite := { addr := addr, data := data, strb := 0xF#4 }
      let b1 : AmbaBusState :=
        { b0 with wq := b0.wq ++ [(b0.next, .write bw)], next := b0.next + 1,
                  pclkCtrlEn := nextPclkCtrlEn b0.pclkCtrlEn bw,
                  cfgTainted := b0.cfgTainted || storeTaintsCfg bw }
      CommitOpSem b1 bio0 (.write bw) bio2 b1.imemLatch rst') :
    ∃ bEnd, AmbaBusWriteAndCommit addr data (b0, bio0) (bEnd, bio2) ∧
      bEnd.wq = [] ∧ bEnd.restartActive = rst' ∧
      bEnd.cfgTainted =
        (b0.cfgTainted || storeTaintsCfg { addr := addr, data := data, strb := 0xF#4 } ||
         !isModeledBusOp (.write { addr := addr, data := data, strb := 0xF#4 })) := by
  let bw : BusWrite := { addr := addr, data := data, strb := 0xF#4 }
  let b1 : AmbaBusState :=
    { b0 with wq := b0.wq ++ [(b0.next, .write bw)], next := b0.next + 1,
              pclkCtrlEn := nextPclkCtrlEn b0.pclkCtrlEn bw,
              cfgTainted := b0.cfgTainted || storeTaintsCfg bw }
  have hWq1 : b1.wq = [(b0.next, .write bw)] := by simp [b1, hWq0]
  have hPos1 : 0 < b1.wq.length := by
    rw [hWq1]; simp
  let idx0 : Fin b1.wq.length := ⟨0, hPos1⟩
  have hAt0 : (b1.wq[idx0]).2 = .write bw := by
    change (b1.wq[0]'hPos1).2 = .write bw
    simp [hWq1]
  have hEr0 : b1.wq.eraseIdx 0 = [] := by simp [hWq1]
  refine ⟨_, .mk
    (.store b0 bio0 bw (nextPclkCtrlEn b0.pclkCtrlEn bw) hM0 (Or.inr (nextPclkCtrlEn_rel _ _)))
    (.commitOp b1 bio0 bio2 idx0 b1.imemLatch rst' (canCommit_head b1.wq _) (hAt0.symm ▸ hCommit))
    hEr0, hEr0, rfl, ?_⟩
  change (b1.cfgTainted || !isModeledBusOp (b1.wq[idx0]).2) = _
  rw [hAt0]

theorem ambaBusDisableAll_reachable (b0 : AmbaBusState) (bio0 : BioSystem)
    (hClean : CleanBusState b0) :
    ∃ bEnd bioEnd, AmbaBusDisableAll (b0, bio0) (bEnd, bioEnd) := by
  rcases hClean with ⟨hWq0, hRst0, hTaint0⟩
  obtain ⟨hM0, hAl, hDec0⟩ := sfrCtrl_props 0#4
  have hDec : decodeBioWriteAddr HW_BIO_SFR_CTRL 0#32 = some (.setCoreCtrl 0#4 0#4) :=
    ctrlWordOfMask_zero ▸ hDec0
  obtain ⟨bEnd, hRun, _⟩ := mk_write_commit_reachable HW_BIO_SFR_CTRL 0#32 b0 bio0
    (applyHostAction bio0 (.setCoreCtrl 0#4 0#4)) 0#4 hWq0 hM0
    (by simp [CommitOpSem, hTaint0, storeTaintsCfg_aligned_full hAl, hRst0, hAl, hDec])
  exact ⟨bEnd, _, hRun⟩

/-- Clear all 4 FIFOs (`SFR_FIFO_CLR := 0xF`) and all 24 event bits
(`SFR_EVENT_CLR := 0xFFFFFF`). -/
inductive AmbaBusClearFifosEvents :
    AmbaBusState × BioSystem → AmbaBusState × BioSystem → Prop where
  | mk {s0 s1 s2 : AmbaBusState × BioSystem}
      (hFifo : AmbaBusWriteAndCommit HW_BIO_SFR_FIFO_CLR 0xF#32 s0 s1)
      (hEvt : AmbaBusWriteAndCommit HW_BIO_SFR_EVENT_CLR 0x00FF_FFFF#32 s1 s2) :
      AmbaBusClearFifosEvents s0 s2

theorem ambaBusClearFifosEvents_sound {b0 bEnd : AmbaBusState} {bio0 bioEnd : BioSystem}
    (hClean : DisabledCleanState b0 bio0)
    (hRun : AmbaBusClearFifosEvents (b0, bio0) (bEnd, bioEnd)) :
    DisabledCleanState bEnd bioEnd ∧
    (∀ f : FifoId, (bioEnd.shared.fifos.get f).entries = []) ∧
    bioEnd.shared.eventBits = 0#24 ∧
    bioEnd.cores = bio0.cores ∧
    bioEnd.shared.imems = bio0.shared.imems ∧
    bioEnd.shared.fifoEvents = bio0.shared.fifoEvents := by
  match hRun with
  | @AmbaBusClearFifosEvents.mk _ ⟨b1, bio1⟩ _ hFifo hEvt =>
    obtain ⟨_, hAlF, hDecF⟩ := sfrFifoClr_props
    obtain ⟨_, _, _, hWq1, hTaint1, hRst1Eq, hSem1⟩ :=
      sole_write_commit_eq hClean.1 hAlF (by simp [hDecF]) hFifo
    simp only [CommitOpSem, hAlF, hDecF, hClean.1.2.1, Bool.false_eq_true, and_self,
      ↓reduceIte] at hSem1
    rcases hSem1 with ⟨hBio1, _, hRst1⟩
    have hClean1 : CleanBusState b1 := ⟨hWq1, hRst1Eq.trans hRst1, hTaint1⟩
    obtain ⟨_, hAlE, hDecE⟩ := sfrEventClr_props
    obtain ⟨_, _, _, hWq2, hTaint2, hRst2Eq, hSem2⟩ :=
      sole_write_commit_eq hClean1 hAlE (by simp [hDecE]) hEvt
    simp only [CommitOpSem, hAlE, hDecE, Bool.false_eq_true, and_self, ↓reduceIte] at hSem2
    rcases hSem2 with ⟨hBio2, _, hRst2⟩
    refine ⟨⟨⟨hWq2, hRst2Eq.trans (hRst2.trans hClean1.2.1), hTaint2⟩, fun c => by
        rw [hBio2, hBio1]
        exact hClean.2 c⟩,
      fun ⟨n, hn⟩ => by
        rw [hBio2, hBio1]
        match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl,
      by simp [hBio2, applyHostAction],
      hBio2 ▸ hBio1 ▸ rfl, hBio2 ▸ hBio1 ▸ rfl, hBio2 ▸ hBio1 ▸ rfl⟩

theorem ambaBusClearFifosEvents_reachable (b0 : AmbaBusState) (bio0 : BioSystem)
    (hClean : DisabledCleanState b0 bio0) :
    ∃ bEnd bioEnd, AmbaBusClearFifosEvents (b0, bio0) (bEnd, bioEnd) := by
  rcases hClean with ⟨⟨hWq0, hRst0, hTaint0⟩, _⟩
  obtain ⟨hM0F, hAlF, hDecF⟩ := sfrFifoClr_props
  obtain ⟨b2, hFifo, hWq2, hRst2, hT2Eq⟩ := mk_write_commit_reachable HW_BIO_SFR_FIFO_CLR 0xF#32
    b0 bio0 (applyHostAction bio0 (.clearFifos 0xF#4)) 0#4 hWq0 hM0F
    (by simp [CommitOpSem, hTaint0, storeTaintsCfg_aligned_full hAlF, hRst0, hAlF, hDecF])
  have hTaint2 : b2.cfgTainted = false := by
    simp [hT2Eq, hTaint0, storeTaintsCfg_aligned_full hAlF, isModeledBusOp, hAlF, hDecF]
  obtain ⟨hM0E, hAlE, hDecE⟩ := sfrEventClr_props
  obtain ⟨b4, hEvt, _⟩ := mk_write_commit_reachable HW_BIO_SFR_EVENT_CLR 0x00FF_FFFF#32
    b2 (applyHostAction bio0 (.clearFifos 0xF#4))
    (applyHostAction (applyHostAction bio0 (.clearFifos 0xF#4)) (.clearEvents 0xFF_FFFF#24))
    0#4 hWq2 hM0E
    (by simp [CommitOpSem, hTaint2, storeTaintsCfg_aligned_full hAlE, hRst2, hAlE, hDecE])
  exact ⟨b4, _, .mk hFifo hEvt⟩

/-- Atomic `SFR_CTRL` enable+restart (`0x11` / `0x77` / `0xFF`) followed by `finishRestart`
closing the `restartActive` window. -/
inductive AmbaBusEnableMask (mask : BitVec 4) :
    AmbaBusState × BioSystem → AmbaBusState × BioSystem → Prop where
  | mk {b0 b1 bEnd : AmbaBusState} {bio0 bio1 bioEnd : BioSystem}
      (hWrite : AmbaBusWriteAndCommit HW_BIO_SFR_CTRL (ctrlWordOfMask mask) (b0, bio0) (b1, bio1))
      (hFinish : AmbaBusStep (b1, bio1) .tau (bEnd, bioEnd))
      (hClosed : bEnd.restartActive = 0#4) :
      AmbaBusEnableMask mask (b0, bio0) (bEnd, bioEnd)

theorem ambaBusEnableMask_sound {mask : BitVec 4} (hNz : mask ≠ 0#4)
    {imemPred : Vec4 Imem → Prop} {b0 bEnd : AmbaBusState} {bio0 bioEnd : BioSystem}
    (hClean : DisabledCleanState b0 bio0)
    (hImem : imemPred bio0.shared.imems)
    (hFifos : ∀ f : FifoId, (bio0.shared.fifos.get f).entries = [])
    (hEv : bio0.shared.eventBits = 0#24)
    (hBase : BioCryptoCleanBaseFor mask bio0)
    (hRun : AmbaBusEnableMask mask (b0, bio0) (bEnd, bioEnd)) :
    CleanBusState bEnd ∧ CryptoBioReadyState mask imemPred bioEnd := by
  obtain ⟨_, hAl, hDec⟩ := sfrCtrl_props mask
  cases hRun with
  | @mk _ b1 _ _ bio1 _ hWrite hFinish hClosed =>
    obtain ⟨_, _, rst1, hWq1, hTaint1, hRst1Eq, hSem1⟩ :=
      sole_write_commit_eq hClean.1 hAl (by simp [hDec]) hWrite
    have hE15 : (mask &&& ~~~mask) = 0#4 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi]
    unfold CommitOpSem at hSem1
    dsimp only at hSem1
    rw [hAl, hDec, hClean.1.2.1] at hSem1
    simp only [Bool.false_eq_true, hE15, and_self, ↓reduceIte] at hSem1
    rcases hSem1 with ⟨hBio1, _, hRst1⟩
    have hAct1 : b1.restartActive = mask := hRst1Eq.trans hRst1
    cases hFinish with
    | finishRestart _ _ _ =>
      have hPack :
          packCoreEn (applyHostAction bio0 (.setCoreCtrl mask 0#4)).coreEnabled = mask := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [packCoreEn_getLsbD _ ⟨i, hi⟩]
        match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      have hBioEnd :
          applyHostAction (applyHostAction bio0 (.setCoreCtrl mask 0#4))
            (.setCoreCtrl mask mask) =
          applyHostAction bio0 (.setCoreCtrl mask mask) := by
        rcases bio0 with ⟨⟨_, _, _, _⟩, _, _, ⟨⟨_, _, _, _⟩, _, _, _, _, _, _, _⟩⟩
        rfl
      have hFinEq :
          applyHostAction bio1 (.setCoreCtrl (packCoreEn bio1.coreEnabled) b1.restartActive) =
          applyHostAction bio0 (.setCoreCtrl mask mask) := by
        rw [hBio1, hPack, hAct1]; exact hBioEnd
      refine ⟨⟨hWq1, rfl, hTaint1⟩,
        fun ⟨n, hn⟩ => by
          rw [hFinEq]
          match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl,
        fun ⟨n, hn⟩ hc => by
          rw [hFinEq]
          match n, hn with
          | 0, _ | 1, _ | 2, _ | 3, _ =>
            dsimp only at hc
            simp [applyHostAction, Vec4.get, hc, BioCoreState.reset],
        fun c hc => by
          rw [hFinEq]
          have h0 := hBase.2 c hc
          rcases c with ⟨n, hn⟩
          match n, hn with
          | 0, _ | 1, _ | 2, _ | 3, _ =>
            dsimp only at hc h0
            simp only [applyHostAction, Vec4.get, hc, Bool.false_eq_true, ↓reduceIte]
            exact h0,
        fun f => by
          rw [hFinEq]
          have hf := hFifos f
          rcases f with ⟨n, hn⟩
          match n, hn with
          | 0, _ | 1, _ | 2, _ | 3, _ =>
            simp only [applyHostAction, Vec4.get] at hf ⊢
            split
            · rfl
            · exact hf,
        hFinEq.symm ▸ hEv, hFinEq.symm ▸ hBase.1, hFinEq.symm ▸ hImem⟩
    | commitOp _ _ _ i _ _ _ _ =>
      have hLt : i.val < 0 := by simpa [hWq1] using i.isLt
      exact absurd hLt (Nat.not_lt_zero _)
    | applyRestartReset _ _ _ _ _ | refreshPclkSnap _ _ _ _ | bioStep _ _ _ _ =>
      exact absurd (hAct1.symm.trans hClosed) hNz

theorem ambaBusEnableMask_reachable (mask : BitVec 4) (hNz : mask ≠ 0#4)
    (b0 : AmbaBusState) (bio0 : BioSystem) (hClean : DisabledCleanState b0 bio0) :
    ∃ bEnd bioEnd, AmbaBusEnableMask mask (b0, bio0) (bEnd, bioEnd) := by
  rcases hClean with ⟨⟨hWq0, hRst0, hTaint0⟩, _⟩
  obtain ⟨hM0, hAl, hDec⟩ := sfrCtrl_props mask
  have hE15 : (mask &&& ~~~mask) = 0#4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  let bio2 := applyHostAction bio0 (.setCoreCtrl mask 0#4)
  obtain ⟨b2, hWrite, _, hRst2, _⟩ := mk_write_commit_reachable HW_BIO_SFR_CTRL
    (ctrlWordOfMask mask) b0 bio0 bio2 mask hWq0 hM0 (by
      intro bw b1
      unfold CommitOpSem
      dsimp only
      rw [show b1.cfgTainted = false by simp [b1, hTaint0, bw, storeTaintsCfg_aligned_full hAl],
        show b1.restartActive = 0#4 from hRst0, hAl, hDec]
      simp [hE15, bio2])
  exact ⟨{ b2 with restartActive := 0#4 },
    applyHostAction bio2 (.setCoreCtrl (packCoreEn bio2.coreEnabled) b2.restartActive),
    .mk hWrite (.finishRestart b2 bio2 (hRst2.symm ▸ hNz)) rfl⟩

/-- Sequential single-in-flight FIFO push over `AmbaBusStep` (`SFR_TXF{fid}`). -/
inductive AmbaBusPushWords (fid : FifoId) :
    List (BitVec 32) → AmbaBusState × BioSystem → AmbaBusState × BioSystem → Prop where
  | nil (s : AmbaBusState × BioSystem) : AmbaBusPushWords fid [] s s
  | cons {w : BitVec 32} {rest : List (BitVec 32)} {s0 s1 s2 : AmbaBusState × BioSystem}
      (hOne : AmbaBusWriteAndCommit (txfAddr fid) w s0 s1)
      (hRest : AmbaBusPushWords fid rest s1 s2) :
      AmbaBusPushWords fid (w :: rest) s0 s2

theorem ambaBusPushWords_sound {fid : FifoId} {ws : List (BitVec 32)}
    {b0 bEnd : AmbaBusState} {bio0 bioEnd : BioSystem}
    (hClean : CleanBusState b0)
    (hCap : (bio0.shared.fifos.get fid).entries.length + ws.length ≤ bioFifoDepth)
    (hRun : AmbaBusPushWords fid ws (b0, bio0) (bEnd, bioEnd)) :
    CleanBusState bEnd ∧ bioEnd = hostPushFifoWords bio0 fid ws := by
  induction ws generalizing b0 bio0 with
  | nil =>
    cases hRun
    exact ⟨hClean, rfl⟩
  | cons w rest ih =>
    cases hRun with
    | @cons _ _ _ s1 _ hOne hRest =>
      rcases s1 with ⟨b1, bio1⟩
      obtain ⟨_, hAl, hDec⟩ := txfAddr_props fid w
      obtain ⟨_, _, rst1, hWq1, hTaint1, hRst1Eq, hSem1⟩ :=
        sole_write_commit_eq hClean hAl (by simp [hDec]) hOne
      have hWr : (bio0.shared.fifos.get fid).writable = true := by
        simp only [BioFifo.writable, decide_eq_true_eq]
        simp only [List.length_cons] at hCap
        omega
      have hCnt :
          ([(b0.next, BusOp.write { addr := txfAddr fid, data := w, strb := 0xF#4 })].countP
            (isWriteToFifoId fid)) ≤ 1 :=
        Nat.le_trans List.countP_le_length (by simp)
      simp only [CommitOpSem, hAl, hDec, hClean.2.1, Bool.false_eq_true, BitVec.getLsbD_zero, hWr,
        hCnt, and_self, ↓reduceIte] at hSem1
      rcases hSem1 with ⟨hBio1, _, hRst1⟩
      have hCap1 : (bio1.shared.fifos.get fid).entries.length + rest.length ≤ bioFifoDepth := by
        simp only [hBio1, applyHostAction, Vec4.get_set_same, BioFifo.push, hWr, ↓reduceIte,
          List.length_append, List.length_cons, List.length_nil]
        simp only [List.length_cons] at hCap
        omega
      obtain ⟨hCleanEnd, hBioEnd⟩ := ih ⟨hWq1, hRst1Eq.trans hRst1, hTaint1⟩ hCap1 hRest
      exact ⟨hCleanEnd, hBioEnd.trans (hBio1 ▸ rfl)⟩

theorem ambaBusPushWords_reachable (fid : FifoId) (ws : List (BitVec 32))
    (b0 : AmbaBusState) (bio0 : BioSystem)
    (hClean : CleanBusState b0)
    (hCap : (bio0.shared.fifos.get fid).entries.length + ws.length ≤ bioFifoDepth) :
    ∃ bEnd bioEnd, AmbaBusPushWords fid ws (b0, bio0) (bEnd, bioEnd) := by
  induction ws generalizing b0 bio0 with
  | nil => exact ⟨b0, bio0, .nil _⟩
  | cons w rest ih =>
    rcases hClean with ⟨hWq0, hRst0, hTaint0⟩
    obtain ⟨hM0, hAl, hDec⟩ := txfAddr_props fid w
    have hWr : (bio0.shared.fifos.get fid).writable = true := by
      simp only [BioFifo.writable, decide_eq_true_eq]
      simp only [List.length_cons] at hCap
      omega
    let bio2 := applyHostAction bio0 (.pushFifo fid w)
    obtain ⟨b2, hOne, hWq2, hRst2, hT2Eq⟩ := mk_write_commit_reachable (txfAddr fid) w
      b0 bio0 bio2 0#4 hWq0 hM0 (by
        intro bw b1
        have hCnt : b1.wq.countP (isWriteToFifoId fid) ≤ 1 :=
          Nat.le_trans List.countP_le_length (by simp [b1, hWq0])
        unfold CommitOpSem
        dsimp only
        rw [show b1.cfgTainted = false by simp [b1, hTaint0, bw, storeTaintsCfg_aligned_full hAl],
          show b1.restartActive = 0#4 from hRst0, hAl, hDec]
        simp [hWr, hCnt, bio2])
    have hClean2 : CleanBusState b2 :=
      ⟨hWq2, hRst2, by
        rw [hT2Eq, hTaint0, storeTaintsCfg_aligned_full hAl,
          show isModeledBusOp (.write { addr := txfAddr fid, data := w, strb := 0xF#4 }) = true by
            dsimp only [isModeledBusOp]
            rw [hAl, hDec]
            rfl]
        rfl⟩
    have hCap2 : (bio2.shared.fifos.get fid).entries.length + rest.length ≤ bioFifoDepth := by
      simp only [bio2, applyHostAction, Vec4.get_set_same, BioFifo.push, hWr, ↓reduceIte,
        List.length_append, List.length_cons, List.length_nil]
      simp only [List.length_cons] at hCap
      omega
    obtain ⟨bEnd, bioEnd, hRest⟩ := ih b2 bio2 hClean2 hCap2
    exact ⟨bEnd, bioEnd, .cons hOne hRest⟩

/-- Pure BIO execution phase embedded inside `AmbaBusStep.bioStep` (zero host writes). -/
inductive AmbaBusRunBio :
    List BioEvent → AmbaBusState × BioSystem → AmbaBusState × BioSystem → Prop where
  | nil (s : AmbaBusState × BioSystem) : AmbaBusRunBio [] s s
  | cons {ev : BioEvent} {rest : List BioEvent} {b : AmbaBusState} {bio0 bio1 bio2 : BioSystem}
      (hEnv : IsCryptoEnvBioEvent ev)
      (hStep : AmbaBusStep (b, bio0) .tau (b, bio1))
      (hSys : (stepSystem bio0 ev).1 = bio1)
      (hRest : AmbaBusRunBio rest (b, bio1) (b, bio2)) :
      AmbaBusRunBio (ev :: rest) (b, bio0) (b, bio2)

theorem ambaBusRunBio_to_bioSystemSteps {evs : List BioEvent} {b0 bEnd : AmbaBusState}
    {bio0 bioEnd : BioSystem} (h : AmbaBusRunBio evs (b0, bio0) (bEnd, bioEnd)) :
    bEnd = b0 ∧ (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) ∧ BioSystemSteps evs bio0 bioEnd := by
  suffices go : ∀ es s0 s1, AmbaBusRunBio es s0 s1 →
      s1.1 = s0.1 ∧ (∀ ev ∈ es, IsCryptoEnvBioEvent ev) ∧ BioSystemSteps es s0.2 s1.2 from
    go evs (b0, bio0) (bEnd, bioEnd) h
  intro es s0 s1 hr
  induction hr with
  | nil _ => exact ⟨rfl, (fun _ hm => nomatch hm), .nil _⟩
  | cons hEnv _ hSys _ ih =>
    obtain ⟨hb, hall, hst⟩ := ih
    refine ⟨hb, fun e he => (List.mem_cons.mp he).elim (· ▸ hEnv) (hall e), .cons hSys hst⟩

theorem ambaBusRunBio_of_bioSystemSteps {evs : List BioEvent} {b : AmbaBusState}
    {bio0 bioEnd : BioSystem} (hRst : b.restartActive = 0#4)
    (hEvs : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev)
    (hSteps : BioSystemSteps evs bio0 bioEnd) :
    AmbaBusRunBio evs (b, bio0) (b, bioEnd) := by
  induction hSteps with
  | nil _ => exact .nil _
  | cons hStep _ ih =>
    have h1 := hEvs _ (List.mem_cons_self ..)
    exact .cons h1 (hStep ▸ .bioStep b _ _ (Or.inr (isEnvBioEvent_of_crypto hRst h1))) hStep
      (ih fun e he => hEvs e (List.mem_cons_of_mem _ he))

/-- Single-word synchronized `SFR_RXF{fid}` readback over `AmbaBusStep`:
refresh `pclkSnap` (`SnapOfBioRel`), execute blocking 32-bit load from `rxfAddr fid`, and commit
the posted `.fifoPop fid` before issuing the next read. -/
inductive AmbaBusPopOneWord (fid : FifoId) (val : BitVec 32) :
    AmbaBusState × BioSystem → AmbaBusState × BioSystem → Prop where
  | mk {b0 b1 b2 b3 : AmbaBusState} {bio0 bio1 bio2 bio3 : BioSystem} {ok : Bool}
      (hSnap : AmbaBusStep (b0, bio0) .tau (b1, bio1))
      (hSnapEq : b1 = { b0 with pclkSnap := b1.pclkSnap } ∧ SnapOfBioRel bio0 b1.pclkSnap ∧
        bio1 = bio0)
      (hLoad : AmbaBusStep (b1, bio1) (.load (rxfAddr fid) 32 val ok) (b2, bio2))
      (hPop : AmbaBusStep (b2, bio2) .tau (b3, bio3))
      (hDrained : b3.wq = []) :
      AmbaBusPopOneWord fid val (b0, bio0) (b3, bio3)

/-- Sequential `n`-word `SFR_RXF{fid}` readback over `AmbaBusStep`. -/
inductive AmbaBusPopWords (fid : FifoId) :
    Nat → List (BitVec 32) → AmbaBusState × BioSystem → AmbaBusState × BioSystem → Prop where
  | zero (s : AmbaBusState × BioSystem) : AmbaBusPopWords fid 0 [] s s
  | succ {n : Nat} {w : BitVec 32} {ws : List (BitVec 32)} {s0 s1 s2 : AmbaBusState × BioSystem}
      (hOne : AmbaBusPopOneWord fid w s0 s1)
      (hRest : AmbaBusPopWords fid n ws s1 s2) :
      AmbaBusPopWords fid (n + 1) (w :: ws) s0 s2

theorem ambaBusPopWords_sound {fid : FifoId} {xs outs : List (BitVec 32)}
    {b0 bEnd : AmbaBusState} {bio0 bioEnd : BioSystem}
    (hClean : CleanBusState b0)
    (hEnt : (bio0.shared.fifos.get fid).entries = xs)
    (hRun : AmbaBusPopWords fid xs.length outs (b0, bio0) (bEnd, bioEnd)) :
    CleanBusState bEnd ∧ outs = xs ∧ (bioEnd.shared.fifos.get fid).entries = [] ∧
    (∀ f' : FifoId, f' ≠ fid → bioEnd.shared.fifos.get f' = bio0.shared.fifos.get f') ∧
    bioEnd.shared.imems = bio0.shared.imems ∧
    bioEnd.shared.fifoEvents = bio0.shared.fifoEvents ∧
    bioEnd.cores = bio0.cores := by
  induction xs generalizing outs b0 bio0 with
  | nil =>
    cases hRun
    exact ⟨hClean, rfl, hEnt, fun _ _ => rfl, rfl, rfl, rfl⟩
  | cons x rest ih =>
    cases hRun with
    | @succ _ w ws _ s1 _ hOne hRest =>
      rcases s1 with ⟨b1, bio1⟩
      rcases hClean with ⟨hWq0, hRst0, hTaint0⟩
      cases hOne with
      | @mk _ b1s b2s _ _ bio1s bio2s _ _ _ hSnapEq hLoad hPop hDrained =>
        rcases hSnapEq with ⟨hbSnap, hRel, hbioSnap⟩
        have hRd : (bio0.shared.fifos.get fid).readable = true := by
          simp [BioFifo.readable, hEnt]
        obtain ⟨_, hAl, hDec⟩ := rxfAddr_props fid
        cases hLoad with
        | load _ _ _ _ _ _ _ _ _ hSem =>
          unfold LoadBioSem at hSem
          rw [hbSnap, hbioSnap] at hSem
          simp only [hTaint0, Bool.false_eq_true, hAl, hDec, and_self, ↓reduceIte] at hSem
          rcases hSem with ⟨_, hb2, hbio2, hValImp⟩
          have hNoPend : (!hasPendingPop b0.wq fid) = true := hWq0.symm ▸ rfl
          have hVal : w = x := by
            have hv := hValImp ⟨hRd, hNoPend⟩
            rw [hv, hRel.2.1]
            simp [hostPeekFifo, BioFifo.peek, hEnt]
          have hWq2 : b2s.wq = [(b0.next, BusOp.fifoPop fid)] := by
            rw [hb2, hWq0]; rfl
          cases hPop with
          | commitOp _ _ _ i imL1 rst1 _ hCSem =>
            have hi0 : i.val = 0 := by
              have hLt : i.val < 1 := by simpa [hWq2] using i.isLt
              omega
            have hIdxEq : (b2s.wq[i]).2 = BusOp.fifoPop fid :=
              congrArg Prod.snd (by simp [hWq2, hi0] : b2s.wq[i] = (b0.next, BusOp.fifoPop fid))
            have hTaint2 : b2s.cfgTainted = false := by rw [hb2]
            have hRst2 : b2s.restartActive = 0#4 := hb2.symm ▸ hRst0
            simp only [CommitOpSem, hIdxEq, hbio2, hTaint2, Bool.false_eq_true, hRst2,
              BitVec.getLsbD_zero, hRd, and_self, ↓reduceIte] at hCSem
            rcases hCSem with ⟨hBio1, _, hRst1⟩
            let b1' : AmbaBusState :=
              { b2s with
                wq := b2s.wq.eraseIdx ↑i
                imemLatch := imL1
                restartActive := rst1
                cfgTainted := b2s.cfgTainted || !isModeledBusOp b2s.wq[i].snd }
            have hClean1 : CleanBusState b1' :=
              ⟨hDrained, hRst1, by
                change (b2s.cfgTainted || !isModeledBusOp (b2s.wq[i]).2) = false
                rw [hTaint2, hIdxEq]
                rfl⟩
            have hEnt1 : (bio1.shared.fifos.get fid).entries = rest := by
              simp [hBio1, applyHostAction, Vec4.get_set_same, BioFifo.pop, hEnt]
            have hNe1 : ∀ f', f' ≠ fid → bio1.shared.fifos.get f' = bio0.shared.fifos.get f' :=
              fun f' hne => by
                rw [hBio1]
                exact vec4_get_set_other _ hne _
            obtain ⟨hCE, hWs, hEmp, hOther, hImE, hFeE, hCoE⟩ := ih hClean1 hEnt1 hRest
            exact ⟨hCE, by rw [hVal, hWs], hEmp, fun f' hf => (hOther f' hf).trans (hNe1 f' hf),
              hImE.trans (hBio1 ▸ rfl), hFeE.trans (hBio1 ▸ rfl), hCoE.trans (hBio1 ▸ rfl)⟩
          | applyRestartReset _ _ mask hNz hSub =>
            rw [hb2] at hSub
            exact False.elim (applyRestartReset_absurd_of_zero hNz (hRst0 ▸ hSub))
          | finishRestart _ _ hAct =>
            rw [hb2] at hAct
            exact absurd hRst0 hAct
          | refreshPclkSnap _ _ _ _ | bioStep _ _ _ _ =>
            rw [hWq2] at hDrained
            cases hDrained

theorem ambaBusPopWords_reachable (fid : FifoId) (xs : List (BitVec 32))
    (b0 : AmbaBusState) (bio0 : BioSystem)
    (hClean : CleanBusState b0)
    (hEnt : (bio0.shared.fifos.get fid).entries = xs) :
    ∃ bEnd bioEnd, AmbaBusPopWords fid xs.length xs (b0, bio0) (bEnd, bioEnd) := by
  induction xs generalizing b0 bio0 with
  | nil => exact ⟨b0, bio0, .zero _⟩
  | cons x rest ih =>
    rcases hClean with ⟨hWq0, hRst0, hTaint0⟩
    obtain ⟨hM0, hAl, hDec⟩ := rxfAddr_props fid
    have hRd : (bio0.shared.fifos.get fid).readable = true := by simp [BioFifo.readable, hEnt]
    let b1 : AmbaBusState := { b0 with pclkSnap := snapOfBio bio0 }
    have hSnap : AmbaBusStep (b0, bio0) .tau (b1, bio0) :=
      .refreshPclkSnap b0 bio0 (snapOfBio bio0) (Or.inr (snapOfBio_rel bio0))
    let b2 : AmbaBusState :=
      { b1 with wq := b1.wq ++ [(b1.next, .fifoPop fid)], next := b1.next + 1 }
    have hLoad : AmbaBusStep (b1, bio0) (.load (rxfAddr fid) 32 x true) (b2, bio0) := by
      refine .load _ _ _ _ _ _ _ _ hM0 ?_
      have hPeek : (snapOfBio bio0).fdout fid = x := by
        simp [snapOfBio, hostPeekFifo, BioFifo.peek, hEnt]
      simp [LoadBioSem, b1, b2, hTaint0, hAl, hDec, hPeek]
    have hWq2 : b2.wq = [(b0.next, .fifoPop fid)] := by simp [b2, b1, hWq0]
    have hPos2 : 0 < b2.wq.length := by simp [hWq2]
    let idx0 : Fin b2.wq.length := ⟨0, hPos2⟩
    let bio3 := applyHostAction bio0 (.popFifo fid)
    let b3 : AmbaBusState :=
      { b2 with
        wq := b2.wq.eraseIdx 0
        cfgTainted := b2.cfgTainted || !isModeledBusOp (b2.wq[idx0]).2 }
    have hAt0 : (b2.wq[idx0]).2 = .fifoPop fid := by
      change (b2.wq[0]'hPos2).2 = .fifoPop fid
      simp [hWq2]
    have hPop : AmbaBusStep (b2, bio0) .tau (b3, bio3) :=
      .commitOp b2 bio0 bio3 idx0 b2.imemLatch b2.restartActive (canCommit_head b2.wq _)
        (by
          unfold CommitOpSem
          rw [hAt0]
          simp [b2, b1, hTaint0, hRst0, hRd, bio3])
    have hOne : AmbaBusPopOneWord fid x (b0, bio0) (b3, bio3) :=
      .mk hSnap ⟨rfl, snapOfBio_rel bio0, rfl⟩ hLoad hPop (by simp [b3, hWq2])
    have hClean3 : CleanBusState b3 :=
      ⟨by simp [b3, hWq2], hRst0, by
        have hMod : isModeledBusOp (b2.wq[idx0]).2 = true := hAt0.symm ▸ rfl
        change (b2.cfgTainted || !isModeledBusOp (b2.wq[idx0]).2) = false
        rw [hMod]
        simp [b2, b1, hTaint0]⟩
    have hEnt3 : (bio3.shared.fifos.get fid).entries = rest := by
      simp [bio3, applyHostAction, Vec4.get_set_same, BioFifo.pop, hEnt]
    obtain ⟨bEnd, bioEnd, hRest⟩ := ih b3 bio3 hClean3 hEnt3
    exact ⟨bEnd, bioEnd, .succ hOne hRest⟩

/-! ## 4. Parametric Single-Phase `AmbaBus` Crypto Invocation -/

/-- Complete single-phase Vex → `AmbaBusStep` → BIO crypto invocation protocol:
1. Disable all cores (`SFR_CTRL := 0`),
2. Clear FIFOs (`0xF`) & events (`0xFFFFFF`),
3. Load & double-read verify all active core IMEMs (`AmbaBusLoadWordList`),
4. Atomic enable+restart (`SFR_CTRL := ctrlWordOfMask mask`, `0x11` / `0x77` / `0xFF`),
5. Push input words onto `FIFO0` (and optionally `FIFO1`, `FIFO2`),
6. Interleaved BIO execution (`AmbaBusRunBio`) reaching `Done`,
7. Pop 8 output words from `FIFO2` (`SFR_RXF2`) + 1 cycle-count word from `FIFO3` (`SFR_RXF3`). -/
inductive AmbaBusCryptoInvoke (mask : BitVec 4)
    (writes : List (CoreId × BitVec 10 × BitVec 32))
    (inF0 inF1 inF2 : List (BitVec 32))
    (Done : BioSystem → Prop)
    (outWords : List (BitVec 32)) (cycWords : List (BitVec 32))
    (s0 sEnd : AmbaBusState × BioSystem) : Prop where
  | mk (s1 s2 s3 s4 s5 s6 s7 s8 s9 : AmbaBusState × BioSystem) (evs : List BioEvent)
      (hDis : AmbaBusDisableAll s0 s1)
      (hClr : AmbaBusClearFifosEvents s1 s2)
      (hLoad : AmbaBusLoadWordList writes s2 s3)
      (hEn : AmbaBusEnableMask mask s3 s4)
      (hPush0 : AmbaBusPushWords ⟨0, by decide⟩ inF0 s4 s5)
      (hPush1 : AmbaBusPushWords ⟨1, by decide⟩ inF1 s5 s6)
      (hPush2 : AmbaBusPushWords ⟨2, by decide⟩ inF2 s6 s7)
      (hRun : AmbaBusRunBio evs s7 s8)
      (hDone : Done s8.2)
      (hPop2 : AmbaBusPopWords ⟨2, by decide⟩ 8 outWords s8 s9)
      (hPop3 : AmbaBusPopWords ⟨3, by decide⟩ 1 cycWords s9 sEnd) :
      AmbaBusCryptoInvoke mask writes inF0 inF1 inF2 Done outWords cycWords s0 sEnd

private theorem bioWriteMasked_fifoEvents (cid : CoreId) (sh : BioSharedState)
    (a w : BitVec 32) (strb : BitVec 4) :
    (bioWriteMasked cid sh a w strb).fifoEvents = sh.fifoEvents := by
  unfold bioWriteMasked
  cases routeAddr sh.filter a <;> rfl

private theorem evalBioEffects_fifoEvents (cid : CoreId) (sh : BioSharedState)
    (eff : Kraken.RISCV.Effects 32) {st' : Kraken.RISCV.MachineState 32} {sh' : BioSharedState}
    (h : evalBioEffects cid sh eff = some (st', sh')) : sh'.fifoEvents = sh.fifoEvents := by
  induction eff generalizing sh with
  | done _ =>
    simp only [evalBioEffects, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ rfl
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () sh h
  | nonmem_load _ _ _ _ ih => exact ih _ _ sh h
  | nonmem_store _ addr v _ ih =>
    refine (ih _ _ h).trans ?_
    split
    · exact bioWriteMasked_fifoEvents cid sh _ _ _
    · split <;> exact bioWriteMasked_fifoEvents cid sh _ _ _
  | unimplemented | gp_unaligned | divide_error | unaligned_sp | nonmem_rmw | undefined =>
    simp [evalBioEffects] at h

private theorem execMisalignedFallback_fifoEvents (cid : CoreId) (sh : BioSharedState)
    (evalRegs : Kraken.RISCV.RegFile 32) (p : Std.Rco Int64) (nextPc32 : BitVec 32)
    (op : Kraken.RISCV.Operation) {npc : BitVec 32} {wb? : Option (BitVec 32)}
    {sh' : BioSharedState}
    (h : execMisalignedFallback cid sh evalRegs p nextPc32 op = some (npc, wb?, sh')) :
    sh'.fifoEvents = sh.fifoEvents := by
  unfold execMisalignedFallback at h
  cases op <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    exact h.2.2 ▸ (by first | rfl | exact bioWriteMasked_fifoEvents cid sh _ _ _)

private theorem applyDeviceWrite_fifoEvents (c : BioCoreState) (sh : BioSharedState)
    (rd : Kraken.RISCV.Reg) (w : BitVec 32) :
    (applyDeviceWrite c sh rd w).2.fifoEvents = sh.fifoEvents := by
  cases rd <;> rfl

private theorem stepCore_preserves_fifoEvents (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) :
    (stepCore cid c sh env).2.1.fifoEvents = sh.fifoEvents := by
  unfold stepCore
  cases c.trapped
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases c.pendingWb with
    | some wb =>
      dsimp only
      cases checkWriteBlock sh env wb.rd <;>
        first | rfl | exact applyDeviceWrite_fifoEvents _ _ _ _
    | none =>
      dsimp only
      cases bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) with
      | none => rfl
      | some d =>
        dsimp only
        cases checkReadBlock c sh env d with
        | some _ => rfl
        | none =>
          dsimp only
          have hPop : (popMaskedFifos sh (bioFifoRdMask d)).fifoEvents = sh.fifoEvents := rfl
          cases hex : execBioDatapath cid (popMaskedFifos sh (bioFifoRdMask d))
              (buildKrakenEvalRegs cid c sh env d) (c.pc &&& ~~~1#32) d with
          | none => rfl
          | some res =>
            rcases res with ⟨nextPc, wbVal?, sh1⟩
            have hEx : sh1.fifoEvents = sh.fifoEvents := by
              unfold execBioDatapath execBioDatapathOp at hex
              dsimp only at hex
              cases hEv : evalBioEffects cid (popMaskedFifos sh (bioFifoRdMask d)) _ with
              | none =>
                rw [hEv] at hex
                exact (execMisalignedFallback_fifoEvents cid _ _ _ _ _ hex).trans hPop
              | some pair =>
                rcases pair with ⟨st', shE⟩
                rw [hEv] at hex
                simp only [Option.some.injEq, Prod.mk.injEq] at hex
                exact hex.2.2 ▸ (evalBioEffects_fifoEvents cid _ _ hEv).trans hPop
            cases d.rd with
            | none => exact hEx
            | some rd =>
              cases wbVal? with
              | none => exact hEx
              | some wdata =>
                dsimp only
                cases checkWriteBlock sh1 env rd with
                | none => exact (applyDeviceWrite_fifoEvents _ _ _ _).trans hEx
                | some _ => cases hasSideEffectOrVolatileRead d <;> first | rfl | exact hEx
  · simp only [↓reduceIte]

private theorem bioSystemSteps_preserves_fifoEvents {es : List BioEvent} {sA sB : BioSystem}
    (hs : BioSystemSteps es sA sB) (hes : ∀ ev ∈ es, IsCryptoEnvBioEvent ev) :
    sB.shared.fifoEvents = sA.shared.fifoEvents := by
  induction hs with
  | nil _ => rfl
  | @cons ev _ s0 _ _ hStep _ ih =>
    have h1 := hes _ (List.mem_cons_self ..)
    have hFe1 : (stepSystem s0 ev).1.shared.fifoEvents = s0.shared.fifoEvents := by
      cases ev with
      | coreStep c _ =>
        simp only [stepSystem]
        split <;> first | rfl | exact stepCore_preserves_fifoEvents c _ _ _
      | quantumTick m clks =>
        have hRel : ∀ (sys : BioSystem) (c : CoreId),
            (releaseQuantumCore sys m clks c).shared.fifoEvents = sys.shared.fifoEvents :=
          fun sys c => by
            unfold releaseQuantumCore
            repeat (dsimp only; split)
            all_goals first | rfl | exact stepCore_preserves_fifoEvents c _ _ _
        dsimp only [stepSystem]
        rw [hRel, hRel, hRel, hRel]
      | pinChange _ => rfl
      | dmaReqSet _ | host _ => exact False.elim h1
    exact (ih fun e he => hes e (List.mem_cons_of_mem _ he)).trans (hStep ▸ hFe1)

private theorem ambaBusPush3_sound {b4 b5 b6 b7 : AmbaBusState}
    {bio4 bio5 bio6 bio7 : BioSystem} {inF0 inF1 inF2 : List (BitVec 32)}
    (hClean4 : CleanBusState b4)
    (hEmp : ∀ f : FifoId, (bio4.shared.fifos.get f).entries = [])
    (hLen0 : inF0.length ≤ 8) (hLen1 : inF1.length ≤ 8) (hLen2 : inF2.length ≤ 8)
    (hP0 : AmbaBusPushWords ⟨0, by decide⟩ inF0 (b4, bio4) (b5, bio5))
    (hP1 : AmbaBusPushWords ⟨1, by decide⟩ inF1 (b5, bio5) (b6, bio6))
    (hP2 : AmbaBusPushWords ⟨2, by decide⟩ inF2 (b6, bio6) (b7, bio7)) :
    CleanBusState b7 ∧
    bio5 = hostPushFifoWords bio4 ⟨0, by decide⟩ inF0 ∧
    bio6 = hostPushFifoWords bio5 ⟨1, by decide⟩ inF1 ∧
    bio7 = hostPushFifoWords bio6 ⟨2, by decide⟩ inF2 := by
  have hCap0 : (bio4.shared.fifos.get ⟨0, by decide⟩).entries.length + inF0.length ≤
      bioFifoDepth := by
    rw [hEmp ⟨0, by decide⟩]; simp [bioFifoDepth]; omega
  obtain ⟨hClean5, hBio5⟩ := ambaBusPushWords_sound hClean4 hCap0 hP0
  have hCap1 : (bio5.shared.fifos.get ⟨1, by decide⟩).entries.length + inF1.length ≤
      bioFifoDepth := by
    rw [hBio5, (hostPushFifoWords_entries bio4 ⟨0, by decide⟩ inF0 hCap0).2.1
      ⟨1, by decide⟩ (by decide), hEmp ⟨1, by decide⟩]
    simp [bioFifoDepth]
    omega
  obtain ⟨hClean6, hBio6⟩ := ambaBusPushWords_sound hClean5 hCap1 hP1
  have hCap2 : (bio6.shared.fifos.get ⟨2, by decide⟩).entries.length + inF2.length ≤
      bioFifoDepth := by
    rw [hBio6, (hostPushFifoWords_entries bio5 ⟨1, by decide⟩ inF1 hCap1).2.1
      ⟨2, by decide⟩ (by decide),
      hBio5, (hostPushFifoWords_entries bio4 ⟨0, by decide⟩ inF0 hCap0).2.1
      ⟨2, by decide⟩ (by decide), hEmp ⟨2, by decide⟩]
    simp [bioFifoDepth]
    omega
  obtain ⟨hClean7, hBio7⟩ := ambaBusPushWords_sound hClean6 hCap2 hP2
  exact ⟨hClean7, hBio5, hBio6, hBio7⟩

private theorem ambaBusCryptoInvoke_sound_ext_core {Inp : Type} {mask : BitVec 4}
    {imemPred imemPredOut : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    {writes : List (CoreId × BitVec 10 × BitVec 32)}
    (Inv : Inp → BioSystem → Prop) (Done : BioSystem → Prop)
    (hTraceSafe : ∀ {inp : Inp} {bio0 bio' : BioSystem} {evs : List BioEvent},
      validInp inp → CryptoBioReadyState mask imemPred bio0 →
      (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) →
      BioSystemSteps evs (feedInputs inp bio0) bio' →
      Inv inp bio' ∧ imemPredOut bio'.shared.imems)
    (hDoneOut : ∀ inp bio, Inv inp bio → Done bio →
      (bio.shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
      (expectedOut inp).length = 8 ∧
      (bio.shared.fifos.get ⟨3, by decide⟩).entries.length = 1)
    (hNz : mask ≠ 0#4)
    (hLoadSound : ∀ b0 bio0 b1 bio1, DisabledCleanState b0 bio0 →
      AmbaBusLoadWordList writes (b0, bio0) (b1, bio1) →
      DisabledCleanState b1 bio1 ∧ imemPred bio1.shared.imems ∧
      bio1.cores = bio0.cores ∧ bio1.shared.fifos = bio0.shared.fifos ∧
      bio1.shared.eventBits = bio0.shared.eventBits ∧
      bio1.shared.fifoEvents = bio0.shared.fifoEvents)
    {inp : Inp} {inF0 inF1 inF2 outWords cycWords : List (BitVec 32)}
    {b0 bEnd : AmbaBusState} {bio0 bioEnd : BioSystem}
    (hInp : validInp inp)
    (hLen0 : inF0.length ≤ 8) (hLen1 : inF1.length ≤ 8) (hLen2 : inF2.length ≤ 8)
    (hFeedEq : ∀ bio,
      hostPushFifoWords (hostPushFifoWords (hostPushFifoWords bio ⟨0, by decide⟩ inF0)
        ⟨1, by decide⟩ inF1) ⟨2, by decide⟩ inF2 = feedInputs inp bio)
    (hClean0 : CleanBusState b0)
    (hBase0 : BioCryptoCleanBaseFor mask bio0)
    (hCall : AmbaBusCryptoInvoke mask writes inF0 inF1 inF2 Done outWords cycWords
      (b0, bio0) (bEnd, bioEnd)) :
    (CleanBusState bEnd ∧
     outWords = expectedOut inp ∧
     cycWords.length = 1 ∧
     imemPredOut bioEnd.shared.imems ∧
     bioEnd.shared.fifoEvents = {}) ∧
    (∃ bioDone, Inv inp bioDone ∧ Done bioDone ∧ bioEnd.cores = bioDone.cores) := by
  rcases hCall with ⟨⟨b1, bio1⟩, ⟨b2, bio2⟩, ⟨b3, bio3⟩, ⟨b4, bio4⟩, ⟨b5, bio5⟩, ⟨b6, bio6⟩,
    ⟨b7, bio7⟩, ⟨b8, bio8⟩, ⟨b9, bio9⟩, evs, hDis, hClr, hLoad, hEn, hP0, hP1, hP2, hRun, hDone,
    hPop2, hPop3⟩
  obtain ⟨hDis1, hCo1, hSh1⟩ := ambaBusDisableAll_sound hClean0 hDis
  obtain ⟨hDis2, hFifos2, hEv2, hCo2, _, hFe2⟩ := ambaBusClearFifosEvents_sound hDis1 hClr
  obtain ⟨hDis3, hIm3, hCo3, hFi3, hEv3, hFe3⟩ := hLoadSound b2 bio2 b3 bio3 hDis2 hLoad
  have hBase3 : BioCryptoCleanBaseFor mask bio3 :=
    ⟨hFe3.symm ▸ hFe2.symm ▸ hSh1.symm ▸ hBase0.1,
     fun cid hc => hCo3.symm ▸ hCo2.symm ▸ hCo1.symm ▸ hBase0.2 cid hc⟩
  obtain ⟨hClean4, hReady4⟩ := ambaBusEnableMask_sound hNz hDis3 hIm3
    (fun f => hFi3.symm ▸ hFifos2 f) (hEv3.symm ▸ hEv2) hBase3 hEn
  obtain ⟨hClean7, hBio5, hBio6, hBio7⟩ :=
    ambaBusPush3_sound hClean4 hReady4.2.2.2.1 hLen0 hLen1 hLen2 hP0 hP1 hP2
  have hFed7 : bio7 = feedInputs inp bio4 := by rw [hBio7, hBio6, hBio5, hFeedEq]
  obtain ⟨hb8, hEvs, hSteps⟩ := ambaBusRunBio_to_bioSystemSteps hRun
  have hSafe := hTraceSafe hInp hReady4 hEvs (hFed7 ▸ hSteps)
  obtain ⟨hF2_8, hOutLen, hF3_8⟩ := hDoneOut inp bio8 hSafe.1 hDone
  obtain ⟨hClean9, hOutEq, _, hOther9, hIm9, hFe9, hCo9⟩ :=
    ambaBusPopWords_sound (hb8 ▸ hClean7) hF2_8 (hOutLen.symm ▸ hPop2)
  have hF3_9 : (bio9.shared.fifos.get ⟨3, by decide⟩).entries =
      (bio8.shared.fifos.get ⟨3, by decide⟩).entries := by
    rw [hOther9 ⟨3, by decide⟩ (by decide)]
  obtain ⟨hCleanEnd, hCycEq, _, _, hImEnd, hFeEnd, hCoEnd⟩ :=
    ambaBusPopWords_sound hClean9 hF3_9 (hF3_8.symm ▸ hPop3)
  have hFePush : ∀ (sys : BioSystem) (fid : FifoId) (ws : List (BitVec 32)),
      (hostPushFifoWords sys fid ws).shared.fifoEvents = sys.shared.fifoEvents := by
    intro sys fid ws
    induction ws generalizing sys with
    | nil => rfl
    | cons _ _ ih => exact ih _
  have hFe8 : bio8.shared.fifoEvents = {} := by
    rw [bioSystemSteps_preserves_fifoEvents hSteps hEvs, hBio7, hFePush, hBio6, hFePush, hBio5,
      hFePush]
    exact hReady4.2.2.2.2.2.1
  refine ⟨⟨hCleanEnd, hOutEq, hCycEq ▸ hF3_8, (hImEnd.trans hIm9).symm ▸ hSafe.2,
    hFeEnd.trans (hFe9.trans hFe8)⟩, bio8, hSafe.1, hDone, hCoEnd.trans hCo9⟩

private theorem ambaBusCryptoInvoke_sound_ext {Inp : Type} {mask : BitVec 4}
    {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    {writes : List (CoreId × BitVec 10 × BitVec 32)}
    (c : BioCryptoOpContract Inp mask imemPred validInp feedInputs expectedOut)
    (hNz : mask ≠ 0#4)
    (hLoadSound : ∀ b0 bio0 b1 bio1, DisabledCleanState b0 bio0 →
      AmbaBusLoadWordList writes (b0, bio0) (b1, bio1) →
      DisabledCleanState b1 bio1 ∧ imemPred bio1.shared.imems ∧
      bio1.cores = bio0.cores ∧ bio1.shared.fifos = bio0.shared.fifos ∧
      bio1.shared.eventBits = bio0.shared.eventBits ∧
      bio1.shared.fifoEvents = bio0.shared.fifoEvents)
    {inp : Inp} {inF0 inF1 inF2 outWords cycWords : List (BitVec 32)}
    {b0 bEnd : AmbaBusState} {bio0 bioEnd : BioSystem}
    (hInp : validInp inp)
    (hLen0 : inF0.length ≤ 8) (hLen1 : inF1.length ≤ 8) (hLen2 : inF2.length ≤ 8)
    (hFeedEq : ∀ bio,
      hostPushFifoWords (hostPushFifoWords (hostPushFifoWords bio ⟨0, by decide⟩ inF0)
        ⟨1, by decide⟩ inF1) ⟨2, by decide⟩ inF2 = feedInputs inp bio)
    (hClean0 : CleanBusState b0)
    (hBase0 : BioCryptoCleanBaseFor mask bio0)
    (hCall : AmbaBusCryptoInvoke mask writes inF0 inF1 inF2 c.Done outWords cycWords
      (b0, bio0) (bEnd, bioEnd)) :
    (CleanBusState bEnd ∧
     outWords = expectedOut inp ∧
     cycWords.length = 1 ∧
     imemPred bioEnd.shared.imems ∧
     bioEnd.shared.fifoEvents = {}) ∧
    (∃ bioDone, c.Done bioDone ∧ bioEnd.cores = bioDone.cores) :=
  let ⟨h1, bioDone, _, hd, hco⟩ := ambaBusCryptoInvoke_sound_ext_core c.Inv c.Done
    (fun hI hR hE hS => let h := c.trace_safe hI hR hE hS; ⟨h.1, h.2.1⟩)
    c.done_exact_output hNz hLoadSound hInp hLen0 hLen1 hLen2 hFeedEq hClean0 hBase0 hCall
  ⟨h1, bioDone, hd, hco⟩

/-- Unified safety & reachability theorem for ANY single-phase `AmbaBusCryptoInvoke` backed by a
`BioCryptoOpContract` (covers all 3 X25519 targets, all 3 Ed25519 Phase-A targets, and Ed25519
4-BIO Phase-B `ed25519_4core_scalar_s`). -/
theorem ambaBusCryptoInvoke_sound {Inp : Type} {mask : BitVec 4}
    {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    {writes : List (CoreId × BitVec 10 × BitVec 32)}
    (c : BioCryptoOpContract Inp mask imemPred validInp feedInputs expectedOut)
    (hNz : mask ≠ 0#4)
    (hLoadSound : ∀ b0 bio0 b1 bio1, DisabledCleanState b0 bio0 →
      AmbaBusLoadWordList writes (b0, bio0) (b1, bio1) →
      DisabledCleanState b1 bio1 ∧ imemPred bio1.shared.imems ∧
      bio1.cores = bio0.cores ∧ bio1.shared.fifos = bio0.shared.fifos ∧
      bio1.shared.eventBits = bio0.shared.eventBits ∧
      bio1.shared.fifoEvents = bio0.shared.fifoEvents)
    {inp : Inp} {inF0 inF1 inF2 outWords cycWords : List (BitVec 32)}
    {b0 bEnd : AmbaBusState} {bio0 bioEnd : BioSystem}
    (hInp : validInp inp)
    (hLen0 : inF0.length ≤ 8) (hLen1 : inF1.length ≤ 8) (hLen2 : inF2.length ≤ 8)
    (hFeedEq : ∀ bio,
      hostPushFifoWords (hostPushFifoWords (hostPushFifoWords bio ⟨0, by decide⟩ inF0)
        ⟨1, by decide⟩ inF1) ⟨2, by decide⟩ inF2 = feedInputs inp bio)
    (hClean0 : CleanBusState b0)
    (hBase0 : BioCryptoCleanBaseFor mask bio0)
    (hCall : AmbaBusCryptoInvoke mask writes inF0 inF1 inF2 c.Done outWords cycWords
      (b0, bio0) (bEnd, bioEnd)) :
    CleanBusState bEnd ∧
    outWords = expectedOut inp ∧
    cycWords.length = 1 ∧
    imemPred bioEnd.shared.imems ∧
    bioEnd.shared.fifoEvents = {} :=
  (ambaBusCryptoInvoke_sound_ext c hNz hLoadSound hInp hLen0 hLen1 hLen2 hFeedEq
    hClean0 hBase0 hCall).1

private theorem ambaBusPush3_reachable {b4 : AmbaBusState} {bio4 : BioSystem}
    {inF0 inF1 inF2 : List (BitVec 32)}
    (hClean4 : CleanBusState b4)
    (hEmp : ∀ f : FifoId, (bio4.shared.fifos.get f).entries = [])
    (hLen0 : inF0.length ≤ 8) (hLen1 : inF1.length ≤ 8) (hLen2 : inF2.length ≤ 8) :
    ∃ b5 bio5 b6 bio6 b7 bio7,
      AmbaBusPushWords ⟨0, by decide⟩ inF0 (b4, bio4) (b5, bio5) ∧
      AmbaBusPushWords ⟨1, by decide⟩ inF1 (b5, bio5) (b6, bio6) ∧
      AmbaBusPushWords ⟨2, by decide⟩ inF2 (b6, bio6) (b7, bio7) ∧
      CleanBusState b7 ∧
      bio7 = hostPushFifoWords (hostPushFifoWords (hostPushFifoWords bio4 ⟨0, by decide⟩ inF0)
        ⟨1, by decide⟩ inF1) ⟨2, by decide⟩ inF2 := by
  have hCap0 : (bio4.shared.fifos.get ⟨0, by decide⟩).entries.length + inF0.length ≤
      bioFifoDepth := by
    rw [hEmp ⟨0, by decide⟩]
    simp [bioFifoDepth]
    omega
  obtain ⟨b5, bio5, hP0⟩ := ambaBusPushWords_reachable ⟨0, by decide⟩ inF0 b4 bio4 hClean4 hCap0
  obtain ⟨hClean5, hBio5⟩ := ambaBusPushWords_sound hClean4 hCap0 hP0
  have hCap1 : (bio5.shared.fifos.get ⟨1, by decide⟩).entries.length + inF1.length ≤
      bioFifoDepth := by
    rw [hBio5, (hostPushFifoWords_entries bio4 ⟨0, by decide⟩ inF0 hCap0).2.1
      ⟨1, by decide⟩ (by decide), hEmp ⟨1, by decide⟩]
    simp [bioFifoDepth]
    omega
  obtain ⟨b6, bio6, hP1⟩ := ambaBusPushWords_reachable ⟨1, by decide⟩ inF1 b5 bio5 hClean5 hCap1
  obtain ⟨hClean6, hBio6⟩ := ambaBusPushWords_sound hClean5 hCap1 hP1
  have hCap2 : (bio6.shared.fifos.get ⟨2, by decide⟩).entries.length + inF2.length ≤
      bioFifoDepth := by
    rw [hBio6, (hostPushFifoWords_entries bio5 ⟨1, by decide⟩ inF1 hCap1).2.1
      ⟨2, by decide⟩ (by decide),
      hBio5, (hostPushFifoWords_entries bio4 ⟨0, by decide⟩ inF0 hCap0).2.1
      ⟨2, by decide⟩ (by decide), hEmp ⟨2, by decide⟩]
    simp [bioFifoDepth]
    omega
  obtain ⟨b7, bio7, hP2⟩ := ambaBusPushWords_reachable ⟨2, by decide⟩ inF2 b6 bio6 hClean6 hCap2
  obtain ⟨hClean7, hBio7⟩ := ambaBusPushWords_sound hClean6 hCap2 hP2
  exact ⟨b5, bio5, b6, bio6, b7, bio7, hP0, hP1, hP2, hClean7, by rw [hBio7, hBio6, hBio5]⟩

private theorem ambaBusCryptoInvoke_reachable_core {Inp : Type} {mask : BitVec 4}
    {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    {writes : List (CoreId × BitVec 10 × BitVec 32)}
    (Done : BioSystem → Prop)
    (hOutLen : ∀ inp bio4, validInp inp → CryptoBioReadyState mask imemPred bio4 →
      (expectedOut inp).length = 8)
    (hReaches : ∀ inp bio0, validInp inp → CryptoBioReadyState mask imemPred bio0 →
      ∃ (evs : List BioEvent) (bioDone : BioSystem),
        (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) ∧
        BioSystemSteps evs (feedInputs inp bio0) bioDone ∧
        Done bioDone ∧
        (bioDone.shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
        (bioDone.shared.fifos.get ⟨3, by decide⟩).entries.length = 1)
    (hNz : mask ≠ 0#4)
    (hLoadSound : ∀ b0 bio0 b1 bio1, DisabledCleanState b0 bio0 →
      AmbaBusLoadWordList writes (b0, bio0) (b1, bio1) →
      DisabledCleanState b1 bio1 ∧ imemPred bio1.shared.imems ∧
      bio1.cores = bio0.cores ∧ bio1.shared.fifos = bio0.shared.fifos ∧
      bio1.shared.eventBits = bio0.shared.eventBits ∧
      bio1.shared.fifoEvents = bio0.shared.fifoEvents)
    (inp : Inp) (inF0 inF1 inF2 : List (BitVec 32))
    (b0 : AmbaBusState) (bio0 : BioSystem)
    (hInp : validInp inp)
    (hLen0 : inF0.length ≤ 8) (hLen1 : inF1.length ≤ 8) (hLen2 : inF2.length ≤ 8)
    (hFeedEq : ∀ bio,
      hostPushFifoWords (hostPushFifoWords (hostPushFifoWords bio ⟨0, by decide⟩ inF0)
        ⟨1, by decide⟩ inF1) ⟨2, by decide⟩ inF2 = feedInputs inp bio)
    (hClean0 : CleanBusState b0)
    (hBase0 : BioCryptoCleanBaseFor mask bio0) :
    ∃ (cycWords : List (BitVec 32)) (bEnd : AmbaBusState) (bioEnd : BioSystem),
      AmbaBusCryptoInvoke mask writes inF0 inF1 inF2 Done (expectedOut inp) cycWords
        (b0, bio0) (bEnd, bioEnd) := by
  obtain ⟨b1, bio1, hDis⟩ := ambaBusDisableAll_reachable b0 bio0 hClean0
  obtain ⟨hDis1, hCo1, hSh1⟩ := ambaBusDisableAll_sound hClean0 hDis
  obtain ⟨b2, bio2, hClr⟩ := ambaBusClearFifosEvents_reachable b1 bio1 hDis1
  obtain ⟨hDis2, hFifos2, hEv2, hCo2, _, hFe2⟩ := ambaBusClearFifosEvents_sound hDis1 hClr
  obtain ⟨b3, bio3, hLoad⟩ := ambaBusLoadWordList_reachable writes b2 bio2 hDis2
  obtain ⟨hDis3, hIm3, hCo3, hFi3, hEv3, hFe3⟩ := hLoadSound b2 bio2 b3 bio3 hDis2 hLoad
  have hBase3 : BioCryptoCleanBaseFor mask bio3 :=
    ⟨hFe3.symm ▸ hFe2.symm ▸ hSh1.symm ▸ hBase0.1,
     fun cid hc => hCo3.symm ▸ hCo2.symm ▸ hCo1.symm ▸ hBase0.2 cid hc⟩
  obtain ⟨b4, bio4, hEn⟩ := ambaBusEnableMask_reachable mask hNz b3 bio3 hDis3
  obtain ⟨hClean4, hReady4⟩ := ambaBusEnableMask_sound hNz hDis3 hIm3
    (fun f => hFi3.symm ▸ hFifos2 f) (hEv3.symm ▸ hEv2) hBase3 hEn
  obtain ⟨b5, bio5, b6, bio6, b7, bio7, hP0, hP1, hP2, hClean7, hBio7⟩ :=
    ambaBusPush3_reachable hClean4 hReady4.2.2.2.1 hLen0 hLen1 hLen2
  have hFed7 : bio7 = feedInputs inp bio4 := hBio7.trans (hFeedEq bio4)
  obtain ⟨evs, bio8, hEvs, hSteps, hDone, hF2_8, hF3_8⟩ := hReaches inp bio4 hInp hReady4
  have hRun := ambaBusRunBio_of_bioSystemSteps (b := b7) hClean7.2.1 hEvs (hFed7.symm ▸ hSteps)
  obtain ⟨b9, bio9, hPop2⟩ :=
    ambaBusPopWords_reachable ⟨2, by decide⟩ (expectedOut inp) b7 bio8 hClean7 hF2_8
  obtain ⟨hClean9, _, _, hOther9, _, _, _⟩ := ambaBusPopWords_sound hClean7 hF2_8 hPop2
  have hF3_9 : (bio9.shared.fifos.get ⟨3, by decide⟩).entries =
      (bio8.shared.fifos.get ⟨3, by decide⟩).entries :=
    congrArg BioFifo.entries (hOther9 ⟨3, by decide⟩ (by decide))
  obtain ⟨bEnd, bioEnd, hPop3⟩ :=
    ambaBusPopWords_reachable ⟨3, by decide⟩ (bio8.shared.fifos.get ⟨3, by decide⟩).entries b9 bio9
      hClean9 hF3_9
  exact ⟨(bio8.shared.fifos.get ⟨3, by decide⟩).entries, bEnd, bioEnd,
    ⟨(b1, bio1), (b2, bio2), (b3, bio3), (b4, bio4), (b5, bio5), (b6, bio6), (b7, bio7),
     (b7, bio8), (b9, bio9), evs, hDis, hClr, hLoad, hEn, hP0, hP1, hP2, hRun, hDone,
     (hOutLen inp bio4 hInp hReady4) ▸ hPop2, hF3_8 ▸ hPop3⟩⟩

/-- Constructive reachability for ANY single-phase `AmbaBusCryptoInvoke` backed by a
`BioCryptoOpContract` from arbitrary dirty power-on IMEMs, arbitrary `imemLatch`, and arbitrary
`pclkSnap`. -/
theorem ambaBusCryptoInvoke_reachable {Inp : Type} {mask : BitVec 4}
    {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
    {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
    {writes : List (CoreId × BitVec 10 × BitVec 32)}
    (c : BioCryptoOpContract Inp mask imemPred validInp feedInputs expectedOut)
    (hNz : mask ≠ 0#4)
    (hLoadSound : ∀ b0 bio0 b1 bio1, DisabledCleanState b0 bio0 →
      AmbaBusLoadWordList writes (b0, bio0) (b1, bio1) →
      DisabledCleanState b1 bio1 ∧ imemPred bio1.shared.imems ∧
      bio1.cores = bio0.cores ∧ bio1.shared.fifos = bio0.shared.fifos ∧
      bio1.shared.eventBits = bio0.shared.eventBits ∧
      bio1.shared.fifoEvents = bio0.shared.fifoEvents)
    (inp : Inp) (inF0 inF1 inF2 : List (BitVec 32))
    (b0 : AmbaBusState) (bio0 : BioSystem)
    (hInp : validInp inp)
    (hLen0 : inF0.length ≤ 8) (hLen1 : inF1.length ≤ 8) (hLen2 : inF2.length ≤ 8)
    (hFeedEq : ∀ bio,
      hostPushFifoWords (hostPushFifoWords (hostPushFifoWords bio ⟨0, by decide⟩ inF0)
        ⟨1, by decide⟩ inF1) ⟨2, by decide⟩ inF2 = feedInputs inp bio)
    (hClean0 : CleanBusState b0)
    (hBase0 : BioCryptoCleanBaseFor mask bio0) :
    ∃ (cycWords : List (BitVec 32)) (bEnd : AmbaBusState) (bioEnd : BioSystem),
      AmbaBusCryptoInvoke mask writes inF0 inF1 inF2 c.Done (expectedOut inp) cycWords
        (b0, bio0) (bEnd, bioEnd) :=
  ambaBusCryptoInvoke_reachable_core c.Done
    (fun i bio4 hi hR4 => by
      obtain ⟨es, bd, hEs, hSt, hDn, _, _⟩ := c.reaches_done i bio4 hi hR4
      exact (c.done_exact_output i bd (c.trace_safe hi hR4 hEs hSt).1 hDn).2.1)
    c.reaches_done hNz hLoadSound inp inF0 inF1 inF2 b0 bio0 hInp hLen0 hLen1 hLen2 hFeedEq
    hClean0 hBase0

/-! ## 5. Full Vex Driver Calls & Safety/Reachability Theorems for ALL 6 Targets -/

/-- Complete Vex-side X25519 driver call over conservative `AmbaBusStep` for `{1, 3, 4}`-BIO
X25519 targets: invokes BIO via `AmbaBusCryptoInvoke` on `(scalar, u)` and writes the 8-word
(32-byte) result into Vex Main SRAM at `dstAddr`. -/
inductive VexX25519Call (t : BioCryptoTarget) (c : BioSystemX25519Contract t)
    (scalar u : List UInt8) (dstAddr : BitVec 32)
    (sram0 : VexMainSram) (b0 : AmbaBusState) (bio0 : BioSystem)
    (sramEnd : VexMainSram) (bEnd : AmbaBusState) (bioEnd : BioSystem) : Prop where
  | mk (outWords cycWords : List (BitVec 32))
      (hInvoke : AmbaBusCryptoInvoke t.coreMask (targetImemWriteList t)
        (bytesToWords32 scalar) (bytesToWords32 u) [] c.Done outWords cycWords
        (b0, bio0) (bEnd, bioEnd))
      (hSram : sramEnd = writeWordsToSram sram0 dstAddr outWords) :
      VexX25519Call t c scalar u dstAddr sram0 b0 bio0 sramEnd bEnd bioEnd

/-- Vex-side SHA-512 + clamping intermediate values for deterministic RFC 8032 Ed25519 signing. -/
def vexEd25519Precompute (seed msg : List UInt8) : List UInt8 × List UInt8 × List UInt8 :=
  let z := sha512 seed
  let k := z.take 32
  let rBytes := Ed25519.edScalarReduceBytes (sha512 (z.drop 32 ++ msg))
  let aBytes := Ed25519.natToLEBytes 32 (Ed25519.clampScalarNat (Ed25519.leBytesToNat k))
  (k, rBytes, aBytes)

/-- Combine BIO `[r]B` words with Vex-computed `S = (r + h·a) mod L` words for
`{1, 3}`-BIO Ed25519. -/
def vexEd25519OutWords (seed msg : List UInt8) (rPtWords : List (BitVec 32)) : List (BitVec 32) :=
  let pre := vexEd25519Precompute seed msg
  let hBytes := Ed25519.edScalarReduceBytes
    (sha512 (words32ToBytes rPtWords ++ Ed25519.edDerivePubkeySpec pre.1 ++ msg))
  rPtWords ++ bytesToWords32 (Ed25519.edScalarMulAddBytes hBytes pre.2.2 pre.2.1)

/-- Complete Vex-side Ed25519 signing driver call over conservative `AmbaBusStep` for
`{1, 3}`-BIO Ed25519 (Vex SHA-512 + clamping + BIO `[r]B` + Vex `S = (r + h·a) mod L`) and
`4`-BIO Ed25519 (Vex SHA-512 + clamping + BIO Phase-A `[r]B` + BIO Phase-B `ed25519_4core_scalar_s`
`S = (r + h·a) mod L` on core 0), writing the 16-word (64-byte) signature into Vex Main SRAM at
`dstAddr`. -/
inductive VexEd25519Call : (t : BioCryptoTarget) → BioSystemCryptoContract t →
    List UInt8 → List UInt8 → BitVec 32 →
    VexMainSram → AmbaBusState → BioSystem →
    VexMainSram → AmbaBusState → BioSystem → Prop where
  | oneBio {c : BioSystemEdBaseContract .ed25519_1bio}
      {seed msg : List UInt8} {dstAddr : BitVec 32}
      {sram0 : VexMainSram} {b0 bEnd : AmbaBusState} {bio0 bioEnd : BioSystem}
      {rPtWords cycWords : List (BitVec 32)}
      (hPhaseA :
        AmbaBusCryptoInvoke BioCryptoTarget.ed25519_1bio.coreMask
          (targetImemWriteList .ed25519_1bio)
          (bytesToWords32 (vexEd25519Precompute seed msg).2.1) [] []
          c.Done rPtWords cycWords (b0, bio0) (bEnd, bioEnd)) :
      VexEd25519Call .ed25519_1bio c seed msg dstAddr sram0 b0 bio0
        (writeWordsToSram sram0 dstAddr (vexEd25519OutWords seed msg rPtWords)) bEnd bioEnd
  | threeBio {c : BioSystemEdBaseContract .ed25519_3bio}
      {seed msg : List UInt8} {dstAddr : BitVec 32}
      {sram0 : VexMainSram} {b0 bEnd : AmbaBusState} {bio0 bioEnd : BioSystem}
      {rPtWords cycWords : List (BitVec 32)}
      (hPhaseA :
        AmbaBusCryptoInvoke BioCryptoTarget.ed25519_3bio.coreMask
          (targetImemWriteList .ed25519_3bio)
          (bytesToWords32 (vexEd25519Precompute seed msg).2.1) [] []
          c.Done rPtWords cycWords (b0, bio0) (bEnd, bioEnd)) :
      VexEd25519Call .ed25519_3bio c seed msg dstAddr sram0 b0 bio0
        (writeWordsToSram sram0 dstAddr (vexEd25519OutWords seed msg rPtWords)) bEnd bioEnd
  | fourBio {cA : BioSystemEdBaseContract .ed25519_4bio} {cB : BioSystemEdScalarSContract}
      {seed msg : List UInt8} {dstAddr : BitVec 32}
      {sram0 : VexMainSram} {b0 bMid bEnd : AmbaBusState} {bio0 bioMid bioEnd : BioSystem}
      {rPtWords cycA sWords cycB : List (BitVec 32)}
      (hPhaseA :
        AmbaBusCryptoInvoke BioCryptoTarget.ed25519_4bio.coreMask
          (targetImemWriteList .ed25519_4bio)
          (bytesToWords32 (vexEd25519Precompute seed msg).2.1) [] []
          cA.Done rPtWords cycA (b0, bio0) (bMid, bioMid))
      (hMidSiblingsUntrapped : ∀ c : CoreId, c ≠ 0 → (bioMid.cores.get c).trapped = false)
      (hPhaseB :
        let pre := vexEd25519Precompute seed msg
        let hBytes := Ed25519.edScalarReduceBytes
          (sha512 (words32ToBytes rPtWords ++ Ed25519.edDerivePubkeySpec pre.1 ++ msg))
        AmbaBusCryptoInvoke phaseBCoreMask phaseBImemWriteList
          (bytesToWords32 pre.2.1) (bytesToWords32 hBytes) (bytesToWords32 pre.2.2)
          cB.Done sWords cycB (bMid, bioMid) (bEnd, bioEnd)) :
      VexEd25519Call .ed25519_4bio (cA, cB) seed msg dstAddr sram0 b0 bio0
        (writeWordsToSram sram0 dstAddr (rPtWords ++ sWords)) bEnd bioEnd

private theorem feed_x25519_eq (k u : List (BitVec 32)) (bio : BioSystem) :
    hostPushFifoWords (hostPushFifoWords (hostPushFifoWords bio ⟨0, by decide⟩ k)
      ⟨1, by decide⟩ u) ⟨2, by decide⟩ [] = feedX25519Inputs (k, u) bio := rfl

private theorem feed_edBase_eq (r : List (BitVec 32)) (bio : BioSystem) :
    hostPushFifoWords (hostPushFifoWords (hostPushFifoWords bio ⟨0, by decide⟩ r)
      ⟨1, by decide⟩ []) ⟨2, by decide⟩ [] = feedEdBaseInputs r bio := rfl

private theorem feed_edScalarS_eq (r h a : List (BitVec 32)) (bio : BioSystem) :
    hostPushFifoWords (hostPushFifoWords (hostPushFifoWords bio ⟨0, by decide⟩ r)
      ⟨1, by decide⟩ h) ⟨2, by decide⟩ a = feedEdScalarSInputs (r, h, a) bio := rfl

/-- **Vex-Perspective X25519 Safety & Reachability (`vex_x25519_call_safe_and_reachable`):**
For ALL 3 X25519 targets (`x25519_1bio`, `x25519_3bio`, `x25519_4bio`), given
`c : BioSystemX25519Contract t`, any 32-byte `(scalar, u)`, any `InVexMainSram dstAddr 8`,
any `AmbaBusState.Init b0` (arbitrary `pclkSnap`, arbitrary `imemLatch`), and any `bio0` with
arbitrary dirty power-on IMEMs (`BioCryptoCleanBase bio0`):
1. **Safety:** Every `VexX25519Call` writes the exact 32-byte `X25519.x25519Spec scalar u` into
   Vex Main SRAM at `dstAddr`, preserves every Main SRAM word outside `[dstAddr, dstAddr + 32)`,
   has zero M0 bus faults, and terminates clean (`wq = []`, `restartActive = 0#4`,
   `cfgTainted = false`).
2. **Reachability:** There exists a concrete `VexX25519Call` execution reaching that post-state. -/
theorem vex_x25519_call_safe_and_reachable (t : BioCryptoTarget) (c : BioSystemX25519Contract t)
    (scalar u : List UInt8) (hScalar : scalar.length = 32) (hU : u.length = 32)
    (dstAddr : BitVec 32) (hDst : InVexMainSram dstAddr 8)
    (sram0 : VexMainSram) (b0 : AmbaBusState) (bio0 : BioSystem)
    (hInit : b0.Init) (hBase : BioCryptoCleanBase bio0) :
    (∀ sramEnd bEnd bioEnd,
      VexX25519Call t c scalar u dstAddr sram0 b0 bio0 sramEnd bEnd bioEnd →
      words32ToBytes (readWordsFromSram sramEnd dstAddr 8) = X25519.x25519Spec scalar u ∧
      (∀ a, OutsideWordRange dstAddr 8 a → sramEnd a = sram0 a) ∧
      CleanBusState bEnd ∧
      TargetImemsLoaded t bioEnd.shared.imems) ∧
    (∃ sramEnd bEnd bioEnd,
      VexX25519Call t c scalar u dstAddr sram0 b0 bio0 sramEnd bEnd bioEnd) := by
  have hNz : t.coreMask ≠ 0#4 := by cases t <;> decide
  have hKLen : (bytesToWords32 scalar).length = 8 := by rw [bytesToWords32_length, hScalar]
  have hULen : (bytesToWords32 u).length = 8 := by rw [bytesToWords32_length, hU]
  have hClean0 := cleanBusState_of_init hInit
  have hLoadS : ∀ bA bioA bB bioB, DisabledCleanState bA bioA →
      AmbaBusLoadWordList (targetImemWriteList t) (bA, bioA) (bB, bioB) →
      DisabledCleanState bB bioB ∧ TargetImemsLoaded t bioB.shared.imems ∧
      bioB.cores = bioA.cores ∧ bioB.shared.fifos = bioA.shared.fifos ∧
      bioB.shared.eventBits = bioA.shared.eventBits ∧
      bioB.shared.fifoEvents = bioA.shared.fifoEvents :=
    fun _ _ _ _ hc hr => ambaBusLoadTarget_sound t hc hr
  constructor
  · intro sramEnd bEnd bioEnd hCall
    rcases hCall with ⟨outW, cycW, hInv, rfl⟩
    obtain ⟨hCE, hOutEq, _, hImEnd, _⟩ :=
      ambaBusCryptoInvoke_sound c hNz hLoadS
        (inp := (bytesToWords32 scalar, bytesToWords32 u))
        ⟨hKLen, hULen⟩ (by omega) (by omega) (by decide)
        (feed_x25519_eq _ _) hClean0 (bioCryptoCleanBaseFor_of_cleanBase _ hBase) hInv
    have hOutLen : outW.length = 8 := hOutEq ▸ x25519SpecWords_length _ _
    have hRead : readWordsFromSram (writeWordsToSram sram0 dstAddr outW) dstAddr 8 = outW := by
      have hr := readWordsFromSram_writeWordsToSram sram0 dstAddr outW
        (hOutLen ▸ inVexMainSram_no_wrap hDst)
      rwa [hOutLen] at hr
    refine ⟨?_, fun a hOut => writeWordsToSram_frame sram0 dstAddr outW a (hOutLen ▸ hOut),
      hCE, hImEnd⟩
    rw [hRead, hOutEq, words32ToBytes_x25519SpecWords,
      words32ToBytes_bytesToWords32 scalar (by omega), words32ToBytes_bytesToWords32 u (by omega)]
  · obtain ⟨cycW, bEnd, bioEnd, hInv⟩ := ambaBusCryptoInvoke_reachable c hNz hLoadS
      (bytesToWords32 scalar, bytesToWords32 u) (bytesToWords32 scalar) (bytesToWords32 u) []
      b0 bio0 ⟨hKLen, hULen⟩ (by omega) (by omega) (by decide) (feed_x25519_eq _ _) hClean0
      (bioCryptoCleanBaseFor_of_cleanBase _ hBase)
    exact ⟨writeWordsToSram sram0 dstAddr
        (x25519SpecWords (bytesToWords32 scalar) (bytesToWords32 u)),
      bEnd, bioEnd, ⟨_, cycW, hInv, rfl⟩⟩

private theorem ed25519_sign_bytes_eq (seed msg : List UInt8) :
    let pre := vexEd25519Precompute seed msg
    let rPtBytes := Ed25519.edScalarmultBaseSpec pre.2.1
    let hBytes := Ed25519.edScalarReduceBytes
      (sha512 (rPtBytes ++ Ed25519.edDerivePubkeySpec pre.1 ++ msg))
    rPtBytes ++ Ed25519.edScalarMulAddBytes hBytes pre.2.2 pre.2.1 = ed25519SignRef seed msg := rfl

private theorem vexEd25519Precompute_r_len (seed msg : List UInt8) :
    (vexEd25519Precompute seed msg).2.1.length = 32 := edScalarReduceBytes_length _
private theorem vexEd25519Precompute_a_len (seed msg : List UInt8) :
    (vexEd25519Precompute seed msg).2.2.length = 32 := natToLEBytes_length 32 _
private theorem vexEd25519Precompute_r_valid (seed msg : List UInt8) :
    ValidEdBaseWords (bytesToWords32 (vexEd25519Precompute seed msg).2.1) :=
  validEdBaseWords_edScalarReduceBytes _
private theorem vexEd25519_phaseB_valid (seed msg : List UInt8) (hBs : List UInt8) :
    ValidEdScalarSWords (bytesToWords32 (vexEd25519Precompute seed msg).2.1,
      bytesToWords32 (Ed25519.edScalarReduceBytes hBs),
      bytesToWords32 (vexEd25519Precompute seed msg).2.2) :=
  validEdScalarSWords_of_sign_inputs _ hBs _
private theorem phaseB_cleanBase_of_siblings {bio : BioSystem}
    (hFe : bio.shared.fifoEvents = {})
    (hSib : ∀ cid : CoreId, cid ≠ 0 → (bio.cores.get cid).trapped = false) :
    BioCryptoCleanBaseFor phaseBCoreMask bio :=
  ⟨hFe, fun cid hc => hSib cid (fun h0 => by subst h0; simp [phaseBCoreMask] at hc)⟩

private theorem ed25519_sram_write_ok (seed msg : List UInt8) (dstAddr : BitVec 32)
    (hDst : InVexMainSram dstAddr 16) (sram0 : VexMainSram) (rPtW sW : List (BitVec 32))
    (hRPtEq : rPtW = edScalarmultBaseSpecWords (bytesToWords32 (vexEd25519Precompute seed msg).2.1))
    (hSBytes : words32ToBytes sW =
      let pre := vexEd25519Precompute seed msg
      let hBytes := Ed25519.edScalarReduceBytes
        (sha512 (words32ToBytes rPtW ++ Ed25519.edDerivePubkeySpec pre.1 ++ msg))
      Ed25519.edScalarMulAddBytes hBytes pre.2.2 pre.2.1)
    (hSLen : sW.length = 8) :
    words32ToBytes (readWordsFromSram (writeWordsToSram sram0 dstAddr (rPtW ++ sW)) dstAddr 16) =
      ed25519SignRef seed msg ∧
    (∀ a, OutsideWordRange dstAddr 16 a →
      writeWordsToSram sram0 dstAddr (rPtW ++ sW) a = sram0 a) := by
  let pre := vexEd25519Precompute seed msg
  have hRBytes : words32ToBytes (bytesToWords32 pre.2.1) = pre.2.1 :=
    words32ToBytes_bytesToWords32 _ (by rw [vexEd25519Precompute_r_len])
  have hRPtLen : rPtW.length = 8 := hRPtEq ▸ edScalarmultBaseSpecWords_length _
  have hTotLen : (rPtW ++ sW).length = 16 := by rw [List.length_append, hRPtLen, hSLen]
  have hRead : readWordsFromSram (writeWordsToSram sram0 dstAddr (rPtW ++ sW)) dstAddr 16 =
      rPtW ++ sW := by
    have hr := readWordsFromSram_writeWordsToSram sram0 dstAddr (rPtW ++ sW)
      (hTotLen ▸ inVexMainSram_no_wrap hDst)
    rwa [hTotLen] at hr
  have hRPtBytes : words32ToBytes rPtW = Ed25519.edScalarmultBaseSpec pre.2.1 := by
    rw [hRPtEq, words32ToBytes_edScalarmultBaseSpecWords, hRBytes]
  refine ⟨?_, fun a hOut => writeWordsToSram_frame sram0 dstAddr (rPtW ++ sW) a (hTotLen ▸ hOut)⟩
  rw [hRead, words32ToBytes_append, hSBytes]
  simp only [pre, hRPtBytes]
  exact ed25519_sign_bytes_eq seed msg

private theorem vex_ed25519_singlePhase_safe (t : BioCryptoTarget) (hNz : t.coreMask ≠ 0#4)
    (cA : BioSystemEdBaseContract t) (seed msg : List UInt8) (dstAddr : BitVec 32)
    (hDst : InVexMainSram dstAddr 16) (sram0 : VexMainSram)
    (b0 bEnd : AmbaBusState) (bio0 bioEnd : BioSystem)
    (hClean0 : CleanBusState b0) (hBase : BioCryptoCleanBase bio0)
    {rPtW cycW : List (BitVec 32)}
    (hPhaseA : AmbaBusCryptoInvoke t.coreMask (targetImemWriteList t)
      (bytesToWords32 (vexEd25519Precompute seed msg).2.1) [] []
      cA.Done rPtW cycW (b0, bio0) (bEnd, bioEnd)) :
    let outW := vexEd25519OutWords seed msg rPtW
    words32ToBytes (readWordsFromSram (writeWordsToSram sram0 dstAddr outW) dstAddr 16) =
      ed25519SignRef seed msg ∧
    (∀ a, OutsideWordRange dstAddr 16 a → writeWordsToSram sram0 dstAddr outW a = sram0 a) ∧
    CleanBusState bEnd := by
  have hRValid := vexEd25519Precompute_r_valid seed msg
  have hRLen : (bytesToWords32 (vexEd25519Precompute seed msg).2.1).length = 8 := hRValid.1
  obtain ⟨hCE, hRPtEq, _, _, _⟩ :=
    ambaBusCryptoInvoke_sound cA hNz (fun _ _ _ _ => ambaBusLoadTarget_sound t)
      (inp := bytesToWords32 (vexEd25519Precompute seed msg).2.1)
      hRValid (by omega) (by decide) (by decide) (feed_edBase_eq _) hClean0
      (bioCryptoCleanBaseFor_of_cleanBase _ hBase) hPhaseA
  have hOk := ed25519_sram_write_ok seed msg dstAddr hDst sram0 rPtW _ hRPtEq
    (words32ToBytes_bytesToWords32 _ (by rw [edScalarMulAddBytes_length]))
    (by rw [bytesToWords32_length, edScalarMulAddBytes_length])
  exact ⟨hOk.1, hOk.2, hCE⟩

/-- **Vex-Perspective Ed25519 Safety & Reachability (`vex_ed25519_call_safe_and_reachable`):**
For ALL 3 Ed25519 targets (`ed25519_1bio`, `ed25519_3bio`, `ed25519_4bio` including Phase B
`ed25519_4core_scalar_s` on core 0), given `c : BioSystemCryptoContract t`, any `(seed, msg)`,
any `InVexMainSram dstAddr 16`, any `AmbaBusState.Init b0`, and any `BioCryptoCleanBase bio0`:
1. **Safety:** Every `VexEd25519Call` writes the exact 64-byte `ed25519SignRef seed msg` into
   Vex Main SRAM at `dstAddr`, preserves every Main SRAM word outside `[dstAddr, dstAddr + 64)`,
   has zero M0 bus faults, and terminates clean (`wq = []`, `restartActive = 0#4`,
   `cfgTainted = false`). -/
theorem vex_ed25519_call_safe
    (t : BioCryptoTarget) (c : BioSystemCryptoContract t)
    (seed msg : List UInt8) (dstAddr : BitVec 32) (hDst : InVexMainSram dstAddr 16)
    (sram0 sramEnd : VexMainSram) (b0 bEnd : AmbaBusState) (bio0 bioEnd : BioSystem)
    (hInit : b0.Init) (hBase : BioCryptoCleanBase bio0)
    (hCall : VexEd25519Call t c seed msg dstAddr sram0 b0 bio0 sramEnd bEnd bioEnd) :
    words32ToBytes (readWordsFromSram sramEnd dstAddr 16) = ed25519SignRef seed msg ∧
    (∀ a, OutsideWordRange dstAddr 16 a → sramEnd a = sram0 a) ∧
    CleanBusState bEnd := by
  have hClean0 := cleanBusState_of_init hInit
  cases hCall with
  | @oneBio cA _ _ _ _ _ _ _ _ _ _ hPhaseA =>
    exact vex_ed25519_singlePhase_safe .ed25519_1bio (by decide) cA seed msg dstAddr hDst sram0
      b0 bEnd bio0 bioEnd hClean0 hBase hPhaseA
  | @threeBio cA _ _ _ _ _ _ _ _ _ _ hPhaseA =>
    exact vex_ed25519_singlePhase_safe .ed25519_3bio (by decide) cA seed msg dstAddr hDst sram0
      b0 bEnd bio0 bioEnd hClean0 hBase hPhaseA
  | @fourBio cA cB _ _ _ _ _ _ _ _ _ _ rPtW _ sW _ hPhaseA hMidSib hPhaseB =>
    let pre := vexEd25519Precompute seed msg
    have hRValid := vexEd25519Precompute_r_valid seed msg
    have hRLen : (bytesToWords32 pre.2.1).length = 8 := hRValid.1
    have hALen : (bytesToWords32 pre.2.2).length = 8 := by
      rw [bytesToWords32_length, vexEd25519Precompute_a_len]
    obtain ⟨hCMid, hRPtEq, _, _, hFeMid⟩ :=
      ambaBusCryptoInvoke_sound cA (by decide)
        (fun _ _ _ _ => ambaBusLoadTarget_sound .ed25519_4bio)
        (inp := bytesToWords32 pre.2.1)
        hRValid (by omega) (by decide) (by decide) (feed_edBase_eq _) hClean0
        (bioCryptoCleanBaseFor_of_cleanBase _ hBase) hPhaseA
    let hBytes := Ed25519.edScalarReduceBytes
      (sha512 (words32ToBytes rPtW ++ Ed25519.edDerivePubkeySpec pre.1 ++ msg))
    have hBValid := vexEd25519_phaseB_valid seed msg
      (sha512 (words32ToBytes rPtW ++ Ed25519.edDerivePubkeySpec pre.1 ++ msg))
    have hHLen : (bytesToWords32 hBytes).length = 8 := hBValid.2.1
    obtain ⟨hCE, hSEq, _, _, _⟩ :=
      ambaBusCryptoInvoke_sound cB (by decide) (fun _ _ _ _ => ambaBusLoadPhaseB_sound)
        (inp := (bytesToWords32 pre.2.1, bytesToWords32 hBytes, bytesToWords32 pre.2.2))
        hBValid (by omega) (by omega) (by omega) (feed_edScalarS_eq _ _ _)
        hCMid (phaseB_cleanBase_of_siblings hFeMid hMidSib) hPhaseB
    have hOk := ed25519_sram_write_ok seed msg dstAddr hDst sram0 rPtW sW hRPtEq
      (by
        rw [hSEq, words32ToBytes_edScalarMulAddSpecWords,
          words32ToBytes_bytesToWords32 _ (by rw [edScalarReduceBytes_length]),
          words32ToBytes_bytesToWords32 _ (by rw [vexEd25519Precompute_a_len]),
          words32ToBytes_bytesToWords32 _ (by rw [vexEd25519Precompute_r_len])])
      (hSEq ▸ edScalarMulAddSpecWords_length _ _ _)
    exact ⟨hOk.1, hOk.2, hCE⟩

/-- Constructive reachability of `VexEd25519Call` for `{ed25519_1bio, ed25519_3bio}`. -/
theorem vex_ed25519_1_3_call_reachable
    (t : BioCryptoTarget) (ht : t = .ed25519_1bio ∨ t = .ed25519_3bio)
    (c : BioSystemCryptoContract t) (seed msg : List UInt8) (dstAddr : BitVec 32)
    (sram0 : VexMainSram) (b0 : AmbaBusState) (bio0 : BioSystem)
    (hInit : b0.Init) (hBase : BioCryptoCleanBase bio0) :
    ∃ sramEnd bEnd bioEnd,
      VexEd25519Call t c seed msg dstAddr sram0 b0 bio0 sramEnd bEnd bioEnd := by
  have hClean0 := cleanBusState_of_init hInit
  have hRValid := vexEd25519Precompute_r_valid seed msg
  have hRLen : (bytesToWords32 (vexEd25519Precompute seed msg).2.1).length = 8 := hRValid.1
  rcases ht with rfl | rfl
  · obtain ⟨_, bEnd, bioEnd, hInv⟩ := ambaBusCryptoInvoke_reachable c (by decide)
      (fun _ _ _ _ => ambaBusLoadTarget_sound .ed25519_1bio)
      (bytesToWords32 (vexEd25519Precompute seed msg).2.1)
      (bytesToWords32 (vexEd25519Precompute seed msg).2.1) [] [] b0 bio0
      hRValid (by omega) (by decide) (by decide) (feed_edBase_eq _) hClean0
      (bioCryptoCleanBaseFor_of_cleanBase _ hBase)
    exact ⟨_, bEnd, bioEnd, .oneBio hInv⟩
  · obtain ⟨_, bEnd, bioEnd, hInv⟩ := ambaBusCryptoInvoke_reachable c (by decide)
      (fun _ _ _ _ => ambaBusLoadTarget_sound .ed25519_3bio)
      (bytesToWords32 (vexEd25519Precompute seed msg).2.1)
      (bytesToWords32 (vexEd25519Precompute seed msg).2.1) [] [] b0 bio0
      hRValid (by omega) (by decide) (by decide) (feed_edBase_eq _) hClean0
      (bioCryptoCleanBaseFor_of_cleanBase _ hBase)
    exact ⟨_, bEnd, bioEnd, .threeBio hInv⟩

/-- Constructive reachability of `VexEd25519Call` for `ed25519_4bio` (Phase A `[r]B` on 4 BIO
cores + Phase B `ed25519_4core_scalar_s` on core 0). Core 0 may trap on `c.unimp` at Phase-A
completion because `SFR_CTRL := 0x11` resets Core 0; only sibling cores `cid ≠ 0` need
`trapped = false`. -/
theorem vex_ed25519_4bio_call_reachable
    (c : BioSystemCryptoContract .ed25519_4bio)
    (hEd4SiblingsUntrapped : ∀ bio, c.1.Done bio →
      ∀ cid : CoreId, cid ≠ 0 → (bio.cores.get cid).trapped = false)
    (seed msg : List UInt8) (dstAddr : BitVec 32)
    (sram0 : VexMainSram) (b0 : AmbaBusState) (bio0 : BioSystem)
    (hInit : b0.Init) (hBase : BioCryptoCleanBase bio0) :
    ∃ sramEnd bEnd bioEnd,
      VexEd25519Call .ed25519_4bio c seed msg dstAddr sram0 b0 bio0 sramEnd bEnd bioEnd := by
  rcases c with ⟨cA, cB⟩
  have hClean0 := cleanBusState_of_init hInit
  have hRValid := vexEd25519Precompute_r_valid seed msg
  have hRLen : (bytesToWords32 (vexEd25519Precompute seed msg).2.1).length = 8 := hRValid.1
  have hALen : (bytesToWords32 (vexEd25519Precompute seed msg).2.2).length = 8 := by
    rw [bytesToWords32_length, vexEd25519Precompute_a_len]
  obtain ⟨_, bMid, bioMid, hInvA⟩ := ambaBusCryptoInvoke_reachable cA (by decide)
    (fun _ _ _ _ => ambaBusLoadTarget_sound .ed25519_4bio)
    (bytesToWords32 (vexEd25519Precompute seed msg).2.1)
    (bytesToWords32 (vexEd25519Precompute seed msg).2.1) [] [] b0 bio0
    hRValid (by omega) (by decide) (by decide) (feed_edBase_eq _) hClean0
    (bioCryptoCleanBaseFor_of_cleanBase _ hBase)
  obtain ⟨⟨hCMid, _, _, _, hFeMid⟩, bioDone, hDone, hCoMid⟩ := ambaBusCryptoInvoke_sound_ext cA
    (by decide) (fun _ _ _ _ => ambaBusLoadTarget_sound .ed25519_4bio)
    hRValid (by omega) (by decide) (by decide) (feed_edBase_eq _) hClean0
    (bioCryptoCleanBaseFor_of_cleanBase _ hBase) hInvA
  have hMidSib : ∀ cid : CoreId, cid ≠ 0 → (bioMid.cores.get cid).trapped = false :=
    fun cid hne => by
      rw [hCoMid]
      exact hEd4SiblingsUntrapped bioDone hDone cid hne
  let rPtW := edScalarmultBaseSpecWords (bytesToWords32 (vexEd25519Precompute seed msg).2.1)
  let hBytes := Ed25519.edScalarReduceBytes
    (sha512 (words32ToBytes rPtW ++
      Ed25519.edDerivePubkeySpec (vexEd25519Precompute seed msg).1 ++ msg))
  have hBValid := vexEd25519_phaseB_valid seed msg
    (sha512 (words32ToBytes rPtW ++
      Ed25519.edDerivePubkeySpec (vexEd25519Precompute seed msg).1 ++ msg))
  have hHLen : (bytesToWords32 hBytes).length = 8 := hBValid.2.1
  obtain ⟨_, bEnd, bioEnd, hInvB⟩ := ambaBusCryptoInvoke_reachable cB (by decide)
    (fun _ _ _ _ => ambaBusLoadPhaseB_sound)
    (bytesToWords32 (vexEd25519Precompute seed msg).2.1,
     bytesToWords32 hBytes,
     bytesToWords32 (vexEd25519Precompute seed msg).2.2)
    (bytesToWords32 (vexEd25519Precompute seed msg).2.1)
    (bytesToWords32 hBytes)
    (bytesToWords32 (vexEd25519Precompute seed msg).2.2)
    bMid bioMid hBValid (by omega) (by omega) (by omega)
    (feed_edScalarS_eq _ _ _) hCMid (phaseB_cleanBase_of_siblings hFeMid hMidSib)
  exact ⟨_, bEnd, bioEnd, .fourBio hInvA hMidSib hInvB⟩

/-! ## 6. Concrete Landed `Ed25519_3Bio` & `Ed25519_4Bio` Vex-Driver Wiring -/

/-- Concrete Vex-side Ed25519 signing driver call over conservative `AmbaBusStep` backed directly
by landed `Ed25519_3Bio.ed25519_3bio_contract` (ZERO abstract contract parameter). -/
inductive VexEd25519_3BioCall (seed msg : List UInt8) (dstAddr : BitVec 32)
    (sram0 : VexMainSram) (b0 : AmbaBusState) (bio0 : BioSystem)
    (sramEnd : VexMainSram) (bEnd : AmbaBusState) (bioEnd : BioSystem) : Prop where
  | mk (rPtWords cycWords : List (BitVec 32))
      (hPhaseA : AmbaBusCryptoInvoke BioCryptoTarget.ed25519_3bio.coreMask
        (targetImemWriteList .ed25519_3bio)
        (bytesToWords32 (vexEd25519Precompute seed msg).2.1) [] []
        Ed25519_3Bio.ed25519_3bio_contract.Done rPtWords cycWords (b0, bio0) (bEnd, bioEnd))
      (hSram : sramEnd = writeWordsToSram sram0 dstAddr (vexEd25519OutWords seed msg rPtWords)) :
      VexEd25519_3BioCall seed msg dstAddr sram0 b0 bio0 sramEnd bEnd bioEnd

/-- Concrete Vex-side 4-BIO Ed25519 signing driver call over conservative `AmbaBusStep` backed
directly by landed `Ed25519_4Bio` (`Core4Done`, Phase A `[r]B` with automatic sibling-trap
discharge via `ed4Kahn_aux_cores_untrapped`) + Phase B `cB : BioSystemEdScalarSContract`. -/
inductive VexEd25519_4BioCall (cB : BioSystemEdScalarSContract)
    (seed msg : List UInt8) (dstAddr : BitVec 32)
    (sram0 : VexMainSram) (b0 : AmbaBusState) (bio0 : BioSystem)
    (sramEnd : VexMainSram) (bEnd : AmbaBusState) (bioEnd : BioSystem) : Prop where
  | mk {bMid : AmbaBusState} {bioMid : BioSystem}
      (rPtWords cycA sWords cycB : List (BitVec 32))
      (hPhaseA : AmbaBusCryptoInvoke BioCryptoTarget.ed25519_4bio.coreMask
        (targetImemWriteList .ed25519_4bio)
        (bytesToWords32 (vexEd25519Precompute seed msg).2.1) [] []
        Ed25519_4Bio.Core4Done rPtWords cycA (b0, bio0) (bMid, bioMid))
      (hPhaseB :
        let pre := vexEd25519Precompute seed msg
        let hBytes := Ed25519.edScalarReduceBytes
          (sha512 (words32ToBytes rPtWords ++ Ed25519.edDerivePubkeySpec pre.1 ++ msg))
        AmbaBusCryptoInvoke phaseBCoreMask phaseBImemWriteList
          (bytesToWords32 pre.2.1) (bytesToWords32 hBytes) (bytesToWords32 pre.2.2)
          cB.Done sWords cycB (bMid, bioMid) (bEnd, bioEnd))
      (hSram : sramEnd = writeWordsToSram sram0 dstAddr (rPtWords ++ sWords)) :
      VexEd25519_4BioCall cB seed msg dstAddr sram0 b0 bio0 sramEnd bEnd bioEnd

private theorem ed25519_4bio_feedEdBase_trace_safe
    {rW : List (BitVec 32)} {bio0 bio' : BioSystem} {evs : List BioEvent}
    (hr : rW.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .ed25519_4bio) bio0)
    (hEvs : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev)
    (hSteps : BioSystemSteps evs (feedEdBaseInputs rW bio0) bio') :
    Ed25519_4Bio.Ed4KahnInv Ed25519_4Bio.ed4KahnSpec rW bio' ∧
    Ed25519_4Bio.Ed4ImemsLoaded bio'.shared.imems := by
  have hInv : Ed25519_4Bio.Ed4KahnInv Ed25519_4Bio.ed4KahnSpec rW bio' := by
    have hGo : ∀ {es s0 s1}, BioSystemSteps es s0 s1 →
        (∀ ev ∈ es, IsCryptoEnvBioEvent ev) →
        Ed25519_4Bio.Ed4KahnInv Ed25519_4Bio.ed4KahnSpec rW s0 →
        Ed25519_4Bio.Ed4KahnInv Ed25519_4Bio.ed4KahnSpec rW s1 := by
      intro es s0 s1 hs
      induction hs with
      | nil _ => exact fun _ h0 => h0
      | cons hst _ ih =>
        intro hes h0
        exact ih (fun e he => hes e (List.mem_cons_of_mem _ he))
          (hst ▸ Ed25519_4Bio.ed4Kahn_step_preserves Ed25519_4Bio.ed4KahnSpec rW _ _ h0
            (hes _ (List.mem_cons_self ..)))
    exact hGo hSteps hEvs ⟨_, Ed25519_4Bio.ed25519_4bio_feedEdBase_at0 rW bio0 hr hR⟩
  exact ⟨hInv, Ed25519_4Bio.ed4Kahn_imem_preserved Ed25519_4Bio.ed4KahnSpec rW bio' hInv⟩

/-- **Concrete Vex-Perspective `Ed25519_3Bio` Safety & Reachability:**
Instantiates `VexCryptoDriver` directly onto landed `Ed25519_3Bio.ed25519_3bio_contract` with
ZERO abstract contract hypothesis. -/
theorem vex_ed25519_3bio_call_safe_and_reachable
    (seed msg : List UInt8) (dstAddr : BitVec 32) (hDst : InVexMainSram dstAddr 16)
    (sram0 : VexMainSram) (b0 : AmbaBusState) (bio0 : BioSystem)
    (hInit : b0.Init) (hBase : BioCryptoCleanBase bio0) :
    (∀ sramEnd bEnd bioEnd,
      VexEd25519_3BioCall seed msg dstAddr sram0 b0 bio0 sramEnd bEnd bioEnd →
      words32ToBytes (readWordsFromSram sramEnd dstAddr 16) = ed25519SignRef seed msg ∧
      (∀ a, OutsideWordRange dstAddr 16 a → sramEnd a = sram0 a) ∧
      CleanBusState bEnd) ∧
    (∃ sramEnd bEnd bioEnd,
      VexEd25519_3BioCall seed msg dstAddr sram0 b0 bio0 sramEnd bEnd bioEnd) := by
  let c := Ed25519_3Bio.ed25519_3bio_contract
  let pre := vexEd25519Precompute seed msg
  have hClean0 := cleanBusState_of_init hInit
  have hRLen : (bytesToWords32 pre.2.1).length = 8 := (vexEd25519Precompute_r_valid seed msg).1
  constructor
  · intro sramEnd bEnd bioEnd hCall
    rcases hCall with ⟨rPtW, _, hPhaseA, rfl⟩
    obtain ⟨⟨hCE, hRPtEq, _, _, _⟩, _⟩ := ambaBusCryptoInvoke_sound_ext_core c.Inv c.Done
      (fun hI hR hE hS =>
        let h := c.trace_safe hI hR hE hS
        ⟨h.1, h.2.1⟩)
      c.done_exact_output (by decide)
      (fun _ _ _ _ => ambaBusLoadTarget_sound .ed25519_3bio) hRLen (by omega) (by decide)
      (by decide) (feed_edBase_eq _) hClean0 (bioCryptoCleanBaseFor_of_cleanBase _ hBase) hPhaseA
    have hOk := ed25519_sram_write_ok seed msg dstAddr hDst sram0 rPtW _ hRPtEq
      (words32ToBytes_bytesToWords32 _ (by rw [edScalarMulAddBytes_length]))
      (by rw [bytesToWords32_length, edScalarMulAddBytes_length])
    exact ⟨hOk.1, hOk.2, hCE⟩
  · obtain ⟨cycW, bEnd, bioEnd, hInv⟩ := ambaBusCryptoInvoke_reachable_core c.Done
      (fun r _ _ _ => edScalarmultBaseSpecWords_length r) c.reaches_done (by decide)
      (fun _ _ _ _ => ambaBusLoadTarget_sound .ed25519_3bio) (bytesToWords32 pre.2.1)
      (bytesToWords32 pre.2.1) [] [] b0 bio0 hRLen (by omega) (by decide) (by decide)
      (feed_edBase_eq _) hClean0 (bioCryptoCleanBaseFor_of_cleanBase _ hBase)
    exact ⟨_, bEnd, bioEnd, .mk _ cycW hInv rfl⟩

private theorem ed4_phaseA_sound_ext {seed msg : List UInt8} {rPtW cycA : List (BitVec 32)}
    {b0 bMid : AmbaBusState} {bio0 bioMid : BioSystem}
    (hClean0 : CleanBusState b0) (hBase : BioCryptoCleanBase bio0)
    (hPhaseA : AmbaBusCryptoInvoke BioCryptoTarget.ed25519_4bio.coreMask
      (targetImemWriteList .ed25519_4bio)
      (bytesToWords32 (vexEd25519Precompute seed msg).2.1) [] []
      Ed25519_4Bio.Core4Done rPtW cycA (b0, bio0) (bMid, bioMid)) :
    CleanBusState bMid ∧
    rPtW = edScalarmultBaseSpecWords (bytesToWords32 (vexEd25519Precompute seed msg).2.1) ∧
    bioMid.shared.fifoEvents = {} ∧
    (∀ cid : CoreId, cid ≠ 0 → (bioMid.cores.get cid).trapped = false) := by
  have hRLen : (bytesToWords32 (vexEd25519Precompute seed msg).2.1).length = 8 :=
    (vexEd25519Precompute_r_valid seed msg).1
  obtain ⟨⟨hCMid, hRPtEq, _, _, hFeMid⟩, bioDone, hInvDone, _, hCoMid⟩ :=
    ambaBusCryptoInvoke_sound_ext_core
      (Ed25519_4Bio.Ed4KahnInv Ed25519_4Bio.ed4KahnSpec) Ed25519_4Bio.Core4Done
      ed25519_4bio_feedEdBase_trace_safe
      (Ed25519_4Bio.ed4Kahn_done_exact_output Ed25519_4Bio.ed4KahnSpec)
      (by decide) (fun _ _ _ _ => ambaBusLoadTarget_sound .ed25519_4bio)
      hRLen (by omega) (by decide) (by decide) (feed_edBase_eq _) hClean0
      (bioCryptoCleanBaseFor_of_cleanBase _ hBase) hPhaseA
  exact ⟨hCMid, hRPtEq, hFeMid, fun cid hne => hCoMid.symm ▸
    Ed25519_4Bio.ed4Kahn_aux_cores_untrapped Ed25519_4Bio.ed4KahnSpec _ bioDone hInvDone cid hne⟩

/-- **Concrete Vex-Perspective `Ed25519_4Bio` Safety & Reachability (Zero Sibling Assumption):**
Instantiates `VexCryptoDriver` directly onto landed `Ed25519_4Bio` (Phase A `[r]B`, discharging
sibling trap-freedom via `ed4Kahn_aux_cores_untrapped`) + Phase B `cB`. -/
theorem vex_ed25519_4bio_concrete_safe_and_reachable
    (cB : BioSystemEdScalarSContract)
    (seed msg : List UInt8) (dstAddr : BitVec 32) (hDst : InVexMainSram dstAddr 16)
    (sram0 : VexMainSram) (b0 : AmbaBusState) (bio0 : BioSystem)
    (hInit : b0.Init) (hBase : BioCryptoCleanBase bio0) :
    (∀ sramEnd bEnd bioEnd,
      VexEd25519_4BioCall cB seed msg dstAddr sram0 b0 bio0 sramEnd bEnd bioEnd →
      words32ToBytes (readWordsFromSram sramEnd dstAddr 16) = ed25519SignRef seed msg ∧
      (∀ a, OutsideWordRange dstAddr 16 a → sramEnd a = sram0 a) ∧
      CleanBusState bEnd) ∧
    (∃ sramEnd bEnd bioEnd,
      VexEd25519_4BioCall cB seed msg dstAddr sram0 b0 bio0 sramEnd bEnd bioEnd) := by
  let pre := vexEd25519Precompute seed msg
  have hClean0 := cleanBusState_of_init hInit
  have hRLen : (bytesToWords32 pre.2.1).length = 8 := (vexEd25519Precompute_r_valid seed msg).1
  have hALen : (bytesToWords32 pre.2.2).length = 8 := by
    rw [bytesToWords32_length, vexEd25519Precompute_a_len]
  constructor
  · intro sramEnd bEnd bioEnd hCall
    cases hCall with
    | @mk bMid bioMid rPtW _ sW _ hPhaseA hPhaseB hSram =>
    subst hSram
    obtain ⟨hCMid, hRPtEq, hFeMid, hMidSib⟩ := ed4_phaseA_sound_ext hClean0 hBase hPhaseA
    let hBytes := Ed25519.edScalarReduceBytes
      (sha512 (words32ToBytes rPtW ++ Ed25519.edDerivePubkeySpec pre.1 ++ msg))
    have hBValid := vexEd25519_phaseB_valid seed msg
      (sha512 (words32ToBytes rPtW ++ Ed25519.edDerivePubkeySpec pre.1 ++ msg))
    have hHLen : (bytesToWords32 hBytes).length = 8 := hBValid.2.1
    obtain ⟨hCE, hSEq, _, _, _⟩ :=
      ambaBusCryptoInvoke_sound cB (by decide) (fun _ _ _ _ => ambaBusLoadPhaseB_sound)
        (inp := (bytesToWords32 pre.2.1, bytesToWords32 hBytes, bytesToWords32 pre.2.2))
        hBValid (by omega) (by omega) (by omega) (feed_edScalarS_eq _ _ _)
        hCMid (phaseB_cleanBase_of_siblings hFeMid hMidSib) hPhaseB
    have hOk := ed25519_sram_write_ok seed msg dstAddr hDst sram0 rPtW sW hRPtEq
      (by
        rw [hSEq, words32ToBytes_edScalarMulAddSpecWords,
          words32ToBytes_bytesToWords32 _ (by rw [edScalarReduceBytes_length]),
          words32ToBytes_bytesToWords32 _ (by rw [vexEd25519Precompute_a_len]),
          words32ToBytes_bytesToWords32 _ (by rw [vexEd25519Precompute_r_len])])
      (hSEq ▸ edScalarMulAddSpecWords_length _ _ _)
    exact ⟨hOk.1, hOk.2, hCE⟩
  · obtain ⟨cycA, bMid, bioMid, hInvA⟩ := ambaBusCryptoInvoke_reachable_core
      Ed25519_4Bio.Core4Done (fun r _ _ _ => edScalarmultBaseSpecWords_length r)
      (fun r bio4 hr hR4 =>
        let ⟨es, bd, hEs, hSt, hDn, _, hF2, hF3⟩ :=
          Ed25519_4Bio.ed25519_4bio_feedEdBase_reaches_done r bio4 hr hR4
        ⟨es, bd, hEs, hSt, hDn, hF2, hF3⟩)
      (by decide) (fun _ _ _ _ => ambaBusLoadTarget_sound .ed25519_4bio)
      (bytesToWords32 pre.2.1) (bytesToWords32 pre.2.1) [] [] b0 bio0
      hRLen (by omega) (by decide) (by decide) (feed_edBase_eq _) hClean0
      (bioCryptoCleanBaseFor_of_cleanBase _ hBase)
    obtain ⟨hCMid, _, hFeMid, hMidSib⟩ := ed4_phaseA_sound_ext hClean0 hBase hInvA
    let rPtW := edScalarmultBaseSpecWords (bytesToWords32 pre.2.1)
    let hBytes := Ed25519.edScalarReduceBytes
      (sha512 (words32ToBytes rPtW ++ Ed25519.edDerivePubkeySpec pre.1 ++ msg))
    have hBValid := vexEd25519_phaseB_valid seed msg
      (sha512 (words32ToBytes rPtW ++ Ed25519.edDerivePubkeySpec pre.1 ++ msg))
    have hHLen : (bytesToWords32 hBytes).length = 8 := hBValid.2.1
    obtain ⟨cycB, bEnd, bioEnd, hInvB⟩ := ambaBusCryptoInvoke_reachable cB (by decide)
      (fun _ _ _ _ => ambaBusLoadPhaseB_sound)
      (bytesToWords32 pre.2.1, bytesToWords32 hBytes, bytesToWords32 pre.2.2)
      (bytesToWords32 pre.2.1) (bytesToWords32 hBytes) (bytesToWords32 pre.2.2)
      bMid bioMid hBValid (by omega) (by omega) (by omega)
      (feed_edScalarS_eq _ _ _) hCMid (phaseB_cleanBase_of_siblings hFeMid hMidSib)
    exact ⟨_, bEnd, bioEnd, .mk _ cycA _ cycB hInvA hInvB rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
