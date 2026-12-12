/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DbusAxi
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Baochip1xCorrectnessSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
import LeanQbe.T.Examples.Quartz.Elab.Notation
meta import LeanQbe.T.Examples.Quartz.Elab.Notation

public section

/-!
# Baochip-1x External Two-Port Bus Automaton & M2-Aperture Transparency
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.BusModel`)

100% Kraken-free (`0` `Kraken.*` imports, `<= std3`, `0` `sorry`, `0` `native_decide`,
`0` `bv_decide`, `0` warnings) physical memory, DbusAxi write-buffer abstraction,
two-port Moore-automaton external bus environment, M2 crossbar routing transparency,
and silicon pin/state-entry predicates for Baochip-1x:

1. **Physical Memory & Disjoint-Region Predicates (`InM2Aperture`, `PhysMemHasBytes`,
   `PhysMemHasWords32`, `RegionsDisjoint32`, `RaOutside32`):**
   Pure byte-addressed `PhysMem := BitVec 32 → BitVec 8` predicates, 64-bit little-endian
   `PhysMem.readWord64`, word-alignment helpers, and non-overlapping code/data/stack bounds.
2. **DbusAxi Pending Write-Buffer Abstraction (`applyPendingDbusWrites`):**
   Pure function applying buffered write commands in `DbusAxi.DbusAxiState` (`s2m` then `m2s`,
   via `PhysMem.writeMasked32`), with `applyPendingDbusWrites_idle` and
   `applyPendingDbusWrites_preserves_disjoint`.
3. **Two-Port Moore-Automaton Bus Environment (`Bao1xBusEnvState`, `Bao1xBusEnvStep`):**
   - Port E1 (IBus ROM): deterministic 4-beat 64-bit line-refill automaton over `codeMem`.
   - Port E2 (DBus / M2 RAM): deterministic AXI4 read/write automaton over `extMem` supporting
     both simultaneous `AW+W` (Core `DbusAxi`) and decoupled `AW`/`W` + burst `AR` (Crossbar M2).
   - Totality (`Bao1xBusEnvStep.exists_next`), determinism, and pin-feed helpers
     (`feedCoreBusEnv`, `feedChipBusEnv`, `busCmdOfSiliconOut_projSiliconOut`).
4. **M2 Crossbar Routing Transparency (on live `AddrMap` & `AxiFabric`):**
   - `m2Aperture_not_io`: `pa ∈ [0x6000_0000, 0x8000_0000) → AddrMap.isIoRange pa = 0#1`.
   - `m2Aperture_routes_m2`: `AddrMap.decodeCrossbarAperture pa[31:28] = (1#1, AxiAperture.m2.toQ)`.
   - `stepCrossbarAddrRouter_m2_accepts`: live `AxiFabric.stepCrossbarAddrRouter` routes M2 hits
     to `AxiAperture.m2` with `mDecerr = 0#1`.
5. **Kraken-Free Pin & Entry Predicates (`Bao1xCleanPinSchedule`, `siliconAbsPc`,
   `siliconAbsReg`):**
   Clean external pin schedule (`rst = 0`, quiescent JTAG, zero IRQs, `ClockTicks5.allActive`,
   `SiliconFunctionalPins`) and bijective `11,548`-FF silicon PC/register projections via
   `unpackSiliconState` / `unapplyRMap`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiFabric
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.DbusAxi
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Rv32IsaSpec
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.CoreBridge
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xChipRams18
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.CorrectnessSpec

/-! ## 1. Physical Memory, Alignment & Disjoint-Region Predicates -/

/-- Round a 32-bit physical address down to its containing 4-byte-aligned word address. -/
@[expose] def wordAlign32 (a : BitVec 32) : BitVec 32 :=
  a &&& 0xfffffffc#32

private theorem mask_fffffc_testBit :
    ∀ j : Fin 32, (0xfffffffc : Nat).testBit j.val = decide (2 ≤ j.val) := by
  decide

private theorem nat_testBit_mul4_div4 (n i : Nat) :
    (4 * (n / 4)).testBit i = (n.testBit i && decide (2 ≤ i)) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hi : 2 ≤ i
  · have hpow : 2 ^ i = 4 * 2 ^ (i - 2) := by
      have h1 : 2 ^ (2 + (i - 2)) = 2 ^ 2 * 2 ^ (i - 2) := Nat.pow_add 2 2 (i - 2)
      rw [show 2 + (i - 2) = i by omega] at h1
      exact h1
    have hdiv : 4 * (n / 4) / 2 ^ i = n / 2 ^ i := by
      rw [hpow, Nat.mul_div_mul_left _ _ (by decide : 0 < 4), Nat.div_div_eq_div_mul]
    simp [hi, hdiv]
  · have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · have hmod : (4 * (n / 4)) % 2 = 0 := by omega
      simp [hmod]
    · have hmod : (4 * (n / 4) / 2) % 2 = 0 := by omega
      simp [hmod]

private theorem wordAlign32_eq_ofNat (a : BitVec 32) :
    wordAlign32 a = BitVec.ofNat 32 (4 * (a.toNat / 4)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmask := mask_fffffc_testBit ⟨i, hi⟩
  simp only [wordAlign32, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, nat_testBit_mul4_div4]
  rw [hmask]
  rfl

theorem wordAlign32_toNat (a : BitVec 32) :
    (wordAlign32 a).toNat = 4 * (a.toNat / 4) := by
  rw [wordAlign32_eq_ofNat, BitVec.toNat_ofNat]
  have ha := a.isLt
  omega

private theorem wordAlign32_le (a : BitVec 32) :
    (wordAlign32 a).toNat ≤ a.toNat := by
  rw [wordAlign32_toNat]
  omega

theorem wordAlign32_of_aligned (a : BitVec 32) (h : a.toNat % 4 = 0) :
    wordAlign32 a = a := by
  apply BitVec.eq_of_toNat_eq
  rw [wordAlign32_toNat]
  omega

private theorem wordAlign32_add_toNat (a : BitVec 32) {k : Nat} (hk : k < 4) :
    (wordAlign32 a + BitVec.ofNat 32 k).toNat = (wordAlign32 a).toNat + k := by
  have hwa : (wordAlign32 a).toNat = 4 * (a.toNat / 4) := wordAlign32_toNat a
  have ha := a.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Single 32-bit physical address lies inside Baochip-1x's M2 external RAM aperture
`[0x6000_0000, 0x8000_0000)`. -/
@[expose] def InM2Addr (pa : BitVec 32) : Prop :=
  0x6000_0000 ≤ pa.toNat ∧ pa.toNat < 0x8000_0000

/-- Contiguous region `[base, base + len)` lies entirely within Baochip-1x's M2 aperture
`[0x6000_0000, 0x8000_0000)`. Automatically prevents 32-bit wraparound and ensures non-IO
cacheable PMA and crossbar M2 routing. -/
@[expose] def InM2Aperture (base : BitVec 32) (len : Nat) : Prop :=
  0x6000_0000 ≤ base.toNat ∧ base.toNat + len ≤ 0x8000_0000

theorem InM2Aperture.no_wrap {base : BitVec 32} {len : Nat} (h : InM2Aperture base len) :
    base.toNat + len < 2 ^ 32 := by
  have := h.2
  omega

theorem InM2Aperture.offset_toNat {base : BitVec 32} {len : Nat} (h : InM2Aperture base len)
    {off : Nat} (hoff : off < len) :
    (base + BitVec.ofNat 32 off).toNat = base.toNat + off := by
  have hnw := h.no_wrap
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem InM2Aperture.offset_inM2 {base : BitVec 32} {len : Nat} (h : InM2Aperture base len)
    {off : Nat} (hoff : off < len) :
    InM2Addr (base + BitVec.ofNat 32 off) := by
  have hLo := h.1
  have hHi := h.2
  rw [InM2Addr, h.offset_toNat hoff]
  exact ⟨by omega, by omega⟩

theorem InM2Aperture.sub {base : BitVec 32} {len off subLen : Nat}
    (h : InM2Aperture base len) (hsub : off + subLen ≤ len) :
    InM2Aperture (base + BitVec.ofNat 32 off) subLen := by
  have hLo := h.1
  have hHi := h.2
  have hnw := h.no_wrap
  have hoff : (base + BitVec.ofNat 32 off).toNat = base.toNat + off := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [InM2Aperture, hoff]
  exact ⟨by omega, by omega⟩

private theorem InM2Addr.wordAlign_inM2 {pa : BitVec 32} (h : InM2Addr pa) :
    InM2Addr (wordAlign32 pa) := by
  rcases h with ⟨hLo, hHi⟩
  rw [InM2Addr, wordAlign32_toNat]
  exact ⟨by omega, by omega⟩

private theorem InM2Addr.wordAlign_add_inM2 {pa : BitVec 32} (h : InM2Addr pa)
    {k : Nat} (hk : k < 4) :
    InM2Addr (wordAlign32 pa + BitVec.ofNat 32 k) := by
  rcases h with ⟨hLo, hHi⟩
  rw [InM2Addr, wordAlign32_add_toNat pa hk, wordAlign32_toNat]
  exact ⟨by omega, by omega⟩

/-- Little-endian 64-bit doubleword read from byte-addressed `PhysMem` (matching `ICache`'s
`winBank[31:0]` = low word at `addr`, `winBank[63:32]` = high word at `addr + 4`). -/
@[expose] def readWord64 (mem : PhysMem) (addr : BitVec 32) : BitVec 64 :=
  mem.readWord32 (addr + 4#32) ++ mem.readWord32 addr

private theorem readWord64_lo32 (mem : PhysMem) (addr : BitVec 32) :
    (readWord64 mem addr).extractLsb' 0 32 = mem.readWord32 addr := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [readWord64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    hi, decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]

private theorem readWord64_hi32 (mem : PhysMem) (addr : BitVec 32) :
    (readWord64 mem addr).extractLsb' 32 32 = mem.readWord32 (addr + 4#32) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hge : ¬(32 + i < 32) := by omega
  simp only [readWord64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    hi, decide_true, Bool.true_and, hge, ↓reduceIte, Nat.add_sub_cancel_left]

theorem readWord32_congr {mem₁ mem₂ : PhysMem} {addr : BitVec 32}
    (h : ∀ k < 4, mem₁ (addr + BitVec.ofNat 32 k) = mem₂ (addr + BitVec.ofNat 32 k)) :
    mem₁.readWord32 addr = mem₂.readWord32 addr := by
  unfold PhysMem.readWord32
  have h0 : mem₁ addr = mem₂ addr := by simpa using h 0 (by decide)
  have h1 : mem₁ (addr + 1#32) = mem₂ (addr + 1#32) := h 1 (by decide)
  have h2 : mem₁ (addr + 2#32) = mem₂ (addr + 2#32) := h 2 (by decide)
  have h3 : mem₁ (addr + 3#32) = mem₂ (addr + 3#32) := h 3 (by decide)
  rw [h0, h1, h2, h3]

private theorem readWord64_congr {mem₁ mem₂ : PhysMem} {addr : BitVec 32}
    (h : ∀ k < 8, mem₁ (addr + BitVec.ofNat 32 k) = mem₂ (addr + BitVec.ofNat 32 k)) :
    readWord64 mem₁ addr = readWord64 mem₂ addr := by
  unfold readWord64
  congr 1
  · apply readWord32_congr
    intro k hk
    have hEq : addr + 4#32 + BitVec.ofNat 32 k = addr + BitVec.ofNat 32 (4 + k) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [hEq]
    exact h (4 + k) (by omega)
  · apply readWord32_congr
    intro k hk
    exact h k (by omega)

/-- Physical memory `mem` contains exact byte sequence `bs` starting at `base`. -/
@[expose] def PhysMemHasBytes (mem : PhysMem) (base : BitVec 32) (bs : ByteArray) : Prop :=
  ∀ (i : Nat) (hi : i < bs.size), mem (base + BitVec.ofNat 32 i) = bs[i].toBitVec

/-- Physical memory `mem` contains exact 32-bit little-endian word list `xs` starting at `base`. -/
@[expose] def PhysMemHasWords32 (mem : PhysMem) (base : BitVec 32) (xs : List (BitVec 32)) : Prop :=
  ∀ (i : Nat) (hi : i < xs.length), mem.readWord32 (base + BitVec.ofNat 32 (4 * i)) = xs[i]

theorem PhysMemHasBytes.congr {mem₁ mem₂ : PhysMem} {base : BitVec 32} {bs : ByteArray}
    (h : ∀ i < bs.size, mem₁ (base + BitVec.ofNat 32 i) = mem₂ (base + BitVec.ofNat 32 i)) :
    PhysMemHasBytes mem₁ base bs ↔ PhysMemHasBytes mem₂ base bs := by
  constructor <;> intro hm i hi
  · rw [← h i hi]; exact hm i hi
  · rw [h i hi]; exact hm i hi

theorem PhysMemHasWords32.congr {mem₁ mem₂ : PhysMem} {base : BitVec 32} {xs : List (BitVec 32)}
    (h : ∀ off < 4 * xs.length,
      mem₁ (base + BitVec.ofNat 32 off) = mem₂ (base + BitVec.ofNat 32 off)) :
    PhysMemHasWords32 mem₁ base xs ↔ PhysMemHasWords32 mem₂ base xs := by
  have hWord : ∀ i (hi : i < xs.length),
      mem₁.readWord32 (base + BitVec.ofNat 32 (4 * i)) =
      mem₂.readWord32 (base + BitVec.ofNat 32 (4 * i)) := by
    intro i hi
    apply readWord32_congr
    intro k hk
    have hEq : base + BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 k =
        base + BitVec.ofNat 32 (4 * i + k) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [hEq]
    exact h (4 * i + k) (by omega)
  constructor <;> intro hm i hi
  · rw [← hWord i hi]; exact hm i hi
  · rw [hWord i hi]; exact hm i hi

/-- Membership of 32-bit address `a` in half-open byte interval `[base, base + len)`. -/
@[expose] def AddrInRange (base : BitVec 32) (len : Nat) (a : BitVec 32) : Prop :=
  base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len

/-- Non-overlapping half-open byte intervals `[b1, b1 + l1)` and `[b2, b2 + l2)`. -/
@[expose] def RangesDisjoint (b1 : BitVec 32) (l1 : Nat) (b2 : BitVec 32) (l2 : Nat) : Prop :=
  b1.toNat + l1 ≤ b2.toNat ∨ b2.toNat + l2 ≤ b1.toNat

theorem RangesDisjoint.symm {b1 : BitVec 32} {l1 : Nat} {b2 : BitVec 32} {l2 : Nat}
    (h : RangesDisjoint b1 l1 b2 l2) : RangesDisjoint b2 l2 b1 l1 :=
  Or.symm h

private theorem RangesDisjoint.not_both_in {b1 : BitVec 32} {l1 : Nat} {b2 : BitVec 32} {l2 : Nat}
    {a : BitVec 32} (hd : RangesDisjoint b1 l1 b2 l2) (h1 : AddrInRange b1 l1 a) :
    ¬AddrInRange b2 l2 a := by
  intro h2
  rcases h1 with ⟨h1Lo, h1Hi⟩
  rcases h2 with ⟨h2Lo, h2Hi⟩
  rcases hd with h12 | h21 <;> omega

/-- Explicit non-overlapping, alignment, `InM2Aperture`, and no-wrap memory layout for
code `[baseAddr, baseAddr + codeLen)`, data array `[arrPtr, arrPtr + arrLen)`, and
downward-growing stack `[sp0 - stackBound, sp0)`. -/
private structure RegionsDisjoint32
    (baseAddr : BitVec 32) (codeLen : Nat)
    (arrPtr : BitVec 32) (arrLen : Nat)
    (sp0 : BitVec 32) (stackBound : Nat) : Prop where
  codeInM2          : InM2Aperture baseAddr codeLen
  arrInM2           : InM2Aperture arrPtr arrLen
  stackBoundLe      : stackBound ≤ sp0.toNat
  stackInM2         : InM2Aperture (sp0 - BitVec.ofNat 32 stackBound) stackBound
  codeAligned       : baseAddr.toNat % 4 = 0
  arrAligned        : arrPtr.toNat % 4 = 0
  spAligned         : sp0.toNat % 16 = 0
  codeArrDisjoint   : RangesDisjoint baseAddr codeLen arrPtr arrLen
  codeStackDisjoint : RangesDisjoint baseAddr codeLen (sp0 - BitVec.ofNat 32 stackBound) stackBound
  arrStackDisjoint  : RangesDisjoint arrPtr arrLen (sp0 - BitVec.ofNat 32 stackBound) stackBound

private theorem RegionsDisjoint32.stackBase_toNat
    {baseAddr arrPtr sp0 : BitVec 32} {codeLen arrLen stackBound : Nat}
    (h : RegionsDisjoint32 baseAddr codeLen arrPtr arrLen sp0 stackBound) :
    (sp0 - BitVec.ofNat 32 stackBound).toNat = sp0.toNat - stackBound := by
  have hle := h.stackBoundLe
  have hsp := sp0.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem RegionsDisjoint32.sp0_le_m2End
    {baseAddr arrPtr sp0 : BitVec 32} {codeLen arrLen stackBound : Nat}
    (h : RegionsDisjoint32 baseAddr codeLen arrPtr arrLen sp0 stackBound) :
    sp0.toNat ≤ 0x8000_0000 := by
  have hst := h.stackInM2.2
  rw [h.stackBase_toNat] at hst
  have hle := h.stackBoundLe
  omega

/-- Return address `ra` lies strictly outside the mapped code image `[base, base + len)`. -/
@[expose] def RaOutside32 (base : BitVec 32) (len : Nat) (ra : BitVec 32) : Prop :=
  ra.toNat < base.toNat ∨ base.toNat + len ≤ ra.toNat

theorem RaOutside32.not_in_range {base : BitVec 32} {len : Nat} {ra : BitVec 32}
    (h : RaOutside32 base len ra) : ¬AddrInRange base len ra := by
  intro hin
  rcases hin with ⟨hLo, hHi⟩
  rcases h with hlt | hge <;> omega

private theorem RaOutside32.ne_offset {base : BitVec 32} {len : Nat} {ra : BitVec 32}
    (h : RaOutside32 base len ra) (hnw : base.toNat + len ≤ 2 ^ 32)
    {off : Nat} (hoff : off < len) :
    ra ≠ base + BitVec.ofNat 32 off := by
  intro heq
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  rcases h with hlt | hge <;> omega

/-! ## 2. DbusAxi Pending Write-Buffer Abstraction (`applyPendingDbusWrites`) -/

/-- Apply a single buffered `DbusAxi` command stage (`s2m` or `m2s`) to `mem`: if valid and
a write (`wr = 1#1`), update the containing 32-bit word via `PhysMem.writeMasked32`; otherwise
leave `mem` unchanged. -/
@[expose] def applyDbusCmdStage (stage : DbusAxi.DbusCmdStage.interp) (mem : PhysMem) : PhysMem :=
  if qget(stage.valid) == 1#1 && qget(stage.payload.wr) == 1#1 then
    mem.writeMasked32 (wordAlign32 qget(stage.payload.address))
      qget(stage.payload.data) qget(stage.payload.mask)
  else
    mem

/-- Logical external memory view including all buffered in-flight writes in `DbusAxiState`
(`s2m` oldest first, then `m2s` newest). -/
@[expose]
def applyPendingDbusWrites (st : DbusAxi.DbusAxiState.interp) (extMem : PhysMem) : PhysMem :=
  applyDbusCmdStage qget(st.m2s) (applyDbusCmdStage qget(st.s2m) extMem)

/-- When both `s2m` and `m2s` stages are idle (`valid = 0#1`), `applyPendingDbusWrites` is
the identity on `extMem`. -/
theorem applyPendingDbusWrites_idle (st : DbusAxi.DbusAxiState.interp) (extMem : PhysMem)
    (hS2m : qget(st.s2m.valid) = 0#1) (hM2s : qget(st.m2s.valid) = 0#1) :
    applyPendingDbusWrites st extMem = extMem := by
  unfold applyPendingDbusWrites applyDbusCmdStage
  change (if qget(st.m2s.valid) == 1#1 && qget(st.m2s.payload.wr) == 1#1 then _
    else if qget(st.s2m.valid) == 1#1 && qget(st.s2m.payload.wr) == 1#1 then _ else extMem) = extMem
  simp [hS2m, hM2s]

private theorem applyDbusCmdStage_invalid (stage : DbusAxi.DbusCmdStage.interp) (mem : PhysMem)
    (hInv : qget(stage.valid) = 0#1) :
    applyDbusCmdStage stage mem = mem := by
  unfold applyDbusCmdStage
  simp [hInv]

private theorem applyDbusCmdStage_read (stage : DbusAxi.DbusCmdStage.interp) (mem : PhysMem)
    (hRd : qget(stage.payload.wr) = 0#1) :
    applyDbusCmdStage stage mem = mem := by
  unfold applyDbusCmdStage
  simp [hRd]

private theorem PhysMem.writeByte_ne (mem : PhysMem) {addr a : BitVec 32} (val : BitVec 8)
    (hne : a ≠ addr) :
    mem.writeByte addr val a = mem a := by
  simp [PhysMem.writeByte, hne]

theorem PhysMem.writeMasked32_disjoint_byte (mem : PhysMem)
    {wordAddr data a : BitVec 32} {mask : BitVec 4}
    (hdisj : ∀ k < 4, mask.getLsbD k = true → a ≠ wordAddr + BitVec.ofNat 32 k) :
    mem.writeMasked32 wordAddr data mask a = mem a := by
  unfold PhysMem.writeMasked32
  have h3 : ∀ m : PhysMem,
      (if mask.getLsbD 3 then m.writeByte (wordAddr + 3#32) (data.extractLsb' 24 8) else m) a =
      m a := by
    intro m; split
    · rename_i hm; exact PhysMem.writeByte_ne m _ (hdisj 3 (by decide) hm)
    · rfl
  have h2 : ∀ m : PhysMem,
      (if mask.getLsbD 2 then m.writeByte (wordAddr + 2#32) (data.extractLsb' 16 8) else m) a =
      m a := by
    intro m; split
    · rename_i hm; exact PhysMem.writeByte_ne m _ (hdisj 2 (by decide) hm)
    · rfl
  have h1 : ∀ m : PhysMem,
      (if mask.getLsbD 1 then m.writeByte (wordAddr + 1#32) (data.extractLsb' 8 8) else m) a =
      m a := by
    intro m; split
    · rename_i hm; exact PhysMem.writeByte_ne m _ (hdisj 1 (by decide) hm)
    · rfl
  have h0 :
      (if mask.getLsbD 0 then mem.writeByte wordAddr (data.extractLsb' 0 8) else mem) a =
      mem a := by
    split
    · rename_i hm
      have hne := hdisj 0 (by decide) hm
      simp only [BitVec.add_zero] at hne
      exact PhysMem.writeByte_ne mem _ hne
    · rfl
  rw [h3, h2, h1, h0]

private theorem wordAlign32_lane_ne_of_outside_aligned
    {base addr : BitVec 32} {len i k : Nat}
    (hBaseAl : base.toNat % 4 = 0) (hLenAl : len % 4 = 0)
    (hNoWrap : base.toNat + len ≤ 2 ^ 32)
    (hOut : ¬AddrInRange base len addr)
    (hi : i < len) (hk : k < 4) :
    base + BitVec.ofNat 32 i ≠ wordAlign32 addr + BitVec.ofNat 32 k := by
  intro heq
  have hnat := congrArg BitVec.toNat heq
  rw [wordAlign32_add_toNat addr hk, wordAlign32_toNat] at hnat
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  have hOut' : addr.toNat < base.toNat ∨ base.toNat + len ≤ addr.toNat := by
    rcases Nat.lt_or_ge addr.toNat base.toNat with hlt | hge
    · exact Or.inl hlt
    · rcases Nat.lt_or_ge addr.toNat (base.toNat + len) with hlt2 | hge2
      · exact absurd ⟨hge, hlt2⟩ hOut
      · exact Or.inr hge2
  rcases hOut' with hlt | hge <;> omega

private theorem applyDbusCmdStage_preserves_bytes_of_lanes_disjoint
    (stage : DbusAxi.DbusCmdStage.interp) (mem : PhysMem)
    {base : BitVec 32} {bs : ByteArray}
    (hMem : PhysMemHasBytes mem base bs)
    (hDisj : qget(stage.valid) = 1#1 → qget(stage.payload.wr) = 1#1 →
      ∀ k < 4, qget(stage.payload.mask).getLsbD k = true →
      ∀ i < bs.size,
        base + BitVec.ofNat 32 i ≠ wordAlign32 qget(stage.payload.address) + BitVec.ofNat 32 k) :
    PhysMemHasBytes (applyDbusCmdStage stage mem) base bs := by
  unfold applyDbusCmdStage
  by_cases hAct : (qget(stage.valid) == 1#1 && qget(stage.payload.wr) == 1#1) = true
  · simp only [hAct, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at hAct
    intro i hi
    rw [PhysMem.writeMasked32_disjoint_byte]
    · exact hMem i hi
    · intro k hk hm
      exact hDisj hAct.1 hAct.2 k hk hm i hi
  · simp only [hAct, Bool.false_eq_true, ↓reduceIte]
    exact hMem

/-- Any buffered write in `DbusAxiState` whose enabled byte lanes are disjoint from
`[base, base + bs.size)` leaves `PhysMemHasBytes` on `[base, base + bs.size)` untouched. -/
private theorem applyPendingDbusWrites_preserves_bytes_of_lanes_disjoint
    (st : DbusAxi.DbusAxiState.interp) (extMem : PhysMem)
    {base : BitVec 32} {bs : ByteArray}
    (hMem : PhysMemHasBytes extMem base bs)
    (hS2m : qget(st.s2m.valid) = 1#1 → qget(st.s2m.payload.wr) = 1#1 →
      ∀ k < 4, qget(st.s2m.payload.mask).getLsbD k = true →
      ∀ i < bs.size,
        base + BitVec.ofNat 32 i ≠
          wordAlign32 qget(st.s2m.payload.address) + BitVec.ofNat 32 k)
    (hM2s : qget(st.m2s.valid) = 1#1 → qget(st.m2s.payload.wr) = 1#1 →
      ∀ k < 4, qget(st.m2s.payload.mask).getLsbD k = true →
      ∀ i < bs.size,
        base + BitVec.ofNat 32 i ≠
          wordAlign32 qget(st.m2s.payload.address) + BitVec.ofNat 32 k) :
    PhysMemHasBytes (applyPendingDbusWrites st extMem) base bs := by
  unfold applyPendingDbusWrites
  exact applyDbusCmdStage_preserves_bytes_of_lanes_disjoint _ _
    (applyDbusCmdStage_preserves_bytes_of_lanes_disjoint _ _ hMem hS2m) hM2s

/-- **Disjoint-Region Write-Buffer Preservation (`applyPendingDbusWrites_preserves_disjoint`):**
For any 4-byte-aligned region `[base, base + bs.size)` (`base % 4 = 0`, `bs.size % 4 = 0`,
no 32-bit wrap), if every valid buffered write in `DbusAxiState` (`s2m`, `m2s`) targets an
address outside `[base, base + bs.size)`, then `applyPendingDbusWrites` preserves
`PhysMemHasBytes` on `[base, base + bs.size)` verbatim. -/
theorem applyPendingDbusWrites_preserves_disjoint
    (st : DbusAxi.DbusAxiState.interp) (extMem : PhysMem)
    {base : BitVec 32} {bs : ByteArray}
    (hBaseAl : base.toNat % 4 = 0) (hLenAl : bs.size % 4 = 0)
    (hNoWrap : base.toNat + bs.size ≤ 2 ^ 32)
    (hMem : PhysMemHasBytes extMem base bs)
    (hS2m : qget(st.s2m.valid) = 1#1 → qget(st.s2m.payload.wr) = 1#1 →
      ¬AddrInRange base bs.size qget(st.s2m.payload.address))
    (hM2s : qget(st.m2s.valid) = 1#1 → qget(st.m2s.payload.wr) = 1#1 →
      ¬AddrInRange base bs.size qget(st.m2s.payload.address)) :
    PhysMemHasBytes (applyPendingDbusWrites st extMem) base bs := by
  refine applyPendingDbusWrites_preserves_bytes_of_lanes_disjoint st extMem hMem ?_ ?_
  · intro hv hwr k hk _ i hi
    exact wordAlign32_lane_ne_of_outside_aligned hBaseAl hLenAl hNoWrap (hS2m hv hwr) hi hk
  · intro hv hwr k hk _ i hi
    exact wordAlign32_lane_ne_of_outside_aligned hBaseAl hLenAl hNoWrap (hM2s hv hwr) hi hk

/-- Disjoint-region write-buffer preservation for 32-bit word lists (`PhysMemHasWords32`). -/
private theorem applyPendingDbusWrites_preserves_words32_disjoint
    (st : DbusAxi.DbusAxiState.interp) (extMem : PhysMem)
    {base : BitVec 32} {xs : List (BitVec 32)}
    (hBaseAl : base.toNat % 4 = 0)
    (hNoWrap : base.toNat + 4 * xs.length ≤ 2 ^ 32)
    (hMem : PhysMemHasWords32 extMem base xs)
    (hS2m : qget(st.s2m.valid) = 1#1 → qget(st.s2m.payload.wr) = 1#1 →
      ¬AddrInRange base (4 * xs.length) qget(st.s2m.payload.address))
    (hM2s : qget(st.m2s.valid) = 1#1 → qget(st.m2s.payload.wr) = 1#1 →
      ¬AddrInRange base (4 * xs.length) qget(st.m2s.payload.address)) :
    PhysMemHasWords32 (applyPendingDbusWrites st extMem) base xs := by
  have hLenAl : (4 * xs.length) % 4 = 0 := by omega
  have hByteEq : ∀ off < 4 * xs.length,
      applyPendingDbusWrites st extMem (base + BitVec.ofNat 32 off) =
      extMem (base + BitVec.ofNat 32 off) := by
    intro off hoff
    unfold applyPendingDbusWrites applyDbusCmdStage
    have hStepStage : ∀ (stage : DbusAxi.DbusCmdStage.interp) (m : PhysMem),
        (qget(stage.valid) = 1#1 → qget(stage.payload.wr) = 1#1 →
          ¬AddrInRange base (4 * xs.length) qget(stage.payload.address)) →
        (if qget(stage.valid) == 1#1 && qget(stage.payload.wr) == 1#1 then
          m.writeMasked32 (wordAlign32 qget(stage.payload.address))
            qget(stage.payload.data) qget(stage.payload.mask)
         else m) (base + BitVec.ofNat 32 off) = m (base + BitVec.ofNat 32 off) := by
      intro stage m hOut
      by_cases hAct : (qget(stage.valid) == 1#1 && qget(stage.payload.wr) == 1#1) = true
      · simp only [hAct, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hAct
        exact PhysMem.writeMasked32_disjoint_byte m fun k hk _ =>
          wordAlign32_lane_ne_of_outside_aligned hBaseAl hLenAl hNoWrap
            (hOut hAct.1 hAct.2) hoff hk
      · simp only [hAct, Bool.false_eq_true, ↓reduceIte]
    rw [hStepStage qget(st.m2s) _ hM2s, hStepStage qget(st.s2m) _ hS2m]
  exact (PhysMemHasWords32.congr hByteEq).2 hMem

/-! ## 3. Kraken-Free Moore-Automaton Two-Port Bus Environment -/

set_option genSizeOf false in set_option genSizeOfSpec false in
/-- Unified command bundle emitted by either `Core.VexCoreOut` (Port E1 + `DbusAxi`) or
whole-chip `Baochip1xOut` / `SiliconOut` (Port E1 + Crossbar M2). -/
structure Bao1xBusCmd where
  /-- Port E1 (IBus): 32-byte line-refill command valid & aligned address. -/
  ibusCmdValid : BitVec 1
  ibusCmdAddr  : BitVec 32
  /-- Port E2 (DBus / M2): AXI4 write-address (`AW`) channel. -/
  awValid      : BitVec 1
  awAddr       : BitVec 32
  awId         : BitVec 1
  /-- Port E2 (DBus / M2): AXI4 write-data (`W`) channel. -/
  wValid       : BitVec 1
  wData        : BitVec 32
  wStrb        : BitVec 4
  /-- Port E2 (DBus / M2): AXI4 write-response ready (`BREADY`). -/
  bReady       : BitVec 1
  /-- Port E2 (DBus / M2): AXI4 read-address (`AR`) channel. -/
  arValid      : BitVec 1
  arAddr       : BitVec 32
  arLen        : BitVec 8
  arId         : BitVec 1
  /-- Port E2 (DBus / M2): AXI4 read-data ready (`RREADY`). -/
  rReady       : BitVec 1
  deriving DecidableEq, Repr

/-- Extract the two-port bus command bundle from `Core.VexCoreOut`. -/
@[expose] def busCmdOfCoreOut (out : VexCoreOut.interp) : Bao1xBusCmd :=
  { ibusCmdValid := qget(out.ibusCmd.cmdValid)
  , ibusCmdAddr  := qget(out.ibusCmd.cmdAddr)
  , awValid      := qget(out.dbusAxi.axiAw.valid)
  , awAddr       := qget(out.dbusAxi.axiAw.addr)
  , awId         := qget(out.dbusAxi.axiAw.id)
  , wValid       := qget(out.dbusAxi.axiW.valid)
  , wData        := qget(out.dbusAxi.axiW.payload.data)
  , wStrb        := qget(out.dbusAxi.axiW.payload.strb)
  , bReady       := qget(out.dbusAxi.axiBReady)
  , arValid      := qget(out.dbusAxi.axiAr.valid)
  , arAddr       := qget(out.dbusAxi.axiAr.addr)
  , arLen        := qget(out.dbusAxi.axiAr.len)
  , arId         := qget(out.dbusAxi.axiAr.id)
  , rReady       := qget(out.dbusAxi.axiRReady) }

/-- Extract the two-port bus command bundle from whole-chip `Baochip1xOut` (IBus + M2). -/
@[expose] def busCmdOfChipOut (out : Baochip1xOut.interp) : Bao1xBusCmd :=
  { ibusCmdValid := qget(out.ibusCmd.cmdValid)
  , ibusCmdAddr  := qget(out.ibusCmd.cmdAddr)
  , awValid      := qget(out.m2Aw.valid)
  , awAddr       := qget(out.m2Aw.payload.addr)
  , awId         := qget(out.m2Aw.payload.id)
  , wValid       := qget(out.m2W.valid)
  , wData        := qget(out.m2W.payload.data)
  , wStrb        := qget(out.m2W.payload.strb)
  , bReady       := qget(out.m2Bready)
  , arValid      := qget(out.m2Ar.valid)
  , arAddr       := qget(out.m2Ar.payload.addr)
  , arLen        := qget(out.m2Ar.payload.len)
  , arId         := qget(out.m2Ar.payload.id)
  , rReady       := qget(out.m2Rready) }

/-- Extract the two-port bus command bundle directly from the packed `2,319`-bit connected
silicon primary output `SiliconOut`. -/
@[expose] def busCmdOfSiliconOut (out2319 : BitVec 2319) : Bao1xBusCmd :=
  let _s := SiliconOut.unpack out2319
  { ibusCmdValid := qget(_s.ibusValid)
  , ibusCmdAddr  := qget(_s.ibusAddr)
  , awValid      := qget(_s.m2Aw.valid)
  , awAddr       := qget(_s.m2Aw.addr)
  , awId         := qget(_s.m2Aw.id)
  , wValid       := qget(_s.m2W.valid)
  , wData        := qget(_s.m2W.payload.data)
  , wStrb        := qget(_s.m2W.payload.strb)
  , bReady       := qget(_s.m2Bready)
  , arValid      := qget(_s.m2Ar.valid)
  , arAddr       := qget(_s.m2Ar.addr)
  , arLen        := qget(_s.m2Ar.len)
  , arId         := qget(_s.m2Ar.id)
  , rReady       := qget(_s.m2Rready) }

/-- All two-port bus commands factor 100% through the `2,319`-bit connected silicon output
projection `projSiliconOut`. -/
theorem busCmdOfSiliconOut_projSiliconOut (out : Baochip1xOut.interp) :
    busCmdOfSiliconOut (projSiliconOut out) = busCmdOfChipOut out := by
  unfold busCmdOfSiliconOut projSiliconOut
  rw [QType.unpack_pack]
  rfl

set_option genSizeOf false in set_option genSizeOfSpec false in
/-- Deterministic Moore-automaton state for Baochip-1x's two external bus ports:
- **Port E1 (IBus ROM):** 4-beat 64-bit line-refill burst responder over immutable `codeMem`.
- **Port E2 (DBus / M2 RAM):** byte-addressed `extMem` with AXI4 read/write response channels
  (supporting simultaneous `AW+W`, decoupled `AW`-then-`W`, and single- or multi-beat INCR `AR`).
-/
structure Bao1xBusEnvState where
  /-- Read-only instruction memory backing Port E1 (IBus ROM). -/
  codeMem     : PhysMem
  /-- Port E1 (IBus ROM): active 4-beat 64-bit refill burst flag. -/
  burstActive : Bool      := false
  /-- Port E1 (IBus ROM): base address of the active 32-byte refill burst. -/
  burstAddr   : BitVec 32 := 0#32
  /-- Port E1 (IBus ROM): current 64-bit beat index (`0..3`). -/
  beatIdx     : Fin 4     := ⟨0, by decide⟩
  /-- Port E2 (DBus / M2 RAM): external byte-addressed 32-bit physical memory. -/
  extMem      : PhysMem
  /-- Port E2 (DBus / M2 RAM): latched `AW` waiting for decoupled `W` beat (Crossbar M2). -/
  awPending   : Bool      := false
  /-- Port E2 (DBus / M2 RAM): latched `AW` address when `awPending = true`. -/
  awAddr      : BitVec 32 := 0#32
  /-- Port E2 (DBus / M2 RAM): latched `AW` transaction ID when `awPending = true`. -/
  awId        : BitVec 1  := 0#1
  /-- Port E2 (DBus / M2 RAM): active read-response valid flag (`RVALID`). -/
  rValid      : BitVec 1  := 0#1
  /-- Port E2 (DBus / M2 RAM): registered 32-bit read-response data (`RDATA`). -/
  rData       : BitVec 32 := 0#32
  /-- Port E2 (DBus / M2 RAM): word-aligned address of the current read beat. -/
  rAddr       : BitVec 32 := 0#32
  /-- Port E2 (DBus / M2 RAM): remaining beats after current beat (`0#8` ⇒ `RLAST = 1#1`). -/
  rRem        : BitVec 8  := 0#8
  /-- Port E2 (DBus / M2 RAM): read-response transaction ID (`RID`). -/
  rId         : BitVec 1  := 0#1
  /-- Port E2 (DBus / M2 RAM): active write-response valid flag (`BVALID`). -/
  bValid      : BitVec 1  := 0#1
  /-- Port E2 (DBus / M2 RAM): write-response transaction ID (`BID`). -/
  bId         : BitVec 1  := 0#1

/-- Initial quiescent bus environment state with given `codeMem` (Port E1) and `extMem`
(Port E2). -/
@[expose] def Bao1xBusEnvState.init (codeMem extMem : PhysMem) : Bao1xBusEnvState :=
  { codeMem := codeMem, extMem := extMem }

/-- Byte address of the current 64-bit IBus beat (`burstAddr + 8 * beatIdx`). -/
@[expose] def Bao1xBusEnvState.ibusBeatAddr (env : Bao1xBusEnvState) : BitVec 32 :=
  env.burstAddr + BitVec.ofNat 32 (8 * env.beatIdx.val)

/-- Pure Moore Port-E1 IBus response pins (`cmdReady = 1#1`, `rspResp = AxiResp.okay`, exact 64-bit
little-endian word from `codeMem` while `burstActive`). -/
@[expose] def Bao1xBusEnvState.ibusRsp (env : Bao1xBusEnvState) : IBusMemRspIn.interp :=
  IBusMemRspInRec.toQ
    { cmdReady := 1#1
    , rspValid := if env.burstActive then 1#1 else 0#1
    , rspData  := if env.burstActive then readWord64 env.codeMem env.ibusBeatAddr else 0#64
    , rspResp  := AxiResp.okay }

/-- Pure Moore Port-E1 IBus `rlast` monitor pin (`1#1` on beat 3 of an active burst). -/
@[expose] def Bao1xBusEnvState.ibusMon (env : Bao1xBusEnvState) : IBusExtMonIn.qtype.interp :=
  IBusExtMonIn.toQ
    { rlast := if env.burstActive && (env.beatIdx.val == 3) then 1#1 else 0#1 }

/-- Pure Moore Port-E2 DBus AXI4 slave response pins for `Core.CpuAclkIn` / `Core.VexCoreIn`
(`awReady = 1#1`, `wReady = 1#1`, `arReady = 1#1`, `b.resp = r.resp = AxiResp.okay`). -/
@[expose] def Bao1xBusEnvState.dbusAxiRsp (env : Bao1xBusEnvState) : DBusAxiRspIn.interp :=
  DBusAxiRspInRec.toQ
    { awReady := 1#1
    , wReady  := 1#1
    , b       := { id := env.bId, resp := AxiResp.okay, user := 0#1, valid := env.bValid }
    , arReady := 1#1
    , r       :=
        { id    := env.rId
        , data  := env.rData
        , resp  := AxiResp.okay
        , last  := if env.rRem == 0#8 then 1#1 else 0#1
        , user  := 0#1
        , valid := env.rValid } }

/-- Pure Moore Port-E2 M2 write-return pins for whole-chip `Baochip1xIn`
(`awready = 1#1`, `wready = 1#1`, `bresp = okay`, `buser = 0#1`). -/
@[expose] def Bao1xBusEnvState.m2WrIn (env : Bao1xBusEnvState) : AxiMasterWrIn.qtype.interp :=
  AxiMasterWrIn.toQ
    { awready := 1#1
    , wready  := 1#1
    , bid     := env.bId
    , bresp   := AxiResp.okay
    , buser   := 0#1
    , bvalid  := env.bValid }

/-- Pure Moore Port-E2 M2 read-return pins for whole-chip `Baochip1xIn`
(`arready = 1#1`, `rresp = okay`, `ruser = 0#1`). -/
@[expose] def Bao1xBusEnvState.m2RdIn (env : Bao1xBusEnvState) : AxiMasterRdIn.qtype.interp :=
  AxiMasterRdIn.toQ
    { arready := 1#1
    , rid     := env.rId
    , rdata   := env.rData
    , rresp   := AxiResp.okay
    , rlast   := if env.rRem == 0#8 then 1#1 else 0#1
    , ruser   := 0#1
    , rvalid  := env.rValid }

/-- Deterministic single-cycle Moore-automaton transition of `Bao1xBusEnvState` driven by
`cmd : Bao1xBusCmd`. -/
@[expose]
def Bao1xBusEnvState.step (cmd : Bao1xBusCmd) (env : Bao1xBusEnvState) : Bao1xBusEnvState :=
  -- Port E1 (IBus ROM): 4-beat 64-bit burst FSM
  let ibusNext : Bool × BitVec 32 × Fin 4 :=
    if env.burstActive then
      if h : env.beatIdx.val < 3 then
        (true, env.burstAddr, ⟨env.beatIdx.val + 1, by omega⟩)
      else if cmd.ibusCmdValid == 1#1 then
        (true, cmd.ibusCmdAddr, ⟨0, by decide⟩)
      else
        (false, env.burstAddr, ⟨0, by decide⟩)
    else if cmd.ibusCmdValid == 1#1 then
      (true, cmd.ibusCmdAddr, ⟨0, by decide⟩)
    else
      (false, env.burstAddr, ⟨0, by decide⟩)
  -- Port E2 (DBus / M2 RAM): write channel (`AW`/`W` handshake → `PhysMem.writeMasked32` + `B`)
  let wrFire : Bool := cmd.wValid == 1#1 && (cmd.awValid == 1#1 || env.awPending)
  let effAwAddr : BitVec 32 := if env.awPending then env.awAddr else cmd.awAddr
  let effAwId   : BitVec 1  := if env.awPending then env.awId   else cmd.awId
  let extMemNext : PhysMem :=
    if wrFire then
      env.extMem.writeMasked32 (wordAlign32 effAwAddr) cmd.wData cmd.wStrb
    else
      env.extMem
  let awPendingNext : Bool :=
    if wrFire then
      env.awPending && (cmd.awValid == 1#1)
    else
      env.awPending || (cmd.awValid == 1#1)
  let awAddrNext : BitVec 32 :=
    if wrFire then
      if env.awPending && (cmd.awValid == 1#1) then cmd.awAddr else env.awAddr
    else
      if cmd.awValid == 1#1 then cmd.awAddr else env.awAddr
  let awIdNext : BitVec 1 :=
    if wrFire then
      if env.awPending && (cmd.awValid == 1#1) then cmd.awId else env.awId
    else
      if cmd.awValid == 1#1 then cmd.awId else env.awId
  let bValidNext : BitVec 1 :=
    if wrFire then 1#1
    else if env.bValid == 1#1 && cmd.bReady == 0#1 then 1#1
    else 0#1
  let bIdNext : BitVec 1 :=
    if wrFire then effAwId else env.bId
  -- Port E2 (DBus / M2 RAM): read channel (`AR` handshake → single- or multi-beat 32-bit `R`)
  let startRead : BitVec 1 × BitVec 32 × BitVec 32 × BitVec 8 × BitVec 1 :=
    if cmd.arValid == 1#1 then
      let a0 := wordAlign32 cmd.arAddr
      (1#1, extMemNext.readWord32 a0, a0, cmd.arLen, cmd.arId)
    else
      (0#1, env.rData, env.rAddr, 0#8, env.rId)
  let rdNext : BitVec 1 × BitVec 32 × BitVec 32 × BitVec 8 × BitVec 1 :=
    if env.rValid == 1#1 then
      if cmd.rReady == 0#1 then
        (1#1, env.rData, env.rAddr, env.rRem, env.rId)
      else if env.rRem != 0#8 then
        let aNext := env.rAddr + 4#32
        (1#1, extMemNext.readWord32 aNext, aNext, env.rRem - 1#8, env.rId)
      else
        startRead
    else
      startRead
  { codeMem     := env.codeMem
  , burstActive := ibusNext.1
  , burstAddr   := ibusNext.2.1
  , beatIdx     := ibusNext.2.2
  , extMem      := extMemNext
  , awPending   := awPendingNext
  , awAddr      := awAddrNext
  , awId        := awIdNext
  , rValid      := rdNext.1
  , rData       := rdNext.2.1
  , rAddr       := rdNext.2.2.1
  , rRem        := rdNext.2.2.2.1
  , rId         := rdNext.2.2.2.2
  , bValid      := bValidNext
  , bId         := bIdNext }

/-- Deterministic two-port bus environment transition relation. -/
@[expose] def Bao1xBusEnvStep (cmd : Bao1xBusCmd) (env env' : Bao1xBusEnvState) : Prop :=
  env' = env.step cmd

/-- Totality of `Bao1xBusEnvStep`: every state and command has a unique valid next state. -/
theorem Bao1xBusEnvStep.exists_next (cmd : Bao1xBusCmd) (env : Bao1xBusEnvState) :
    ∃ env', Bao1xBusEnvStep cmd env env' :=
  ⟨env.step cmd, rfl⟩

/-- Determinism of `Bao1xBusEnvStep`. -/
theorem Bao1xBusEnvStep.deterministic {cmd : Bao1xBusCmd} {env env₁ env₂ : Bao1xBusEnvState}
    (h₁ : Bao1xBusEnvStep cmd env env₁) (h₂ : Bao1xBusEnvStep cmd env env₂) :
    env₁ = env₂ :=
  h₁.trans h₂.symm

/-- Port E1 `codeMem` is strictly read-only across every bus transition. -/
theorem Bao1xBusEnvStep.codeMem_preserved {cmd : Bao1xBusCmd} {env env' : Bao1xBusEnvState}
    (h : Bao1xBusEnvStep cmd env env') :
    env'.codeMem = env.codeMem := by
  rw [h]; rfl

theorem Bao1xBusEnvState.ibusRsp_props (env : Bao1xBusEnvState) :
    qget(env.ibusRsp.cmdReady) = 1#1 ∧
    qget(env.ibusRsp.rspResp) = AxiResp.okay.toQ ∧
    (env.burstActive = false → qget(env.ibusRsp.rspValid) = 0#1) ∧
    (env.burstActive = true →
      qget(env.ibusRsp.rspValid) = 1#1 ∧
      qget(env.ibusRsp.rspData) = readWord64 env.codeMem env.ibusBeatAddr) := by
  refine ⟨rfl, rfl, fun hf => ?_, fun ht => ?_⟩
  · simp [Bao1xBusEnvState.ibusRsp, IBusMemRspInRec.toQ, hf, QPath.get, QType.structGetAt]
  · simp [Bao1xBusEnvState.ibusRsp, IBusMemRspInRec.toQ, ht, QPath.get, QType.structGetAt]

private theorem Bao1xBusEnvState.dbusAxiRsp_props (env : Bao1xBusEnvState) :
    qget(env.dbusAxiRsp.awReady) = 1#1 ∧
    qget(env.dbusAxiRsp.wReady) = 1#1 ∧
    qget(env.dbusAxiRsp.arReady) = 1#1 ∧
    qget(env.dbusAxiRsp.r.resp) = AxiResp.okay.toQ ∧
    qget(env.dbusAxiRsp.b.valid) = env.bValid ∧
    qget(env.dbusAxiRsp.r.valid) = env.rValid ∧
    qget(env.dbusAxiRsp.r.data) = env.rData :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem Bao1xBusEnvState.m2_props (env : Bao1xBusEnvState) :
    qget(env.m2WrIn.awready) = 1#1 ∧
    qget(env.m2WrIn.wready) = 1#1 ∧
    qget(env.m2WrIn.bresp) = AxiResp.okay.toQ ∧
    qget(env.m2WrIn.buser) = 0#1 ∧
    qget(env.m2WrIn.bvalid) = env.bValid ∧
    qget(env.m2RdIn.arready) = 1#1 ∧
    qget(env.m2RdIn.rresp) = AxiResp.okay.toQ ∧
    qget(env.m2RdIn.ruser) = 0#1 ∧
    qget(env.m2RdIn.rvalid) = env.rValid ∧
    qget(env.m2RdIn.rdata) = env.rData :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Simultaneous `AW` + `W` handshake (with `awPending = false`) updates `extMem` via
`PhysMem.writeMasked32` and raises `bValid = 1#1`. -/
private theorem Bao1xBusEnvStep.write_simultaneous {cmd : Bao1xBusCmd} {env : Bao1xBusEnvState}
    (hNoPend : env.awPending = false) (hAw : cmd.awValid = 1#1) (hW : cmd.wValid = 1#1) :
    (env.step cmd).extMem =
      env.extMem.writeMasked32 (wordAlign32 cmd.awAddr) cmd.wData cmd.wStrb ∧
    (env.step cmd).bValid = 1#1 ∧
    (env.step cmd).awPending = false := by
  simp [Bao1xBusEnvState.step, hNoPend, hAw, hW]

/-- Single-beat `AR` handshake from idle read channel (with no concurrent write) loads
`extMem.readWord32 (wordAlign32 cmd.arAddr)` into `rData` with `rValid = 1#1`, `rRem = 0#8`. -/
private theorem Bao1xBusEnvStep.read_single {cmd : Bao1xBusCmd} {env : Bao1xBusEnvState}
    (hRdIdle : env.rValid = 0#1) (hNoW : cmd.wValid = 0#1)
    (hAr : cmd.arValid = 1#1) (hLen : cmd.arLen = 0#8) :
    (env.step cmd).rValid = 1#1 ∧
    (env.step cmd).rData = env.extMem.readWord32 (wordAlign32 cmd.arAddr) ∧
    (env.step cmd).rRem = 0#8 := by
  simp [Bao1xBusEnvState.step, hRdIdle, hNoW, hAr, hLen]

/-- Idle Port E1 starts a 4-beat burst at `cmd.ibusCmdAddr`, `beatIdx = 0` on
`ibusCmdValid = 1#1`. -/
private theorem Bao1xBusEnvStep.ibus_start_burst {cmd : Bao1xBusCmd} {env : Bao1xBusEnvState}
    (hIdle : env.burstActive = false) (hCmd : cmd.ibusCmdValid = 1#1) :
    (env.step cmd).burstActive = true ∧
    (env.step cmd).burstAddr = cmd.ibusCmdAddr ∧
    (env.step cmd).beatIdx = ⟨0, by decide⟩ := by
  simp [Bao1xBusEnvState.step, hIdle, hCmd]

/-- Active Port E1 advances `beatIdx` on beats `0, 1, 2`. -/
private theorem Bao1xBusEnvStep.ibus_advance_burst {cmd : Bao1xBusCmd} {env : Bao1xBusEnvState}
    (hAct : env.burstActive = true) (hLt : env.beatIdx.val < 3) :
    (env.step cmd).burstActive = true ∧
    (env.step cmd).burstAddr = env.burstAddr ∧
    (env.step cmd).beatIdx = ⟨env.beatIdx.val + 1, by omega⟩ := by
  simp [Bao1xBusEnvState.step, hAct, hLt]

/-- Active Port E1 returns to idle after beat `3` when no new `ibusCmdValid` arrives. -/
private theorem Bao1xBusEnvStep.ibus_finish_burst {cmd : Bao1xBusCmd} {env : Bao1xBusEnvState}
    (hAct : env.burstActive = true) (hLast : env.beatIdx.val = 3)
    (hNoCmd : cmd.ibusCmdValid = 0#1) :
    (env.step cmd).burstActive = false ∧
    (env.step cmd).beatIdx = ⟨0, by decide⟩ := by
  simp [Bao1xBusEnvState.step, hAct, hLast, hNoCmd]

/-! ### Pin-Feed Helpers (`feedCoreBusEnv`, `feedChipBusEnv`) -/

/-- Feed Moore outputs of `Bao1xBusEnvState` (`ibusRsp` + `dbusAxi`) into `Core.CpuAclkIn`. -/
@[expose] def feedCoreBusEnv (env : Bao1xBusEnvState) (inp : Core.CpuAclkIn.interp) :
    Core.CpuAclkIn.interp :=
  qupd(inp with ibusRsp := env.ibusRsp, dbusAxi := env.dbusAxiRsp)

/-- Feed Moore outputs of `Bao1xBusEnvState` (`ibusRsp` + `dbusAxi`) into `Core.VexCoreIn`. -/
@[expose] def feedVexCoreBusEnv (env : Bao1xBusEnvState) (inp : Core.VexCoreIn.interp) :
    Core.VexCoreIn.interp :=
  qupd(inp with ibusRsp := env.ibusRsp, dbusAxi := env.dbusAxiRsp)

/-- Feed Moore outputs of `Bao1xBusEnvState` (`ibusRsp`, `ibusMon`, `m2WrIn`, `m2RdIn`) into
functional `Baochip1xIn`. -/
@[expose] def feedChipBusEnvIn (env : Bao1xBusEnvState) (inp : Baochip1xIn.interp) :
    Baochip1xIn.interp :=
  qupd(inp with
    ibusRsp := env.ibusRsp,
    ibusMon := env.ibusMon,
    m2WrIn  := env.m2WrIn,
    m2RdIn  := env.m2RdIn)

/-- Feed Moore outputs of `Bao1xBusEnvState` (`ibusRsp`, `ibusMon`, `m2WrIn`, `m2RdIn`) into
`Baochip1xSiliconWrapIn`. -/
@[expose] def feedChipBusEnv (env : Bao1xBusEnvState) (wInp : Baochip1xSiliconWrapIn.interp) :
    Baochip1xSiliconWrapIn.interp :=
  qupd(wInp with func := feedChipBusEnvIn env qget(wInp.func))

/-- `feedChipBusEnv` and `feedChipRams18` update disjoint pin groups and commute identically. -/
theorem feedChipBusEnv_comm_feedChipRams18 (rams : ChipRams18) (env : Bao1xBusEnvState)
    (wInp : Baochip1xSiliconWrapIn.interp) :
    feedChipRams18 rams (feedChipBusEnv env wInp) =
      feedChipBusEnv env (feedChipRams18 rams wInp) := by
  rcases wInp with ⟨ticks, testSe, ⟨rst, jtagTrstN, jtag, ibusRsp, ibusMon, pAxiRsp,
    m2WrIn, m2RdIn, irqBanks, extMbox, defaultUser, defaultMm, trimmingReset,
    cacheSramExt, mboxSramExt, ⟨⟩⟩, ⟨⟩⟩
  rfl

/-- `feedChipBusEnv` preserves `SiliconFunctionalPins` (driving `m2WrIn.buser = 0#1` and
`m2RdIn.ruser = 0#1` and leaving all DFT/BIST/ATPG/shared-pin ties untouched). -/
theorem siliconFunctionalPins_feedChipBusEnv (env : Bao1xBusEnvState)
    (wInp : Baochip1xSiliconWrapIn.interp) (hPins : SiliconFunctionalPins wInp) :
    SiliconFunctionalPins (feedChipBusEnv env wInp) := by
  rcases hPins with ⟨hSe, _, _, hCB, hCA, hMB, hMA, hAclk, hTrm, hRb⟩
  refine ⟨hSe, rfl, rfl, hCB, hCA, hMB, hMA, hAclk, hTrm, hRb⟩

/-! ## 4. M2 Crossbar Routing Transparency Lemmas (Live `AddrMap` & `AxiFabric`) -/

private theorem m2Aperture_extract_hi3 (pa : BitVec 32)
    (hLo : 0x6000_0000 ≤ pa.toNat) (hHi : pa.toNat < 0x8000_0000) :
    pa.extractLsb' 29 3 = 3#3 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat]
  change (pa.toNat >>> 29) % 2 ^ 3 = 3
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem m2Aperture_extract_top4 (pa : BitVec 32)
    (hLo : 0x6000_0000 ≤ pa.toNat) (hHi : pa.toNat < 0x8000_0000) :
    pa.extractLsb' 28 4 = 6#4 ∨ pa.extractLsb' 28 4 = 7#4 := by
  have hdiv : pa.toNat / 2 ^ 28 = 6 ∨ pa.toNat / 2 ^ 28 = 7 := by omega
  rcases hdiv with h6 | h7
  · left
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat]
    change (pa.toNat >>> 28) % 2 ^ 4 = 6
    rw [Nat.shiftRight_eq_div_pow, h6]
  · right
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat]
    change (pa.toNat >>> 28) % 2 ^ 4 = 7
    rw [Nat.shiftRight_eq_div_pow, h7]

/-- **PMA Non-IO Transparency (`m2Aperture_not_io`):**
Every physical address `pa ∈ [0x6000_0000, 0x8000_0000)` has live `AddrMap.isIoRange pa = 0#1`
(cacheable non-IO RAM). -/
theorem m2Aperture_not_io (pa : BitVec 32)
    (hLo : 0x6000_0000 ≤ pa.toNat) (hHi : pa.toNat < 0x8000_0000) :
    (AddrMap.isIoRange (var := QType.interp) (fn := QType.interpFn) (.const pa)).interp = 0#1 := by
  have h3 := m2Aperture_extract_hi3 pa hLo hHi
  change (AddrMap.isIoRangeHi3 (var := QType.interp) (fn := QType.interpFn)
    (.const (pa.extractLsb' 29 3))).interp = 0#1
  rw [h3]
  rfl

/-- **Crossbar M2 Aperture Transparency (`m2Aperture_routes_m2`):**
Every physical address `pa ∈ [0x6000_0000, 0x8000_0000)` decodes in live
`AddrMap.decodeCrossbarAperture` to `(1#1, AxiAperture.m2.toQ)`. -/
theorem m2Aperture_routes_m2 (pa : BitVec 32)
    (hLo : 0x6000_0000 ≤ pa.toNat) (hHi : pa.toNat < 0x8000_0000) :
    (AddrMap.decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn)
      (.const (pa.extractLsb' 28 4))).interp = (1#1, AxiAperture.m2.toQ) := by
  rcases m2Aperture_extract_top4 pa hLo hHi with h6 | h7
  · rw [h6]; rfl
  · rw [h7]; rfl

/-- Any region satisfying `InM2Aperture base len` has `AddrMap.isIoRange = 0#1` at every byte
offset `off < len`. -/
private theorem InM2Aperture.not_io {base : BitVec 32} {len : Nat} (h : InM2Aperture base len)
    {off : Nat} (hoff : off < len) :
    (AddrMap.isIoRange (var := QType.interp) (fn := QType.interpFn)
      (.const (base + BitVec.ofNat 32 off))).interp = 0#1 := by
  have hIn := h.offset_inM2 hoff
  exact m2Aperture_not_io _ hIn.1 hIn.2

/-- Any region satisfying `InM2Aperture base len` routes to `(1#1, AxiAperture.m2.toQ)` in
`AddrMap.decodeCrossbarAperture` at every byte offset `off < len`. -/
private theorem InM2Aperture.routes_m2 {base : BitVec 32} {len : Nat} (h : InM2Aperture base len)
    {off : Nat} (hoff : off < len) :
    (AddrMap.decodeCrossbarAperture (var := QType.interp) (fn := QType.interpFn)
      (.const ((base + BitVec.ofNat 32 off).extractLsb' 28 4))).interp =
      (1#1, AxiAperture.m2.toQ) := by
  have hIn := h.offset_inM2 hoff
  exact m2Aperture_routes_m2 _ hIn.1 hIn.2

private theorem stepCrossbarAddrRouter_m2_accepts_top4 (top4 : BitVec 4)
    (hTop : top4 = 6#4 ∨ top4 = 7#4)
    (sAid mAready extraHold mRcReady sCplId sCplValid : BitVec 1) :
    let res :=
      (AxiFabric.stepCrossbarAddrRouter (var := QType.interp) (fn := QType.interpFn)
        (.const 0#1) (.const sAid) (.const top4)
        (.const 1#1) (.const mAready) (.const extraHold) (.const mRcReady)
        (.const sCplId) (.const sCplValid)
        (.const CrossbarAddrRouterState.qtype.default)).interp
    res.2 = 1#1 ∧
    qget(res.1 .ctrl.state) = 1#1 ∧
    qget(res.1 .ctrl.mAvalid) = 1#1 ∧
    qget(res.1 .ctrl.mSelect) = AxiAperture.m2.toQ ∧
    qget(res.1 .ctrl.mDecerr) = 0#1 ∧
    qget(res.1 .ctrl.mRcValid) = 0#1 := by
  rcases hTop with rfl | rfl <;>
  rcases QType.bool_cases sAid with rfl | rfl <;>
  rcases QType.bool_cases mAready with rfl | rfl <;>
  rcases QType.bool_cases extraHold with rfl | rfl <;>
  rcases QType.bool_cases mRcReady with rfl | rfl <;>
  rcases QType.bool_cases sCplId with rfl | rfl <;>
  rcases QType.bool_cases sCplValid with rfl | rfl <;>
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Live `AxiFabric.stepCrossbarAddrRouter` M2 Routing Transparency:**
From an idle crossbar address router (`CrossbarAddrRouterState.qtype.default`, `rst = 0#1`,
`sAvalid = 1#1`), any physical address `pa ∈ [0x6000_0000, 0x8000_0000)` triggers an immediate
M2 master transaction (`startTxn = 1#1`, `ctrl.state = 1#1`, `ctrl.mAvalid = 1#1`,
`ctrl.mSelect = AxiAperture.m2.toQ`, `ctrl.mDecerr = 0#1`, `ctrl.mRcValid = 0#1`). -/
theorem stepCrossbarAddrRouter_m2_accepts
    (sAid mAready extraHold mRcReady sCplId sCplValid : BitVec 1)
    (pa : BitVec 32) (hLo : 0x6000_0000 ≤ pa.toNat) (hHi : pa.toNat < 0x8000_0000) :
    let res :=
      (AxiFabric.stepCrossbarAddrRouter (var := QType.interp) (fn := QType.interpFn)
        (.const 0#1) (.const sAid) (.const (pa.extractLsb' 28 4))
        (.const 1#1) (.const mAready) (.const extraHold) (.const mRcReady)
        (.const sCplId) (.const sCplValid)
        (.const CrossbarAddrRouterState.qtype.default)).interp
    res.2 = 1#1 ∧
    qget(res.1 .ctrl.state) = 1#1 ∧
    qget(res.1 .ctrl.mAvalid) = 1#1 ∧
    qget(res.1 .ctrl.mSelect) = AxiAperture.m2.toQ ∧
    qget(res.1 .ctrl.mDecerr) = 0#1 ∧
    qget(res.1 .ctrl.mRcValid) = 0#1 :=
  stepCrossbarAddrRouter_m2_accepts_top4 (pa.extractLsb' 28 4)
    (m2Aperture_extract_top4 pa hLo hHi) sAid mAready extraHold mRcReady sCplId sCplValid

/-! ## 5. Kraken-Free Pin & Entry Predicates
(`Bao1xCleanPinSchedule`, `siliconAbsPc`, `siliconAbsReg`) -/

/-- Single-cycle clean external pin predicate on `Baochip1xSiliconWrapIn`:
- `SiliconFunctionalPins wInp` (`testSe = 0`, `buser/ruser = 0`, `cmBist/cmAtpg = 0`, shared pins),
- `ticks = ClockTicks5.allActive`,
- `rst = 0#1`,
- JTAG quiescent (`jtagTrstN = 1#1`, `jtag.tms = 0#1`, `jtag.tdi = 0#1`),
- all 20 external IRQ array banks quiescent (`0#16`). -/
@[expose] def Bao1xCleanPins (wInp : Baochip1xSiliconWrapIn.interp) : Prop :=
  SiliconFunctionalPins wInp ∧
  qget(wInp.ticks) = ClockTicks5.allActive ∧
  qget(wInp.func.rst) = 0#1 ∧
  qget(wInp.func.jtagTrstN) = 1#1 ∧
  qget(wInp.func.jtag.tms) = 0#1 ∧
  qget(wInp.func.jtag.tdi) = 0#1 ∧
  qget(wInp.func.irqBanks) = QVec.replicate 20 (0#16)

/-- Multi-cycle (`k`-cycle) clean external pin schedule for whole-chip Baochip-1x execution. -/
@[expose]
def Bao1xCleanPinSchedule (inputs : Nat → Baochip1xSiliconWrapIn.interp) (k : Nat) : Prop :=
  ∀ t < k, Bao1xCleanPins (inputs t)

/-- Single-cycle clean external pin predicate on tick-free `Core.CpuAclkIn`
(`rst = 0#1`, `extIrq = 0#32`). -/
@[expose] def CoreCleanPins (inp : Core.CpuAclkIn.interp) : Prop :=
  qget(inp.rst) = 0#1 ∧
  qget(inp.extIrq) = 0#32

/-- Multi-cycle (`k`-cycle) clean external pin schedule on `Core.CpuAclkIn`. -/
@[expose] def CoreCleanPinSchedule (inputs : Nat → Core.CpuAclkIn.interp) (k : Nat) : Prop :=
  ∀ t < k, CoreCleanPins (inputs t)

/-- `feedChipRams18` only updates cut-SRAM `qa` read-return pins and preserves `Bao1xCleanPins`
identically. -/
private theorem bao1xCleanPins_feedChipRams18 (rams : ChipRams18)
    (wInp : Baochip1xSiliconWrapIn.interp) :
    Bao1xCleanPins (feedChipRams18 rams wInp) ↔ Bao1xCleanPins wInp := by
  unfold Bao1xCleanPins
  rw [siliconFunctionalPins_feedChipRams18]
  rfl

/-- `feedChipBusEnv` preserves `Bao1xCleanPins` (setting `buser = 0`, `ruser = 0` and leaving
`ticks`, `rst`, `jtag*`, `irqBanks`, and SRAM control pins untouched). -/
theorem bao1xCleanPins_feedChipBusEnv (env : Bao1xBusEnvState)
    (wInp : Baochip1xSiliconWrapIn.interp) (hClean : Bao1xCleanPins wInp) :
    Bao1xCleanPins (feedChipBusEnv env wInp) := by
  rcases hClean with ⟨hPins, hTks, hRst, hTrst, hTms, hTdi, hIrq⟩
  exact ⟨siliconFunctionalPins_feedChipBusEnv env wInp hPins,
    hTks, hRst, hTrst, hTms, hTdi, hIrq⟩

/-- Both `feedChipRams18` and `feedChipBusEnv` preserve `Bao1xCleanPinSchedule` over any
horizon `k`. -/
theorem bao1xCleanPinSchedule_feedChipRams18_busEnv
    (ramTrace : Nat → ChipRams18) (envTrace : Nat → Bao1xBusEnvState)
    (inputs : Nat → Baochip1xSiliconWrapIn.interp) (k : Nat)
    (hSched : Bao1xCleanPinSchedule inputs k) :
    Bao1xCleanPinSchedule
      (fun t => feedChipRams18 (ramTrace t) (feedChipBusEnv (envTrace t) (inputs t))) k := by
  intro t ht
  rw [bao1xCleanPins_feedChipRams18]
  exact bao1xCleanPins_feedChipBusEnv (envTrace t) (inputs t) (hSched t ht)

private theorem coreCleanPins_feedRamsToCpuAclk (rams : CacheRams16) (inp : Core.CpuAclkIn.interp) :
    CoreCleanPins (feedRamsToCpuAclk rams inp) ↔ CoreCleanPins inp :=
  Iff.rfl

private theorem coreCleanPins_feedCoreBusEnv
    (env : Bao1xBusEnvState) (inp : Core.CpuAclkIn.interp) :
    CoreCleanPins (feedCoreBusEnv env inp) ↔ CoreCleanPins inp :=
  Iff.rfl

-- Re-export canonical `unpackSiliconState` from `Baochip1xCorrectnessSpec`.
export _root_.LeanQbe.T.Examples.Quartz.Bao1x.Verify.CorrectnessSpec (unpackSiliconState)

/-- Abstract architectural PC of a `11,548`-FF silicon state vector `a`, defined directly via
`unpackSiliconState` and `CoreBridge.absPc` (zero `hCert` / `AuditCaveats` / `Kraken`). -/
@[expose] def siliconAbsPc
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (a : BitVec Baochip1xState.size) : BitVec 32 :=
  let _q := unpackSiliconState hBij invBit a
  absPc qget(_q.vexCore.cpuAclk)

/-- Abstract architectural RV32 integer register `r : Fin 32` of a `11,548`-FF silicon state
vector `a`, defined directly via `unpackSiliconState` and `CoreBridge.qvecGet`
(zero `hCert` / `AuditCaveats` / `Kraken`). -/
@[expose] def siliconAbsReg
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (a : BitVec Baochip1xState.size) (r : Fin 32) : BitVec 32 :=
  let _q := unpackSiliconState hBij invBit a
  qvecGet qget(_q.vexCore.cpuAclk.regFile.regFile) r

/-- Project the `188`-FF `DbusAxiState` directly from a `11,548`-FF silicon state vector `a`. -/
@[expose] def siliconDbusAxiState
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (a : BitVec Baochip1xState.size) : DbusAxi.DbusAxiState.interp :=
  let _q := unpackSiliconState hBij invBit a
  qget(_q.vexCore.cpuAclk.dbusAxi)

/-- Whenever `StatesRelated rmap invBit q a`, `unpackSiliconState` recovers `q` exactly. -/
theorem unpackSiliconState_of_statesRelated
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    {q : Baochip1xState.interp} {a : BitVec Baochip1xState.size}
    (hRel : StatesRelated rmap invBit q a) :
    unpackSiliconState hBij invBit a = q := by
  unfold unpackSiliconState
  rw [hRel, unapplyRMap_applyRMap, QType.unpack_pack]

theorem siliconAbsPc_of_statesRelated
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    {q : Baochip1xState.interp} {a : BitVec Baochip1xState.size}
    (hRel : StatesRelated rmap invBit q a) :
    siliconAbsPc hBij invBit a = absPc qget(q.vexCore.cpuAclk) := by
  unfold siliconAbsPc
  dsimp only
  rw [unpackSiliconState_of_statesRelated hBij invBit hRel]

theorem siliconAbsReg_of_statesRelated
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    {q : Baochip1xState.interp} {a : BitVec Baochip1xState.size}
    (hRel : StatesRelated rmap invBit q a) (r : Fin 32) :
    siliconAbsReg hBij invBit a r =
      qvecGet qget(q.vexCore.cpuAclk.regFile.regFile) r := by
  unfold siliconAbsReg
  dsimp only
  rw [unpackSiliconState_of_statesRelated hBij invBit hRel]

private theorem siliconAbsPc_eq_absIsa_pc
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (a : BitVec Baochip1xState.size) (mem : PhysMem) :
    siliconAbsPc hBij invBit a =
      let _q := unpackSiliconState hBij invBit a
      (absIsa qget(_q.vexCore.cpuAclk) mem).pc :=
  rfl

private theorem siliconAbsReg_eq_absIsa_reg
    {rmap : Fin Baochip1xState.size → Fin Baochip1xState.size}
    (hBij : BijectiveRMap Baochip1xState.size rmap)
    (invBit : Fin Baochip1xState.size → Bool := fun _ => false)
    (a : BitVec Baochip1xState.size) (mem : PhysMem) (r : Fin 32) :
    siliconAbsReg hBij invBit a r =
      let _q := unpackSiliconState hBij invBit a
      (absIsa qget(_q.vexCore.cpuAclk) mem).regs r :=
  rfl

/-! ## 6. Axiom Hygiene Audit (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.applyPendingDbusWrites_idle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms applyPendingDbusWrites_idle

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.applyPendingDbusWrites_preserves_disjoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms applyPendingDbusWrites_preserves_disjoint

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.Bao1xBusEnvStep.exists_next'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Bao1xBusEnvStep.exists_next

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.busCmdOfSiliconOut_projSiliconOut'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms busCmdOfSiliconOut_projSiliconOut

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.m2Aperture_not_io'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms m2Aperture_not_io

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.m2Aperture_routes_m2'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms m2Aperture_routes_m2

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.stepCrossbarAddrRouter_m2_accepts'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stepCrossbarAddrRouter_m2_accepts

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.siliconAbsPc_of_statesRelated'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms siliconAbsPc_of_statesRelated

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.siliconAbsReg_of_statesRelated'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms siliconAbsReg_of_statesRelated

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.siliconFunctionalPins_feedChipBusEnv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms siliconFunctionalPins_feedChipBusEnv

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines.bao1xCleanPinSchedule_feedChipRams18_busEnv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bao1xCleanPinSchedule_feedChipRams18_busEnv

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.KrakenRefines

end
