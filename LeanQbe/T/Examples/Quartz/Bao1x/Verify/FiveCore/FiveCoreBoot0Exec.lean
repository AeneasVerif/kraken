/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0RealEnv
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CfgStepCases
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0WordTree4
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit

/-!
# Fast Reflective `Boot0Steps` Concrete/Symbolic Engine (`FiveCoreBoot0Exec`)

Strictly Tier-0 (`<= std3`, zero `sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`) decode-once
cached dual-SRAM reflective RV32IMAC executor (`RxState`, `RxCache`, `rxRunN`, `rxRunN_sound`)
preserving `FiveCoreRealMemInv`, `NonSramEq`, `Boot0NoBioMmio`, `IrqCsrsEq`, and PC-avoidance
(`Boot0StepsAvoids`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit (shift_or_eq_add)

/-! ## 1. Word-Addressed Dual-SRAM Reflective State & Decode Cache -/

private def rxRegIdx : Reg → Nat
  | .x0  => 0  | .x1  => 1  | .x2  => 2  | .x3  => 3  | .x4  => 4  | .x5  => 5  | .x6  => 6
  | .x7  => 7  | .x8  => 8  | .x9  => 9  | .x10 => 10 | .x11 => 11 | .x12 => 12 | .x13 => 13
  | .x14 => 14 | .x15 => 15 | .x16 => 16 | .x17 => 17 | .x18 => 18 | .x19 => 19 | .x20 => 20
  | .x21 => 21 | .x22 => 22 | .x23 => 23 | .x24 => 24 | .x25 => 25 | .x26 => 26 | .x27 => 27
  | .x28 => 28 | .x29 => 29 | .x30 => 30 | .x31 => 31

private def rxRegOfIdx : Nat → Reg
  | 0  => .x0  | 1  => .x1  | 2  => .x2  | 3  => .x3  | 4  => .x4  | 5  => .x5  | 6  => .x6
  | 7  => .x7  | 8  => .x8  | 9  => .x9  | 10 => .x10 | 11 => .x11 | 12 => .x12 | 13 => .x13
  | 14 => .x14 | 15 => .x15 | 16 => .x16 | 17 => .x17 | 18 => .x18 | 19 => .x19 | 20 => .x20
  | 21 => .x21 | 22 => .x22 | 23 => .x23 | 24 => .x24 | 25 => .x25 | 26 => .x26 | 27 => .x27
  | 28 => .x28 | 29 => .x29 | 30 => .x30 | _  => .x31

private theorem rxRegOfIdx_rxRegIdx (r : Reg) : rxRegOfIdx (rxRegIdx r) = r := by cases r <;> rfl
private theorem rxRegIdx_lt (r : Reg) : rxRegIdx r < 4 ^ 3 := by cases r <;> decide
private theorem rxRegIdx_inj {r1 r2 : Reg} (h : rxRegIdx r1 = rxRegIdx r2) : r1 = r2 := by
  have := congrArg rxRegOfIdx h; rwa [rxRegOfIdx_rxRegIdx, rxRegOfIdx_rxRegIdx] at this

@[expose] public section

abbrev RxRegs  := Tree4 (Option (BitVec 32))
abbrev RxSram  := Tree4 (Option (BitVec 32))
abbrev RxCache := Tree4 (Option (Nat × Operation))

/-- Low SRAM window base (`0x6100_0000`, `4^7 = 16,384` words = `64 KiB`). -/
def RX_SRAM_LO_BASE : BitVec 32 := 0x6100_0000#32
/-- High SRAM stack window base (`0x611f_c000`, `4^6 = 4,096` words = `16 KiB`). -/
def RX_SRAM_HI_BASE : BitVec 32 := 0x611f_c000#32

def RxRegs.empty : RxRegs := .leaf none
def RxRegs.get (fr : RxRegs) (r : Reg) : Option (BitVec 32) :=
  let idx := r.toFin.val
  if idx == 0 then some 0#32 else Tree4.get 3 fr idx
def RxRegs.set (fr : RxRegs) (r : Reg) (v : Option (BitVec 32)) : RxRegs :=
  let idx := r.toFin.val
  if idx == 0 then fr else Tree4.set 3 fr idx v

/-- Dual-window reflective RV32IMAC machine state for fast `Boot0Steps` execution. -/
structure RxState where
  pc     : BitVec 32
  dt     : Nat
  regs   : RxRegs
  sramLo : RxSram
  sramHi : RxSram

/-- Insert a list of `(pc, sz, op)` entries into an `RxCache` (`depth = 8`, halfword-indexed). -/
def rxBuildCacheAux : List (BitVec 32 × Nat × Operation) → RxCache → RxCache
  | [], c => c
  | (pc, sz, op) :: rest, c =>
    rxBuildCacheAux rest (c.set 8 ((pc.toNat - 0x6000_0000) / 2) (some (sz, op)))

def rxBuildCache (entries : List (BitVec 32 × Nat × Operation)) : RxCache :=
  rxBuildCacheAux entries (.leaf none)

/-- Fast Boolean check that every entry in `entries` matches `boot0FetchDecodeFast`. -/
def rxCheckEntries : List (BitVec 32 × Nat × Operation) → Bool
  | [] => true
  | (pc, sz, op) :: rest =>
    let n := pc.toNat
    (0x6000_0000 ≤ n && n < 0x6000_0000 + 0x14004 && n % 2 == 0) &&
    decide (boot0FetchDecodeFast pc = some (sz, ⟨op⟩)) &&
    rxCheckEntries rest

/-- Semantic validity of an `RxCache` against `boot0FetchDecode`. -/
def RxCacheValid (c : RxCache) : Prop :=
  ∀ (pc : BitVec 32) (sz : Nat) (op : Operation),
    0x6000_0000 ≤ pc.toNat → pc.toNat < 0x6000_0000 + 0x14004 → pc.toNat % 2 = 0 →
    c.get 8 ((pc.toNat - 0x6000_0000) / 2) = some (sz, op) →
    boot0FetchDecode pc = some (sz, ⟨op⟩)

/-- Word-addressed `Tree4` agreement with `Mem 32` over `[base, base + 4 * 4^d)`. -/
def RxSramAgrees (d : Nat) (base : BitVec 32) (t : RxSram) (dmem : Mem 32) : Prop :=
  ∀ (wIdx : Nat) (w : BitVec 32), wIdx < 4 ^ d → t.get d wIdx = some w →
    Mem.loadInt dmem (base + BitVec.ofNat 32 (4 * wIdx)) 4 = some (w.toNat : Int)

def RxRegsAgrees (fr : RxRegs) (rf : RegFile 32) : Prop :=
  ∀ (r : Reg) (v : BitVec 32), fr.get r = some v → rf.get r = v

/-- Agreement between `RxState` and a concrete `MmioState 32` anchored at base tick `t0`. -/
def RxStateMatches (t0 : Nat) (rx : RxState) (st : MmioState 32) : Prop :=
  st.mach.pc = pc64 rx.pc ∧
  st.tick = t0 + rx.dt ∧
  RxRegsAgrees rx.regs st.mach.data.regs ∧
  RxSramAgrees 7 RX_SRAM_LO_BASE rx.sramLo st.mach.data.dmem ∧
  RxSramAgrees 6 RX_SRAM_HI_BASE rx.sramHi st.mach.data.dmem

/-- Agreement between an external `MmioEnv 32` and a pure relative-tick response oracle `mmioVal`.
-/
def RxEnvAgrees (t0 : Nat) (env : MmioEnv 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32)) : Prop :=
  ∀ dt addr w v, mmioVal dt addr w = some v → env.mmioRead (t0 + dt) addr w = v.setWidth w

end -- @[expose] public section

private theorem reg_toFin_eq_rxRegIdx (r : Reg) : r.toFin.val = rxRegIdx r := by cases r <;> rfl

public theorem rxRegs_empty_agrees (rf : RegFile 32) : RxRegsAgrees RxRegs.empty rf := by
  intro r v h; unfold RxRegs.get RxRegs.empty at h
  rw [reg_toFin_eq_rxRegIdx] at h
  by_cases h0 : (rxRegIdx r == 0) = true
  · have hr : r = .x0 := rxRegIdx_inj (beq_iff_eq.mp h0)
    subst hr; simp only [h0, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, Tree4.get] at h; cases h

public theorem rxRegs_set_agrees {fr : RxRegs} {rf : RegFile 32}
    (hA : RxRegsAgrees fr rf) (r : Reg) (v : BitVec 32) (sv : Option (BitVec 32))
    (hv : ∀ x, sv = some x → x = v) :
    RxRegsAgrees (fr.set r sv) (rf.set r v) := by
  intro r' x hx; unfold RxRegs.get RxRegs.set at hx
  rw [reg_toFin_eq_rxRegIdx, reg_toFin_eq_rxRegIdx] at hx
  by_cases h0 : r' = .x0
  · subst h0; have hz : (rxRegIdx Reg.x0 == 0) = true := rfl
    simp only [hz, ↓reduceIte, Option.some.injEq] at hx; subst hx
    exact regFile_get_x0 _
  · have h0b : (rxRegIdx r' == 0) = false := beq_false_of_ne (fun e => h0 (rxRegIdx_inj e))
    simp only [h0b, Bool.false_eq_true, ↓reduceIte] at hx
    by_cases hr0 : r = .x0
    · subst hr0; have hrz : (rxRegIdx Reg.x0 == 0) = true := rfl
      simp only [hrz, ↓reduceIte] at hx
      rw [regFile_set_x0]
      exact hA r' x (by dsimp only [RxRegs.get]; rw [reg_toFin_eq_rxRegIdx, h0b]; exact hx)
    · have hrb : (rxRegIdx r == 0) = false := beq_false_of_ne (fun e => hr0 (rxRegIdx_inj e))
      simp only [hrb, Bool.false_eq_true, ↓reduceIte] at hx
      by_cases he : r' = r
      · subst he; rw [Tree4.get_set_same] at hx
        rw [regFile_get_set_same rf h0, ← hv x hx]
      · rw [Tree4.get_set_ne 3 fr (rxRegIdx r) (rxRegIdx r') sv (rxRegIdx_lt r) (rxRegIdx_lt r')
          (fun h => he (rxRegIdx_inj h).symm)] at hx
        rw [regFile_get_set_of_ne rf (Ne.symm he)]
        exact hA r' x (by dsimp only [RxRegs.get]; rw [reg_toFin_eq_rxRegIdx, h0b]; exact hx)

public theorem rxRegs_set_agrees_same {fr : RxRegs} {rf : RegFile 32} (r : Reg) (v : BitVec 32)
    (hA : RxRegsAgrees fr rf) (hrv : rf.get r = v) : RxRegsAgrees (fr.set r (some v)) rf := by
  have h1 := rxRegs_set_agrees hA r v (some v) (fun _ h => (Option.some.inj h).symm)
  intro r' x hx; have h2 := h1 r' x hx
  by_cases he : r' = r
  · subst he; by_cases h0 : r' = .x0
    · subst h0; rw [← h2]; rfl
    · rw [regFile_get_set_same rf h0] at h2; exact hrv.trans h2
  · rw [regFile_get_set_of_ne rf (Ne.symm he)] at h2; exact h2

private theorem rxCacheValid_aux (entries : List (BitVec 32 × Nat × Operation)) (c : RxCache)
    (hC : RxCacheValid c) (hE : rxCheckEntries entries = true) :
    RxCacheValid (rxBuildCacheAux entries c) := by
  induction entries generalizing c with
  | nil => exact hC
  | cons hd tl ih =>
    rcases hd with ⟨pc0, sz0, op0⟩
    unfold rxCheckEntries at hE
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hE
    rcases hE with ⟨⟨⟨⟨hLo0, hHi0⟩, hEv0⟩, hDec0⟩, hTl⟩
    apply ih _ _ hTl
    intro pc sz op hLo hHi hEv hGet
    by_cases hIdx : (pc0.toNat - 0x6000_0000) / 2 = (pc.toNat - 0x6000_0000) / 2
    · have hPcEq : pc = pc0 := BitVec.eq_of_toNat_eq (by omega)
      rw [hIdx, Tree4.get_set_same] at hGet
      injection hGet with hP; injection hP with hSz hOp; subst hSz; subst hOp
      have hB0 : BOOT0_START.toNat = 0x6000_0000 := by decide
      rw [hPcEq]
      exact boot0FetchDecode_of_fast (by omega) (by omega) (by omega) hDec0
    · rw [Tree4.get_set_ne 8 c _ _ _ (by omega) (by omega) hIdx] at hGet
      exact hC pc sz op hLo hHi hEv hGet

public theorem rxBuildCache_valid (entries : List (BitVec 32 × Nat × Operation))
    (h : rxCheckEntries entries = true) : RxCacheValid (rxBuildCache entries) :=
  rxCacheValid_aux entries (.leaf none) (fun _ _ _ _ _ _ hG => by cases hG) h

@[expose] public section

/-- Auto-insert one decoded instruction at `pc` into an `RxCache` using `boot0FetchDecodeFast`. -/
def rxCacheInsert (c : RxCache) (pc : BitVec 32) : RxCache :=
  let n := pc.toNat
  if 0x6000_0000 ≤ n ∧ n < 0x6000_0000 + 0x14004 ∧ n % 2 = 0 then
    match boot0FetchDecodeFast pc with
    | some (sz, ins) => c.set 8 ((n - 0x6000_0000) / 2) (some (sz, ins.op))
    | none => c
  else c

/-- Auto-populate `fuel` sequential instructions starting at `pc` into an `RxCache` (1 decode/insn).
-/
def rxPopulateRange : Nat → Nat → RxCache → RxCache
  | _, 0, c => c
  | pc, fuel + 1, c =>
    let pcBv := BitVec.ofNat 32 pc
    let n := pcBv.toNat
    if 0x6000_0000 ≤ n ∧ n < 0x6000_0000 + 0x14004 ∧ n % 2 = 0 then
      match boot0FetchDecodeFast pcBv with
      | some (sz, ins) =>
        rxPopulateRange (pc + sz) fuel (c.set 8 ((n - 0x6000_0000) / 2) (some (sz, ins.op)))
      | none => rxPopulateRange (pc + 2) fuel c
    else rxPopulateRange (pc + 2) fuel c

/-- Auto-populate a list of `(startPc, instrCount)` code ranges into an `RxCache`. -/
def rxPopulateRanges : List (Nat × Nat) → RxCache → RxCache
  | [], c => c
  | (lo, cnt) :: rest, c => rxPopulateRanges rest (rxPopulateRange lo cnt c)

end -- @[expose] public section

public theorem rxCacheEmpty_valid : RxCacheValid (.leaf none) :=
  fun _ _ _ _ _ _ hG => by cases hG

private theorem rxCacheSet_valid {c : RxCache} (hV : RxCacheValid c) {pc : BitVec 32}
    {sz : Nat} {ins : Kraken.RISCV.Instr}
    (hLo : 0x6000_0000 ≤ pc.toNat) (hHi : pc.toNat < 0x6000_0000 + 0x14004) (hEv : pc.toNat % 2 = 0)
    (hF : boot0FetchDecodeFast pc = some (sz, ins)) :
    RxCacheValid (c.set 8 ((pc.toNat - 0x6000_0000) / 2) (some (sz, ins.op))) := by
  intro pc' sz' op' hLo' hHi' hEv' hGet
  by_cases hIdx : (pc.toNat - 0x6000_0000) / 2 = (pc'.toNat - 0x6000_0000) / 2
  · rw [hIdx, Tree4.get_set_same] at hGet
    have hEqPc : pc' = pc := BitVec.eq_of_toNat_eq (by omega)
    subst hEqPc; rcases ins with ⟨op0⟩
    have hPair := Option.some.inj hGet
    have h1 : sz = sz' := congrArg Prod.fst hPair
    have h2 : op0 = op' := congrArg Prod.snd hPair
    subst h1; subst h2
    have hB0 : BOOT0_START.toNat = 0x6000_0000 := by decide
    exact boot0FetchDecode_of_fast (by omega) (by omega) hEv' hF
  · rw [Tree4.get_set_ne 8 c _ _ _ (by omega) (by omega) hIdx] at hGet
    exact hV pc' sz' op' hLo' hHi' hEv' hGet

public theorem rxCacheInsert_valid {c : RxCache} (hV : RxCacheValid c) (pc : BitVec 32) :
    RxCacheValid (rxCacheInsert c pc) := by
  unfold rxCacheInsert; dsimp only
  by_cases hCond : 0x6000_0000 ≤ pc.toNat ∧ pc.toNat < 0x6000_0000 + 0x14004 ∧ pc.toNat % 2 = 0
  · rw [ite_eq_left hCond]
    cases hF : boot0FetchDecodeFast pc with
    | none => exact hV
    | some p => exact rxCacheSet_valid hV hCond.1 hCond.2.1 hCond.2.2 hF
  · rw [ite_eq_right hCond]; exact hV

public theorem rxPopulateRange_valid : ∀ (pc fuel : Nat) (c : RxCache),
    RxCacheValid c → RxCacheValid (rxPopulateRange pc fuel c)
  | _, 0, _, hV => hV
  | pc, fuel + 1, c, hV => by
    unfold rxPopulateRange; dsimp only
    by_cases hCond :
        0x6000_0000 ≤ (BitVec.ofNat 32 pc).toNat ∧
        (BitVec.ofNat 32 pc).toNat < 0x6000_0000 + 0x14004 ∧
        (BitVec.ofNat 32 pc).toNat % 2 = 0
    · rw [ite_eq_left hCond]
      cases hF : boot0FetchDecodeFast (BitVec.ofNat 32 pc) with
      | none => exact rxPopulateRange_valid _ fuel _ hV
      | some p =>
        exact rxPopulateRange_valid _ fuel _
          (rxCacheSet_valid hV hCond.1 hCond.2.1 hCond.2.2 hF)
    · rw [ite_eq_right hCond]; exact rxPopulateRange_valid _ fuel _ hV

public theorem rxPopulateRanges_valid : ∀ (ivs : List (Nat × Nat)) (c : RxCache),
    RxCacheValid c → RxCacheValid (rxPopulateRanges ivs c)
  | [], _, hV => hV
  | (lo, cnt) :: rest, c, hV => rxPopulateRanges_valid rest _ (rxPopulateRange_valid lo cnt c hV)

/-! ### Pure Fast Read-Only Memory & Word-Splicing Helpers -/

@[expose] public section

def rxPackU32 (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  b3.toBitVec ++ (b2.toBitVec ++ (b1.toBitVec ++ b0.toBitVec))

def rxPackU16 (b0 b1 : UInt8) : BitVec 16 :=
  b1.toBitVec ++ b0.toBitVec

def rxReadRoByteGen (stage1 : ByteArray) (seed : BitVec 32) (addr : BitVec 32) : Option UInt8 :=
  let n := addr.toNat
  if 0x6000_0000 ≤ n && n < 0x6000_0000 + 93296 then some (boot0ByteAt (n - 0x6000_0000))
  else if 0x6002_0000 ≤ n && n < 0x6002_0000 + 1056 then
    let off := n - 0x6002_0000
    let w := FiveCore.readU32LE stage1 (4 * (off / 4))
    some (UInt8.ofBitVec (w.extractLsb' (8 * (off % 4)) 8))
  else if 0x6002_0500 ≤ n && n < 0x6002_0504 then
    some (UInt8.ofBitVec (seed.extractLsb' (8 * (n - 0x6002_0500)) 8))
  else if 0x603d_a000 ≤ n && n < 0x603d_b000 then
    some (realOwcByteAt (n - 0x603d_a000))
  else none

def rxReadRoByte (seed : BitVec 32) (addr : BitVec 32) : Option UInt8 :=
  rxReadRoByteGen vexStage1Bytes seed addr

def rxReadRo (seed : BitVec 32) (addr : BitVec 32) (mw : MemWidth) : Option (BitVec 32) :=
  match mw with
  | .W8 => (rxReadRoByte seed addr).map (fun b => b.toBitVec.zeroExtend 32)
  | .W16 =>
    match rxReadRoByte seed addr, rxReadRoByte seed (addr + 1#32) with
    | some b0, some b1 => some ((rxPackU16 b0 b1).zeroExtend 32)
    | _, _ => none
  | .W32 =>
    match rxReadRoByte seed addr, rxReadRoByte seed (addr + 1#32),
          rxReadRoByte seed (addr + 2#32), rxReadRoByte seed (addr + 3#32) with
    | some b0, some b1, some b2, some b3 => some (rxPackU32 b0 b1 b2 b3)
    | _, _, _, _ => none
  | .W64 => none

def rxSramLoad (sLo sHi : RxSram) (addr : BitVec 32) (mw : MemWidth) :
    Option (Option (BitVec 32)) :=
  let n := addr.toNat
  let readFrom (d : Nat) (base : Nat) (t : RxSram) : Option (BitVec 32) :=
    let off := n - base
    let wIdx := off / 4; let bOff := off % 4
    match t.get d wIdx with
    | none => none
    | some w =>
      match mw with
      | .W8  => some ((w.extractLsb' (8 * bOff) 8).zeroExtend 32)
      | .W16 => some ((w.extractLsb' (8 * bOff) 16).zeroExtend 32)
      | .W32 => some w
      | .W64 => none
  if 0x6100_0000 ≤ n && n + mw.bytes ≤ 0x6101_0000 then some (readFrom 7 0x6100_0000 sLo)
  else if 0x611f_c000 ≤ n && n + mw.bytes ≤ 0x6120_0000 then some (readFrom 6 0x611f_c000 sHi)
  else none

def rxSpliceWord (old : BitVec 32) (bOff : Nat) (mw : MemWidth) (v : BitVec 32) :
    BitVec 32 :=
  match mw with
  | .W8  =>
    let sh := 8 * bOff
    (old &&& ~~~(0xFF#32 <<< sh)) ||| ((v &&& 0xFF#32) <<< sh)
  | .W16 =>
    let sh := 8 * bOff
    (old &&& ~~~(0xFFFF#32 <<< sh)) ||| ((v &&& 0xFFFF#32) <<< sh)
  | .W32 => v
  | .W64 => old

def rxSramUpdateOne (d : Nat) (base : Nat) (t : RxSram) (addr : BitVec 32)
    (mw : MemWidth) (sv : Option (BitVec 32)) : RxSram :=
  let off := addr.toNat - base
  let wIdx := off / 4; let bOff := off % 4
  match mw with
  | .W32 => t.set d wIdx sv
  | _ =>
    let nw := match t.get d wIdx, sv with
      | some old, some v => some (rxSpliceWord old bOff mw v)
      | _, _ => none
    t.set d wIdx nw

def rxSramStore (sLo sHi : RxSram) (addr : BitVec 32) (mw : MemWidth)
    (sv : Option (BitVec 32)) : Option (RxSram × RxSram) :=
  let n := addr.toNat
  if 0x6100_0000 ≤ n && n + mw.bytes ≤ 0x6101_0000 then
    some (rxSramUpdateOne 7 0x6100_0000 sLo addr mw sv, sHi)
  else if 0x611f_c000 ≤ n && n + mw.bytes ≤ 0x6120_0000 then
    some (sLo, rxSramUpdateOne 6 0x611f_c000 sHi addr mw sv)
  else none

def rxOptBin (f : BitVec 32 → BitVec 32 → BitVec 32) :
    Option (BitVec 32) → Option (BitVec 32) → Option (BitVec 32)
  | some a, some b => some (f a b)
  | _, _ => none

def rxExecAluI (nextPc : BitVec 32) (op : Operation) (s : RxState) : Option RxState :=
  let r := s.regs
  let step1 (rd : Reg) (v : Option (BitVec 32)) : Option RxState :=
    some { s with pc := nextPc, dt := s.dt + 1, regs := r.set rd v }
  match op with
  | .ADDI rd rs1 (.int64 imm) => step1 rd ((r.get rs1).map (· + imm.toBitVec.setWidth 32))
  | .SLTI rd rs1 (.int64 imm) =>
    step1 rd ((r.get rs1).map fun a => if a.slt (imm.toBitVec.setWidth 32) then 1#32 else 0#32)
  | .SLTIU rd rs1 (.int64 imm) =>
    step1 rd ((r.get rs1).map fun a => if a.ult (imm.toBitVec.setWidth 32) then 1#32 else 0#32)
  | .XORI rd rs1 (.int64 imm) => step1 rd ((r.get rs1).map (· ^^^ imm.toBitVec.setWidth 32))
  | .ORI rd rs1 (.int64 imm)  => step1 rd ((r.get rs1).map (· ||| imm.toBitVec.setWidth 32))
  | .ANDI rd rs1 (.int64 imm) => step1 rd ((r.get rs1).map (· &&& imm.toBitVec.setWidth 32))
  | .SLLI rd rs1 sh =>
    if sh < 32 then step1 rd ((r.get rs1).map (fun (a : BitVec 32) => a <<< sh)) else none
  | .SRLI rd rs1 sh =>
    if sh < 32 then step1 rd ((r.get rs1).map (fun (a : BitVec 32) => a >>> sh)) else none
  | .SRAI rd rs1 sh =>
    if sh < 32 then step1 rd ((r.get rs1).map (fun a => a.sshiftRight sh)) else none
  | _ => none

def rxExecAluR (nextPc : BitVec 32) (op : Operation) (s : RxState) : Option RxState :=
  let r := s.regs
  let step2 (rd rs1 rs2 : Reg) (f : BitVec 32 → BitVec 32 → BitVec 32) : Option RxState :=
    some
      { s with
        pc := nextPc, dt := s.dt + 1,
        regs := r.set rd (rxOptBin f (r.get rs1) (r.get rs2)) }
  match op with
  | .ADD rd rs1 rs2  => step2 rd rs1 rs2 (· + ·)
  | .SUB rd rs1 rs2  => step2 rd rs1 rs2 (· - ·)
  | .MUL rd rs1 rs2   => step2 rd rs1 rs2 (· * ·)
  | .MULHU rd rs1 rs2 => step2 rd rs1 rs2 rvMulhu
  | .SLL rd rs1 rs2  => step2 rd rs1 rs2 (fun a b => a <<< (b.toNat % 32))
  | .SLT rd rs1 rs2  => step2 rd rs1 rs2 (fun a b => if a.slt b then 1#32 else 0#32)
  | .SLTU rd rs1 rs2 => step2 rd rs1 rs2 (fun a b => if a.ult b then 1#32 else 0#32)
  | .XOR rd rs1 rs2  => step2 rd rs1 rs2 (· ^^^ ·)
  | .SRL rd rs1 rs2  => step2 rd rs1 rs2 (fun a b => a >>> (b.toNat % 32))
  | .SRA rd rs1 rs2  => step2 rd rs1 rs2 (fun a b => a.sshiftRight (b.toNat % 32))
  | .OR rd rs1 rs2   => step2 rd rs1 rs2 (· ||| ·)
  | .AND rd rs1 rs2  => step2 rd rs1 rs2 (· &&& ·)
  | _ => none

def rxExecCtrl (nextPc : BitVec 32) (op : Operation) (s : RxState) : Option RxState :=
  let r := s.regs
  let br (cond : Bool) (imm : Int64) : Option RxState :=
    let dst := if cond then s.pc + imm.toBitVec.setWidth 32 else nextPc
    if dst.toNat % 2 = 0 then some { s with pc := dst, dt := s.dt + 1 } else none
  match op with
  | .LUI rd (.int64 imm) =>
    some
      { s with
        pc := nextPc, dt := s.dt + 1,
        regs := r.set rd (some (imm.toBitVec.setWidth 32 <<< 12)) }
  | .AUIPC rd (.int64 imm) =>
    some
      { s with
        pc := nextPc, dt := s.dt + 1,
        regs := r.set rd (some (s.pc + (imm.toBitVec.setWidth 32 <<< 12))) }
  | .JAL rd (.int64 imm) =>
    let dst := s.pc + imm.toBitVec.setWidth 32
    if dst.toNat % 2 = 0 then some
      { s with
        pc := dst, dt := s.dt + 1,
        regs := r.set rd (some nextPc) }
    else none
  | .JALR rd rs1 (.int64 imm) =>
    match r.get rs1 with
    | some base =>
      let dst := (base + imm.toBitVec.setWidth 32) &&& ~~~1#32
      if dst.toNat % 2 = 0 then some
        { s with
          pc := dst, dt := s.dt + 1,
          regs := r.set rd (some nextPc) }
      else none
    | none => none
  | .BEQ r1 r2 (.int64 imm) =>
    match r.get r1, r.get r2 with | some a, some b => br (a == b) imm | _, _ => none
  | .BNE r1 r2 (.int64 imm) =>
    match r.get r1, r.get r2 with | some a, some b => br (a != b) imm | _, _ => none
  | .BLT r1 r2 (.int64 imm) =>
    match r.get r1, r.get r2 with | some a, some b => br (a.slt b) imm | _, _ => none
  | .BGE r1 r2 (.int64 imm) =>
    match r.get r1, r.get r2 with | some a, some b => br (!a.slt b) imm | _, _ => none
  | .BLTU r1 r2 (.int64 imm) =>
    match r.get r1, r.get r2 with | some a, some b => br (a.ult b) imm | _, _ => none
  | .BGEU r1 r2 (.int64 imm) =>
    match r.get r1, r.get r2 with | some a, some b => br (!a.ult b) imm | _, _ => none
  | .FENCE _ _ | .FENCE_I | .CFLUSH_D_L1 => some { s with pc := nextPc, dt := s.dt + 1 }
  | _ => none

def rxSextVal (mw : MemWidth) (signed : Bool) (v : BitVec 32) : BitVec 32 :=
  if !signed then v
  else match mw with
    | .W8  => (v.setWidth 8).signExtend 32
    | .W16 => (v.setWidth 16).signExtend 32
    | _    => v

def rxExecMem (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (nextPc : BitVec 32) (op : Operation) (s : RxState) : Option RxState :=
  let r := s.regs
  let doLoad (rd : Reg) (breg : Reg) (imm : Int64) (mw : MemWidth) (signed : Bool) :
      Option RxState :=
    match r.get breg with
    | none => none
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      if !isAligned mw addr then none
      else if realUnmappedAddrB addr then
        if !isBioM0AddrB addr then
          let rv := (mmioVal s.dt addr mw.bits).map (fun v =>
            let mask := if mw == .W8 then v &&& 0xFF#32
                        else if mw == .W16 then v &&& 0xFFFF#32 else v
            rxSextVal mw signed mask)
          some { s with pc := nextPc, dt := s.dt + 1, regs := r.set rd rv }
        else none
      else match rxReadRo seed addr mw with
        | some v =>
            some
              { s with
                pc := nextPc, dt := s.dt + 1,
                regs := r.set rd (some (rxSextVal mw signed v)) }
        | none =>
          match rxSramLoad s.sramLo s.sramHi addr mw with
          | some ov =>
              some
                { s with
                  pc := nextPc, dt := s.dt + 1,
                  regs := r.set rd (ov.map (rxSextVal mw signed)) }
          | none => none
  let doStore (rs2 breg : Reg) (imm : Int64) (mw : MemWidth) : Option RxState :=
    match r.get breg with
    | none => none
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      if !isAligned mw addr then none
      else if realUnmappedAddrB addr then
        if !isBioM0AddrB addr then some { s with pc := nextPc, dt := s.dt + 1 } else none
      else match rxSramStore s.sramLo s.sramHi addr mw (r.get rs2) with
        | some (sLo', sHi') =>
          some { s with pc := nextPc, dt := s.dt + 1, sramLo := sLo', sramHi := sHi' }
        | none => none
  match op with
  | .LB rd ⟨b, .int64 imm⟩  => doLoad rd b imm .W8 true
  | .LH rd ⟨b, .int64 imm⟩  => doLoad rd b imm .W16 true
  | .LW rd ⟨b, .int64 imm⟩  => doLoad rd b imm .W32 false
  | .LBU rd ⟨b, .int64 imm⟩ => doLoad rd b imm .W8 false
  | .LHU rd ⟨b, .int64 imm⟩ => doLoad rd b imm .W16 false
  | .SB rs2 ⟨b, .int64 imm⟩ => doStore rs2 b imm .W8
  | .SH rs2 ⟨b, .int64 imm⟩ => doStore rs2 b imm .W16
  | .SW rs2 ⟨b, .int64 imm⟩ => doStore rs2 b imm .W32
  | .AMO_W .or rd rs1 rs2 =>
    match r.get rs1 with
    | none => none
    | some addr =>
      if !isAligned .W32 addr then none
      else match rxSramLoad s.sramLo s.sramHi addr .W32 with
        | none => none
        | some oldOpt =>
          let nvOpt := rxOptBin (· ||| ·) oldOpt (r.get rs2)
          match rxSramStore s.sramLo s.sramHi addr .W32 nvOpt with
          | some (sLo', sHi') =>
            some
              { s with
                pc := nextPc, dt := s.dt + 1, regs := r.set rd oldOpt, sramLo := sLo',
                sramHi := sHi' }
          | none => none
  | _ => none

def rxExecOp (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (sz : Nat) (op : Operation) (s : RxState) : Option RxState :=
  let nextPc := s.pc + BitVec.ofNat 32 sz
  match rxExecAluI nextPc op s with
  | some s' => some s'
  | none =>
    match rxExecAluR nextPc op s with
    | some s' => some s'
    | none =>
      match rxExecCtrl nextPc op s with
      | some s' => some s'
      | none => rxExecMem seed mmioVal nextPc op s

/-- Single cached step checking `avoidB s.pc = true` and fetching from `cache`. -/
def rxStep (cache : RxCache) (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (avoidB : BitVec 32 → Bool) (s : RxState) : Option RxState :=
  let n := s.pc.toNat
  if !(avoidB s.pc && 0x6000_0000 ≤ n && n < 0x6000_0000 + 0x14004 && n % 2 == 0) then none
  else match cache.get 8 ((n - 0x6000_0000) / 2) with
    | none => none
    | some (sz, op) =>
      match rxExecOp seed mmioVal sz op s with
      | none => none
      | some ⟨pc', dt', regs', sLo', sHi'⟩ =>
        if pc' == 0#32 && dt' == 0 then none
        else some ⟨pc', dt', regs', sLo', sHi'⟩

/-- Balanced `2^d`-step executor (shallow `O(d)` stack depth in Lean's kernel!). -/
def rxRunPow2 (cache : RxCache) (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (avoidB : BitVec 32 → Bool) : Nat → RxState → Option RxState
  | 0, s => rxStep cache seed mmioVal avoidB s
  | d + 1, s =>
    match rxRunPow2 cache seed mmioVal avoidB d s with
    | none => none
    | some s1 => rxRunPow2 cache seed mmioVal avoidB d s1

/-- Exact `n`-step balanced executor (fuel `f` ≥ `log2 n + 1`). -/
def rxRunN (cache : RxCache) (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (avoidB : BitVec 32 → Bool) : Nat → Nat → RxState → Option RxState
  | 0, n, s => if n == 0 then some s else none
  | f + 1, n, s =>
    if n == 0 then some s
    else if n == 1 then rxStep cache seed mmioVal avoidB s
    else
      let half := n / 2
      match rxRunN cache seed mmioVal avoidB f half s with
      | none => none
      | some s1 => rxRunN cache seed mmioVal avoidB f (n - half) s1

end -- @[expose] public section

/-! ## 4. Soundness of `rxStep` & `rxRunN` (`<= std3`) -/

private theorem rx_optMap_eq {f : BitVec 32 → BitVec 32} {oa : Option (BitVec 32)} {a : BitVec 32}
    (ha : ∀ x, oa = some x → x = a) : ∀ y, oa.map f = some y → y = f a := by
  intro y hy; cases oa with
  | none => cases hy
  | some x => simp only [Option.map_some, Option.some.injEq] at hy; rw [← hy, ha x rfl]

private theorem rx_optBin_eq {f : BitVec 32 → BitVec 32 → BitVec 32}
    {oa ob : Option (BitVec 32)} {a b : BitVec 32}
    (ha : ∀ x, oa = some x → x = a) (hb : ∀ x, ob = some x → x = b) :
    ∀ y, rxOptBin f oa ob = some y → y = f a b := by
  intro y hy; cases oa with
  | none => cases hy
  | some x1 =>
    cases ob with
    | none => cases hy
    | some x2 => simp only [rxOptBin, Option.some.injEq] at hy; rw [← hy, ha x1 rfl, hb x2 rfl]

private theorem rx_step_reg_only {env : MmioEnv 32} {t0 : Nat} {x : BitVec 32}
    {s : RxState} {st : MmioState 32} {sz : Nat} {op : Operation}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : RxStateMatches t0 s st)
    (hd : boot0FetchDecode s.pc = some (sz, ⟨op⟩))
    (rd : Reg) (v : BitVec 32) (sv : Option (BitVec 32))
    (hv : ∀ y, sv = some y → y = v)
    (hEval : ∀ uCause, evalEffectsMmio bao1xCfg.priv env
      ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
        pc64 s.pc⟩
      st.tick st.mmioLog (execDecoded bao1xCfg
        ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
         pc64 s.pc⟩ sz ⟨op⟩ .done) uCause =
      some (⟨{ st.mach.data with
               regs := st.mach.data.regs.set rd v
               csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
             pc64 (s.pc + BitVec.ofNat 32 sz)⟩, st.mmioLog)) :
    ∃ st', Boot0Step env st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      RxStateMatches t0 { s with pc := s.pc + BitVec.ofNat 32 sz, dt := s.dt + 1,
                                 regs := s.regs.set rd sv } st' := by
  refine ⟨_, boot0Step_of_eval hM.1 hd hEval, hInv, nonSramEq_refl _,
    boot0NoBioMmio_refl _, IrqCsrsEq.refl _,
    rfl, by dsimp only; rw [hM.2.1]; omega, rxRegs_set_agrees hM.2.2.1 rd v sv hv, hM.2.2.2.1,
      hM.2.2.2.2⟩

private theorem rx_execAluI_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {s s' : RxState} {st : MmioState 32} {sz : Nat} {op : Operation}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : RxStateMatches t0 s st)
    (hd : boot0FetchDecode s.pc = some (sz, ⟨op⟩))
    (hStep : rxExecAluI (s.pc + BitVec.ofNat 32 sz) op s = some s') :
    ∃ st', Boot0Step env st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      RxStateMatches t0 s' st' := by
  unfold rxExecAluI at hStep
  cases op with
  | ADDI rd rs1 imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hStep; injection hStep with hEq; subst hEq
      refine rx_step_reg_only hInv hM hd rd
        (st.mach.data.regs.get rs1 + imm.toBitVec.setWidth 32) _
        (rx_optMap_eq (fun y hy => (hM.2.2.1 rs1 y hy).symm)) ?_
      intro uCause; unfold execDecoded Instr.interp Operation.interp ConstExpr.interp!
      dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, Config.xlen, bao1xCfg]
      rw [pc64_add_nat]
    | _ => cases hStep
  | SLTI rd rs1 imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hStep; injection hStep with hEq; subst hEq
      refine rx_step_reg_only hInv hM hd rd
        (if (st.mach.data.regs.get rs1).slt (imm.toBitVec.setWidth 32) then 1#32 else 0#32) _
        (rx_optMap_eq (fun y hy => (hM.2.2.1 rs1 y hy).symm)) ?_
      intro uCause; unfold execDecoded Instr.interp Operation.interp ConstExpr.interp!
      dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, Config.xlen, bao1xCfg]
      rw [pc64_add_nat]
    | _ => cases hStep
  | SLTIU rd rs1 imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hStep; injection hStep with hEq; subst hEq
      refine rx_step_reg_only hInv hM hd rd
        (if (st.mach.data.regs.get rs1).ult (imm.toBitVec.setWidth 32) then 1#32 else 0#32) _
        (rx_optMap_eq (fun y hy => (hM.2.2.1 rs1 y hy).symm)) ?_
      intro uCause; unfold execDecoded Instr.interp Operation.interp ConstExpr.interp!
      dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, Config.xlen, bao1xCfg]
      rw [pc64_add_nat]
    | _ => cases hStep
  | XORI rd rs1 imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hStep; injection hStep with hEq; subst hEq
      refine rx_step_reg_only hInv hM hd rd
        (st.mach.data.regs.get rs1 ^^^ imm.toBitVec.setWidth 32) _
        (rx_optMap_eq (fun y hy => (hM.2.2.1 rs1 y hy).symm)) ?_
      intro uCause; unfold execDecoded Instr.interp Operation.interp ConstExpr.interp!
      dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, Config.xlen, bao1xCfg]
      rw [pc64_add_nat]
    | _ => cases hStep
  | ORI rd rs1 imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hStep; injection hStep with hEq; subst hEq
      refine rx_step_reg_only hInv hM hd rd
        (st.mach.data.regs.get rs1 ||| imm.toBitVec.setWidth 32) _
        (rx_optMap_eq (fun y hy => (hM.2.2.1 rs1 y hy).symm)) ?_
      intro uCause; unfold execDecoded Instr.interp Operation.interp ConstExpr.interp!
      dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, Config.xlen, bao1xCfg]
      rw [pc64_add_nat]
    | _ => cases hStep
  | ANDI rd rs1 imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hStep; injection hStep with hEq; subst hEq
      refine rx_step_reg_only hInv hM hd rd
        (st.mach.data.regs.get rs1 &&& imm.toBitVec.setWidth 32) _
        (rx_optMap_eq (fun y hy => (hM.2.2.1 rs1 y hy).symm)) ?_
      intro uCause; unfold execDecoded Instr.interp Operation.interp ConstExpr.interp!
      dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, Config.xlen, bao1xCfg]
      rw [pc64_add_nat]
    | _ => cases hStep
  | SLLI rd rs1 sh =>
    dsimp only at hStep; split at hStep
    · rename_i hSh; injection hStep with hEq; subst hEq
      refine rx_step_reg_only hInv hM hd rd (st.mach.data.regs.get rs1 <<< sh) _
        (rx_optMap_eq (fun y hy => (hM.2.2.1 rs1 y hy).symm)) ?_
      intro uCause; unfold execDecoded Instr.interp Operation.interp
      dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, Config.xlen, Xlen.bits,
        bao1xCfg]
      rw [decide_eq_true hSh]; dsimp only [evalEffectsMmio]; rw [pc64_add_nat]
    · cases hStep
  | SRLI rd rs1 sh =>
    dsimp only at hStep; split at hStep
    · rename_i hSh; injection hStep with hEq; subst hEq
      refine rx_step_reg_only hInv hM hd rd (st.mach.data.regs.get rs1 >>> sh) _
        (rx_optMap_eq (fun y hy => (hM.2.2.1 rs1 y hy).symm)) ?_
      intro uCause; unfold execDecoded Instr.interp Operation.interp
      dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, Config.xlen, Xlen.bits,
        bao1xCfg]
      rw [decide_eq_true hSh]; dsimp only [evalEffectsMmio]; rw [pc64_add_nat]; rfl
    · cases hStep
  | SRAI rd rs1 sh =>
    dsimp only at hStep; split at hStep
    · rename_i hSh; injection hStep with hEq; subst hEq
      refine rx_step_reg_only hInv hM hd rd ((st.mach.data.regs.get rs1).sshiftRight sh) _
        (rx_optMap_eq (fun y hy => (hM.2.2.1 rs1 y hy).symm)) ?_
      intro uCause; unfold execDecoded Instr.interp Operation.interp
      dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, Config.xlen, Xlen.bits,
        bao1xCfg]
      have hDecT : decide (sh < 32) = true := decide_eq_true hSh
      rw [hDecT]; dsimp only [evalEffectsMmio]; rw [pc64_add_nat]
    · cases hStep
  | _ => cases hStep

private theorem rx_execAluR_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {s s' : RxState} {st : MmioState 32} {sz : Nat} {op : Operation}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : RxStateMatches t0 s st)
    (hd : boot0FetchDecode s.pc = some (sz, ⟨op⟩))
    (hStep : rxExecAluR (s.pc + BitVec.ofNat 32 sz) op s = some s') :
    ∃ st', Boot0Step env st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      RxStateMatches t0 s' st' := by
  unfold rxExecAluR at hStep
  cases op with
  | ADD rd r1 r2 | SUB rd r1 r2 | MUL rd r1 r2 | MULHU rd r1 r2 | SLL rd r1 r2 | SLT rd r1 r2
  | SLTU rd r1 r2 | XOR rd r1 r2 | SRL rd r1 r2 | SRA rd r1 r2 | OR rd r1 r2 | AND rd r1 r2 =>
    dsimp only at hStep; injection hStep with hEq; subst hEq
    refine rx_step_reg_only hInv hM hd rd _ _
      (rx_optBin_eq (fun y hy => (hM.2.2.1 r1 y hy).symm)
        (fun y hy => (hM.2.2.1 r2 y hy).symm)) ?_
    intro uCause; unfold execDecoded Instr.interp Operation.interp
    dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, Config.xlen, Xlen.bits,
      Config.hasM, Config.rv32imacM, bao1xCfg]
    simp only [pc64_add_nat]; try rfl
  | _ => cases hStep

private theorem rx_execCtrl_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {s s' : RxState} {st : MmioState 32} {sz : Nat} {op : Operation}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : RxStateMatches t0 s st)
    (hd : boot0FetchDecode s.pc = some (sz, ⟨op⟩))
    (hStep : rxExecCtrl (s.pc + BitVec.ofNat 32 sz) op s = some s') :
    ∃ st', Boot0Step env st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      RxStateMatches t0 s' st' := by
  unfold rxExecCtrl at hStep
  cases op with
  | LUI rd imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hStep; injection hStep with hEq; subst hEq
      refine rx_step_reg_only hInv hM hd rd (imm.toBitVec.setWidth 32 <<< 12) _
        (fun _ h => (Option.some.inj h).symm) ?_
      intro uCause; unfold execDecoded Instr.interp Operation.interp ConstExpr.interp!
      dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, Config.xlen, Xlen.bits,
        bao1xCfg]
      rw [BitVec.signExtend_eq, pc64_add_nat]
    | _ => cases hStep
  | AUIPC rd imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hStep; injection hStep with hEq; subst hEq
      refine rx_step_reg_only hInv hM hd rd (s.pc + (imm.toBitVec.setWidth 32 <<< 12)) _
        (fun _ h => (Option.some.inj h).symm) ?_
      intro uCause; unfold execDecoded Instr.interp Operation.interp ConstExpr.interp!
      dsimp only [evalEffectsMmio, MachineData.setReg, Config.bits, Config.xlen, Xlen.bits,
        bao1xCfg]
      rw [pc64_add_nat, pc32_pc64, BitVec.signExtend_eq]
    | _ => cases hStep
  | JAL rd imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hStep; split at hStep
      · rename_i hAl; injection hStep with hEq; subst hEq
        refine ⟨_, boot0Step_jal hM.1 hd rfl hAl,
          hInv, nonSramEq_refl _, boot0NoBioMmio_refl _, IrqCsrsEq.refl _,
          rfl, by dsimp only; rw [hM.2.1]; omega,
          rxRegs_set_agrees hM.2.2.1 rd _ _ (fun _ h => (Option.some.inj h).symm),
          hM.2.2.2.1, hM.2.2.2.2⟩
      · cases hStep
    | _ => cases hStep
  | JALR rd rs1 imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hStep
      cases hB : s.regs.get rs1 with
      | none => rw [hB] at hStep; cases hStep
      | some base =>
        rw [hB] at hStep; dsimp only at hStep
        split at hStep
        · rename_i hAl; injection hStep with hEq; subst hEq
          have hBase := hM.2.2.1 rs1 base hB
          obtain ⟨st', hSt, hPc', hD', hR', hC', hL', hT'⟩ :=
            boot0Step_jalr_ex (env := env) (st := st) hM.1 hd (tgt := (base +
              imm.toBitVec.setWidth 32) &&& ~~~1#32)
              (by rw [hBase]) hAl
          exact ⟨st', hSt, hD'.symm ▸ hInv, hD'.symm ▸ nonSramEq_refl _,
            boot0NoBioMmio_of_log_eq hL', by rw [hC']; exact IrqCsrsEq.refl _,
            hPc', by dsimp only; rw [hT', hM.2.1]; omega,
            hR'.symm ▸ rxRegs_set_agrees hM.2.2.1 rd _ _ (fun _ h => (Option.some.inj h).symm),
            hD'.symm ▸ hM.2.2.2.1, hD'.symm ▸ hM.2.2.2.2⟩
        · cases hStep
    | _ => cases hStep
  | BEQ r1 r2 imm|BNE r1 r2 imm|BLT r1 r2 imm|BGE r1 r2 imm|BLTU r1 r2 imm|BGEU r1 r2 imm =>
    cases imm with
    | int64 imm =>
      dsimp only at hStep
      cases h1 : s.regs.get r1 with
      | none => rw [h1] at hStep; cases hStep
      | some a =>
        cases h2 : s.regs.get r2 with
        | none => rw [h1, h2] at hStep; cases hStep
        | some b =>
          rw [h1, h2] at hStep; dsimp only at hStep
          have hr1 := hM.2.2.1 r1 a h1; have hr2 := hM.2.2.1 r2 b h2
          split at hStep
          · rename_i hC
            split at hStep
            · rename_i hAl; injection hStep with hEq; subst hEq
              refine
                ⟨{ mach :=
                    ⟨{ st.mach.data with
                        csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                      pc64 (s.pc + imm.toBitVec.setWidth 32)⟩,
                   mmioLog := st.mmioLog, tick := st.tick + 1 },
                boot0Step_of_eval hM.1 hd (fun uCause => by
                  unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
                  dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg]
                  rw [hr1, hr2, pc64_add_int64_setWidth32]
                  simp only [hC, hAl, ↓reduceIte, pc64]; rfl),
                hInv, nonSramEq_refl _, boot0NoBioMmio_refl _, IrqCsrsEq.refl _,
                rfl, by dsimp only; rw [hM.2.1]; omega, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2⟩
            · cases hStep
          · rename_i hC
            split at hStep
            · rename_i hAl; injection hStep with hEq; subst hEq
              refine
                ⟨{ mach :=
                    ⟨{ st.mach.data with
                        csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                      pc64 (s.pc + BitVec.ofNat 32 sz)⟩,
                   mmioLog := st.mmioLog, tick := st.tick + 1 },
                boot0Step_of_eval hM.1 hd (fun uCause => by
                  unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
                  dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg]
                  rw [hr1, hr2]
                  simp only [hC, Bool.false_eq_true, ↓reduceIte, pc64_add_nat]; rfl),
                hInv, nonSramEq_refl _, boot0NoBioMmio_refl _, IrqCsrsEq.refl _,
                rfl, by dsimp only; rw [hM.2.1]; omega, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2⟩
            · cases hStep
    | _ => cases hStep
  | FENCE _ _ | FENCE_I =>
    dsimp only at hStep; injection hStep with hEq; subst hEq
    refine
      ⟨
        { mach :=
          ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                pc64 (s.pc + BitVec.ofNat 32 sz)⟩,
              mmioLog := st.mmioLog, tick := st.tick + 1 },
      boot0Step_of_eval hM.1 hd (fun uCause => by
        unfold execDecoded Instr.interp Operation.interp
        dsimp only [evalEffectsMmio, Config.bits, Config.xlen, Xlen.bits, bao1xCfg]
        rw [pc64_add_nat]),
      hInv, nonSramEq_refl _, boot0NoBioMmio_refl _, IrqCsrsEq.refl _,
      rfl, by dsimp only; rw [hM.2.1]; omega, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2⟩
  | CFLUSH_D_L1 =>
    dsimp only at hStep; injection hStep with hEq; subst hEq
    refine
      ⟨
        { mach :=
          ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                pc64 (s.pc + BitVec.ofNat 32 sz)⟩,
              mmioLog := st.mmioLog, tick := st.tick + 1 },
      boot0Step_of_eval hM.1 hd (fun uCause => by
        unfold execDecoded Instr.interp Operation.interp
        dsimp only [evalEffectsMmio, Config.bits, Config.xlen, Xlen.bits, Config.hasCflush,
          Config.rv32imacM, bao1xCfg]
        rw [pc64_add_nat]),
      hInv, nonSramEq_refl _, boot0NoBioMmio_refl _, IrqCsrsEq.refl _,
      rfl, by dsimp only; rw [hM.2.1]; omega, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2⟩
  | _ => cases hStep

/-! ### Memory & Unmapped-MMIO Soundness Lemmas -/

private theorem mem_loadInt_w_of_bytes {dmem : Mem 32} {addr : BitVec 32} {bs : List UInt8}
    (hAt : ∀ i (hi : i < bs.length), dmem.get? (addr + BitVec.ofNat 32 i) = some bs[i]) :
    Mem.loadInt dmem addr bs.length = some (Int.ofBytes bs) := by
  rw [LeanQbe.T.mem_loadInt_def, mem_loadBytes_eq_some_of_get? hAt]; rfl

private theorem rx_loadInt_of_eq {d1 d2 : Mem 32} {addr : BitVec 32} {w : Nat}
    (h : ∀ i < w, d2.get? (addr + BitVec.ofNat 32 i) = d1.get? (addr + BitVec.ofNat 32 i)) :
    Mem.loadInt d2 addr w = Mem.loadInt d1 addr w := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def]; congr 1
  rw [LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]; congr 1
  apply List.map_congr_left; intro i hi; exact h i (List.mem_range.mp hi)

private theorem rx_bv_ofInt_natCast (w n : Nat) :
    BitVec.ofInt w (n : Int) = BitVec.ofNat w n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  exact congrArg Int.toNat (Int.natCast_emod n (2 ^ w))

private theorem rxPackU16_toNat (b0 b1 : UInt8) :
    (rxPackU16 b0 b1).toNat = b0.toNat + 256 * b1.toNat := by
  unfold rxPackU16
  rw [BitVec.toNat_append, shift_or_eq_add _ _ 8 (BitVec.isLt _)]
  have h0 : b0.toBitVec.toNat = b0.toNat := rfl
  have h1 : b1.toBitVec.toNat = b1.toNat := rfl
  rw [h0, h1]; omega

private theorem rxPackU32_toNat (b0 b1 b2 b3 : UInt8) :
    (rxPackU32 b0 b1 b2 b3).toNat =
      b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) := by
  unfold rxPackU32
  rw [BitVec.toNat_append, shift_or_eq_add _ _ 24 (BitVec.isLt _),
      BitVec.toNat_append, shift_or_eq_add _ _ 16 (BitVec.isLt _),
      BitVec.toNat_append, shift_or_eq_add _ _ 8 (BitVec.isLt _)]
  have h0 : b0.toBitVec.toNat = b0.toNat := rfl
  have h1 : b1.toBitVec.toNat = b1.toNat := rfl
  have h2 : b2.toBitVec.toNat = b2.toNat := rfl
  have h3 : b3.toBitVec.toNat = b3.toNat := rfl
  rw [h0, h1, h2, h3]; omega

private theorem mem_loadInt_get?_u8 {dmem : Mem 32} {addr : BitVec 32} {b : UInt8}
    (h : dmem.get? addr = some b) : Mem.loadInt dmem addr 1 = some (b.toNat : Int) := by
  have h1 := mem_loadInt_w_of_bytes (dmem := dmem) (addr := addr) (bs := [b]) (fun i hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simpa using h)
  simpa [Int.ofBytes] using h1

private theorem rx_get?_of_loadInt_1 {dmem : Mem 32} {a : BitVec 32} {u : UInt8}
    (hl : Mem.loadInt dmem a 1 = some (u.toNat : Int)) : dmem.get? a = some u := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at hl
  simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, List.mapM_cons,
    List.mapM_nil, id_eq, Option.pure_def, Option.bind_eq_bind] at hl
  cases hg : dmem.get? a with
  | none => rw [hg] at hl; simp at hl
  | some u' =>
    rw [hg] at hl; simp only [Option.bind_some, Option.map_some, Option.some.injEq,
      Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul, Int.zero_add] at hl
    have hEq : u'.toNat = u.toNat := by omega
    cases u; cases u'; exact congrArg some (congrArg UInt8.ofBitVec (BitVec.eq_of_toNat_eq hEq))

private theorem rxReadRoByte_boot0 {dmem : Mem 32} {addr : BitVec 32}
    (hRom : ∀ off < bao1xBoot0Size, Mem.loadInt dmem (BOOT0_START + BitVec.ofNat 32 off) 1 =
      some ((boot0ByteAt off).toNat : Int))
    (hLo : 0x6000_0000 ≤ addr.toNat) (hHi : addr.toNat < 0x6000_0000 + 93296) :
    dmem.get? addr = some (boot0ByteAt (addr.toNat - 0x6000_0000)) := by
  have hB0 : BOOT0_START.toNat = 0x6000_0000 := rfl
  have hSz0 : bao1xBoot0Size = 93296 := rfl
  have hL := hRom (addr.toNat - 0x6000_0000) (by omega)
  have hAE : BOOT0_START + BitVec.ofNat 32 (addr.toNat - 0x6000_0000) = addr := by
    apply BitVec.eq_of_toNat_eq; rw [bv32_add_ofNat_toNat (by omega)]; omega
  rw [hAE] at hL; exact rx_get?_of_loadInt_1 hL

private theorem rxReadRoByte_stage1 (stage1 : ByteArray) (hSz1 : stage1.size = 1056)
    {dmem : Mem 32} {addr : BitVec 32}
    (hS1 : ∀ off, off + 4 ≤ stage1.size →
      Mem.loadInt dmem (BOOT1_START + BitVec.ofNat 32 off) 4 =
        some ((FiveCore.readU32LE stage1 off).toNat : Int))
    (hLo : 0x6002_0000 ≤ addr.toNat) (hHi : addr.toNat < 0x6002_0000 + 1056) :
    dmem.get? addr = some (UInt8.ofBitVec
      ((FiveCore.readU32LE stage1 (4 * ((addr.toNat - 0x6002_0000) / 4))).extractLsb'
        (8 * ((addr.toNat - 0x6002_0000) % 4)) 8)) := by
  have hB1 : BOOT1_START.toNat = 0x6002_0000 := rfl
  let off := addr.toNat - 0x6002_0000
  have hW := hS1 (4 * (off / 4)) (by omega)
  have hB := memLoadU8_of_loadU32 hW (off % 4) (by omega)
  have hAE : BOOT1_START + BitVec.ofNat 32 (4 * (off / 4)) + BitVec.ofNat 32 (off % 4) = addr := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv32_add_ofNat_toNat (by omega)]; omega
  rw [hAE] at hB; exact rx_get?_of_loadInt_1 hB

private theorem rxReadRoByte_seed {x : BitVec 32} {dmem : Mem 32} {addr : BitVec 32}
    (hSeed : memLoadU32 dmem FIVE_CORE_SEED_ADDR x)
    (hLo : 0x6002_0500 ≤ addr.toNat) (hHi : addr.toNat < 0x6002_0504) :
    dmem.get? addr = some (UInt8.ofBitVec (x.extractLsb' (8 * (addr.toNat - 0x6002_0500)) 8)) := by
  have hSd : FIVE_CORE_SEED_ADDR.toNat = 0x6002_0500 := rfl
  have hB := memLoadU8_of_loadU32 hSeed (addr.toNat - 0x6002_0500) (by omega)
  have hAE : FIVE_CORE_SEED_ADDR + BitVec.ofNat 32 (addr.toNat - 0x6002_0500) = addr := by
    apply BitVec.eq_of_toNat_eq; rw [bv32_add_ofNat_toNat (by omega)]; omega
  rw [hAE] at hB; exact rx_get?_of_loadInt_1 hB

private theorem rxReadRoByte_owc {dmem : Mem 32} {addr : BitVec 32}
    (hOwc : ∀ off < 4096, dmem.get? (ONEWAY_START + BitVec.ofNat 32 off) = some (realOwcByteAt off))
    (hLo : 0x603d_a000 ≤ addr.toNat) (hHi : addr.toNat < 0x603d_b000) :
    dmem.get? addr = some (realOwcByteAt (addr.toNat - 0x603d_a000)) := by
  have hOw : ONEWAY_START.toNat = 0x603d_a000 := rfl
  have hAE : ONEWAY_START + BitVec.ofNat 32 (addr.toNat - 0x603d_a000) = addr := by
    apply BitVec.eq_of_toNat_eq; rw [bv32_add_ofNat_toNat (by omega)]; omega
  have hG := hOwc (addr.toNat - 0x603d_a000) (by omega); rwa [hAE] at hG

private theorem rxReadRoByteGen_sound (stage1 : ByteArray) (hSz1 : stage1.size = 1056)
    {x : BitVec 32} {dmem : Mem 32} {addr : BitVec 32} {b : UInt8}
    (hRom : ∀ off < bao1xBoot0Size, Mem.loadInt dmem (BOOT0_START + BitVec.ofNat 32 off) 1 =
      some ((boot0ByteAt off).toNat : Int))
    (hS1 : ∀ off, off + 4 ≤ stage1.size →
      Mem.loadInt dmem (BOOT1_START + BitVec.ofNat 32 off) 4 =
        some ((FiveCore.readU32LE stage1 off).toNat : Int))
    (hSeed : memLoadU32 dmem FIVE_CORE_SEED_ADDR x)
    (hOwc : ∀ off < 4096, dmem.get? (ONEWAY_START + BitVec.ofNat 32 off) = some (realOwcByteAt off))
    (h : rxReadRoByteGen stage1 x addr = some b) :
    dmem.get? addr = some b := by
  unfold rxReadRoByteGen at h
  dsimp only at h
  split at h
  · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hEq := Option.some.inj h; subst hEq; exact rxReadRoByte_boot0 hRom hc.1 hc.2
  · split at h
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hEq := Option.some.inj h; subst hEq; exact rxReadRoByte_stage1 stage1 hSz1 hS1 hc.1 hc.2
    · split at h
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hEq := Option.some.inj h; subst hEq; exact rxReadRoByte_seed hSeed hc.1 hc.2
      · split at h
        · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have hEq := Option.some.inj h; subst hEq; exact rxReadRoByte_owc hOwc hc.1 hc.2
        · cases h

private theorem rxReadRoByte_sound {x : BitVec 32} {dmem : Mem 32} {addr : BitVec 32} {b : UInt8}
    (hInv : FiveCoreRealMemInv x dmem) (h : rxReadRoByte x addr = some b) :
    dmem.get? addr = some b :=
  rxReadRoByteGen_sound vexStage1Bytes vexStage1_partition_and_rodata_exact.2.2.2.1
    hInv.1.2.1 hInv.2.2.1.2.1 hInv.2.2.1.2.2.1 hInv.2.2.2.1 h

private theorem rxReadRo_sound {x : BitVec 32} {dmem : Mem 32} {addr : BitVec 32}
    {mw : MemWidth} {v : BitVec 32}
    (hInv : FiveCoreRealMemInv x dmem) (h : rxReadRo x addr mw = some v) :
    ∃ raw : Int, Mem.loadInt dmem addr mw.bytes = some raw ∧
      (BitVec.ofInt mw.bits raw).zeroExtend 32 = v := by
  unfold rxReadRo at h
  cases mw with
  | W8 =>
    cases hb : rxReadRoByte x addr with
    | none => rw [hb] at h; cases h
    | some b0 =>
      rw [hb] at h; injection h with hv; subst hv
      refine ⟨b0.toNat, mem_loadInt_get?_u8 (rxReadRoByte_sound hInv hb), ?_⟩
      apply BitVec.eq_of_toNat_eq
      change (BitVec.setWidth 32 (BitVec.ofInt 8 (b0.toNat : Int))).toNat =
        (BitVec.setWidth 32 b0.toBitVec).toNat
      rw [rx_bv_ofInt_natCast, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have hlt := b0.toNat_lt; have hb0 : b0.toBitVec.toNat = b0.toNat := rfl
      rw [hb0, Nat.mod_eq_of_lt hlt]
  | W16 =>
    cases hb0 : rxReadRoByte x addr with
    | none => rw [hb0] at h; cases h
    | some b0 =>
      cases hb1 : rxReadRoByte x (addr + 1#32) with
      | none => rw [hb0, hb1] at h; cases h
      | some b1 =>
        rw [hb0, hb1] at h; injection h with hv; subst hv
        have hM :=
          mem_loadInt_w_of_bytes (dmem := dmem) (addr := addr) (bs := [b0, b1]) (fun i hi => by
          have hlt : i < 2 := by simpa using hi
          match i, hlt with
          | 0, _ => simpa using rxReadRoByte_sound hInv hb0
          | 1, _ => exact rxReadRoByte_sound hInv hb1)
        refine ⟨Int.ofBytes [b0, b1], hM, ?_⟩
        apply BitVec.eq_of_toNat_eq
        have hOB : Int.ofBytes [b0, b1] = ((b0.toNat + 256 * b1.toNat : Nat) : Int) := by
          simp [Int.ofBytes]; omega
        change (BitVec.setWidth 32 (BitVec.ofInt 16 _)).toNat = (BitVec.setWidth 32 _).toNat
        rw [hOB, rx_bv_ofInt_natCast, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
            BitVec.toNat_ofNat, rxPackU16_toNat]
        have hlt : b0.toNat + 256 * b1.toNat < 2 ^ 16 := by
          have := b0.toNat_lt; have := b1.toNat_lt; omega
        rw [Nat.mod_eq_of_lt hlt]
  | W32 =>
    cases hb0 : rxReadRoByte x addr with
    | none => rw [hb0] at h; cases h
    | some b0 =>
      cases hb1 : rxReadRoByte x (addr + 1#32) with
      | none => rw [hb0, hb1] at h; cases h
      | some b1 =>
        cases hb2 : rxReadRoByte x (addr + 2#32) with
        | none => rw [hb0, hb1, hb2] at h; cases h
        | some b2 =>
          cases hb3 : rxReadRoByte x (addr + 3#32) with
          | none => rw [hb0, hb1, hb2, hb3] at h; cases h
          | some b3 =>
            rw [hb0, hb1, hb2, hb3] at h; injection h with hv; subst hv
            have hM := mem_loadInt_w_of_bytes (dmem := dmem) (addr := addr) (bs := [b0, b1, b2, b3])
              (fun i hi => by
                have hlt : i < 4 := by simpa using hi
                match i, hlt with
                | 0, _ => simpa using rxReadRoByte_sound hInv hb0
                | 1, _ => exact rxReadRoByte_sound hInv hb1
                | 2, _ => exact rxReadRoByte_sound hInv hb2
                | 3, _ => exact rxReadRoByte_sound hInv hb3)
            refine ⟨Int.ofBytes [b0, b1, b2, b3], hM, ?_⟩
            apply BitVec.eq_of_toNat_eq
            have hOB : Int.ofBytes [b0, b1, b2, b3] =
                ((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) : Nat) : Int) :=
                  by
              simp [Int.ofBytes]; omega
            change (BitVec.setWidth 32 (BitVec.ofInt 32 _)).toNat = _
            rw [hOB, rx_bv_ofInt_natCast, BitVec.setWidth_eq, BitVec.toNat_ofNat, rxPackU32_toNat]
            have hlt : b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) < 2 ^ 32 :=
              by
              have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have :=
                b3.toNat_lt; omega
            rw [Nat.mod_eq_of_lt hlt]
  | W64 => cases h

private def rxFit (mw : MemWidth) (bOff : Nat) : Prop :=
  match mw with
  | .W8 => bOff < 4 | .W16 => bOff = 0 ∨ bOff = 2 | .W32 => bOff = 0 | .W64 => False

private theorem mem_loadInt_sub_of_u32 {dmem : Mem 32} {base : BitVec 32} {w : BitVec 32}
    (hW : Mem.loadInt dmem base 4 = some (w.toNat : Int))
    (mw : MemWidth) (bOff : Nat) (hFit : rxFit mw bOff) :
    ∃ raw : Int, Mem.loadInt dmem (base + BitVec.ofNat 32 bOff) mw.bytes = some raw ∧
      (BitVec.ofInt mw.bits raw).zeroExtend 32 =
        match mw with
        | .W8  => (w.extractLsb' (8 * bOff) 8).zeroExtend 32
        | .W16 => (w.extractLsb' (8 * bOff) 16).zeroExtend 32
        | .W32 => w
        | .W64 => 0#32 := by
  have hByte : ∀ k < 4, dmem.get? (base + BitVec.ofNat 32 k) =
      some (UInt8.ofBitVec (w.extractLsb' (8 * k) 8)) := by
    intro k hk
    have h8 := memLoadU8_of_loadU32 hW k hk
    unfold memLoadU8 at h8
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at h8
    simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, List.mapM_cons,
      List.mapM_nil, id_eq, Option.pure_def, Option.bind_eq_bind] at h8
    cases hg : dmem.get? (base + BitVec.ofNat 32 k) with
    | none => rw [hg] at h8; simp at h8
    | some b =>
      rw [hg] at h8; simp only [Option.bind_some, Option.map_some, Option.some.injEq,
        Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul, Int.zero_add] at h8
      exact congrArg some (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
        change b.toNat = (w.extractLsb' (8 * k) 8).toNat; omega)))
  cases mw with
  | W8 =>
    refine ⟨((w.extractLsb' (8 * bOff) 8).toNat : Int), mem_loadInt_get?_u8 (hByte bOff hFit), ?_⟩
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 32 (BitVec.ofInt 8 _)).toNat = (BitVec.setWidth 32 _).toNat
    rw [rx_bv_ofInt_natCast, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    exact congrArg (· % 2 ^ 32) (Nat.mod_eq_of_lt (BitVec.isLt _))
  | W16 =>
    have hLt1 : bOff + 1 < 4 := by rcases hFit with rfl | rfl <;> decide
    let b0 := UInt8.ofBitVec (w.extractLsb' (8 * bOff) 8)
    let b1 := UInt8.ofBitVec (w.extractLsb' (8 * (bOff + 1)) 8)
    have hM := mem_loadInt_w_of_bytes (dmem := dmem) (addr := base + BitVec.ofNat 32 bOff)
      (bs := [b0, b1]) (fun i hi => by
        have hlt : i < 2 := by simpa using hi
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        match i, hlt with
        | 0, _ => simpa [b0] using hByte bOff (by omega)
        | 1, _ => exact hByte (bOff + 1) hLt1)
    refine ⟨Int.ofBytes [b0, b1], hM, ?_⟩
    have hOB : Int.ofBytes [b0, b1] = ((w.extractLsb' (8 * bOff) 16).toNat : Int) := by
      simp only [Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul, Int.zero_add]
      have h0 : b0.toNat = (w.toNat / 2 ^ (8 * bOff)) % 256 := by
        change (w.extractLsb' (8 * bOff) 8).toNat = _
        rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      have h1 : b1.toNat = (w.toNat / 2 ^ (8 * (bOff + 1))) % 256 := by
        change (w.extractLsb' (8 * (bOff + 1)) 8).toNat = _
        rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      have h16 : (w.extractLsb' (8 * bOff) 16).toNat = (w.toNat / 2 ^ (8 * bOff)) % 65536 := by
        rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      have hDiv : w.toNat / 2 ^ (8 * (bOff + 1)) = (w.toNat / 2 ^ (8 * bOff)) / 256 := by
        rw [Nat.div_div_eq_div_mul, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add,
          show 8 * (bOff + 1) = 8 * bOff + 8 by omega]
      rw [h0, h1, h16, hDiv]; omega
    rw [hOB]; apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 32 (BitVec.ofInt 16 _)).toNat = (BitVec.setWidth 32 _).toNat
    rw [rx_bv_ofInt_natCast, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    exact congrArg (· % 2 ^ 32) (Nat.mod_eq_of_lt (BitVec.isLt _))
  | W32 =>
    have hb0 : bOff = 0 := hFit; subst hb0
    refine ⟨(w.toNat : Int), by simpa using hW, ?_⟩
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 32 (BitVec.ofInt 32 _)).toNat = w.toNat
    rw [rx_bv_ofInt_natCast, BitVec.setWidth_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt]
  | W64 => exact False.elim hFit

private theorem rxSramLoad_sound {sLo sHi : RxSram} {dmem : Mem 32} {addr : BitVec 32}
    {mw : MemWidth} {ov : Option (BitVec 32)}
    (hSram : SramMapped dmem)
    (hLo : RxSramAgrees 7 RX_SRAM_LO_BASE sLo dmem)
    (hHi : RxSramAgrees 6 RX_SRAM_HI_BASE sHi dmem)
    (hAl : isAligned mw addr = true)
    (hLoad : rxSramLoad sLo sHi addr mw = some ov) :
    InSramSpan addr mw.bytes ∧
    ∃ raw : Int, Mem.loadInt dmem addr mw.bytes = some raw ∧
      ∀ v, ov = some v → (BitVec.ofInt mw.bits raw).zeroExtend 32 = v := by
  have hCheck : ∀ (d : Nat) (base : BitVec 32) (t : RxSram),
      base.toNat % 4 = 0 →
      InSramSpan base (4 * 4 ^ d) →
      RxSramAgrees d base t dmem →
      base.toNat ≤ addr.toNat →
      addr.toNat + mw.bytes ≤ base.toNat + 4 * 4 ^ d →
      InSramSpan addr mw.bytes ∧
      ∃ raw : Int, Mem.loadInt dmem addr mw.bytes = some raw ∧
        ∀ v,
          (match t.get d ((addr.toNat - base.toNat) / 4) with
           | none => none
           | some w =>
             match mw with
             | .W8  => some ((w.extractLsb' (8 * ((addr.toNat - base.toNat) % 4)) 8).zeroExtend 32)
             | .W16 => some ((w.extractLsb' (8 * ((addr.toNat - base.toNat) % 4)) 16).zeroExtend 32)
             | .W32 => some w
             | .W64 => none) = some v →
          (BitVec.ofInt mw.bits raw).zeroExtend 32 = v := by
    intro d base t hBAl hBSpan hAgr hL1 hL2
    have hTop := sram_top_lt_pow32
    have hSpan : InSramSpan addr mw.bytes :=
      ⟨by have := hBSpan.1; omega, by have := hBSpan.2; omega⟩
    obtain ⟨raw, hRaw⟩ := sram_loadInt_isSome hSram hSpan
    refine ⟨hSpan, raw, hRaw, fun v hv => ?_⟩
    let off := addr.toNat - base.toNat
    cases hG : t.get d (off / 4) with
    | none => rw [hG] at hv; cases hv
    | some w =>
      rw [hG] at hv
      have hW := hAgr (off / 4) w (by cases mw <;> simp [MemWidth.bytes] at hL2; all_goals omega) hG
      have hAddrEq : base + BitVec.ofNat 32 (4 * (off / 4)) + BitVec.ofNat 32 (off % 4) = addr := by
        apply BitVec.eq_of_toNat_eq
        have := hBSpan.2
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv32_add_ofNat_toNat (by omega)]; omega
      have hFit : rxFit mw (off % 4) := by
        cases mw with
        | W8 => unfold rxFit; omega
        | W16 =>
          unfold isAligned at hAl; simp only [Bool.not_eq_true'] at hAl
          have hEv : addr.toNat % 2 = 0 := by
            change Nat.testBit addr.toNat 0 = false at hAl
            rw [Nat.testBit_zero] at hAl
            have hc : addr.toNat % 2 = 0 ∨ addr.toNat % 2 = 1 := by omega
            rcases hc with h | h
            · exact h
            · rw [h] at hAl; cases hAl
          unfold rxFit; omega
        | W32 =>
          unfold isAligned at hAl; simp only [beq_iff_eq] at hAl
          have hM4 : addr.toNat % 4 = 0 := by
            have := congrArg BitVec.toNat hAl
            rw [BitVec.extractLsb'_toNat] at this; simpa using this
          unfold rxFit; omega
        | W64 => cases hv
      obtain ⟨raw', hRaw', hEq'⟩ := mem_loadInt_sub_of_u32 hW mw (off % 4) hFit
      rw [hAddrEq, hRaw] at hRaw'; injection hRaw' with hRR; subst hRR
      cases mw with
      | W8 | W16 | W32 => injection hv with hv'; rw [← hv']; exact hEq'
      | W64 => cases hv
  unfold rxSramLoad at hLoad; dsimp only at hLoad
  have hLoB : RX_SRAM_LO_BASE.toNat = 0x6100_0000 := by decide
  have hHiB : RX_SRAM_HI_BASE.toNat = 0x611f_c000 := by decide
  split at hLoad
  · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    injection hLoad with hEq; subst hEq
    exact hCheck 7 RX_SRAM_LO_BASE sLo (by decide)
      (by unfold InSramSpan RX_SRAM_LO_BASE SRAM_BASE SRAM_TOP; decide) hLo
      (by omega) (by rw [hLoB]; omega)
  · split at hLoad
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      injection hLoad with hEq; subst hEq
      exact hCheck 6 RX_SRAM_HI_BASE sHi (by decide)
        (by unfold InSramSpan RX_SRAM_HI_BASE SRAM_BASE SRAM_TOP; decide) hHi
        (by omega) (by rw [hHiB]; omega)
    · cases hLoad

private theorem rx_int_take_bv32 (w : BitVec 32) : w.toInt.take 32 = (w.toNat : Int) := by
  unfold Int.take; rw [BitVec.toInt_eq_toNat_cond]; have := w.isLt
  split <;> omega

private theorem rxSpliceWord_w8_byte (old v : BitVec 32) (bOff k : Nat) (hb : bOff < 4)
  (hk : k < 4) :
    (rxSpliceWord old bOff .W8 v).extractLsb' (8 * k) 8 =
      if k = bOff then v.setWidth 8 else old.extractLsb' (8 * k) 8 := by
  unfold rxSpliceWord
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and]
  have hMask : ∀ m < 32, (0xFF#32 : BitVec 32).getLsbD m = decide (m < 8) := fun m hm => by
    revert m hm; decide
  have hLt32 : 8 * k + j < 32 := by omega
  by_cases hEq : k = bOff
  · subst hEq
    simp only [hLt32, decide_true, Bool.true_and, show ¬(8 * k + j < 8 * k) by omega,
      decide_false, Bool.not_false, show 8 * k + j - 8 * k = j by omega, hMask j (by omega), hj,
      Bool.not_true, Bool.and_false, Bool.false_or, ↓reduceIte, BitVec.getLsbD_setWidth,
      Bool.and_true]
  · simp only [hEq, ↓reduceIte, hLt32, decide_true, Bool.true_and, BitVec.getLsbD_extractLsb', hj]
    by_cases hLt : 8 * k + j < 8 * bOff
    · simp only [hLt, decide_true, Bool.not_true, Bool.false_and, Bool.not_false, Bool.and_true,
        Bool.or_false]
    · have hGe8 : ¬(8 * k + j - 8 * bOff < 8) := by omega
      simp only [hLt, decide_false, Bool.not_false,
        hMask (8 * k + j - 8 * bOff) (by omega), hGe8, Bool.and_false, Bool.and_true,
        Bool.or_false]

private theorem rxSpliceWord_w16_byte (old v : BitVec 32) (bOff k : Nat) (hb : bOff = 0 ∨ bOff = 2)
    (hk : k < 4) :
    (rxSpliceWord old bOff .W16 v).extractLsb' (8 * k) 8 =
      if k = bOff then v.extractLsb' 0 8
      else if k = bOff + 1 then v.extractLsb' 8 8
      else old.extractLsb' (8 * k) 8 := by
  unfold rxSpliceWord
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and]
  have hMask : ∀ m < 32, (0xFFFF#32 : BitVec 32).getLsbD m = decide (m < 16) := fun m hm => by
    revert m hm; decide
  have hLt32 : 8 * k + j < 32 := by omega
  by_cases h0 : k = bOff
  · subst h0
    simp only [hLt32, decide_true, Bool.true_and, show ¬(8 * k + j < 8 * k) by omega,
      decide_false, Bool.not_false, show 8 * k + j - 8 * k = j by omega, hMask j (by omega),
      show j < 16 by omega, Bool.not_true, Bool.and_false, Bool.false_or, ↓reduceIte,
      BitVec.getLsbD_extractLsb', hj, Nat.zero_add, Bool.and_true]
  · by_cases h1 : k = bOff + 1
    · subst h1
      simp only [h0, ↓reduceIte, hLt32, decide_true, Bool.true_and,
        show ¬(8 * (bOff + 1) + j < 8 * bOff) by omega, decide_false, Bool.not_false,
        show 8 * (bOff + 1) + j - 8 * bOff = 8 + j by omega, hMask (8 + j) (by omega),
        show 8 + j < 16 by omega, Bool.not_true, Bool.and_false, Bool.false_or,
        BitVec.getLsbD_extractLsb', hj, Bool.and_true]
    · simp only [h0, h1, ↓reduceIte, hLt32, decide_true, Bool.true_and,
        BitVec.getLsbD_extractLsb', hj]
      by_cases hLt : 8 * k + j < 8 * bOff
      · simp only [hLt, decide_true, Bool.not_true, Bool.false_and, Bool.not_false, Bool.and_true,
          Bool.or_false]
      · have hGe16 : ¬(8 * k + j - 8 * bOff < 16) := by rcases hb with rfl | rfl <;> omega
        simp only [hLt, decide_false, Bool.not_false,
          hMask (8 * k + j - 8 * bOff) (by omega), hGe16, Bool.and_false, Bool.and_true,
          Bool.or_false]

private theorem rx_storeInt_splice_u32 {dmem : Mem 32} {base : BitVec 32} {old : BitVec 32}
    (hOld : Mem.loadInt dmem base 4 = some (old.toNat : Int))
    (hNW : base.toNat + 4 ≤ 2 ^ 32)
    (mw : MemWidth) (bOff : Nat) (v : BitVec 32) (hFit : rxFit mw bOff) :
    Mem.loadInt
      (Mem.storeInt dmem (base + BitVec.ofNat 32 bOff) mw.bytes (v.setWidth mw.bits).toInt)
      base 4 = some ((rxSpliceWord old bOff mw v).toNat : Int) := by
  have hOldByte : ∀ k < 4, dmem.get? (base + BitVec.ofNat 32 k) =
      some (UInt8.ofBitVec (old.extractLsb' (8 * k) 8)) := by
    intro k hk
    have h8 := memLoadU8_of_loadU32 hOld k hk
    unfold memLoadU8 at h8
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at h8
    simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, List.mapM_cons,
      List.mapM_nil, id_eq, Option.pure_def, Option.bind_eq_bind] at h8
    cases hg : dmem.get? (base + BitVec.ofNat 32 k) with
    | none => rw [hg] at h8; simp at h8
    | some b =>
      rw [hg] at h8; simp only [Option.bind_some, Option.map_some, Option.some.injEq,
        Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul, Int.zero_add] at h8
      exact congrArg some (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
        change b.toNat = (old.extractLsb' (8 * k) 8).toNat; omega)))
  cases mw with
  | W32 =>
    have hb0 : bOff = 0 := hFit; subst hb0
    simp only [BitVec.add_zero, rxSpliceWord, MemWidth.bytes, MemWidth.bits, BitVec.setWidth_eq]
    rw [mem_loadInt_storeInt_self (by decide), ofBytes_toBytes, rx_int_take_bv32]
  | W8 =>
    have hLt4 : bOff < 4 := hFit
    have hToB1 : Int.toBytes 1 (v.setWidth 8).toInt = [UInt8.ofBitVec (v.setWidth 8)] := by
      have h1 : Int.toBytes 1 (v.setWidth 8).toInt =
        [((v.setWidth 8).toInt.take 8).toNat.toUInt8] := rfl
      rw [h1]; congr 1
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change ((v.setWidth 8).toInt.take 8).toNat % 256 = (v.setWidth 8).toNat
      unfold Int.take; rw [BitVec.toInt_eq_toNat_cond]; have := (v.setWidth 8).isLt
      split <;> omega
    have hNewByte : ∀ k < 4,
        (Mem.storeInt dmem (base + BitVec.ofNat 32 bOff) 1 (v.setWidth 8).toInt).get?
          (base + BitVec.ofNat 32 k) =
        some (UInt8.ofBitVec ((rxSpliceWord old bOff .W8 v).extractLsb' (8 * k) 8)) := by
      intro k hk
      rw [LeanQbe.T.mem_storeInt_def, hToB1, rxSpliceWord_w8_byte old v bOff k hLt4 hk]
      by_cases hkEq : k = bOff
      · subst hkEq; simp only [↓reduceIte]
        have hIn := storeBytes_get?_inside (m := dmem) (a := base + BitVec.ofNat 32 k)
          (bs := [UInt8.ofBitVec (v.setWidth 8)]) (by simp) (i := 0) (by simp)
        simpa using hIn
      · simp only [hkEq, ↓reduceIte]
        have hOut := storeBytes_get?_outside (m := dmem) (a := base + BitVec.ofNat 32 bOff)
          (bs := [UInt8.ofBitVec (v.setWidth 8)]) (k := base + BitVec.ofNat 32 k) (by simp)
          (fun j hj heq => by
            have hj0 : j = 0 := by simp at hj; omega
            subst hj0; simp only [BitVec.add_zero] at heq
            have hN := congrArg BitVec.toNat heq
            rw [bv32_add_ofNat_toNat (by omega), bv32_add_ofNat_toNat (by omega)] at hN; omega)
        rw [hOut, hOldByte k hk]
    let w' := rxSpliceWord old bOff .W8 v
    have hM := mem_loadInt_w_of_bytes (addr := base)
      (bs := [UInt8.ofBitVec (w'.extractLsb' 0 8), UInt8.ofBitVec (w'.extractLsb' 8 8),
              UInt8.ofBitVec (w'.extractLsb' 16 8), UInt8.ofBitVec (w'.extractLsb' 24 8)])
      (fun i hi => by
        have hlt : i < 4 := by simpa using hi
        match i, hlt with
        | 0, _ => exact hNewByte 0 (by decide)
        | 1, _ => exact hNewByte 1 (by decide)
        | 2, _ => exact hNewByte 2 (by decide)
        | 3, _ => exact hNewByte 3 (by decide))
    dsimp only [MemWidth.bytes, MemWidth.bits]
    simp only [List.length_cons, List.length_nil] at hM
    rw [hM]; congr 1
    change Int.ofBytes _ = (w'.toNat : Int)
    simp only [Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul, Int.zero_add]
    have h0 : (UInt8.ofBitVec (w'.extractLsb' 0 8)).toNat = w'.toNat % 256 := by
      change (w'.extractLsb' 0 8).toNat = _; rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    have h1 : (UInt8.ofBitVec (w'.extractLsb' 8 8)).toNat = (w'.toNat / 256) % 256 := by
      change (w'.extractLsb' 8 8).toNat = _; rw [BitVec.extractLsb'_toNat,
        Nat.shiftRight_eq_div_pow]
    have h2 : (UInt8.ofBitVec (w'.extractLsb' 16 8)).toNat = (w'.toNat / 65536) % 256 := by
      change (w'.extractLsb' 16 8).toNat = _; rw [BitVec.extractLsb'_toNat,
        Nat.shiftRight_eq_div_pow]
    have h3 : (UInt8.ofBitVec (w'.extractLsb' 24 8)).toNat = (w'.toNat / 16777216) % 256 := by
      change (w'.extractLsb' 24 8).toNat = _; rw [BitVec.extractLsb'_toNat,
        Nat.shiftRight_eq_div_pow]
    have hlt := w'.isLt; omega
  | W16 =>
    have h02 : bOff = 0 ∨ bOff = 2 := hFit
    have hToB2 : Int.toBytes 2 (v.setWidth 16).toInt =
        [UInt8.ofBitVec (v.extractLsb' 0 8), UInt8.ofBitVec (v.extractLsb' 8 8)] := by
      have hLen := Int.toBytes_length 2 (v.setWidth 16).toInt
      have hOB := ofBytes_toBytes 2 (v.setWidth 16).toInt
      cases hB : Int.toBytes 2 (v.setWidth 16).toInt with
      | nil => rw [hB] at hLen; simp at hLen
      | cons b0 rest =>
        cases rest with
        | nil => rw [hB] at hLen; simp at hLen
        | cons b1 rest2 =>
          cases rest2 with
          | cons _ _ => rw [hB] at hLen; simp at hLen
          | nil =>
            rw [hB] at hOB
            simp only [Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul,
              Int.zero_add] at hOB
            have hTk : (v.setWidth 16).toInt.take 16 = ((v.setWidth 16).toNat : Int) := by
              unfold Int.take; rw [BitVec.toInt_eq_toNat_cond]; have := (v.setWidth 16).isLt
              split <;> omega
            rw [hTk] at hOB
            have hb0lt := b0.toNat_lt; have hb1lt := b1.toNat_lt
            have h16 : (v.setWidth 16).toNat = v.toNat % 65536 := BitVec.toNat_setWidth _ _
            have hE0 : (v.extractLsb' 0 8).toNat = v.toNat % 256 := by
              rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
            have hE1 : (v.extractLsb' 8 8).toNat = (v.toNat / 256) % 256 := by
              rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
            have hb0eq : b0 = UInt8.ofBitVec (v.extractLsb' 0 8) :=
              UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
                change b0.toNat = (v.extractLsb' 0 8).toNat; omega))
            have hb1eq : b1 = UInt8.ofBitVec (v.extractLsb' 8 8) :=
              UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
                change b1.toNat = (v.extractLsb' 8 8).toNat; omega))
            rw [hb0eq, hb1eq]
    have hNewByte : ∀ k < 4,
        (Mem.storeInt dmem (base + BitVec.ofNat 32 bOff) 2 (v.setWidth 16).toInt).get?
          (base + BitVec.ofNat 32 k) =
        some (UInt8.ofBitVec ((rxSpliceWord old bOff .W16 v).extractLsb' (8 * k) 8)) := by
      intro k hk
      rw [LeanQbe.T.mem_storeInt_def, hToB2, rxSpliceWord_w16_byte old v bOff k h02 hk]
      by_cases h0 : k = bOff
      · subst h0; simp only [↓reduceIte]
        have hIn := storeBytes_get?_inside (m := dmem) (a := base + BitVec.ofNat 32 k)
          (bs := [UInt8.ofBitVec (v.extractLsb' 0 8), UInt8.ofBitVec (v.extractLsb' 8 8)])
          (by simp) (i := 0) (by simp)
        simpa using hIn
      · by_cases h1 : k = bOff + 1
        · subst h1; simp only [h0, ↓reduceIte]
          have hIn := storeBytes_get?_inside (m := dmem) (a := base + BitVec.ofNat 32 bOff)
            (bs := [UInt8.ofBitVec (v.extractLsb' 0 8), UInt8.ofBitVec (v.extractLsb' 8 8)])
            (by simp) (i := 1) (by simp)
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hIn; simpa using hIn
        · simp only [h0, h1, ↓reduceIte]
          have hOut := storeBytes_get?_outside (m := dmem) (a := base + BitVec.ofNat 32 bOff)
            (bs := [UInt8.ofBitVec (v.extractLsb' 0 8), UInt8.ofBitVec (v.extractLsb' 8 8)])
            (k := base + BitVec.ofNat 32 k) (by simp) (fun j hj heq => by
              have hj2 : j < 2 := by simp at hj; omega
              rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
              have hN := congrArg BitVec.toNat heq
              rw [bv32_add_ofNat_toNat (by omega), bv32_add_ofNat_toNat (by omega)] at hN
              rcases h02 with rfl | rfl <;> omega)
          rw [hOut, hOldByte k hk]
    let w' := rxSpliceWord old bOff .W16 v
    have hM := mem_loadInt_w_of_bytes (addr := base)
      (bs := [UInt8.ofBitVec (w'.extractLsb' 0 8), UInt8.ofBitVec (w'.extractLsb' 8 8),
              UInt8.ofBitVec (w'.extractLsb' 16 8), UInt8.ofBitVec (w'.extractLsb' 24 8)])
      (fun i hi => by
        have hlt : i < 4 := by simpa using hi
        match i, hlt with
        | 0, _ => exact hNewByte 0 (by decide)
        | 1, _ => exact hNewByte 1 (by decide)
        | 2, _ => exact hNewByte 2 (by decide)
        | 3, _ => exact hNewByte 3 (by decide))
    dsimp only [MemWidth.bytes, MemWidth.bits]
    simp only [List.length_cons, List.length_nil] at hM
    rw [hM]; congr 1
    change Int.ofBytes _ = (w'.toNat : Int)
    simp only [Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul, Int.zero_add]
    have h0 : (UInt8.ofBitVec (w'.extractLsb' 0 8)).toNat = w'.toNat % 256 := by
      change (w'.extractLsb' 0 8).toNat = _; rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    have h1 : (UInt8.ofBitVec (w'.extractLsb' 8 8)).toNat = (w'.toNat / 256) % 256 := by
      change (w'.extractLsb' 8 8).toNat = _; rw [BitVec.extractLsb'_toNat,
        Nat.shiftRight_eq_div_pow]
    have h2 : (UInt8.ofBitVec (w'.extractLsb' 16 8)).toNat = (w'.toNat / 65536) % 256 := by
      change (w'.extractLsb' 16 8).toNat = _; rw [BitVec.extractLsb'_toNat,
        Nat.shiftRight_eq_div_pow]
    have h3 : (UInt8.ofBitVec (w'.extractLsb' 24 8)).toNat = (w'.toNat / 16777216) % 256 := by
      change (w'.extractLsb' 24 8).toNat = _; rw [BitVec.extractLsb'_toNat,
        Nat.shiftRight_eq_div_pow]
    have hlt := w'.isLt; omega
  | W64 => exact False.elim hFit

private theorem rxSramStore_sound {sLo sHi sLo' sHi' : RxSram} {dmem : Mem 32} {addr v : BitVec 32}
    {mw : MemWidth} {sv : Option (BitVec 32)}
    (hLo : RxSramAgrees 7 RX_SRAM_LO_BASE sLo dmem)
    (hHi : RxSramAgrees 6 RX_SRAM_HI_BASE sHi dmem)
    (hAl : isAligned mw addr = true)
    (hMw : mw = .W8 ∨ mw = .W16 ∨ mw = .W32)
    (hv : ∀ y, sv = some y → y = v)
    (hSt : rxSramStore sLo sHi addr mw sv = some (sLo', sHi')) :
    InSramSpan addr mw.bytes ∧
    RxSramAgrees 7 RX_SRAM_LO_BASE sLo'
      (Mem.storeInt dmem addr mw.bytes (v.setWidth mw.bits).toInt) ∧
    RxSramAgrees 6 RX_SRAM_HI_BASE sHi'
      (Mem.storeInt dmem addr mw.bytes (v.setWidth mw.bits).toInt) := by
  have hDisjWin : ∀ (d : Nat) (base : BitVec 32) (t : RxSram),
      InSramSpan base (4 * 4 ^ d) →
      RxSramAgrees d base t dmem →
      (addr.toNat + mw.bytes ≤ base.toNat ∨ base.toNat + 4 * 4 ^ d ≤ addr.toNat) →
      RxSramAgrees d base t (Mem.storeInt dmem addr mw.bytes (v.setWidth mw.bits).toInt) := by
    intro d base t hBSpan hAgr hDisj wIdx w hw hGet
    have hTop := sram_top_lt_pow32
    have hMwLt : mw.bytes ≤ 4 := by rcases hMw with rfl | rfl | rfl <;> decide
    have hAddrNW : addr.toNat + mw.bytes < 2 ^ 32 := by
      have := hBSpan.2; have := addr.isLt
      rcases hDisj with h | h
      · omega
      · have hS : addr.toNat + mw.bytes ≤ SRAM_TOP.toNat := by
          have hSr1 : SRAM_TOP.toNat = 0x6120_0000 := by decide
          unfold rxSramStore at hSt; dsimp only at hSt
          split at hSt
          · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
          · split at hSt
            · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
            · cases hSt
        omega
    rw [rx_loadInt_of_eq (d1 := dmem) (fun i hi => by
      rw [LeanQbe.T.mem_storeInt_def]
      exact storeBytes_get?_outside (by rw [Int.toBytes_length]; omega) (fun j hj heq => by
        rw [Int.toBytes_length] at hj
        have hN := congrArg BitVec.toNat heq
        have := hBSpan.2
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv32_add_ofNat_toNat (by omega),
            bv32_add_ofNat_toNat (by omega)] at hN
        rcases hDisj with h | h <;> omega))]
    exact hAgr wIdx w hw hGet
  have hSameWin : ∀ (d : Nat) (base : BitVec 32) (t : RxSram),
      base.toNat % 4 = 0 →
      InSramSpan base (4 * 4 ^ d) →
      RxSramAgrees d base t dmem →
      base.toNat ≤ addr.toNat →
      addr.toNat + mw.bytes ≤ base.toNat + 4 * 4 ^ d →
      InSramSpan addr mw.bytes ∧
      RxSramAgrees d base (rxSramUpdateOne d base.toNat t addr mw sv)
        (Mem.storeInt dmem addr mw.bytes (v.setWidth mw.bits).toInt) := by
    intro d base t hBAl hBSpan hAgr hL1 hL2
    have hTop := sram_top_lt_pow32
    have hSpan : InSramSpan addr mw.bytes :=
      ⟨by have := hBSpan.1; omega, by have := hBSpan.2; omega⟩
    refine ⟨hSpan, fun wIdx w hw hGet => ?_⟩
    let off := addr.toNat - base.toNat
    have hFit : rxFit mw (off % 4) := by
      rcases hMw with rfl | rfl | rfl
      · unfold rxFit; omega
      · unfold isAligned at hAl; simp only [Bool.not_eq_true'] at hAl
        have hEv : addr.toNat % 2 = 0 := by
          change Nat.testBit addr.toNat 0 = false at hAl; rw [Nat.testBit_zero] at hAl
          have hc : addr.toNat % 2 = 0 ∨ addr.toNat % 2 = 1 := by omega
          rcases hc with h | h
          · exact h
          · rw [h] at hAl; cases hAl
        unfold rxFit; omega
      · unfold isAligned at hAl; simp only [beq_iff_eq] at hAl
        have hM4 : addr.toNat % 4 = 0 := by
          have := congrArg BitVec.toNat hAl; rw [BitVec.extractLsb'_toNat] at this; simpa using this
        unfold rxFit; omega
    by_cases hEqIdx : wIdx = off / 4
    · subst hEqIdx
      have hAddrEq : base + BitVec.ofNat 32 (4 * (off / 4)) + BitVec.ofNat 32 (off % 4) = addr := by
        apply BitVec.eq_of_toNat_eq; have := hBSpan.2
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv32_add_ofNat_toNat (by omega)]; omega
      rcases hMw with rfl | rfl | rfl
      · unfold rxSramUpdateOne at hGet; dsimp only at hGet
        rw [Tree4.get_set_same] at hGet
        cases hOldG : t.get d (off / 4) with
        | none => rw [hOldG] at hGet; cases hGet
        | some old =>
          cases hSvG : sv with
          | none => rw [hOldG, hSvG] at hGet; cases hGet
          | some u =>
            rw [hOldG, hSvG] at hGet; injection hGet with hw'; subst hw'
            rw [hv u hSvG]
            have hRes := rx_storeInt_splice_u32 (hAgr _ old (by omega) hOldG)
              (by have := hBSpan.2; rw [bv32_add_ofNat_toNat (by omega)]; omega) .W8
                (off % 4) v hFit
            rwa [hAddrEq] at hRes
      · unfold rxSramUpdateOne at hGet; dsimp only at hGet
        rw [Tree4.get_set_same] at hGet
        cases hOldG : t.get d (off / 4) with
        | none => rw [hOldG] at hGet; cases hGet
        | some old =>
          cases hSvG : sv with
          | none => rw [hOldG, hSvG] at hGet; cases hGet
          | some u =>
            rw [hOldG, hSvG] at hGet; injection hGet with hw'; subst hw'
            rw [hv u hSvG]
            have hRes := rx_storeInt_splice_u32 (hAgr _ old (by omega) hOldG)
              (by have := hBSpan.2; rw [bv32_add_ofNat_toNat (by omega)]; omega) .W16
                (off % 4) v hFit
            rwa [hAddrEq] at hRes
      · unfold rxSramUpdateOne at hGet; dsimp only at hGet
        rw [Tree4.get_set_same] at hGet
        have hVeq := hv w hGet; subst hVeq
        have hOff0 : off % 4 = 0 := hFit
        have hAE : base + BitVec.ofNat 32 (4 * (off / 4)) = addr := by
          rw [← hAddrEq, hOff0]; simp
        rw [hAE, mem_loadInt_storeInt_self (by decide), ofBytes_toBytes]
        simp only [MemWidth.bits, MemWidth.bytes, BitVec.setWidth_eq]
        change some (w.toInt.take 32) = some (w.toNat : Int)
        rw [rx_int_take_bv32]
    · have hGetOld : t.get d wIdx = some w := by
        rcases hMw with rfl | rfl | rfl <;>
          (unfold rxSramUpdateOne at hGet; dsimp only at hGet
           rw [Tree4.get_set_ne d t (off / 4) wIdx _ (by simp [MemWidth.bytes] at hL2; omega) hw
             (Ne.symm hEqIdx)] at hGet
           exact hGet)
      rw [rx_loadInt_of_eq (d1 := dmem) (fun i hi => by
        rw [LeanQbe.T.mem_storeInt_def]
        exact storeBytes_get?_outside
          (by rw [Int.toBytes_length]; rcases hMw with rfl | rfl | rfl <;> decide)
          (fun j hj heq => by
            rw [Int.toBytes_length] at hj
            have hN := congrArg BitVec.toNat heq; have := hBSpan.2
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv32_add_ofNat_toNat (by omega),
                bv32_add_ofNat_toNat (by omega)] at hN
            rcases hMw with rfl | rfl | rfl <;>
              (dsimp only [off, rxFit, MemWidth.bytes] at *; omega)))]
      exact hAgr wIdx w hw hGetOld
  unfold rxSramStore at hSt; dsimp only at hSt
  have hLoSp : InSramSpan RX_SRAM_LO_BASE (4 * 4 ^ 7) := by
    unfold InSramSpan RX_SRAM_LO_BASE SRAM_BASE SRAM_TOP; decide
  have hHiSp : InSramSpan RX_SRAM_HI_BASE (4 * 4 ^ 6) := by
    unfold InSramSpan RX_SRAM_HI_BASE SRAM_BASE SRAM_TOP; decide
  have hLoBase : RX_SRAM_LO_BASE.toNat = 0x6100_0000 := by decide
  have hHiBase : RX_SRAM_HI_BASE.toNat = 0x611f_c000 := by decide
  split at hSt
  · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    injection hSt with hP; injection hP with h1 h2; subst h1; subst h2
    have hL := hSameWin 7 RX_SRAM_LO_BASE sLo (by decide) hLoSp hLo (by omega)
      (by rw [hLoBase]; omega)
    rw [hLoBase] at hL
    exact ⟨hL.1, hL.2, hDisjWin 6 RX_SRAM_HI_BASE sHi hHiSp hHi (Or.inl (by omega))⟩
  · split at hSt
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      injection hSt with hP; injection hP with h1 h2; subst h1; subst h2
      have hH := hSameWin 6 RX_SRAM_HI_BASE sHi (by decide) hHiSp hHi (by omega)
        (by rw [hHiBase]; omega)
      rw [hHiBase] at hH
      exact ⟨hH.1,
        hDisjWin 7 RX_SRAM_LO_BASE sLo hLoSp hLo (Or.inr (by rw [hLoBase]; omega)),
        hH.2⟩
    · cases hSt

private theorem rx_sextVal_eq (mw : MemWidth) (signed : Bool) (v : BitVec mw.bits)
    (hMw : mw = .W8 ∨ mw = .W16 ∨ mw = .W32) :
    rxSextVal mw signed (v.zeroExtend 32) =
      if signed then v.signExtend 32 else v.zeroExtend 32 := by
  unfold rxSextVal
  cases signed
  · rfl
  · rcases hMw with rfl | rfl | rfl
    · simp [BitVec.setWidth_setWidth_of_le v (by decide : 8 ≤ 32)]
    · simp [BitVec.setWidth_setWidth_of_le v (by decide : 16 ≤ 32)]
    · simp

private theorem rx_not_isBioM0Addr {a : BitVec 32} (h : (!isBioM0AddrB a) = true) :
    ¬ IsBioM0Addr a := by
  intro hB; rw [(isBioM0AddrB_eq_true a).mpr hB] at h; cases h

private theorem rx_doLoad_sound {env : MmioEnv 32} {t0 : Nat} {x : BitVec 32}
    {mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32)}
    {s s' : RxState} {st : MmioState 32} {sz : Nat} {op : Operation}
    (hEnv : RxEnvAgrees t0 env mmioVal)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : RxStateMatches t0 s st)
    (hd : boot0FetchDecode s.pc = some (sz, ⟨op⟩))
    (rd breg : Reg) (imm : Int64) (mw : MemWidth) (signed : Bool)
    (hMw : mw = .W8 ∨ mw = .W16 ∨ mw = .W32)
    (hOp : op = match mw, signed with
      | .W8, true => .LB rd ⟨breg, .int64 imm⟩
      | .W8, false => .LBU rd ⟨breg, .int64 imm⟩
      | .W16, true => .LH rd ⟨breg, .int64 imm⟩
      | .W16, false => .LHU rd ⟨breg, .int64 imm⟩
      | _, _ => .LW rd ⟨breg, .int64 imm⟩)
    (hOk : (match s.regs.get breg with
      | none => none
      | some base =>
        let addr := base + imm.toBitVec.setWidth 32
        if !isAligned mw addr then none
        else if realUnmappedAddrB addr then
          if !isBioM0AddrB addr then
            let rv := (mmioVal s.dt addr mw.bits).map (fun v =>
              let mask := if mw == .W8 then v &&& 0xFF#32
                          else if mw == .W16 then v &&& 0xFFFF#32 else v
              rxSextVal mw signed mask)
            some
              { s with
                pc := s.pc + BitVec.ofNat 32 sz, dt := s.dt + 1,
                regs := s.regs.set rd rv }
          else none
        else match rxReadRo x addr mw with
          | some v =>
              some
                { s with
                  pc := s.pc + BitVec.ofNat 32 sz, dt := s.dt + 1,
                  regs := s.regs.set rd (some (rxSextVal mw signed v)) }
          | none =>
            match rxSramLoad s.sramLo s.sramHi addr mw with
            | some ov =>
                some
                  { s with
                    pc := s.pc + BitVec.ofNat 32 sz, dt := s.dt + 1,
                    regs := s.regs.set rd (ov.map (rxSextVal mw signed)) }
            | none => none) = some s') :
    ∃ st', Boot0Step env st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      RxStateMatches t0 s' st' := by
  cases hB : s.regs.get breg with
  | none => rw [hB] at hOk; cases hOk
  | some base =>
    rw [hB] at hOk; dsimp only at hOk
    let addr := base + imm.toBitVec.setWidth 32
    have hBase := hM.2.2.1 breg base hB
    split at hOk
    · cases hOk
    · rename_i hNotAl
      have hAl : isAligned mw addr = true := by
        cases hc : isAligned mw addr
        · rw [hc] at hNotAl; simp at hNotAl
        · rfl
      have hStepLoad : ∀ (v : BitVec mw.bits) (log' : List (MmioEvent 32))
          (hCase : (Mem.loadInt st.mach.data.dmem addr mw.bytes = none ∧
                    v = env.mmioRead st.tick addr mw.bits ∧
                    log' = .read addr (v.zeroExtend 32) mw.bits :: st.mmioLog) ∨
                   (∃ raw : Int, Mem.loadInt st.mach.data.dmem addr mw.bytes = some raw ∧
                    v = BitVec.ofInt mw.bits raw ∧ log' = st.mmioLog)),
          Boot0Step env st
            { mach := ⟨{ st.mach.data with
                         regs := st.mach.data.regs.set rd
                           (if signed then v.signExtend 32 else v.zeroExtend 32)
                         csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                       pc64 (s.pc + BitVec.ofNat 32 sz)⟩
            , mmioLog := log', tick := st.tick + 1 } := by
        intro v log' hCase
        apply boot0Step_of_eval hM.1 hd; intro uCause
        subst hOp
        have hExec : ∀ (res : BitVec 32),
          res = (if signed then v.signExtend 32 else v.zeroExtend 32) →
            evalEffectsMmio bao1xCfg.priv env
              ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                pc64 s.pc⟩
              st.tick st.mmioLog
              (MachineData.load
                { st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }
                addr mw fun w d => MachineData.setReg d rd
                  (if signed then w.signExtend 32 else w.zeroExtend 32)
                  fun d' => .done ⟨d', pc64 (s.pc + BitVec.ofNat 32 sz)⟩) uCause =
              some (⟨{ st.mach.data with
                       regs := st.mach.data.regs.set rd res
                       csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                     pc64 (s.pc + BitVec.ofNat 32 sz)⟩, log') := by
          intro res hRes; subst hRes
          unfold MachineData.load
          simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hReq : ∀ (k : Unit → Effects 32) (a b : BitVec 32),
              evalEffectsMmio bao1xCfg.priv env
                ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                  pc64 s.pc⟩
                st.tick st.mmioLog
                  (Kraken.require_access Kraken.Effects.require_read_access a b k) uCause =
              evalEffectsMmio bao1xCfg.priv env
                ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                  pc64 s.pc⟩
                st.tick st.mmioLog (k ()) uCause := by
            intro k a b; unfold Kraken.require_access; dsimp only; split <;> rfl
          rw [hReq]
          rcases hCase with ⟨hNone, hV, hL⟩ | ⟨raw, hSome, hV, hL⟩
          · rw [hNone]
            have hW : mw.bytes * 8 = mw.bits := by rcases hMw with rfl | rfl | rfl <;> rfl
            have hR : ∀ x : BitVec mw.bits,
                BitVec.ofBytes mw.bits (x.toBytes mw.bytes) = x := fun x =>
              BitVec.ofInt_ofBytes_toBytes mw.bits mw.bytes (by omega) x
            simp only [evalEffectsMmio, MachineData.setReg, hW, hR, hV, hL]
          · rw [hSome]; simp only [evalEffectsMmio, MachineData.setReg, hV, hL]
        rcases hMw with rfl | rfl | rfl <;> cases signed <;>
        · unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
          dsimp only [Config.bits, Config.xlen, Xlen.bits, bao1xCfg]
          rw [hBase, pc64_add_nat]
          first
          | exact hExec _ rfl
          | (have hEq := hExec _ rfl; simp only [BitVec.signExtend_eq,
              BitVec.setWidth_eq] at hEq ⊢; exact hEq)
      split at hOk
      · rename_i hUnmB
        split at hOk
        · rename_i hNotBio; injection hOk with hEq; subst hEq
          have hNone : Mem.loadInt st.mach.data.dmem addr mw.bytes = none :=
            realUnmapped_loadInt_none hInv.2.2.2.2 (realUnmappedAddr_of_bool hUnmB)
              (by rcases hMw with rfl | rfl | rfl <;> decide)
          let rvReal := env.mmioRead st.tick addr mw.bits
          refine ⟨_, hStepLoad rvReal (.read addr (rvReal.zeroExtend 32) mw.bits :: st.mmioLog)
            (Or.inl ⟨hNone, rfl, rfl⟩), hInv, nonSramEq_refl _,
            boot0NoBioMmio_of_cons rfl (rx_not_isBioM0Addr hNotBio), IrqCsrsEq.refl _,
            rfl, by dsimp only; rw [hM.2.1]; omega, ?_, hM.2.2.2.1, hM.2.2.2.2⟩
          refine rxRegs_set_agrees hM.2.2.1 rd _ _ (fun y hy => ?_)
          cases hMVal : mmioVal s.dt addr mw.bits with
          | none => rw [hMVal] at hy; cases hy
          | some v0 =>
            rw [hMVal] at hy; simp only [Option.map_some, Option.some.injEq] at hy
            have hER : rvReal = v0.setWidth mw.bits := by
              dsimp only [rvReal]; rw [hM.2.1]; exact hEnv s.dt addr mw.bits v0 hMVal
            rw [← hy, hER, ← rx_sextVal_eq mw signed _ hMw]
            congr 1
            rcases hMw with rfl | rfl | rfl
            · apply BitVec.eq_of_getLsbD_eq; intro i hi
              have hM : ∀ m < 32, (0xFF#32 : BitVec 32).getLsbD m = decide (m < 8) :=
                fun m hm => by revert m hm; decide
              have hEq8 : (MemWidth.W8 == MemWidth.W8) = true := rfl
              simp only [hEq8, ↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
                hM i hi, hi, decide_true, Bool.true_and]
              cases (decide (i < 8)) <;> simp
            · apply BitVec.eq_of_getLsbD_eq; intro i hi
              have hM : ∀ m < 32, (0xFFFF#32 : BitVec 32).getLsbD m = decide (m < 16) :=
                fun m hm => by revert m hm; decide
              have hNe : (MemWidth.W16 == MemWidth.W8) = false := rfl
              have hEq16 : (MemWidth.W16 == MemWidth.W16) = true := rfl
              simp only [hNe, Bool.false_eq_true, hEq16, ↓reduceIte, BitVec.getLsbD_and,
                BitVec.getLsbD_setWidth, hM i hi, hi, decide_true, Bool.true_and]
              cases (decide (i < 16)) <;> simp
            · rfl
        · cases hOk
      · cases hRo : rxReadRo x addr mw with
        | some v =>
          rw [hRo] at hOk; injection hOk with hEq; subst hEq
          obtain ⟨raw, hRaw, hVeq⟩ := rxReadRo_sound hInv hRo
          refine ⟨_, hStepLoad (BitVec.ofInt mw.bits raw) st.mmioLog (Or.inr ⟨raw, hRaw, rfl, rfl⟩),
            hInv, nonSramEq_refl _, boot0NoBioMmio_refl _, IrqCsrsEq.refl _,
            rfl, by dsimp only; rw [hM.2.1]; omega,
            rxRegs_set_agrees hM.2.2.1 rd _ _ (fun y hy => by
              injection hy with hy'; rw [← hy', ← hVeq, rx_sextVal_eq mw signed _ hMw]),
            hM.2.2.2.1, hM.2.2.2.2⟩
        | none =>
          rw [hRo] at hOk
          cases hSL : rxSramLoad s.sramLo s.sramHi addr mw with
          | none => rw [hSL] at hOk; cases hOk
          | some ov =>
            rw [hSL] at hOk; injection hOk with hEq; subst hEq
            obtain ⟨_, raw, hRaw, hOv⟩ := rxSramLoad_sound hInv.2.1 hM.2.2.2.1 hM.2.2.2.2 hAl hSL
            refine ⟨_,
              hStepLoad (BitVec.ofInt mw.bits raw) st.mmioLog (Or.inr ⟨raw, hRaw, rfl, rfl⟩),
              hInv, nonSramEq_refl _, boot0NoBioMmio_refl _, IrqCsrsEq.refl _,
              rfl, by dsimp only; rw [hM.2.1]; omega,
              rxRegs_set_agrees hM.2.2.1 rd _ _ (fun y hy => by
                cases hO : ov with
                | none => rw [hO] at hy; cases hy
                | some u =>
                  rw [hO] at hy; simp only [Option.map_some, Option.some.injEq] at hy
                  rw [← hy, ← hOv u hO, rx_sextVal_eq mw signed _ hMw]),
              hM.2.2.2.1, hM.2.2.2.2⟩

private theorem rx_doStore_sound {env : MmioEnv 32} {t0 : Nat} {x : BitVec 32}
    {s s' : RxState} {st : MmioState 32} {sz : Nat} {op : Operation}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : RxStateMatches t0 s st)
    (hd : boot0FetchDecode s.pc = some (sz, ⟨op⟩))
    (rs2 breg : Reg) (imm : Int64) (mw : MemWidth)
    (hMw : mw = .W8 ∨ mw = .W16 ∨ mw = .W32)
    (hOp : op = match mw with
      | .W8 => .SB rs2 ⟨breg, .int64 imm⟩
      | .W16 => .SH rs2 ⟨breg, .int64 imm⟩
      | _ => .SW rs2 ⟨breg, .int64 imm⟩)
    (hOk : (match s.regs.get breg with
      | none => none
      | some base =>
        let addr := base + imm.toBitVec.setWidth 32
        if !isAligned mw addr then none
        else if realUnmappedAddrB addr then
          if !isBioM0AddrB addr then some { s with pc := s.pc + BitVec.ofNat 32 sz, dt := s.dt + 1 }
          else none
        else match rxSramStore s.sramLo s.sramHi addr mw (s.regs.get rs2) with
          | some (sLo', sHi') =>
            some
              { s with
                pc := s.pc + BitVec.ofNat 32 sz, dt := s.dt + 1, sramLo := sLo',
                sramHi := sHi' }
          | none => none) = some s') :
    ∃ st', Boot0Step env st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      RxStateMatches t0 s' st' := by
  cases hB : s.regs.get breg with
  | none => rw [hB] at hOk; cases hOk
  | some base =>
    rw [hB] at hOk; dsimp only at hOk
    let addr := base + imm.toBitVec.setWidth 32
    have hBase := hM.2.2.1 breg base hB
    split at hOk
    · cases hOk
    · rename_i hNotAl
      have hAl : isAligned mw addr = true := by
        cases hc : isAligned mw addr
        · rw [hc] at hNotAl; simp at hNotAl
        · rfl
      let val : BitVec 32 := st.mach.data.regs.get rs2
      have hStepSt : ∀ (dmem' : Mem 32) (log' : List (MmioEvent 32))
          (hCase : (Mem.loadInt st.mach.data.dmem addr mw.bytes = none ∧
                    dmem' = st.mach.data.dmem ∧
                    log' = .write addr
                      ((val.setWidth mw.bits).zeroExtend 32) mw.bits :: st.mmioLog) ∨
                   ((∃ raw, Mem.loadInt st.mach.data.dmem addr mw.bytes = some raw) ∧
                    dmem' =
                      Mem.storeInt st.mach.data.dmem addr mw.bytes (val.setWidth mw.bits).toInt ∧
                    log' = st.mmioLog)),
          Boot0Step env st
            { mach := ⟨{ st.mach.data with
                         dmem := dmem'
                         csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                       pc64 (s.pc + BitVec.ofNat 32 sz)⟩
            , mmioLog := log', tick := st.tick + 1 } := by
        intro dmem' log' hCase
        apply boot0Step_of_eval hM.1 hd; intro uCause
        subst hOp
        have hExec :
            evalEffectsMmio bao1xCfg.priv env
              ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                pc64 s.pc⟩
              st.tick st.mmioLog
              (MachineData.store
                { st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }
                addr (mw := mw) (val.setWidth mw.bits)
                fun d' => .done ⟨d', pc64 (s.pc + BitVec.ofNat 32 sz)⟩) uCause =
              some (⟨{ st.mach.data with
                       dmem := dmem'
                       csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                     pc64 (s.pc + BitVec.ofNat 32 sz)⟩, log') := by
          unfold MachineData.store
          simp only [hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hReq : ∀ (k : Unit → Effects 32) (a b : BitVec 32),
              evalEffectsMmio bao1xCfg.priv env
                ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                  pc64 s.pc⟩
                st.tick st.mmioLog
                  (Kraken.require_access Kraken.Effects.require_write_access a b k) uCause =
              evalEffectsMmio bao1xCfg.priv env
                ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                  pc64 s.pc⟩
                st.tick st.mmioLog (k ()) uCause := by
            intro k a b; unfold Kraken.require_access; dsimp only; split <;> rfl
          rw [hReq]
          rcases hCase with ⟨hNone, hD, hL⟩ | ⟨⟨raw, hSome⟩, hD, hL⟩
          · rw [hNone]
            have hW : mw.bytes * 8 = mw.bits := by rcases hMw with rfl | rfl | rfl <;> rfl
            have hB : BitVec.ofBytes 32 ((val.setWidth mw.bits).toBytes mw.bytes) =
                (val.setWidth mw.bits).zeroExtend 32 := by
              unfold BitVec.ofBytes BitVec.toBytes BitVec.zeroExtend
              rw [ofBytes_toBytes]
              dsimp only [Int.take]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
              rcases hMw with rfl | rfl | rfl <;> dsimp only [MemWidth.bytes, MemWidth.bits] <;>
                (split <;> have := (val.setWidth _).isLt <;> omega)
            simp only [evalEffectsMmio, Int.toBytes_length, hW, hB, hD, hL]
          · rw [hSome]; simp only [evalEffectsMmio, hD, hL]
        rcases hMw with rfl | rfl | rfl <;>
        · unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
          dsimp only [Config.bits, bao1xCfg]
          rw [hBase, pc64_add_nat]
          exact hExec
      split at hOk
      · rename_i hUnmB
        split at hOk
        · rename_i hNotBio; injection hOk with hEq; subst hEq
          have hNone : Mem.loadInt st.mach.data.dmem addr mw.bytes = none :=
            realUnmapped_loadInt_none hInv.2.2.2.2 (realUnmappedAddr_of_bool hUnmB)
              (by rcases hMw with rfl | rfl | rfl <;> decide)
          refine ⟨_, hStepSt st.mach.data.dmem _ (Or.inl ⟨hNone, rfl, rfl⟩),
            hInv, nonSramEq_refl _, boot0NoBioMmio_of_cons rfl (rx_not_isBioM0Addr hNotBio),
            IrqCsrsEq.refl _, rfl, by dsimp only; rw [hM.2.1]; omega, hM.2.2.1, hM.2.2.2.1,
              hM.2.2.2.2⟩
        · cases hOk
      · cases hSS : rxSramStore s.sramLo s.sramHi addr mw (s.regs.get rs2) with
        | none => rw [hSS] at hOk; cases hOk
        | some p =>
          rcases p with ⟨sLo', sHi'⟩
          rw [hSS] at hOk; injection hOk with hEq; subst hEq
          obtain ⟨hSpan, hLo', hHi'⟩ := rxSramStore_sound hM.2.2.2.1 hM.2.2.2.2 hAl hMw
            (fun y hy => (hM.2.2.1 rs2 y hy).symm) hSS
          have hSome := sram_loadInt_isSome hInv.2.1 hSpan
          have hNs' :=
            nonSramEq_storeInt_sram hSpan (val.setWidth mw.bits).toInt (d := st.mach.data.dmem)
          have hLay' := sram_storeInt_preserves_layout hInv.1 hSpan (val.setWidth mw.bits).toInt
          have hSr' := sram_storeInt_preserves_sramMapped hInv.2.1 addr mw.bytes
            (by rcases hMw with rfl | rfl | rfl <;> decide) (val.setWidth mw.bits).toInt
          refine ⟨_, hStepSt _ st.mmioLog (Or.inr ⟨hSome, rfl, rfl⟩),
            nonSramEq_preserves_realMemInv hNs' hLay' hSr' hInv,
            hNs', boot0NoBioMmio_refl _, IrqCsrsEq.refl _,
            rfl, by dsimp only; rw [hM.2.1]; omega, hM.2.2.1, hLo', hHi'⟩

private theorem rx_execMem_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32)}
    {s s' : RxState} {st : MmioState 32} {sz : Nat} {op : Operation}
    (hEnv : RxEnvAgrees t0 env mmioVal)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : RxStateMatches t0 s st)
    (hd : boot0FetchDecode s.pc = some (sz, ⟨op⟩))
    (hStep : rxExecMem x mmioVal (s.pc + BitVec.ofNat 32 sz) op s = some s') :
    ∃ st', Boot0Step env st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      RxStateMatches t0 s' st' := by
  unfold rxExecMem at hStep
  cases op with
  | LB rd src =>
    rcases src with ⟨b, off⟩; cases off with
    | int64 imm => exact rx_doLoad_sound hEnv hInv hM hd rd b imm .W8 true (Or.inl rfl) rfl hStep
    | _ => cases hStep
  | LH rd src =>
    rcases src with ⟨b, off⟩; cases off with
    | int64 imm =>
        exact rx_doLoad_sound hEnv hInv hM hd rd b imm .W16 true (Or.inr (Or.inl rfl)) rfl hStep
    | _ => cases hStep
  | LW rd src =>
    rcases src with ⟨b, off⟩; cases off with
    | int64 imm =>
        exact rx_doLoad_sound hEnv hInv hM hd rd b imm .W32 false (Or.inr (Or.inr rfl)) rfl hStep
    | _ => cases hStep
  | LBU rd src =>
    rcases src with ⟨b, off⟩; cases off with
    | int64 imm => exact rx_doLoad_sound hEnv hInv hM hd rd b imm .W8 false (Or.inl rfl) rfl hStep
    | _ => cases hStep
  | LHU rd src =>
    rcases src with ⟨b, off⟩; cases off with
    | int64 imm =>
        exact rx_doLoad_sound hEnv hInv hM hd rd b imm .W16 false (Or.inr (Or.inl rfl)) rfl hStep
    | _ => cases hStep
  | SB rs2 dst =>
    rcases dst with ⟨b, off⟩; cases off with
    | int64 imm => exact rx_doStore_sound hInv hM hd rs2 b imm .W8 (Or.inl rfl) rfl hStep
    | _ => cases hStep
  | SH rs2 dst =>
    rcases dst with ⟨b, off⟩; cases off with
    | int64 imm => exact rx_doStore_sound hInv hM hd rs2 b imm .W16 (Or.inr (Or.inl rfl)) rfl hStep
    | _ => cases hStep
  | SW rs2 dst =>
    rcases dst with ⟨b, off⟩; cases off with
    | int64 imm => exact rx_doStore_sound hInv hM hd rs2 b imm .W32 (Or.inr (Or.inr rfl)) rfl hStep
    | _ => cases hStep
  | AMO_W amo rd rs1 rs2 =>
    cases amo with
    | or =>
      dsimp only at hStep
      cases hA : s.regs.get rs1 with
      | none => rw [hA] at hStep; cases hStep
      | some addr =>
        rw [hA] at hStep; dsimp only at hStep
        split at hStep
        · cases hStep
        · rename_i hNotAl
          have hAl : isAligned .W32 addr = true := by
            cases hc : isAligned .W32 addr
            · rw [hc] at hNotAl; simp at hNotAl
            · rfl
          cases hSL : rxSramLoad s.sramLo s.sramHi addr .W32 with
          | none => rw [hSL] at hStep; cases hStep
          | some oldOpt =>
            rw [hSL] at hStep; dsimp only at hStep
            cases hSS : rxSramStore s.sramLo s.sramHi addr .W32
                (rxOptBin (· ||| ·) oldOpt (s.regs.get rs2)) with
            | none => rw [hSS] at hStep; cases hStep
            | some p =>
              rcases p with ⟨sLo', sHi'⟩
              rw [hSS] at hStep; injection hStep with hEq; subst hEq
              obtain ⟨hSpan, raw, hRaw, hOldEq⟩ :=
                rxSramLoad_sound hInv.2.1 hM.2.2.2.1 hM.2.2.2.2 hAl hSL
              let oldV : BitVec 32 := BitVec.ofInt 32 raw
              let srcV : BitVec 32 := st.mach.data.regs.get rs2
              let newV : BitVec 32 := oldV ||| srcV
              obtain ⟨_, hLo', hHi'⟩ :=
                rxSramStore_sound hM.2.2.2.1 hM.2.2.2.2 hAl (Or.inr (Or.inr rfl))
                (rx_optBin_eq (fun y hy => by simpa [oldV] using (hOldEq y hy).symm)
                  (fun y hy => (hM.2.2.1 rs2 y hy).symm)) hSS
              have hBase := hM.2.2.1 rs1 addr hA
              have hStepA : Boot0Step env st
                  { mach := ⟨{ regs := st.mach.data.regs.set rd oldV
                             , dmem := Mem.storeInt st.mach.data.dmem addr 4 newV.toInt
                             , csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
                             pc64 (s.pc + BitVec.ofNat 32 sz)⟩
                  , mmioLog := st.mmioLog, tick := st.tick + 1 } := by
                apply boot0Step_of_eval hM.1 hd; intro uCause
                unfold execDecoded Instr.interp Operation.interp
                dsimp only [evalEffectsMmio, Config.bits, Config.hasA, Config.rv32imacM, bao1xCfg]
                rw [hBase, pc64_add_nat]
                unfold MachineData.load MachineData.store
                simp only [↓reduceIte, hAl, Bool.not_true, Bool.false_eq_true]
                have hReqR : ∀ (d : MachineData 32) (k : Unit → Effects 32) (a b : BitVec 32),
                    evalEffectsMmio .M env ⟨d, pc64 s.pc⟩ st.tick st.mmioLog
                      (Kraken.require_access Kraken.Effects.require_read_access a b k) uCause =
                    evalEffectsMmio .M env ⟨d, pc64 s.pc⟩ st.tick st.mmioLog (k ()) uCause := by
                  intro d k a b; unfold Kraken.require_access; dsimp only; split <;> rfl
                have hReqW : ∀ (d : MachineData 32) (k : Unit → Effects 32) (a b : BitVec 32),
                    evalEffectsMmio .M env ⟨d, pc64 s.pc⟩ st.tick st.mmioLog
                      (Kraken.require_access Kraken.Effects.require_write_access a b k) uCause =
                    evalEffectsMmio .M env ⟨d, pc64 s.pc⟩ st.tick st.mmioLog (k ()) uCause := by
                  intro d k a b; unfold Kraken.require_access; dsimp only; split <;> rfl
                rw [hReqR, hRaw]; dsimp only [AmoOp.eval, MemWidth.bits, MemWidth.bytes]
                simp only [BitVec.setWidth_eq, BitVec.signExtend_eq]
                rw [hReqW]
                unfold MachineData.setReg; dsimp only [evalEffectsMmio]
              have hNs' := nonSramEq_storeInt_sram hSpan newV.toInt (d := st.mach.data.dmem)
              have hLay' := sram_storeInt_preserves_layout hInv.1 hSpan newV.toInt
              have hSr' := sram_storeInt_preserves_sramMapped hInv.2.1 addr 4 (by decide) newV.toInt
              refine ⟨_, hStepA, nonSramEq_preserves_realMemInv hNs' hLay' hSr' hInv,
                hNs', boot0NoBioMmio_refl _, IrqCsrsEq.refl _,
                rfl, by dsimp only; rw [hM.2.1]; omega,
                rxRegs_set_agrees hM.2.2.1 rd oldV oldOpt
                  (fun y hy => by simpa [oldV] using (hOldEq y hy).symm),
                hLo', hHi'⟩
    | _ => cases hStep
  | _ => cases hStep

public theorem rxExecOp_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32)}
    {s s' : RxState} {st : MmioState 32} {sz : Nat} {op : Operation}
    (hEnv : RxEnvAgrees t0 env mmioVal)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : RxStateMatches t0 s st)
    (hd : boot0FetchDecode s.pc = some (sz, ⟨op⟩))
    (hEx : rxExecOp x mmioVal sz op s = some s') :
    ∃ st', Boot0Step env st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      RxStateMatches t0 s' st' := by
  unfold rxExecOp at hEx; dsimp only at hEx
  cases h1 : rxExecAluI (s.pc + BitVec.ofNat 32 sz) op s with
  | some _ =>
      rw [h1] at hEx; injection hEx with he; subst he; exact rx_execAluI_sound env hInv hM hd h1
  | none =>
    rw [h1] at hEx
    cases h2 : rxExecAluR (s.pc + BitVec.ofNat 32 sz) op s with
    | some _ =>
        rw [h2] at hEx; injection hEx with he; subst he; exact rx_execAluR_sound env hInv hM hd h2
    | none =>
      rw [h2] at hEx
      cases h3 : rxExecCtrl (s.pc + BitVec.ofNat 32 sz) op s with
      | some _ =>
          rw [h3] at hEx; injection hEx with he; subst he; exact rx_execCtrl_sound env hInv hM hd h3
      | none => rw [h3] at hEx; exact rx_execMem_sound env hEnv hInv hM hd hEx

public theorem rxStep_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {cache : RxCache} {mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32)}
    {avoidB : BitVec 32 → Bool} {s s' : RxState} {st : MmioState 32}
    (hCache : RxCacheValid cache)
    (hEnv : RxEnvAgrees t0 env mmioVal)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : RxStateMatches t0 s st)
    (hStep : rxStep cache x mmioVal avoidB s = some s') :
    avoidB s.pc = true ∧
    ∃ st', Boot0Step env st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      RxStateMatches t0 s' st' := by
  unfold rxStep at hStep; dsimp only at hStep
  split at hStep
  · cases hStep
  · rename_i hCond
    have hC : (avoidB s.pc && 0x6000_0000 ≤ s.pc.toNat &&
        s.pc.toNat < 0x6000_0000 + 0x14004 && s.pc.toNat % 2 == 0) = true := by
      cases hc : (avoidB s.pc && _ && _ && _)
      · rw [hc] at hCond; simp at hCond
      · rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hC
    rcases hC with ⟨⟨⟨hAv, hLo⟩, hHi⟩, hEv⟩
    cases hGet : cache.get 8 ((s.pc.toNat - 0x6000_0000) / 2) with
    | none => rw [hGet] at hStep; cases hStep
    | some p =>
      rcases p with ⟨sz, op⟩
      rw [hGet] at hStep; dsimp only at hStep
      have hd := hCache s.pc sz op hLo hHi hEv hGet
      cases hEx : rxExecOp x mmioVal sz op s with
      | none => rw [hEx] at hStep; cases hStep
      | some s1 =>
        rw [hEx] at hStep; rcases s1 with ⟨pc1, dt1, r1, lo1, hi1⟩
        dsimp only at hStep; split at hStep
        · cases hStep
        · injection hStep with hEq; subst hEq
          exact ⟨hAv, rxExecOp_sound env hEnv hInv hM hd hEx⟩

public section

/-- **Master Soundness Theorem for Balanced `rxRunN` (`<= std3`):**
Executing `n` steps via `rxRunN` produces genuine `Boot0StepsAvoids env (fun p => avoidB p = true) n
st st'`,
preserving `FiveCoreRealMemInv`, `NonSramEq`, `Boot0NoBioMmio`, `IrqCsrsEq`, and exact
`RxStateMatches`! -/
theorem rxRunN_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {cache : RxCache} {mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32)}
    {avoidB : BitVec 32 → Bool} :
    ∀ (fuel n : Nat) {s s' : RxState} {st : MmioState 32},
      RxCacheValid cache →
      RxEnvAgrees t0 env mmioVal →
      FiveCoreRealMemInv x st.mach.data.dmem →
      RxStateMatches t0 s st →
      rxRunN cache x mmioVal avoidB fuel n s = some s' →
      ∃ st', Boot0StepsAvoids env (fun p => avoidB p = true) n st st' ∧
        FiveCoreRealMemInv x st'.mach.data.dmem ∧
        NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        Boot0NoBioMmio st st' ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        RxStateMatches t0 s' st'
  | 0, n, s, s', st, _, _, hInv, hM, hRun => by
    unfold rxRunN at hRun; split at hRun
    · rename_i h0; have hn0 : n = 0 := beq_iff_eq.mp h0; subst hn0
      injection hRun with hEq; subst hEq
      exact ⟨st, ⟨.refl (cfg := bao1xCfg) st, fun j hj => by omega⟩, hInv, nonSramEq_refl _,
        boot0NoBioMmio_refl _, IrqCsrsEq.refl _, hM⟩
    · cases hRun
  | f + 1, n, s, s', st, hCache, hEnv, hInv, hM, hRun => by
    unfold rxRunN at hRun
    by_cases h0 : (n == 0) = true
    · have hn0 : n = 0 := beq_iff_eq.mp h0; subst hn0
      simp only [h0, ↓reduceIte, Option.some.injEq] at hRun; subst hRun
      exact ⟨st, ⟨.refl (cfg := bao1xCfg) st, fun j hj => by omega⟩, hInv, nonSramEq_refl _,
        boot0NoBioMmio_refl _, IrqCsrsEq.refl _, hM⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hRun
      by_cases h1 : (n == 1) = true
      · have hn1 : n = 1 := beq_iff_eq.mp h1; subst hn1
        simp only [h1, ↓reduceIte] at hRun
        obtain ⟨hAv, st1, hSt1, hInv1, hNs1, hNb1, hIrq1, hM1⟩ :=
          rxStep_sound env hCache hEnv hInv hM hRun
        refine ⟨st1, ⟨.step hSt1 (.refl (cfg := bao1xCfg) st1), fun j hj sj hsj => ?_⟩,
          hInv1, hNs1, hNb1, hIrq1, hM1⟩
        have hj0 : j = 0 := by omega
        subst hj0
        have hEq := MmioByteSteps.deterministic hsj (.refl (cfg := bao1xCfg) st)
        subst hEq; unfold pc32; rw [hM.1, pc32_pc64]; exact hAv
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hRun
        let half := n / 2
        cases hA : rxRunN cache x mmioVal avoidB f half s with
        | none => rw [hA] at hRun; cases hRun
        | some s1 =>
          rw [hA] at hRun
          obtain ⟨st1, hB1, hInv1, hNs1, hNb1, hIrq1, hM1⟩ :=
            rxRunN_sound env f half hCache hEnv hInv hM hA
          obtain ⟨st2, hB2, hInv2, hNs2, hNb2, hIrq2, hM2⟩ :=
            rxRunN_sound env f (n - half) hCache hEnv hInv1 hM1 hRun
          have hSum : half + (n - half) = n := by omega
          have hAll := boot0StepsAvoids_trans hB1 hB2
          rw [hSum] at hAll
          exact ⟨st2, hAll, hInv2, nonSramEq_trans hNs1 hNs2,
            boot0NoBioMmio_trans_steps hB1.1 hB2.1 hNb1 hNb2, hIrq1.trans hIrq2, hM2⟩

/-- Zeroed SRAM (`∀ a ∈ [SRAM_BASE, SRAM_TOP), dmem.get? a = some 0`) immediately satisfies
`RxSramAgrees` for `.leaf (some 0#32)` on both low and high SRAM windows. -/
theorem rxSram_zero_agrees {d : Nat} {base : BitVec 32} {dmem : Mem 32}
    (hSpan : InSramSpan base (4 * 4 ^ d))
    (hZero : ∀ a : BitVec 32, SRAM_BASE.toNat ≤ a.toNat → a.toNat < SRAM_TOP.toNat →
      dmem.get? a = some 0) :
    RxSramAgrees d base (.leaf (some 0#32)) dmem := by
  intro wIdx w hw hGet
  simp only [Tree4.get, Option.some.injEq] at hGet; subst hGet
  have hTop := sram_top_lt_pow32
  have hM := mem_loadInt_w_of_bytes (dmem := dmem) (addr := base + BitVec.ofNat 32 (4 * wIdx))
    (bs := [0, 0, 0, 0]) (fun i hi => by
      have hlt : i < 4 := by simpa using hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have h1 := hSpan.1; have h2 := hSpan.2
      have hG := hZero (base + BitVec.ofNat 32 (4 * wIdx + i))
        (by rw [bv32_add_ofNat_toNat (by omega)]; omega)
        (by rw [bv32_add_ofNat_toNat (by omega)]; omega)
      match i, hlt with | 0, _ | 1, _ | 2, _ | 3, _ => exact hG)
  simpa [Int.ofBytes] using hM

end -- public section

/-! ## 5. Tier-0 Axiom Hygiene Guards (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.rxRunN_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rxRunN_sound

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.rxBuildCache_valid'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rxBuildCache_valid

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
