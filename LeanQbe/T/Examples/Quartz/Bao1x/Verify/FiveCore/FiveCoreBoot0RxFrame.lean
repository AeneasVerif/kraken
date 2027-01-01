/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Direct
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Reflective Memory-Frame, Register-Preservation & COMBOHASH MMIO-Trace Soundness
(`FiveCoreBoot0RxFrame`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`) providing:
1. `rxRunFrame`: single-pass reflective checker alongside `rxRunDirect` verifying:
   - Every SRAM store stays inside `[lo, hi)` (preserving all bytes `a < lo ∨ hi ≤ a`),
   - Every instruction avoids writing to `untr : List Reg`,
   - Exact `countOpt2Ifstart`, `countDigestReads`, and digest-read `0`/`56` presence!
2. `rxRunFrame_sound`: proves all of the above + `CombohashReadsMatch` directly from
   `rxRunDirect_sound` (zero changes to `FiveCoreBoot0Exec` or `FiveCoreBoot0Direct`).
3. `patchEnvFrom`: causal `MmioEnv 32` tick-suffix patcher preserving `EnvAgreesLt` and all
   hardware readiness invariants.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Crypto.Sha512.Spec

/-! ## 1. Pure Frame & MMIO Event Checker (`@[expose] public`) -/

@[expose] public section

/-- Summary of COMBOHASH MMIO activity observed along a direct reflective trace. -/
structure RxMmioSummary where
  opt2Cnt  : Nat
  digCnt   : Nat
  sawDig0  : Bool
  sawDig56 : Bool
  deriving DecidableEq

/-- `EnvDigestFrom t0 env msg`: for every tick `t ≥ t0` and digest word `j < 16`, reading
`COMBOHASH` digest word `0x4002_0600 + 4*j` returns `bytesU32LEAt (sha512 msg) (4*j)`. -/
def EnvDigestFrom (t0 : Nat) (env : MmioEnv 32) (msg : List UInt8) : Prop :=
  ∀ t ≥ t0, ∀ j < 16,
    env.mmioRead t (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)) 32 =
      CombohashDriver.bytesU32LEAt (sha512 msg) (4 * j)

/-- Destination register written by an RV32IMAC operation (if any, excluding `x0`). -/
def rxOpWriteReg : Operation → Option Reg
  | .ADDI rd _ _ | .SLTI rd _ _ | .SLTIU rd _ _ | .XORI rd _ _ | .ORI rd _ _ | .ANDI rd _ _
  | .SLLI rd _ _ | .SRLI rd _ _ | .SRAI rd _ _ | .LUI rd _ | .AUIPC rd _
  | .ADD rd _ _ | .SUB rd _ _ | .SLL rd _ _ | .SLT rd _ _ | .SLTU rd _ _ | .XOR rd _ _
  | .SRL rd _ _ | .SRA rd _ _ | .OR rd _ _ | .AND rd _ _
  | .MUL rd _ _ | .MULH rd _ _ | .MULHSU rd _ _ | .MULHU rd _ _ | .DIV rd _ _ | .DIVU rd _ _
  | .REM rd _ _ | .REMU rd _ _
  | .JAL rd _ | .JALR rd _ _
  | .LB rd _ | .LH rd _ | .LW rd _ | .LBU rd _ | .LHU rd _
  | .SH1ADD rd _ _ | .SH2ADD rd _ _ | .SH3ADD rd _ _
  | .ANDN rd _ _ | .ORN rd _ _ | .XNOR rd _ _ | .MAX rd _ _ | .MAXU rd _ _
  | .MIN rd _ _ | .MINU rd _ _ | .ROL rd _ _ | .ROR rd _ _ | .RORI rd _ _
  | .CLZ rd _ | .CTZ rd _ | .CPOP rd _ | .SEXT_B rd _ | .SEXT_H rd _ | .ZEXT_H rd _
  | .ORC_B rd _ | .REV8 rd _ | .BCLR rd _ _ | .BCLRI rd _ _ | .BEXT rd _ _ | .BEXTI rd _ _
  | .BINV rd _ _ | .BINVI rd _ _ | .BSET rd _ _ | .BSETI rd _ _
  | .PACK rd _ _ | .PACKH rd _ _ | .BREV8 rd _ | .ZIP rd _ | .UNZIP rd _
  | .CLMUL rd _ _ | .CLMULH rd _ _
  | .CZERO_EQZ rd _ _ | .CZERO_NEZ rd _ _ => if rd == .x0 then none else some rd
  | _ => none

/-- True iff `op` is a pure non-memory/non-CSR/non-system RV32IMAC operation handled uniformly. -/
def rxOpIsNonMem : Operation → Bool
  | .LB _ _ | .LH _ _ | .LW _ _ | .LBU _ _ | .LHU _ _
  | .SB _ _ | .SH _ _ | .SW _ _
  | .CSRRW _ _ _ | .CSRRS _ _ _ | .CSRRC _ _ _
  | .CSRRWI _ _ _ | .CSRRSI _ _ _ | .CSRRCI _ _ _
  | .ECALL | .EBREAK | .MRET | .WFI | .FENCE _ _ | .FENCE_I | .CFLUSH_D_L1
  | .LD _ _ | .LWU _ _ | .SD _ _
  | .LR_W _ _ | .SC_W _ _ _ | .AMO_W _ _ _ _ => false
  | _ => true

/-- Per-operation frame & MMIO accounting check: every SRAM store stays in `[lo, hi)` AND
disjoint from `[pLo, pHi)` (set `pLo = 0, pHi = 0` when no inner protected band is needed). -/
def rxOpStepFrame (lo hi pLo pHi : Nat) (untr : List Reg) (s : RxState) (op : Operation) :
    Option RxMmioSummary :=
  let regOk := match rxOpWriteReg op with
    | none => true
    | some rd => !(untr.elem rd)
  let inSpan (a n : Nat) : Bool :=
    lo ≤ a && a + n ≤ hi && (a + n ≤ pLo || pHi ≤ a)
  if !regOk then none
  else if rxOpIsNonMem op then some ⟨0, 0, false, false⟩
  else match op with
  | .SB _ ⟨b, .int64 imm⟩ =>
    match s.regs.get b with
    | none => none
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      if realUnmappedAddrB addr then some ⟨0, 0, false, false⟩
      else if inSpan addr.toNat 1 then some ⟨0, 0, false, false⟩
      else none
  | .SH _ ⟨b, .int64 imm⟩ =>
    match s.regs.get b with
    | none => none
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      if !isAligned .W16 addr then none
      else if realUnmappedAddrB addr then some ⟨0, 0, false, false⟩
      else if inSpan addr.toNat 2 then some ⟨0, 0, false, false⟩
      else none
  | .SW rs2 ⟨b, .int64 imm⟩ =>
    match s.regs.get b with
    | none => none
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      if !isAligned .W32 addr then none
      else if realUnmappedAddrB addr then
        if addr == CombohashDriver.COMBOHASH_SFR_OPT2 then
          match s.regs.get rs2 with
          | some v => some ⟨if v == 4#32 then 1 else 0, 0, false, false⟩
          | none => none
        else some ⟨0, 0, false, false⟩
      else if inSpan addr.toNat 4 then some ⟨0, 0, false, false⟩
      else none
  | .LW _ ⟨b, .int64 imm⟩ =>
    match s.regs.get b with
    | none => none
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      let n := addr.toNat
      if !isAligned .W32 addr then none
      else if realUnmappedAddrB addr && 0x4002_0600 ≤ n && n < 0x4002_0640 then
        some ⟨0, 1, addr == HW_SEG_LKEY_MEM + 0x600#32 + 0#32,
                    addr == HW_SEG_LKEY_MEM + 0x600#32 + 56#32⟩
      else some ⟨0, 0, false, false⟩
  | .LH _ _ | .LHU _ _ | .LB _ _ | .LBU _ _ => some ⟨0, 0, false, false⟩
  | _ => none

/-- Check one `rxStepDirect` step for frame preservation (`< lo ∨ hi ≤ a ∨ pLo ≤ a < pHi`),
untouched registers `untr`, and exact COMBOHASH `OPT2 := 4` / digest-read MMIO accounting. -/
def rxStepFrame (lo hi pLo pHi : Nat) (untr : List Reg) (s : RxState) : Option RxMmioSummary :=
  match boot0FetchDecodeFast s.pc with
  | none => none
  | some (_, ⟨op⟩) => rxOpStepFrame lo hi pLo pHi untr s op

/-- Run `rxRunDirect` and `rxStepFrame` in lockstep for `n` steps, returning the final `RxState`
and accumulated `RxMmioSummary`. -/
def rxRunDirectFrame (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (avoidB : BitVec 32 → Bool) (lo hi pLo pHi : Nat) (untr : List Reg) :
    Nat → RxState → RxMmioSummary → Option (RxState × RxMmioSummary)
  | 0, s, acc => some (s, acc)
  | n + 1, s, acc =>
    match rxStepFrame lo hi pLo pHi untr s, rxStepDirect seed mmioVal avoidB s with
    | some d, some s1 =>
      rxRunDirectFrame seed mmioVal avoidB lo hi pLo pHi untr n s1
        ⟨acc.opt2Cnt + d.opt2Cnt, acc.digCnt + d.digCnt,
         acc.sawDig0 || d.sawDig0, acc.sawDig56 || d.sawDig56⟩
    | _, _ => none

/-- Causal tick-suffix patch of an `MmioEnv 32`: identical to `env0` for all `t < t0`, and
delegates to `newRead` for all `t ≥ t0`. -/
def patchEnvFrom (t0 : Nat) (env0 : MmioEnv 32)
    (newRead : Nat → BitVec 32 → (w : Nat) → BitVec w) : MmioEnv 32 where
  mmioRead t addr w := if t < t0 then env0.mmioRead t addr w else newRead t addr w
  extMip := env0.extMip

/-- Predicate identifying the 16 32-bit `COMBOHASH` digest-window word addresses
`0x4002_0600 .. 0x4002_063c`. -/
def isCombohashDigestAddrB (addr : BitVec 32) : Bool :=
  0x4002_0600 ≤ addr.toNat && addr.toNat < 0x4002_0640 && (addr.toNat - 0x4002_0600) % 4 == 0

/-- Causally patch `env0` from tick `t0` onwards so that 32-bit reads of the `COMBOHASH` digest
window `[0x4002_0600, 0x4002_0640)` return `bytesU32LEAt (sha512 msg)`, while keeping every tick
`t < t0` and every non-digest address/width identical to `env0`. -/
def withDigestFrom (t0 : Nat) (env0 : MmioEnv 32) (msg : List UInt8) : MmioEnv 32 :=
  patchEnvFrom t0 env0 (fun t addr w =>
    if w == 32 && isCombohashDigestAddrB addr then
      (CombohashDriver.bytesU32LEAt (sha512 msg) (addr.toNat - 0x4002_0600)).setWidth w
    else env0.mmioRead t addr w)

end -- @[expose] public section

/-! ## 2. Soundness of `rxStepFrame` & `rxRunDirectFrame` (`<= std3`) -/

private def EffectsSafe (lo hi pLo pHi : Nat) (untr : List Reg) (env : MmioEnv 32) (t : Nat)
    (dmem0 : Mem 32) (rf0 : RegFile 32) (d : RxMmioSummary) (msg : List UInt8)
    (hDig : EnvDigestFrom t env msg) : Effects 32 → Prop
  | .done s =>
    d = ⟨0, 0, false, false⟩ ∧
    (∀ a : BitVec 32, (a.toNat < lo ∨ hi ≤ a.toNat ∨ (pLo ≤ a.toNat ∧ a.toNat < pHi)) →
      s.data.dmem.get? a = dmem0.get? a) ∧
    (∀ r ∈ untr, s.data.regs.get r = rf0.get r)
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    EffectsSafe lo hi pLo pHi untr env t dmem0 rf0 d msg hDig (ok ())
  | .nonmem_load dmem addr bytes cont =>
    let w := bytes * 8
    let ev : MmioEvent 32 := .read addr ((env.mmioRead t addr w).setWidth 32) w
    (countOpt2Ifstart [ev] = d.opt2Cnt) ∧
    (countDigestReads [ev] = d.digCnt) ∧
    (CombohashReadsMatch [ev] msg) ∧
    (d.sawDig0 = true →
      ev = .read (HW_SEG_LKEY_MEM + 0x600#32 + 0#32)
        (CombohashDriver.bytesU32LEAt (sha512 msg) 0) 32) ∧
    (d.sawDig56 = true →
      ev = .read (HW_SEG_LKEY_MEM + 0x600#32 + 56#32)
        (CombohashDriver.bytesU32LEAt (sha512 msg) 56) 32) ∧
    EffectsSafe lo hi pLo pHi untr env t dmem0 rf0 ⟨0, 0, false, false⟩ msg hDig
      (cont ((env.mmioRead t addr w).toBytes bytes) dmem)
  | .nonmem_store dmem addr bs cont =>
    let w := bs.length * 8
    let ev : MmioEvent 32 := .write addr (BitVec.ofBytes 32 bs) w
    (countOpt2Ifstart [ev] = d.opt2Cnt) ∧
    (countDigestReads [ev] = d.digCnt) ∧
    (CombohashReadsMatch [ev] msg) ∧
    d.sawDig0 = false ∧ d.sawDig56 = false ∧
    EffectsSafe lo hi pLo pHi untr env t dmem0 rf0 ⟨0, 0, false, false⟩ msg hDig (cont dmem)
  | .unimplemented _ | .gp_unaligned _ _ => d = ⟨0, 0, false, false⟩
  | .divide_error | .unaligned_sp _ | .nonmem_rmw .. | @Kraken.Effects.undefined _ _ _ _ _ => True

private theorem evalEffectsMmio_safe {lo hi pLo pHi : Nat} {untr : List Reg} {env : MmioEnv 32}
    {t : Nat} {dmem0 : Mem 32} {rf0 : RegFile 32} {d : RxMmioSummary} {msg : List UInt8}
    {hDig : EnvDigestFrom t env msg} {s0 : MachineState 32} {log0 : List (MmioEvent 32)}
    {eff : Effects 32} {uCause : Nat} {mach' : MachineState 32} {log' : List (MmioEvent 32)}
    (hS0D : s0.data.dmem = dmem0) (hS0R : s0.data.regs = rf0)
    (hSafe : EffectsSafe lo hi pLo pHi untr env t dmem0 rf0 d msg hDig eff)
    (hEval : evalEffectsMmio PrivMode.M env s0 t log0 eff uCause = some (mach', log')) :
    (∀ a : BitVec 32, (a.toNat < lo ∨ hi ≤ a.toNat ∨ (pLo ≤ a.toNat ∧ a.toNat < pHi)) →
      mach'.data.dmem.get? a = dmem0.get? a) ∧
    (∀ r ∈ untr, mach'.data.regs.get r = rf0.get r) ∧
    ∃ pfx : List (MmioEvent 32), log' = pfx ++ log0 ∧
      countOpt2Ifstart pfx = d.opt2Cnt ∧ countDigestReads pfx = d.digCnt ∧
      CombohashReadsMatch pfx msg ∧
      (d.sawDig0 = true →
        MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 0#32)
          (CombohashDriver.bytesU32LEAt (sha512 msg) 0) 32 ∈ pfx) ∧
      (d.sawDig56 = true →
        MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 56#32)
          (CombohashDriver.bytesU32LEAt (sha512 msg) 56) 32 ∈ pfx) := by
  induction eff generalizing d log0 with
  | done s =>
    simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hEval
    rcases hEval with ⟨rfl, rfl⟩; rcases hSafe with ⟨rfl, hMem, hReg⟩
    refine ⟨hMem, hReg, [], rfl, rfl, rfl, (fun _ _ _ h => by cases h),
      (fun h => by cases h), (fun h => by cases h)⟩
  | require_read_access _ ok ih => exact ih () hSafe hEval
  | require_write_access _ ok ih => exact ih () hSafe hEval
  | require_exec_access _ ok ih => exact ih () hSafe hEval
  | nonmem_load dmem addr bytes cont ih =>
    rcases hSafe with ⟨hO, hD, hM, h0, h56, hRest⟩
    obtain ⟨hMem, hReg, pfx, hLog, hO2, hD2, hM2, _, _⟩ := ih _ _ hRest hEval
    refine ⟨hMem, hReg, pfx ++ [.read addr ((env.mmioRead t addr (bytes * 8)).setWidth 32)
        (bytes * 8)],
      by rw [hLog, List.append_assoc]; rfl,
      by rw [countOpt2Ifstart_append, hO2, hO, Nat.zero_add],
      by rw [countDigestReads_append, hD2, hD, Nat.zero_add],
      fun j hj v hv => by
        rw [List.mem_append] at hv
        rcases hv with h1 | h2
        · exact hM2 j hj v h1
        · exact hM j hj v h2,
      fun h => by rw [List.mem_append]; exact Or.inr (by simp [h0 h]),
      fun h => by rw [List.mem_append]; exact Or.inr (by simp [h56 h])⟩
  | nonmem_store dmem addr bs cont ih =>
    rcases hSafe with ⟨hO, hD, hM, h0, h56, hRest⟩
    obtain ⟨hMem, hReg, pfx, hLog, hO2, hD2, hM2, _, _⟩ := ih _ hRest hEval
    refine ⟨hMem, hReg, pfx ++ [.write addr (BitVec.ofBytes 32 bs) (bs.length * 8)],
      by rw [hLog, List.append_assoc]; rfl,
      by rw [countOpt2Ifstart_append, hO2, hO, Nat.zero_add],
      by rw [countDigestReads_append, hD2, hD, Nat.zero_add],
      fun j hj v' hv => by
        rw [List.mem_append] at hv
        rcases hv with h1 | h2
        · exact hM2 j hj v' h1
        · exact hM j hj v' h2,
      (fun h => by rw [h0] at h; cases h),
      (fun h => by rw [h56] at h; cases h)⟩
  | unimplemented m =>
    subst hSafe; simp only [evalEffectsMmio] at hEval
    split at hEval
    · cases hEval
    · split at hEval <;>
      · simp only [Option.some.injEq, Prod.mk.injEq] at hEval
        rcases hEval with ⟨rfl, rfl⟩
        refine ⟨fun _ _ => by simp [mModeTrap, hS0D], fun _ _ => by simp [mModeTrap, hS0R],
          [], rfl, rfl, rfl, (fun _ _ _ h => by cases h), (fun h => by cases h),
            (fun h => by cases h)⟩
  | gp_unaligned _ _ =>
    subst hSafe; simp only [evalEffectsMmio, Option.some.injEq, Prod.mk.injEq] at hEval
    rcases hEval with ⟨rfl, rfl⟩
    refine ⟨fun _ _ => by simp [mModeTrap, hS0D], fun _ _ => by simp [mModeTrap, hS0R],
      [], rfl, rfl, rfl, (fun _ _ _ h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
  | divide_error => simp only [evalEffectsMmio] at hEval; cases hEval
  | unaligned_sp _ => simp only [evalEffectsMmio] at hEval; cases hEval
  | nonmem_rmw _ _ _ _ _ _ => simp only [evalEffectsMmio] at hEval; cases hEval
  | undefined _ => simp only [evalEffectsMmio] at hEval; cases hEval

private theorem ite_effectsSafe {c : Prop} [Decidable c] {lo hi pLo pHi : Nat} {untr : List Reg}
    {env : MmioEnv 32} {t : Nat} {dmem0 : Mem 32} {rf0 : RegFile 32} {d : RxMmioSummary}
    {msg : List UInt8} {hDig : EnvDigestFrom t env msg} {a b : Effects 32}
    (ha : EffectsSafe lo hi pLo pHi untr env t dmem0 rf0 d msg hDig a)
    (hb : EffectsSafe lo hi pLo pHi untr env t dmem0 rf0 d msg hDig b) :
    EffectsSafe lo hi pLo pHi untr env t dmem0 rf0 d msg hDig (if c then a else b) := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact ha
  · rw [ite_eq_right hc]; exact hb

private theorem req_effectsSafe
    {acc : Std.Rco (Kraken.AddressBound 32) → (Unit → Effects 32) → Effects 32}
    {lo hi pLo pHi : Nat} {untr : List Reg} {env : MmioEnv 32} {t : Nat} {dmem0 : Mem 32}
    {rf0 : RegFile 32} {d : RxMmioSummary} {msg : List UInt8} {hDig : EnvDigestFrom t env msg}
    (hAcc : ∀ sp k, EffectsSafe lo hi pLo pHi untr env t dmem0 rf0 d msg hDig (k ()) →
      EffectsSafe lo hi pLo pHi untr env t dmem0 rf0 d msg hDig (acc sp k))
    (addr bytes : BitVec 32) {ok : Unit → Effects 32}
    (hOk : EffectsSafe lo hi pLo pHi untr env t dmem0 rf0 d msg hDig (ok ())) :
    EffectsSafe lo hi pLo pHi untr env t dmem0 rf0 d msg hDig
      (Kraken.require_access acc addr bytes ok) := by
  unfold Kraken.require_access
  by_cases h : addr.toFin.castSucc.val + bytes.toNat ≤ 2 ^ 32
  · rw [dite_eq_left h]; exact hAcc _ _ hOk
  · rw [dite_eq_right h]; exact hAcc _ _ (hAcc _ _ hOk)

private theorem reg_beq_true_iff (r1 r2 : Reg) : (r1 == r2) = true ↔ r1 = r2 := by
  cases r1 <;> cases r2 <;> decide

private theorem reg_elem_of_mem {r : Reg} : ∀ {l : List Reg}, r ∈ l → l.elem r = true
  | [], h => by cases h
  | hd :: tl, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | hTl
    · simp [(reg_beq_true_iff r r).mpr rfl]
    · simp [reg_elem_of_mem hTl]

private theorem regOk_of_if_none_some {untr : List Reg} {rd : Reg}
    (h : (match (if rd == .x0 then none else some rd) with
          | none => true | some r => !(untr.elem r)) = true) :
    (if rd == .x0 then true else !(untr.elem rd)) = true := by
  by_cases hc : (rd == .x0) = true <;> simp [hc] at h ⊢; exact h

private theorem rxRegPres_set {rf0 : RegFile 32} {untr : List Reg} {rd : Reg} {v : BitVec 32}
    (hOk : (if rd == .x0 then true else !(untr.elem rd)) = true) :
    ∀ r ∈ untr, (rf0.set rd v).get r = rf0.get r := by
  intro r hr
  by_cases h0 : rd = .x0
  · subst h0; rw [regFile_set_x0]
  · have h0f : (rd == .x0) = false := by
      cases h : (rd == .x0); rfl; exact absurd ((reg_beq_true_iff rd .x0).mp h) h0
    rw [h0f] at hOk; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hOk
    have hNe : r ≠ rd := by
      intro hEq; subst hEq
      have hMem := reg_elem_of_mem hr
      rw [hOk] at hMem; cases hMem
    exact regFile_get_set_ne rf0 rd r hNe.symm v

private theorem rx_loadInt_none_of_unmapped {x : BitVec 32} {dmem : Mem 32} {addr : BitVec 32}
    {n : Nat} (hInv : FiveCoreRealMemInv x dmem) (hUnm : realUnmappedAddrB addr = true)
    (hPos : 0 < n) : Mem.loadInt dmem addr n = none := by
  have h0 : dmem.get? addr = none := hInv.2.2.2.2 addr (realUnmappedAddr_of_bool hUnm)
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  cases n with
  | zero => omega
  | succ m =>
    rw [List.range_succ_eq_map, List.map_cons, List.mapM_cons]
    simp only [BitVec.add_zero, h0, id_eq, Option.bind_eq_bind, Option.bind_none, Option.map_none]

private theorem rx_combohash_match_single {env : MmioEnv 32} {t : Nat} {msg : List UInt8}
    (hDig : EnvDigestFrom t env msg) (addr : BitVec 32) (w : Nat) :
    CombohashReadsMatch [.read addr ((env.mmioRead t addr w).setWidth 32) w] msg := by
  intro j hj v hv
  simp only [List.mem_singleton] at hv
  cases hv
  simpa using hDig t (Nat.le_refl t) j hj

private theorem rx_load_safe_gen {lo hi pLo pHi : Nat} {untr : List Reg} {env : MmioEnv 32}
  {t : Nat}
    {x : BitVec 32} {st : MmioState 32} {rd : Reg} {addr : BitVec 32} {mw : MemWidth}
    {nextPc : BitVec 32} {d : RxMmioSummary} {msg : List UInt8}
    (hDig : EnvDigestFrom t env msg) (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hReg : (if rd == .x0 then true else !(untr.elem rd)) = true)
    (f : mw.type → BitVec 32)
    (hD : (mw = .W32 ∧ isAligned .W32 addr = true ∧ realUnmappedAddrB addr = true ∧
            0x4002_0600 ≤ addr.toNat ∧ addr.toNat < 0x4002_0640 ∧
            d = ⟨0, 1, addr == HW_SEG_LKEY_MEM + 0x600#32 + 0#32,
                       addr == HW_SEG_LKEY_MEM + 0x600#32 + 56#32⟩) ∨
          (d = ⟨0, 0, false, false⟩ ∧
            (mw ≠ .W32 ∨ ¬(0x4002_0600 ≤ addr.toNat ∧ addr.toNat < 0x4002_0640)))) :
    let d0 := { st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip t } }
    EffectsSafe lo hi pLo pHi untr env t st.mach.data.dmem st.mach.data.regs d msg hDig
      (d0.load addr mw fun v s' =>
        s'.setReg rd (f v) fun s'' => Kraken.Effects.done ⟨s'', pc64 nextPc⟩) := by
  intro d0; unfold MachineData.load
  rcases hD with ⟨rfl, hAl, hUnm, hLo, hHi, rfl⟩ | ⟨rfl, hNotDig⟩
  · have hAlF : (!isAligned .W32 addr) = false := by rw [hAl]; rfl
    rw [ite_eq_right (by rw [hAlF]; decide)]
    refine req_effectsSafe (acc := Kraken.Effects.require_read_access) (fun _ _ h => h) _ _ ?_
    have hNone := rx_loadInt_none_of_unmapped hInv hUnm (n := 4) (by decide)
    dsimp only [d0]; rw [hNone]
    refine ⟨by unfold countOpt2Ifstart; rfl,
      by unfold countDigestReads; simp [hLo, hHi],
      rx_combohash_match_single hDig addr 32,
      fun h0 => by
        have hEq : addr = HW_SEG_LKEY_MEM + 0x600#32 + 0#32 := beq_iff_eq.mp h0
        subst hEq
        have h0' : env.mmioRead t (HW_SEG_LKEY_MEM + 0x600#32 + 0#32) 32 =
            CombohashDriver.bytesU32LEAt (sha512 msg) 0 := hDig t (Nat.le_refl t) 0 (by decide)
        change MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 0#32)
            ((env.mmioRead t (HW_SEG_LKEY_MEM + 0x600#32 + 0#32) 32).setWidth 32) 32 = _
        rw [BitVec.setWidth_eq, h0'],
      fun h56 => by
        have hEq : addr = HW_SEG_LKEY_MEM + 0x600#32 + 56#32 := beq_iff_eq.mp h56
        subst hEq
        have h56' : env.mmioRead t (HW_SEG_LKEY_MEM + 0x600#32 + 56#32) 32 =
            CombohashDriver.bytesU32LEAt (sha512 msg) 56 := hDig t (Nat.le_refl t) 14 (by decide)
        change MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 56#32)
            ((env.mmioRead t (HW_SEG_LKEY_MEM + 0x600#32 + 56#32) 32).setWidth 32) 32 = _
        rw [BitVec.setWidth_eq, h56'],
      ⟨rfl, fun _ _ => rfl, rxRegPres_set hReg⟩⟩
  · refine ite_effectsSafe rfl
      (req_effectsSafe (acc := Kraken.Effects.require_read_access) (fun _ _ h => h) _ _ ?_)
    cases hL : Mem.loadInt d0.dmem addr mw.bytes with
    | some v => exact ⟨rfl, fun _ _ => rfl, rxRegPres_set hReg⟩
    | none =>
      refine ⟨by unfold countOpt2Ifstart; rfl, ?_, rx_combohash_match_single hDig addr mw.bits,
        (fun h => by cases h), (fun h => by cases h), ⟨rfl, fun _ _ => rfl, rxRegPres_set hReg⟩⟩
      unfold countDigestReads
      cases mw with
      | W8 | W16 | W64 => rfl
      | W32 =>
        rcases hNotDig with hNe | hOut
        · exact absurd rfl hNe
        · have hF : (0x4002_0600 ≤ addr.toNat && addr.toNat < 0x4002_0640) = false := by
            cases hc : (0x4002_0600 ≤ addr.toNat && addr.toNat < 0x4002_0640)
            · rfl
            · exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hOut hc
          change (if (0x4002_0600 ≤ addr.toNat &&
            addr.toNat < 0x4002_0640) = true then 1 else 0) = 0
          rw [hF]; rfl

private theorem rx_store_safe {lo hi pLo pHi : Nat} {untr : List Reg} {env : MmioEnv 32} {t : Nat}
    {x : BitVec 32} {st : MmioState 32} {addr : BitVec 32} {mw : MemWidth}
    {v : mw.type} {nextPc : BitVec 32} {d : RxMmioSummary} {msg : List UInt8}
    (hDig : EnvDigestFrom t env msg) (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hLoSram : 0x6100_0000 ≤ lo) (hHi : hi < 2 ^ 32)
    (hD : (realUnmappedAddrB addr = true ∧
            ((mw = .W32 ∧ isAligned .W32 addr = true ∧ addr = CombohashDriver.COMBOHASH_SFR_OPT2 ∧
              d = ⟨if (v.setWidth 32) == (4#32 : BitVec 32) then 1 else 0,
                   0, false, false⟩) ∨
             (d = ⟨0, 0, false, false⟩ ∧
              (mw ≠ .W32 ∨ addr ≠ CombohashDriver.COMBOHASH_SFR_OPT2)))) ∨
          (d = ⟨0, 0, false, false⟩ ∧ lo ≤ addr.toNat ∧ addr.toNat + mw.bytes ≤ hi ∧
            (addr.toNat + mw.bytes ≤ pLo ∨ pHi ≤ addr.toNat))) :
    let d0 := { st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip t } }
    EffectsSafe lo hi pLo pHi untr env t st.mach.data.dmem st.mach.data.regs d msg hDig
      (d0.store addr (mw := mw) v fun s' => Kraken.Effects.done ⟨s', pc64 nextPc⟩) := by
  intro d0; unfold MachineData.store
  rcases hD with ⟨hUnm, hMmio⟩ | ⟨rfl, hLo, hHiA, hDisjP⟩
  · rcases hMmio with ⟨rfl, hAl, rfl, rfl⟩ | ⟨rfl, hNotOpt2⟩
    · have hAlF : (!isAligned .W32 CombohashDriver.COMBOHASH_SFR_OPT2) = false := by rw [hAl]; rfl
      generalize hOptC : (if (v.setWidth 32) == (4#32 : BitVec 32) then 1 else 0) = opt2C
      rw [ite_eq_right (by rw [hAlF]; decide)]
      refine req_effectsSafe (acc := Kraken.Effects.require_write_access) (fun _ _ h => h) _ _ ?_
      have hNone := rx_loadInt_none_of_unmapped hInv hUnm (n := 4) (by decide)
      dsimp only [d0]; rw [hNone]
      refine ⟨?_, by unfold countDigestReads; rfl, (fun _ _ _ h => by simp at h),
        rfl, rfl, ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
      unfold countOpt2Ifstart
      rw [Int.toBytes_length, BitVec.ofInt_ofBytes_toBytes 32 4 rfl v, ← hOptC]
      simp
    · refine ite_effectsSafe rfl
        (req_effectsSafe (acc := Kraken.Effects.require_write_access) (fun _ _ h => h) _ _ ?_)
      have hPos : 0 < mw.bytes := by cases mw <;> decide
      have hNone := rx_loadInt_none_of_unmapped hInv hUnm hPos
      dsimp only [d0]; rw [hNone]
      refine ⟨?_, by unfold countDigestReads; rfl, (fun _ _ _ h => by simp at h),
        rfl, rfl, ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
      unfold countOpt2Ifstart
      rw [Int.toBytes_length]
      cases mw with
      | W8 | W16 | W64 => rfl
      | W32 =>
        rcases hNotOpt2 with hNe | hAddrNe
        · exact absurd rfl hNe
        · have hF : (addr == CombohashDriver.COMBOHASH_SFR_OPT2) = false := beq_false_of_ne hAddrNe
          simp [hF]
  · refine ite_effectsSafe rfl
      (req_effectsSafe (acc := Kraken.Effects.require_write_access) (fun _ _ h => h) _ _ ?_)
    cases hL : Mem.loadInt d0.dmem addr mw.bytes with
    | none =>
      refine ⟨?_, by unfold countDigestReads; rfl, (fun _ _ _ h => by simp at h),
        rfl, rfl, ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
      unfold countOpt2Ifstart
      rw [Int.toBytes_length]
      cases mw with
      | W8 | W16 | W64 => rfl
      | W32 =>
        have hNe : addr ≠ CombohashDriver.COMBOHASH_SFR_OPT2 := by
          intro hEq; subst hEq
          have hO : CombohashDriver.COMBOHASH_SFR_OPT2.toNat = 0x4002_b014 := by decide
          omega
        have hF : (addr == CombohashDriver.COMBOHASH_SFR_OPT2) = false := beq_false_of_ne hNe
        simp [hF]
    | some _ =>
      refine ⟨rfl, fun a hOut => ?_, fun _ _ => rfl⟩
      change (Mem.storeInt st.mach.data.dmem addr mw.bytes v.toInt).get? a =
        st.mach.data.dmem.get? a
      rw [LeanQbe.T.mem_storeInt_def]
      apply storeBytes_get?_outside
      · rw [Int.toBytes_length]; omega
      · intro i hi hEq
        rw [Int.toBytes_length] at hi
        have hN := congrArg BitVec.toNat hEq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hN
        rcases hOut with h1 | h2 | ⟨h3, h4⟩ <;> rcases hDisjP with hP1 | hP2 <;> omega

private theorem op_nonMem_effectsSafe {instL : Kraken.Labels} {lo hi pLo pHi : Nat}
  {untr : List Reg}
    {env : MmioEnv 32} {t : Nat} {dmem0 : Mem 32} {rf0 : RegFile 32} {msg : List UInt8}
    {hDig : EnvDigestFrom t env msg} (op : Operation) (p : Std.Rco Int64) (s : MachineData 32)
    (hDmem : s.dmem = dmem0) (hRegs : s.regs = rf0)
    (hRegOk : (match rxOpWriteReg op with | none => true | some rd => !(untr.elem rd)) = true)
    (hNotMem : rxOpIsNonMem op = true)
    (next : MachineData 32 → Effects 32) (jmp : Int64 → MachineData 32 → Effects 32)
    (hNext : ∀ s', s'.dmem = dmem0 → (∀ r ∈ untr, s'.regs.get r = rf0.get r) →
      EffectsSafe lo hi pLo pHi untr env t dmem0 rf0 ⟨0, 0, false, false⟩ msg hDig (next s'))
    (hJmp : ∀ tgt s', s'.dmem = dmem0 → (∀ r ∈ untr, s'.regs.get r = rf0.get r) →
      EffectsSafe lo hi pLo pHi untr env t dmem0 rf0 ⟨0, 0, false, false⟩ msg hDig (jmp tgt s')) :
    EffectsSafe lo hi pLo pHi untr env t dmem0 rf0 ⟨0, 0, false, false⟩ msg hDig
      (@Operation.interp instL bao1xCfg op p s next jmp) := by
  have hSet : ∀ (rd : Reg) (v : BitVec 32),
      (if rd == .x0 then true else !(untr.elem rd)) = true →
      (∀ r ∈ untr, (s.regs.set rd v).get r = rf0.get r) := fun rd v hOk => by
    rw [hRegs]; exact rxRegPres_set hOk
  cases op <;>
    first
    | (dsimp only [rxOpIsNonMem] at hNotMem; exact Bool.noConfusion hNotMem)
    | (dsimp only [rxOpWriteReg] at hRegOk
       dsimp only [Operation.interp, evalWordOp, MachineData.setReg, bao1xCfg, Config.rv32imacM,
        Config.bits, Config.xlen, Xlen.bits, Config.hasM, Config.hasA, Config.hasC, Config.hasZicsr,
        Config.hasZba, Config.hasZbb, Config.hasZbs, Config.hasZbkb, Config.hasZbkc,
        Config.hasZicond, Config.hasCflush, Config.priv]
       try (split <;> dsimp only)
       all_goals
         first
         | exact trivial
         | exact rfl
         | exact hNext _ hDmem (by rw [hRegs]; intro _ _; rfl)
         | exact hJmp _ _ hDmem (by rw [hRegs]; intro _ _; rfl)
         | exact hNext _ hDmem (hSet _ _ (regOk_of_if_none_some hRegOk))
         | exact hJmp _ _ hDmem (hSet _ _ (regOk_of_if_none_some hRegOk))
         | exact ite_effectsSafe (hJmp _ _ hDmem (by rw [hRegs]; intro _ _; rfl))
             (hNext _ hDmem (by rw [hRegs]; intro _ _; rfl))
         | (apply ite_effectsSafe
            · exact hNext _ hDmem (hSet _ _ (regOk_of_if_none_some hRegOk))
            · first | exact rfl | exact trivial)
         | (split <;>
            first
              | exact rfl
              | exact hNext _ hDmem (hSet _ _ (regOk_of_if_none_some hRegOk))))

private theorem rxOpStepFrame_effectsSafe (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {lo hi pLo pHi : Nat} {untr : List Reg} {s : RxState} {op : Operation} {sz : Nat}
    {d : RxMmioSummary} {st : MmioState 32} {msg : List UInt8}
    (hLoSram : 0x6100_0000 ≤ lo) (hHi : hi < 2 ^ 32)
    (hDig : EnvDigestFrom st.tick env msg)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : RxStateMatches t0 s st)
    (hF : rxOpStepFrame lo hi pLo pHi untr s op = some d) :
    EffectsSafe lo hi pLo pHi untr env st.tick st.mach.data.dmem st.mach.data.regs d msg hDig
      (execDecoded bao1xCfg
        ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
         pc64 s.pc⟩ sz ⟨op⟩ .done) := by
  unfold rxOpStepFrame at hF; dsimp only at hF
  have hRegOk : (match rxOpWriteReg op with
      | none => true | some rd => !(untr.elem rd)) = true := by
    cases hR : (match rxOpWriteReg op with | none => true | some rd => !(untr.elem rd))
    · rw [hR] at hF; cases hF
    · rfl
  rw [hRegOk] at hF; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hF
  unfold execDecoded Instr.interp
  dsimp only [EffectsSafe]
  by_cases hNm : rxOpIsNonMem op = true
  · rw [hNm] at hF; simp only [↓reduceIte, Option.some.injEq] at hF; subst hF
    refine op_nonMem_effectsSafe (instL := _) op _
      { st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }
      rfl rfl hRegOk hNm _ _ ?_ ?_
    · intro _ hDm hRg; exact ⟨rfl, fun _ _ => by rw [hDm], hRg⟩
    · intro _ _ hDm hRg
      exact ite_effectsSafe ⟨rfl, fun _ _ => by rw [hDm], hRg⟩ rfl
  · have hNmF : rxOpIsNonMem op = false := by
      cases h : rxOpIsNonMem op; rfl; exact absurd h hNm
    rw [hNmF] at hF; simp only [Bool.false_eq_true, ↓reduceIte] at hF
    cases op with
    | SB rs2 dst =>
      cases dst with | mk b off => cases off with
      | int64 imm =>
        dsimp only at hF
        cases hb : s.regs.get b with
        | none => rw [hb] at hF; cases hF
        | some base =>
          rw [hb] at hF; dsimp only at hF
          have hBase := hM.2.2.1 b base hb
          unfold Operation.interp; dsimp only [MemExpr.eval, ConstExpr.interp!, Config.bits,
            Config.xlen, Xlen.bits, bao1xCfg]
          rw [hBase]
          split at hF
          · rename_i hU; injection hF with hD; subst hD
            exact rx_store_safe hDig hInv hLoSram hHi
              (Or.inl ⟨hU, Or.inr ⟨rfl, Or.inl (by decide)⟩⟩)
          · split at hF
            · rename_i hSpan; injection hF with hD; subst hD
              simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hSpan
              exact rx_store_safe hDig hInv hLoSram hHi (Or.inr ⟨rfl, hSpan.1.1, hSpan.1.2,
                hSpan.2⟩)
            · cases hF
      | _ => cases hF
    | SH rs2 dst =>
      cases dst with | mk b off => cases off with
      | int64 imm =>
        dsimp only at hF
        cases hb : s.regs.get b with
        | none => rw [hb] at hF; cases hF
        | some base =>
          rw [hb] at hF; dsimp only at hF
          have hBase := hM.2.2.1 b base hb
          unfold Operation.interp; dsimp only [MemExpr.eval, ConstExpr.interp!, Config.bits,
            Config.xlen, Xlen.bits, bao1xCfg]
          rw [hBase]
          split at hF
          · cases hF
          · split at hF
            · rename_i hU; injection hF with hD; subst hD
              exact rx_store_safe hDig hInv hLoSram hHi
                (Or.inl ⟨hU, Or.inr ⟨rfl, Or.inl (by decide)⟩⟩)
            · split at hF
              · rename_i hSpan; injection hF with hD; subst hD
                simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hSpan
                exact rx_store_safe hDig hInv hLoSram hHi (Or.inr ⟨rfl, hSpan.1.1, hSpan.1.2,
                  hSpan.2⟩)
              · cases hF
      | _ => cases hF
    | SW rs2 dst =>
      cases dst with | mk b off => cases off with
      | int64 imm =>
        dsimp only at hF
        cases hb : s.regs.get b with
        | none => rw [hb] at hF; cases hF
        | some base =>
          rw [hb] at hF; dsimp only at hF
          have hBase := hM.2.2.1 b base hb
          unfold Operation.interp; dsimp only [MemExpr.eval, ConstExpr.interp!, Config.bits,
            Config.xlen, Xlen.bits, bao1xCfg]
          rw [hBase]
          split at hF
          · cases hF
          · rename_i hNotAl
            have hAl : isAligned .W32 (base + imm.toBitVec.setWidth 32) = true := by
              cases hc : isAligned .W32 (base + imm.toBitVec.setWidth 32)
              · exfalso; apply hNotAl; rw [hc]; rfl
              · rfl
            split at hF
            · rename_i hU
              split at hF
              · rename_i hOpt
                have hOptEq : base + imm.toBitVec.setWidth 32 =
                  CombohashDriver.COMBOHASH_SFR_OPT2 :=
                  beq_iff_eq.mp hOpt
                cases hv : s.regs.get rs2 with
                | none => rw [hv] at hF; cases hF
                | some rv =>
                  rw [hv] at hF; injection hF with hD; subst hD
                  have hRv := hM.2.2.1 rs2 rv hv
                  rw [hRv]
                  exact rx_store_safe hDig hInv hLoSram hHi
                    (Or.inl ⟨hU, Or.inl ⟨rfl, hAl, hOptEq, rfl⟩⟩)
              · rename_i hNotOpt; injection hF with hD; subst hD
                have hNe : base + imm.toBitVec.setWidth 32 ≠ CombohashDriver.COMBOHASH_SFR_OPT2 :=
                  fun h => hNotOpt (beq_iff_eq.mpr h)
                exact rx_store_safe hDig hInv hLoSram hHi (Or.inl ⟨hU, Or.inr ⟨rfl, Or.inr hNe⟩⟩)
            · split at hF
              · rename_i hSpan; injection hF with hD; subst hD
                simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hSpan
                exact rx_store_safe hDig hInv hLoSram hHi (Or.inr ⟨rfl, hSpan.1.1, hSpan.1.2,
                  hSpan.2⟩)
              · cases hF
      | _ => cases hF
    | LW rd dst =>
      cases dst with | mk b off => cases off with
      | int64 imm =>
        dsimp only at hF
        cases hb : s.regs.get b with
        | none => rw [hb] at hF; cases hF
        | some base =>
          rw [hb] at hF; dsimp only at hF
          have hBase := hM.2.2.1 b base hb
          unfold Operation.interp; dsimp only [MemExpr.eval, ConstExpr.interp!, Config.bits,
            Config.xlen, Xlen.bits, bao1xCfg]
          rw [hBase]
          have hReg' : (if rd == .x0 then true else !(untr.elem rd)) = true :=
            regOk_of_if_none_some hRegOk
          split at hF
          · cases hF
          · rename_i hNotAl
            have hAl : isAligned .W32 (base + imm.toBitVec.setWidth 32) = true := by
              cases hc : isAligned .W32 (base + imm.toBitVec.setWidth 32)
              · exfalso; apply hNotAl; rw [hc]; rfl
              · rfl
            split at hF
            · rename_i hDg; injection hF with hD; subst hD
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hDg
              exact rx_load_safe_gen hDig hInv hReg' _ (Or.inl ⟨rfl, hAl, hDg.1.1, hDg.1.2, hDg.2,
                rfl⟩)
            · rename_i hNotDg; injection hF with hD; subst hD
              by_cases hIn : 0x4002_0600 ≤ (base + imm.toBitVec.setWidth 32).toNat ∧
                  (base + imm.toBitVec.setWidth 32).toNat < 0x4002_0640
              · exfalso; apply hNotDg
                have hUnm : realUnmappedAddrB (base + imm.toBitVec.setWidth 32) = true := by
                  unfold realUnmappedAddrB
                  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
                    decide_eq_false_iff_not]; omega
                rw [hUnm]; simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
                exact hIn
              · exact rx_load_safe_gen hDig hInv hReg' _ (Or.inr ⟨rfl, Or.inr hIn⟩)
      | _ => cases hF
    | LH rd dst | LHU rd dst | LB rd dst | LBU rd dst =>
      injection hF with hD; subst hD
      unfold Operation.interp; dsimp only [ConstExpr.interp!, Config.bits, Config.xlen, bao1xCfg]
      have hReg' : (if rd == .x0 then true else !(untr.elem rd)) = true :=
        regOk_of_if_none_some hRegOk
      exact rx_load_safe_gen hDig hInv hReg' _ (Or.inr ⟨rfl, Or.inl (by decide)⟩)
    | _ => cases hF

private theorem eval_of_mmioStep_gen (img : ByteArray) {env : MmioEnv 32} {st st1 : MmioState 32}
    {pc : BitVec 32} {sz : Nat} {ins : Instr}
    (hPc : st.mach.pc = pc64 pc)
    (hStepB : ∀ d, Kraken.RISCV.stepB bao1xCfg img BOOT0_START ⟨d, pc64 pc⟩ .done =
      execDecoded bao1xCfg ⟨d, pc64 pc⟩ sz ins .done)
    (hStep : MmioByteStep bao1xCfg img BOOT0_START env st st1) :
    ∃ uCause, evalEffectsMmio PrivMode.M env
      ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
       pc64 pc⟩ st.tick st.mmioLog
      (execDecoded bao1xCfg
        ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
         pc64 pc⟩ sz ins .done) uCause = some (st1.mach, st1.mmioLog) := by
  rcases hStep with ⟨_, hEv⟩
  dsimp only at hEv
  rw [hPc, hStepB] at hEv
  cases hE : evalEffectsMmio PrivMode.M env _ _ _ _ _ with
  | none => rw [hE] at hEv; cases hEv
  | some res =>
    rw [hE] at hEv
    have hEq : st1 = { mach := res.1, mmioLog := res.2, tick := st.tick + 1 } := by simpa using hEv
    subst hEq; exact ⟨_, hE⟩

private theorem rxStepFrame_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {lo hi pLo pHi : Nat} {untr : List Reg} {mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32)}
    {avoidB : BitVec 32 → Bool} {s s1 : RxState} {d : RxMmioSummary} {st st1 : MmioState 32}
    {msg : List UInt8}
    (hLoSram : 0x6100_0000 ≤ lo) (hHi : hi < 2 ^ 32)
    (hDig : EnvDigestFrom st.tick env msg)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : RxStateMatches t0 s st)
    (hStep : Boot0Step env st st1)
    (hF : rxStepFrame lo hi pLo pHi untr s = some d)
    (hDir : rxStepDirect x mmioVal avoidB s = some s1) :
    (∀ a : BitVec 32, (a.toNat < lo ∨ hi ≤ a.toNat ∨ (pLo ≤ a.toNat ∧ a.toNat < pHi)) →
      st1.mach.data.dmem.get? a = st.mach.data.dmem.get? a) ∧
    (∀ r ∈ untr, st1.mach.data.regs.get r = st.mach.data.regs.get r) ∧
    ∃ pfx : List (MmioEvent 32), st1.mmioLog = pfx ++ st.mmioLog ∧
      countOpt2Ifstart pfx = d.opt2Cnt ∧ countDigestReads pfx = d.digCnt ∧
      CombohashReadsMatch pfx msg ∧
      (d.sawDig0 = true →
        MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 0#32)
          (CombohashDriver.bytesU32LEAt (sha512 msg) 0) 32 ∈ pfx) ∧
      (d.sawDig56 = true →
        MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 56#32)
          (CombohashDriver.bytesU32LEAt (sha512 msg) 56) 32 ∈ pfx) := by
  unfold rxStepDirect at hDir; dsimp only at hDir
  split at hDir
  · cases hDir
  · rename_i hCond
    have hC : (avoidB s.pc && 0x6000_0000 ≤ s.pc.toNat &&
        s.pc.toNat < 0x6000_0000 + 0x14004 && s.pc.toNat % 2 == 0) = true := by
      cases hc : (avoidB s.pc && _ && _ && _)
      · rw [hc] at hCond; simp at hCond
      · rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hC
    rcases hC with ⟨⟨⟨_, hLoP⟩, hHiP⟩, hEvP⟩
    cases hDecF : boot0FetchDecodeFast s.pc with
    | none => rw [hDecF] at hDir; cases hDir
    | some p =>
      rcases p with ⟨sz, ⟨op⟩⟩
      have hB0 : BOOT0_START.toNat = 0x6000_0000 := by decide
      have hDec : boot0FetchDecode s.pc = some (sz, ⟨op⟩) :=
        boot0FetchDecode_of_fast (by omega) (by omega) hEvP hDecF
      unfold rxStepFrame at hF; rw [hDecF] at hF; dsimp only at hF
      obtain ⟨uCause, hEval⟩ := eval_of_mmioStep_gen bao1xBoot0Bytes hM.1
        (stepB_of_boot0FetchDecode hDec) hStep
      exact evalEffectsMmio_safe (lo := lo) (hi := hi) (pLo := pLo) (pHi := pHi)
        (untr := untr) (d := d) (hDig := hDig)
        (s0 := ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
          pc64 s.pc⟩)
        rfl rfl (rxOpStepFrame_effectsSafe env (sz := sz) hLoSram hHi hDig hInv hM hF) hEval

private theorem rx_mmioStep_of_one {img : ByteArray} {env : MmioEnv 32} {s0 s1 : MmioState 32}
    (h : MmioByteSteps bao1xCfg img BOOT0_START env 1 s0 s1) :
    MmioByteStep bao1xCfg img BOOT0_START env s0 s1 :=
  match h with
  | .step hs (.refl _) => hs

private theorem rx_boot0Step_of_one {env : MmioEnv 32} {s0 s1 : MmioState 32}
    (h : Boot0Steps env 1 s0 s1) : Boot0Step env s0 s1 :=
  rx_mmioStep_of_one h

/-- Lockstep soundness of `rxRunDirectFrame`: proves `Boot0StepsAvoids`, `Boot0NoBioMmio`,
`FiveCoreRealMemInv`, `NonSramEq`, `IrqCsrsEq`, `RxStateMatches`, **memory preservation outside
`[lo, hi)`**, **register preservation on `untr`**, AND **exact COMBOHASH `OPT2 := 4` / digest-read
MMIO accounting & `CombohashReadsMatch`** in a single reflective pass! -/
public theorem rxRunDirectFrame_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {lo hi pLo pHi : Nat} {untr : List Reg} {mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32)}
    {avoidB : BitVec 32 → Bool} {msg : List UInt8}
    (hLoSram : 0x6100_0000 ≤ lo) (hHi : hi < 2 ^ 32) :
    ∀ (n : Nat) {s s' : RxState} {acc acc' : RxMmioSummary} {st : MmioState 32},
      RxEnvAgrees t0 env mmioVal →
      EnvDigestFrom st.tick env msg →
      FiveCoreRealMemInv x st.mach.data.dmem →
      RxStateMatches t0 s st →
      rxRunDirectFrame x mmioVal avoidB lo hi pLo pHi untr n s acc = some (s', acc') →
      ∃ st' pfx, Boot0StepsAvoids env (fun p => avoidB p = true) n st st' ∧
        FiveCoreRealMemInv x st'.mach.data.dmem ∧
        NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        Boot0NoBioMmio st st' ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        RxStateMatches t0 s' st' ∧
        (∀ a : BitVec 32, (a.toNat < lo ∨ hi ≤ a.toNat ∨ (pLo ≤ a.toNat ∧ a.toNat < pHi)) →
          st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a) ∧
        (∀ r ∈ untr, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
        st'.mmioLog = pfx ++ st.mmioLog ∧
        acc'.opt2Cnt = acc.opt2Cnt + countOpt2Ifstart pfx ∧
        acc'.digCnt = acc.digCnt + countDigestReads pfx ∧
        CombohashReadsMatch pfx msg ∧
        (acc'.sawDig0 = true → acc.sawDig0 = true ∨
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 0#32)
            (CombohashDriver.bytesU32LEAt (sha512 msg) 0) 32 ∈ pfx) ∧
        (acc'.sawDig56 = true → acc.sawDig56 = true ∨
          MmioEvent.read (HW_SEG_LKEY_MEM + 0x600#32 + 56#32)
            (CombohashDriver.bytesU32LEAt (sha512 msg) 56) 32 ∈ pfx)
  | 0, s, s', acc, acc', st, _, _, hInv, hM, hRun => by
    unfold rxRunDirectFrame at hRun
    have hEq := Option.some.inj hRun
    have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
    subst h1; subst h2
    exact ⟨st, [], ⟨.refl (cfg := bao1xCfg) st, fun _ hj => by omega⟩, hInv, nonSramEq_refl _,
      boot0NoBioMmio_refl _, IrqCsrsEq.refl _, hM, fun _ _ => rfl, fun _ _ => rfl, rfl,
      by simp [countOpt2Ifstart], by simp [countDigestReads],
      (fun _ _ _ h => by cases h), fun h => Or.inl h, fun h => Or.inl h⟩
  | n + 1, s, s', acc, acc', st, hEnv, hDig, hInv, hM, hRun => by
    unfold rxRunDirectFrame at hRun
    cases hF : rxStepFrame lo hi pLo pHi untr s with
    | none => rw [hF] at hRun; cases hRun
    | some d =>
      cases hD : rxStepDirect x mmioVal avoidB s with
      | none => rw [hF, hD] at hRun; cases hRun
      | some s1 =>
        rw [hF, hD] at hRun
        obtain ⟨st1, hB1, hInv1, hNs1, hNb1, hIrq1, hM1⟩ :=
          rxRunDirect_sound env 1 hEnv hInv hM (by unfold rxRunDirect; rw [hD]; rfl)
        have hStep1 : Boot0Step env st st1 := rx_boot0Step_of_one hB1.1
        obtain ⟨hMem1, hReg1, pfx1, hLog1, hO1, hD1, hMatch1, hS01, hS561⟩ :=
          rxStepFrame_sound env hLoSram hHi hDig hInv hM hStep1 hF hD
        have hTick1 : st1.tick = st.tick + 1 := boot0Steps_tick_eq hB1.1
        have hDig1 : EnvDigestFrom st1.tick env msg := fun t ht j hj =>
          hDig t (by omega) j hj
        obtain ⟨st', pfx2, hB2, hInv2, hNs2, hNb2, hIrq2, hM2, hMem2, hReg2, hLog2, hO2, hD2,
            hMatch2, hS02, hS562⟩ :=
          rxRunDirectFrame_sound env hLoSram hHi n hEnv hDig1 hInv1 hM1 hRun
        dsimp only at hO2 hD2 hS02 hS562
        refine ⟨st', pfx2 ++ pfx1, ?_, hInv2, nonSramEq_trans hNs1 hNs2,
          boot0NoBioMmio_trans_steps hB1.1 hB2.1 hNb1 hNb2, hIrq1.trans hIrq2, hM2,
          fun a hOut => (hMem2 a hOut).trans (hMem1 a hOut),
          fun r hr => (hReg2 r hr).trans (hReg1 r hr),
          by rw [hLog2, hLog1, List.append_assoc],
          by rw [hO2, countOpt2Ifstart_append, hO1]; omega,
          by rw [hD2, countDigestReads_append, hD1]; omega,
          fun j hj v hv => by
            rw [List.mem_append] at hv
            rcases hv with h | h; exact hMatch2 j hj v h; exact hMatch1 j hj v h,
          fun h => by
            rcases hS02 h with h1 | h2
            · simp only [Bool.or_eq_true] at h1
              rcases h1 with hA | hD0
              · exact Or.inl hA
              · exact Or.inr (List.mem_append.mpr (Or.inr (hS01 hD0)))
            · exact Or.inr (List.mem_append.mpr (Or.inl h2)),
          fun h => by
            rcases hS562 h with h1 | h2
            · simp only [Bool.or_eq_true] at h1
              rcases h1 with hA | hD56
              · exact Or.inl hA
              · exact Or.inr (List.mem_append.mpr (Or.inr (hS561 hD56)))
            · exact Or.inr (List.mem_append.mpr (Or.inl h2))⟩
        · have hBTr := boot0StepsAvoids_trans hB1 hB2
          rwa [Nat.add_comm] at hBTr

/-! ## 3. Causal `patchEnvFrom` Lemmas -/

public theorem patchEnvFrom_agrees_lt (t0 : Nat) (env0 : MmioEnv 32)
    (newRead : Nat → BitVec 32 → (w : Nat) → BitVec w) :
    ∀ t < t0, ∀ addr w, (patchEnvFrom t0 env0 newRead).mmioRead t addr w = env0.mmioRead t addr w :=
      by
  intro t ht addr w; simp [patchEnvFrom, ht]

public theorem patchEnvFrom_extMip (t0 : Nat) (env0 : MmioEnv 32)
    (newRead : Nat → BitVec 32 → (w : Nat) → BitVec w) :
    (patchEnvFrom t0 env0 newRead).extMip = env0.extMip := rfl

public theorem patchEnvFrom_steps_lt {t0 n : Nat} {env0 : MmioEnv 32}
    {newRead : Nat → BitVec 32 → (w : Nat) → BitVec w} {s0 s1 : MmioState 32}
    (hSteps : Boot0Steps env0 n s0 s1) (hTick : s1.tick ≤ t0) :
    Boot0Steps (patchEnvFrom t0 env0 newRead) n s0 s1 := by
  have hTeq : s1.tick = s0.tick + n := boot0Steps_tick_eq hSteps
  exact boot0Steps_env_agree_lt hSteps
    (fun t _ ht => funext fun addr => funext fun w =>
      patchEnvFrom_agrees_lt t0 env0 newRead t (by omega) addr w)
    (fun _ _ _ => rfl)

public theorem patchEnvFrom_avoids_lt {t0 n : Nat} {env0 : MmioEnv 32}
    {newRead : Nat → BitVec 32 → (w : Nat) → BitVec w} {P : BitVec 32 → Prop}
    {s0 s1 : MmioState 32}
    (hAv : Boot0StepsAvoids env0 P n s0 s1) (hTick : s1.tick ≤ t0) :
    Boot0StepsAvoids (patchEnvFrom t0 env0 newRead) P n s0 s1 := by
  have hTeq : s1.tick = s0.tick + n := boot0Steps_tick_eq hAv.1
  refine ⟨patchEnvFrom_steps_lt hAv.1 hTick, fun j hj sj hSj => ?_⟩
  have hSj0 : Boot0Steps env0 j s0 sj :=
    boot0Steps_env_agree_lt hSj
      (fun t _ ht => funext fun addr => funext fun w =>
        (patchEnvFrom_agrees_lt t0 env0 newRead t (by omega) addr w).symm)
      (fun _ _ _ => rfl)
  exact hAv.2 j hj sj hSj0

public theorem withDigestFrom_agrees_lt (t0 : Nat) (env0 : MmioEnv 32) (msg : List UInt8) :
    ∀ t < t0, ∀ addr w, (withDigestFrom t0 env0 msg).mmioRead t addr w = env0.mmioRead t addr w :=
  patchEnvFrom_agrees_lt t0 env0 _

public theorem withDigestFrom_extMip (t0 : Nat) (env0 : MmioEnv 32) (msg : List UInt8) :
    (withDigestFrom t0 env0 msg).extMip = env0.extMip := rfl

public theorem withDigestFrom_nonDigest (t0 : Nat) (env0 : MmioEnv 32) (msg : List UInt8)
    (t : Nat) (addr : BitVec 32) (w : Nat) (hNd : isCombohashDigestAddrB addr = false) :
    (withDigestFrom t0 env0 msg).mmioRead t addr w = env0.mmioRead t addr w := by
  unfold withDigestFrom patchEnvFrom; dsimp only
  split
  · rfl
  · simp [hNd]

public theorem withDigestFrom_envDigestFrom (t0 : Nat) (env0 : MmioEnv 32) (msg : List UInt8) :
    EnvDigestFrom t0 (withDigestFrom t0 env0 msg) msg := by
  intro t ht j hj
  unfold withDigestFrom patchEnvFrom; dsimp only
  rw [ite_eq_right (by omega)]
  have hBase : (HW_SEG_LKEY_MEM + 0x600#32).toNat = 0x4002_0600 := by decide
  have hTo : (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)).toNat =
      0x4002_0600 + 4 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hBase, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
  have hDigB : isCombohashDigestAddrB (HW_SEG_LKEY_MEM + 0x600#32 + BitVec.ofNat 32 (4 * j)) =
      true := by
    unfold isCombohashDigestAddrB; rw [hTo]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
  rw [hDigB, hTo]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, Nat.add_sub_cancel_left,
    BitVec.setWidth_eq]

public theorem withDigestFrom_steps_lt {t0 n : Nat} {env0 : MmioEnv 32} {msg : List UInt8}
    {s0 s1 : MmioState 32} (hSteps : Boot0Steps env0 n s0 s1) (hTick : s1.tick ≤ t0) :
    Boot0Steps (withDigestFrom t0 env0 msg) n s0 s1 :=
  patchEnvFrom_steps_lt hSteps hTick

public theorem withDigestFrom_avoids_lt {t0 n : Nat} {env0 : MmioEnv 32} {msg : List UInt8}
    {P : BitVec 32 → Prop} {s0 s1 : MmioState 32}
    (hAv : Boot0StepsAvoids env0 P n s0 s1) (hTick : s1.tick ≤ t0) :
    Boot0StepsAvoids (withDigestFrom t0 env0 msg) P n s0 s1 :=
  patchEnvFrom_avoids_lt hAv hTick

/-- `EnvNonDigestEq env1 env2`: two `MmioEnv`s have identical `extMip` and identical `mmioRead` on
every non-COMBOHASH-digest address (preserving TRNG, DUART, PLL, TIMER0, `COMBOHASH_SFR_FR`,
and unmapped M2 reads across causal digest-window patches). -/
@[expose] public def EnvNonDigestEq (env1 env2 : MmioEnv 32) : Prop :=
  env1.extMip = env2.extMip ∧
  ∀ t addr w, isCombohashDigestAddrB addr = false → env1.mmioRead t addr w = env2.mmioRead t addr w

public theorem envNonDigestEq_refl (env : MmioEnv 32) : EnvNonDigestEq env env :=
  ⟨rfl, fun _ _ _ _ => rfl⟩

public theorem envNonDigestEq_trans {e1 e2 e3 : MmioEnv 32}
    (h12 : EnvNonDigestEq e1 e2) (h23 : EnvNonDigestEq e2 e3) : EnvNonDigestEq e1 e3 :=
  ⟨h12.1.trans h23.1, fun t a w h => (h12.2 t a w h).trans (h23.2 t a w h)⟩

public theorem withDigestFrom_nonDigestEq (t0 : Nat) (env0 : MmioEnv 32) (msg : List UInt8) :
    EnvNonDigestEq (withDigestFrom t0 env0 msg) env0 :=
  ⟨rfl, fun t a w h => withDigestFrom_nonDigest t0 env0 msg t a w h⟩

/-! ## 4. Tier-0 Axiom Hygiene Guards (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.rxRunDirectFrame_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rxRunDirectFrame_sound

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.patchEnvFrom_steps_lt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms patchEnvFrom_steps_lt

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
