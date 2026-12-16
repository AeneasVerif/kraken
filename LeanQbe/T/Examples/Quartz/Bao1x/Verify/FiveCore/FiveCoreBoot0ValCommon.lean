/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0CuHelper
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Phase 3 Validation & No-Revisit Helpers (`FiveCoreBoot0ValCommon`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`, zero `maxRecDepth`/`maxHeartbeats`):
1. `val_boot1_stuck` & `val_noRev_of_boot1`: proves `Boot0Step` is stuck at `BOOT1_START =
   0x6002_0000`,
   discharging `VERIFY_PH` `a0 = 0` contradictions for Slots `0..2` and `hPhFirstRet` for Slot `3`.
2. `val_uart_putc_hits_mmio`: proves `0x6000_2202` (`uart_putc`) emits an MMIO write in ≤ 20 steps
   regardless of `lo[1]` (`USE_UDMA_UART`), discharging all `DECOMP` `tag = 0` & `ae36 s4 = 0`
   branches.
3. `val_memHasSigHeader_of_fState`, `val_memLoadSig64_of_fState`, `val_hasher_of_fState`: closed
   `decide` extraction bridges for `ValidateImageRun` gates and `fiveCore_verify_ph_exec`.
4. `val_isSubseq` & `val_hasOrderedMmio_of_subseq`: closed `decide` bridge from `fRunProt`'s logged
   COMBOHASH writes to `Sha512HasherHolds.2`.
5. `val_carve_sram_word4` & `val_carve_sram_5words`: 5-line SRAM separation-logic carvers for
   `hRevSlotSep` and `hPackSep`.
6. `val_dmem_eq_of_sram_pres`: proves `st'.dmem = st.dmem` from `fRunProt [0x6100_0000,
   0x6120_0000)`
   + `NonSramEq` (for `stValCall` and `hRetDmem`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.Crypto.Sha512.Spec

@[expose] public section

/-- Exact Rust-ABI padding bytes observed in real POR `validate_image` `Sha512` hasher struct. -/
def valPad1 : List UInt8 := [2, 0, 0, 0]
def valPad2 : List UInt8 := [246, 31, 97, 0, 0, 0, 0]

/-- Executable subsequence check for ordered MMIO write lists. -/
def valIsSubseq {α : Type} [DecidableEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x = y then valIsSubseq xs ys else valIsSubseq (x :: xs) ys

/-- Combined avoidance predicate carried across all Phase 2 & Phase 3 traces: avoids all 4
early-init
targets (`2c18`, `3344`, `3eb4`, `44b4`) AND both `mtvec` write PCs (`0450`, `3684`). -/
def ValSafePc (p : BitVec 32) : Prop :=
  earlyAvoidAll p = true ∧ p ≠ 0x6000_0450#32 ∧ p ≠ 0x6000_3684#32

/-- Strict no-revisit avoidance predicate extending `p2AvoidAll` to also exclude all 3 crypto leaf
return sites (`0x6000_ad70`, `0x6000_b5c4`, `0x6000_b66a`). -/
def valNoRetAvoid (p : BitVec 32) : Bool :=
  p2AvoidAll p && (p != 0x6000_ad70#32) && (p != 0x6000_b5c4#32) && (p != 0x6000_b66a#32)

def valUartCache : FCache :=
  fCachePopTree valNoRetAvoid
    (.node
      (.leaf [(0x60002206, 12), (0x60002236, 4)])
      (.leaf [(0x600075d6, 12)]))
    (.leaf none)

def valB66aStepCache : FCache :=
  fCachePopTree (p2AvoidExcept 0x6000_b66a#32) (.leaf [(0x6000b66a, 1)]) (.leaf none)

def valUartInitNz (spVal : Nat) : FState :=
  { pc := 0x6000_220c, dt := 0, regs := FR32.empty.set 2 spVal,
    sramLo := .leaf FUnk, sramHi := .leaf FUnk }

def valExpectedHasherBytes : List UInt8 :=
  [ 0x00, 0x06, 0x02, 0x40, 0x10, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
  , 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xb0, 0x02, 0x40, 0x02, 0x00, 0x00, 0x00
  , 0x93, 0xd5, 0xff, 0x00, 0x93, 0xd5, 0xf5, 0x00, 0x33, 0x05, 0xb5, 0x00, 0x13, 0x08, 0x05, 0x00
  , 0x13, 0x0e, 0x10, 0x00, 0x13, 0x0b, 0x10, 0x00, 0x63, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
  , 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
  , 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
  , 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
  , 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
  , 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
  , 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
  , 0x1c, 0xf6, 0x1f, 0x61, 0x00, 0x00, 0x00, 0x00 ]

def valExpectedHasherWords : List Nat :=
  [ 0x40020600, 0x00000010, 0x00000007, 0x00000000, 0x00000000, 0x00000000, 0x4002b000, 0x00000002
  , 0x00ffd593, 0x00f5d593, 0x00b50533, 0x00050813, 0x00100e13, 0x00100b13, 0x00000063, 0x00000000
  , 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000
  , 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000
  , 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000
  , 0x611ff61c, 0x00000000 ]

end -- @[expose] public section

private theorem valUartCache_valid : FCacheValid valNoRetAvoid valUartCache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

public theorem valB66aStepCache_valid : FCacheValid
  (p2AvoidExcept 0x6000_b66a#32) valB66aStepCache :=
  fCachePopTree_valid _ _ _ (fCacheEmpty_valid _)

private def valUartInitZ : FState :=
  { pc := 0x6000_2206, dt := 0,
    regs := ((FR32.empty.set 9 0x4004_2000).set 20 1).set 10 0,
    sramLo := .leaf FUnk, sramHi := .leaf FUnk }

private theorem valUartRunZ_ok (x : BitVec 32) :
    ((fRun valUartCache x (p2FMmio none) 4 5 valUartInitZ).map fun s =>
      (s.pc == 0x6000_223c) && (s.regs.get 9 == 0x4004_2000) && (s.regs.get 20 == 1)) = some true :=
        rfl

private theorem val_pc64_nxt (pc0 : BitVec 32) (sz : Nat) :
    Int64.ofBitVec (BitVec.zeroExtend 64
      (BitVec.setWidth 32 (pc64 pc0).toBitVec + BitVec.ofNat 32 sz)) =
    pc64 (BitVec.ofNat 32 ((pc0.toNat + sz) % FUnk)) := by
  have h1 : BitVec.setWidth 32 (pc64 pc0).toBitVec = pc0 := by
    apply BitVec.eq_of_toNat_eq; unfold pc64 BitVec.zeroExtend; simp
  rw [h1]; unfold pc64; congr 1; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide) : (pc0.toNat + sz) % FUnk < 2 ^ 32)]
  change (pc0.toNat + sz % 2 ^ 32) % 2 ^ 32 = (pc0.toNat + sz) % 2 ^ 32
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem val_eval_req (env : MmioEnv 32) (orig : MachineState 32) (tick : Nat)
    (log : List (MmioEvent 32)) (uCause : Nat)
    {acc : Std.Rco (Kraken.AddressBound 32) → (Unit → Effects 32) → Effects 32}
    (hAcc : acc = Kraken.Effects.require_read_access ∨ acc = Kraken.Effects.require_write_access)
    (addr bytes : BitVec 32) (ok : Unit → Effects 32) :
    evalEffectsMmio .M env orig tick log (Kraken.require_access acc addr bytes ok) uCause =
      evalEffectsMmio .M env orig tick log (ok ()) uCause := by
  unfold Kraken.require_access
  by_cases h : addr.toNat + bytes.toNat ≤ 4294967296 <;>
    rcases hAcc with rfl | rfl <;> simp [h, evalEffectsMmio]

private theorem val_fr32_empty_get_ne0 (r : Reg) (h0 : r.toFin.val ≠ 0) :
    FR32.empty.get r.toFin.val = FUnk := by
  cases r <;> first | exact absurd rfl h0 | rfl

private theorem val_step_lb_2202 (env : MmioEnv 32) {x : BitVec 32} {st : MmioState 32}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hPc : st.mach.pc = pc64 0x6000_2202#32)
    (hS3 : st.mach.data.regs.get .s3 = 0x6100_0000#32) :
    ∃ (st1 : MmioState 32) (v : BitVec 32),
      Boot0StepsAvoids env (fun p => valNoRetAvoid p = true) 1 st st1 ∧
      st1.mach.pc = pc64 0x6000_2206#32 ∧
      st1.mach.data.dmem = st.mach.data.dmem ∧
      st1.mmioLog = st.mmioLog ∧
      st1.mach.data.regs = st.mach.data.regs.set .a0 v := by
  have hDec : boot0FetchDecode 0x6000_2202#32 = some (4, ⟨.LB .a0 ⟨.s3, .int64 4⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  obtain ⟨b, hb⟩ := hInv.2.1 0x6100_0004#32 (by decide) (by decide)
  have hLoad : Mem.loadInt st.mach.data.dmem 0x6100_0004#32 1 = some (b.toNat : Int) := by
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
    simp only [List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, List.mapM_cons,
      List.mapM_nil, Option.pure_def, Option.bind_eq_bind, hb, id_eq, Option.bind_some,
        Option.map_some]
    simp [Int.ofBytes]
  let v : BitVec 32 := (BitVec.ofInt 8 (b.toNat : Int)).signExtend 32
  let st1 : MmioState 32 :=
    { mach := ⟨{ st.mach.data with
        regs := st.mach.data.regs.set .a0 v
        csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
        pc64 0x6000_2206#32⟩
      mmioLog := st.mmioLog
      tick := st.tick + 1 }
  have hStep : Boot0Step env st st1 := by
    refine boot0Step_of_eval hPc hDec (fun uCause => ?_)
    unfold execDecoded Instr.interp Operation.interp MemExpr.eval ConstExpr.interp!
      MachineData.load MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, st1]
    rw [hS3,
      show (0x6100_0000#32 : BitVec 32) + (4 : Int64).toBitVec.setWidth 32 =
      0x6100_0004#32 by decide,
        show isAligned .W8 0x6100_0004#32 = true from rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [val_eval_req _ _ _ _ _ (Or.inl rfl), hLoad]
    dsimp only [evalEffectsMmio, MemWidth.bytes, MemWidth.bits, v]
    rw [val_pc64_nxt,
      show BitVec.ofNat 32 (((0x6000_2202#32 : BitVec 32).toNat + 4) % FUnk) =
      0x6000_2206#32 by decide]
  exact ⟨st1, v, ⟨.step hStep (.refl (cfg := bao1xCfg) _), fun j hj sj hSj => by
    cases j with
    | zero =>
        rw [MmioByteSteps.deterministic hSj (.refl (cfg := bao1xCfg) _)]; unfold pc32; rw [hPc,
        pc32_pc64]; decide
    | succ _ => omega⟩, rfl, rfl, rfl, rfl⟩

private theorem val_step_fence_2206 (env : MmioEnv 32) {st : MmioState 32}
    (hPc : st.mach.pc = pc64 0x6000_2206#32) :
    ∃ st', Boot0StepsAvoids env (fun p => valNoRetAvoid p = true) 1 st st' ∧
      st'.mach.pc = pc64 0x6000_220a#32 ∧
      st'.mach.data.dmem = st.mach.data.dmem ∧
      st'.mach.data.regs = st.mach.data.regs ∧
      st'.mmioLog = st.mmioLog := by
  have hDec : boot0FetchDecode 0x6000_2206#32 = some (4, ⟨.FENCE 2 3⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  let st' : MmioState 32 :=
    { mach := ⟨{ st.mach.data with
        csrs := { st.mach.data.csrs with mip := env.extMip st.tick } },
        pc64 0x6000_220a#32⟩
      mmioLog := st.mmioLog
      tick := st.tick + 1 }
  have hStep : Boot0Step env st st' := by
    refine boot0Step_of_eval hPc hDec (fun uCause => ?_)
    unfold execDecoded Instr.interp Operation.interp
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, st']
    rfl
  exact ⟨st', ⟨.step hStep (.refl (cfg := bao1xCfg) _), fun j hj sj hSj => by
    cases j with
    | zero =>
        rw [MmioByteSteps.deterministic hSj (.refl (cfg := bao1xCfg) _)]; unfold pc32; rw [hPc,
        pc32_pc64]; decide
    | succ _ => omega⟩, rfl, rfl, rfl, rfl⟩

private theorem val_hasOrderedMmio_append_right {full1 full2 : List (MmioEvent 32)} :
    ∀ req, HasOrderedMmio full1 req → HasOrderedMmio (full1 ++ full2) req
  | [], _ => trivial
  | [_], h => List.mem_append_left full2 h
  | _ :: _ :: _, ⟨pfx, sfx, hEq, hRest⟩ =>
    ⟨pfx, sfx ++ full2, by rw [hEq, List.append_assoc, List.cons_append], hRest⟩

private theorem val_hasOrderedMmio_tail {full : List (MmioEvent 32)} {y : MmioEvent 32} :
    ∀ {ys : List (MmioEvent 32)}, HasOrderedMmio full (y :: ys) → HasOrderedMmio full ys
  | [], _ => trivial
  | _ :: _, ⟨_, _, hEq, hRest⟩ => by rw [hEq]; exact val_hasOrderedMmio_append_right _ hRest

private theorem val_hasOrderedMmio_head_mem {full : List (MmioEvent 32)} {y : MmioEvent 32} :
    ∀ {ys : List (MmioEvent 32)}, HasOrderedMmio full (y :: ys) → y ∈ full
  | [], h => h
  | _ :: _, ⟨pfx, sfx, hEq, _⟩ => by rw [hEq]; simp

private theorem val_hasOrderedMmio_subseq_aux :
    ∀ (log req full : List (MmioEvent 32)),
      valIsSubseq req log = true →
      HasOrderedMmio full log → HasOrderedMmio full req
  | [], [], _, _, _ => trivial
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, _, _ => trivial
  | y :: ys, x :: xs, full, h, hOrd => by
    unfold valIsSubseq at h
    by_cases hEq : x = y
    · subst hEq
      simp only [↓reduceIte] at h
      cases xs with
      | nil => exact val_hasOrderedMmio_head_mem hOrd
      | cons x' xs' =>
        cases ys with
        | nil => cases h
        | cons y' ys' =>
          rcases hOrd with ⟨pfx, sfx, hFull, hRest⟩
          exact ⟨pfx, sfx, hFull, val_hasOrderedMmio_subseq_aux (y' :: ys') (x' :: xs') pfx h hRest⟩
    · simp only [hEq, ↓reduceIte] at h
      exact val_hasOrderedMmio_subseq_aux ys (x :: xs) full h (val_hasOrderedMmio_tail hOrd)

public section

theorem valSafePc_of_p2AvoidAll {p : BitVec 32} (h : p2AvoidAll p = true) : ValSafePc p :=
  ⟨p2AvoidAll_imp_earlyAvoidAll h, (p2AvoidAll_imp_noMtvec h).1, (p2AvoidAll_imp_noMtvec h).2⟩

theorem valSafePc_of_isCryptoPcB {p : BitVec 32} (h : isCryptoPcB p = true) : ValSafePc p :=
  valSafePc_of_p2AvoidAll (p2AvoidAll_of_isCryptoPcB h)

theorem valSafePc_of_boot0StepsAvoids_p2 {env : MmioEnv 32} {n : Nat} {s0 s1 : MmioState 32}
    (h : Boot0StepsAvoids env (fun p => p2AvoidAll p = true) n s0 s1) :
    Boot0StepsAvoids env ValSafePc n s0 s1 :=
  ⟨h.1, fun j hj sj hSj => valSafePc_of_p2AvoidAll (h.2 j hj sj hSj)⟩

theorem valSafePc_of_boot0StepsAvoids_crypto {env : MmioEnv 32} {n : Nat} {s0 s1 : MmioState 32}
    (h : Boot0StepsAvoids env (fun p => isCryptoPcB p = true) n s0 s1) :
    Boot0StepsAvoids env ValSafePc n s0 s1 :=
  ⟨h.1, fun j hj sj hSj => valSafePc_of_isCryptoPcB (h.2 j hj sj hSj)⟩

/-- **`BOOT1_START` (`0x6002_0000`) is permanently stuck under `Boot0Step` (`<= std3`):**
`boot0FetchDecode` only decodes `[0x6000_0000, 0x6001_6c70)`, so ZERO further `Boot0Step`s exist
once `pc = pc64 BOOT1_START`! -/
theorem val_boot1_no_step (env : MmioEnv 32) {st st' : MmioState 32}
    (hPc : st.mach.pc = pc64 BOOT1_START) : ¬ Boot0Step env st st' := by
  intro hStep
  have hIn := hStep.1
  unfold pcInImage at hIn
  rw [hPc, bao1xBoot0Bytes_size] at hIn
  have hN : (pc64 BOOT1_START).toUInt64.toNat = 0x6002_0000 := by decide
  have hB : BOOT0_START.toNat = 0x6000_0000 := by decide
  omega

theorem val_boot1_stuck (env : MmioEnv 32) {m : Nat} {st s2 : MmioState 32}
    (hm : m ≥ 1) (hPc : st.mach.pc = pc64 BOOT1_START) : ¬ Boot0Steps env m st s2 := by
  intro hSteps
  match m, hSteps with
  | 0, _ => omega
  | _ + 1, .step h1 _ => exact val_boot1_no_step env hPc h1

/-- **No-revisit closure via reaching `BOOT1_START` (`<= std3`):** if `st0` reaches `BOOT1_START`
in `n` steps without visiting `retPc` on `1..n`, then NO `m ≥ 1` revisit to `retPc` exists! -/
theorem val_noRev_of_boot1 {env : MmioEnv 32} {n : Nat} {retPc : BitVec 32}
    {st0 stBoot1 : MmioState 32}
    (hSteps : Boot0Steps env n st0 stBoot1)
    (hAv : ∀ j, 0 < j → j ≤ n → ∀ sj, Boot0Steps env j st0 sj → sj.mach.pc ≠ pc64 retPc)
    (hBoot1 : stBoot1.mach.pc = pc64 BOOT1_START) :
    ∀ m ≥ 1, ∀ s2, Boot0Steps env m st0 s2 → s2.mach.pc ≠ pc64 retPc := by
  intro m hm s2 hS2 hPc2
  by_cases hLe : m ≤ n
  · exact hAv m hm hLe s2 hS2 hPc2
  · exact val_boot1_stuck env (by
      omega : m -
      n ≥ 1) hBoot1 (boot0Steps_suffix_of_le hSteps hS2 (by omega))

/-- **`uart_putc` (`0x6000_2202`) unconditionally emits an MMIO write within ≤ 20 steps without
revisiting `0x6000_ad70`, regardless of `lo[1]` (`USE_UDMA_UART`) (`<= std3`):** -/
theorem val_uart_putc_hits_mmio (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {fs : FState} {st : MmioState 32} (spVal : Nat)
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : FStateMatches t0 fs st)
    (hPc : fs.pc = 0x6000_2202)
    (hSp : fs.regs.get 2 = spVal)
    (hSpLt : spVal < FUnk)
    (hS1 : fs.regs.get 9 = 0x4004_2000)
    (hS3 : fs.regs.get 19 = 0x6100_0000)
    (hS4 : fs.regs.get 20 = 1)
    (hRunNz : ((fRun valUartCache x (p2FMmio none) 5 16 (valUartInitNz spVal)).map fun s =>
      (s.pc == 0x6000_221c) && (s.regs.get 12 == 0x5001_f000)) = some true) :
    ∃ n stHit, n ≥ 1 ∧ Boot0StepsAvoids env (fun p => valNoRetAvoid p = true) n st stHit ∧
      st.mmioLog.length < stHit.mmioLog.length := by
  have hDecBeq : boot0FetchDecode 0x6000_220a#32 = some (2, ⟨.BEQ .a0 .x0 (.int64 44)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDecSw : boot0FetchDecode 0x6000_223c#32 = some (4, ⟨.SW .s4 ⟨.s1, .int64 4⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDecSb : boot0FetchDecode 0x6000_221c#32 = some (4, ⟨.SB .s6 ⟨.a2, .int64 0⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hPcEq : st.mach.pc = pc64 0x6000_2202#32 := by rw [hM.2.1, hPc]
  have hS3Eq : st.mach.data.regs.get .s3 = 0x6100_0000#32 := by
    have h := hM.2.2.2.1 .s3 (by change fs.regs.get 19 < FUnk; rw [hS3]; decide)
    change st.mach.data.regs.get .s3 = BitVec.ofNat 32 (fs.regs.get 19) at h; rw [hS3] at h; exact h
  have hS1Eq : st.mach.data.regs.get .s1 = 0x4004_2000#32 := by
    have h := hM.2.2.2.1 .s1 (by change fs.regs.get 9 < FUnk; rw [hS1]; decide)
    change st.mach.data.regs.get .s1 = BitVec.ofNat 32 (fs.regs.get 9) at h; rw [hS1] at h; exact h
  have hS4Eq : st.mach.data.regs.get .s4 = 1#32 := by
    have h := hM.2.2.2.1 .s4 (by change fs.regs.get 20 < FUnk; rw [hS4]; decide)
    change st.mach.data.regs.get .s4 = BitVec.ofNat 32 (fs.regs.get 20) at h; rw [hS4] at h; exact h
  have hSpEq : st.mach.data.regs.get .sp = BitVec.ofNat 32 spVal := by
    have h := hM.2.2.2.1 .sp (by change fs.regs.get 2 < FUnk; rw [hSp]; exact hSpLt)
    change st.mach.data.regs.get .sp = BitVec.ofNat 32 (fs.regs.get 2) at h; rw [hSp] at h; exact h
  have hI4 : ((4 : Int64).toBitVec.setWidth 32).toNat = 4 := rfl
  obtain ⟨st1, v, hB1, hPc1, hDm1, hL1, hRg1⟩ := val_step_lb_2202 env hInv hPcEq hS3Eq
  have hInv1 : FiveCoreRealMemInv x st1.mach.data.dmem := hDm1 ▸ hInv
  by_cases hv : v = 0#32
  · have hM1Z' : FStateMatches st1.tick valUartInitZ st1 := by
      refine ⟨by decide, hPc1, (Nat.add_zero _).symm, fun r hlt => ?_,
        fun _ _ h => by simp [valUartInitZ, Tree4.get] at h,
        fun _ _ h => by simp [valUartInitZ, Tree4.get] at h⟩
      by_cases h0 : r.toFin.val = 0
      · have hrx : r = .x0 := Reg.toFin_inj.mp (Fin.ext h0); subst hrx; exact regFile_get_x0 _
      · by_cases h9 : r.toFin.val = 9
        · have hrx : r = .s1 := Reg.toFin_inj.mp (Fin.ext h9); subst hrx
          rw [hRg1, regFile_get_set_ne _ .a0 .s1 (by decide), hS1Eq]; rfl
        · by_cases h10 : r.toFin.val = 10
          · have hrx : r = .a0 := Reg.toFin_inj.mp (Fin.ext h10); subst hrx
            rw [hRg1, regFile_get_set_eq _ .a0 (by decide), hv]; rfl
          · by_cases h20 : r.toFin.val = 20
            · have hrx : r = .s4 := Reg.toFin_inj.mp (Fin.ext h20); subst hrx
              rw [hRg1, regFile_get_set_ne _ .a0 .s4 (by decide), hS4Eq]; rfl
            · have hUnk : valUartInitZ.regs.get r.toFin.val = FUnk := by
                dsimp only [valUartInitZ]
                rw [fr32_get_set _ 10 _ _ (by decide) r.toFin.isLt, ite_eq_right h0,
                  ite_eq_right h10,
                    fr32_get_set _ 20 _ _ (by decide) r.toFin.isLt, ite_eq_right h0,
                      ite_eq_right h20,
                    fr32_get_set _ 9 _ _ (by decide) r.toFin.isLt, ite_eq_right h0, ite_eq_right h9]
                exact val_fr32_empty_get_ne0 r h0
              omega
    have hR5 := valUartRunZ_ok x
    cases h5 : fRun valUartCache x (p2FMmio none) 4 5 valUartInitZ with
    | none => rw [h5] at hR5; cases hR5
    | some s5 =>
      rw [h5] at hR5; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
        beq_iff_eq] at hR5
      have hEnv1 := p2FMmio_none_agrees env st1.tick hNd
      obtain ⟨st5, hB5, hInv5, _, _, _, hM5⟩ :=
        fRun_sound env 4 5 valUartCache_valid hEnv1 hInv1 hM1Z' h5
      have hS1_5 : s5.regs.get Reg.s1.toFin.val = 0x4004_2000 := hR5.1.2
      have hS4_5 : s5.regs.get Reg.s4.toFin.val = 1 := hR5.2
      obtain ⟨st6, hB6, hL6⟩ :=
        p2_step_mmio_sw_log env (avoidP := fun p => valNoRetAvoid p = true) 0x6000_223c#32 .s4 .s1 4
          hDecSw (by decide) hInv5 hM5 hR5.1.1 (by rw [hS1_5]; decide) (by rw [hS4_5]; decide)
          (by rw [hS1_5, hI4]; decide) (by rw [hS1_5, hI4]; decide)
      obtain ⟨p5, hp5⟩ := MmioByteSteps.log_extends hB5.1
      refine ⟨1 + 5 + 1, st6, by decide,
        boot0StepsAvoids_trans (boot0StepsAvoids_trans hB1 hB5) hB6, ?_⟩
      rw [hL6, hp5, hL1]; simp; omega
  · obtain ⟨st2, hB2, hPc2, hDm2, hRg2, hL2⟩ := val_step_fence_2206 env hPc1
    have hInv2 : FiveCoreRealMemInv x st2.mach.data.dmem := hDm2 ▸ hInv1
    let fs2 : FState :=
      { pc := 0x6000_220a, dt := 0, regs := FR32.empty.set 2 spVal,
        sramLo := .leaf FUnk, sramHi := .leaf FUnk }
    have hM2 : FStateMatches st2.tick fs2 st2 := by
      refine ⟨show 0x6000_220a < FUnk by decide, hPc2, (Nat.add_zero _).symm, fun r hlt => ?_,
        fun _ _ h => by simp [fs2, Tree4.get] at h, fun _ _ h => by simp [fs2, Tree4.get] at h⟩
      by_cases h0 : r.toFin.val = 0
      · have hrx : r = .x0 := Reg.toFin_inj.mp (Fin.ext h0); subst hrx; exact regFile_get_x0 _
      · by_cases h2 : r.toFin.val = 2
        · have hrx : r = .sp := Reg.toFin_inj.mp (Fin.ext h2); subst hrx
          rw [hRg2, hRg1, regFile_get_set_ne _ .a0 .sp (by decide), hSpEq]
          change BitVec.ofNat 32 spVal = BitVec.ofNat 32 ((FR32.empty.set 2 spVal).get 2)
          rw [fr32_get_set _ 2 2 spVal (by decide) (by decide)]; rfl
        · have hUnk : fs2.regs.get r.toFin.val = FUnk := by
            dsimp only [fs2]
            rw [fr32_get_set _ 2 _ _ (by decide) r.toFin.isLt, ite_eq_right h0, ite_eq_right h2]
            exact val_fr32_empty_get_ne0 r h0
          omega
    have hA0Ne : st2.mach.data.regs.get .a0 ≠ 0#32 := by
      rw [hRg2, hRg1, regFile_get_set_eq _ .a0 (by decide)]; exact hv
    obtain ⟨st3, hB3, _, _, hL3, hInv3, _, _, hM3⟩ :=
      p2_step_beq_x0_ne env (avoidP := fun p => valNoRetAvoid p = true) 0x6000_220a#32 .a0 44
        hDecBeq (by decide) hInv2 hM2 rfl hA0Ne
    have hM3' : FStateMatches st3.tick (valUartInitNz spVal) st3 :=
      ⟨show 0x6000_220c < FUnk by decide,
        by
          rw [hM3.2.1]
          exact congrArg (fun n => pc64 (BitVec.ofNat 32 n))
            (by decide : ((0x6000_220a#32 : BitVec 32).toNat + 2) % FUnk = 0x6000_220c),
        (Nat.add_zero _).symm, hM3.2.2.2.1,
        hM3.2.2.2.2.1, hM3.2.2.2.2.2⟩
    cases h16 : fRun valUartCache x (p2FMmio none) 5 16 (valUartInitNz spVal) with
    | none => rw [h16] at hRunNz; cases hRunNz
    | some s16 =>
      rw [h16] at hRunNz; simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true,
        beq_iff_eq] at hRunNz
      have hEnv3 := p2FMmio_none_agrees env st3.tick hNd
      obtain ⟨st4, hB4, hInv4, _, _, _, hM4⟩ :=
        fRun_sound env 5 16 valUartCache_valid hEnv3 hInv3 hM3' h16
      have hA2_4 : s16.regs.get Reg.a2.toFin.val = 0x5001_f000 := hRunNz.2
      have hI0 : ((0 : Int64).toBitVec.setWidth 32).toNat = 0 := rfl
      obtain ⟨st5, _, hB5, hL5⟩ :=
        p2_step_mmio_sb_log env (avoidP := fun p => valNoRetAvoid p = true) 0x6000_221c#32 .s6 .a2 0
          hDecSb (by decide) hInv4 hM4 hRunNz.1 (by rw [hA2_4]; decide) (by rw [hA2_4, hI0]; decide)
      obtain ⟨p4, hp4⟩ := MmioByteSteps.log_extends hB4.1
      refine ⟨1 + 1 + 1 + 16 + 1, st5, by decide,
        boot0StepsAvoids_trans
          (boot0StepsAvoids_trans (boot0StepsAvoids_trans (boot0StepsAvoids_trans hB1 hB2) hB3) hB4)
          hB5, ?_⟩
      rw [hL5, hp4, hL3, hL2, hL1]; simp; omega

/-- Extract `MemHasSigHeader (0x611f_f42c#32 + 48#32) vexStage1SigHeader` from `FStateMatches`. -/
theorem val_memHasSigHeader_of_fState {t0 : Nat} {fs : FState} {st : MmioState 32}
    (hM : FStateMatches t0 fs st)
    (hSig : ((List.range 64).all fun i =>
      fSramByte? 6 0x611f_c000 fs.sramHi (0x611f_f460 + i) ==
        some (UInt8.ofBitVec (vexStage1SigHeader.signature.extractLsb' (8 * i) 8))) = true)
    (hW : fs.sramHi.get 6 3368 == 0 &&
          fs.sramHi.get 6 3384 == BAOCHIP_SIG_VER.toNat &&
          fs.sramHi.get 6 3385 == MAGIC_WORD0.toNat &&
          fs.sramHi.get 6 3386 == MAGIC_WORD1.toNat &&
          fs.sramHi.get 6 3387 == 924 &&
          fs.sramHi.get 6 3388 == 2 &&
          fs.sramHi.get 6 3389 == 1) :
    MemHasSigHeader st.mach.data.dmem (0x611f_f42c#32 + 48#32) vexStage1SigHeader := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hW
  have hWord : ∀ (idx val : Nat) (off : BitVec 32), idx < 4096 → val < FUnk →
      fs.sramHi.get 6 idx = val →
      RX_SRAM_HI_BASE + BitVec.ofNat 32 (4 * idx) = 0x611f_f42c#32 + 48#32 + off →
      memLoadU32 st.mach.data.dmem (0x611f_f42c#32 + 48#32 + off) (BitVec.ofNat 32 val) := by
    intro idx val off hIdx hLt hGet hEq
    have h1 := hM.2.2.2.2.2 idx hIdx (by rw [hGet]; exact hLt)
    rw [hGet, hEq] at h1
    unfold memLoadU32; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]; exact h1
  refine ⟨?_,
    hWord 3368 0 0x44#32 (by decide) (by decide) hW.1.1.1.1.1.1 (by decide),
    hWord 3384 BAOCHIP_SIG_VER.toNat 0x84#32 (by decide) (by decide) hW.1.1.1.1.1.2 (by decide),
    hWord 3385 MAGIC_WORD0.toNat 0x88#32 (by decide) (by decide) hW.1.1.1.1.2 (by decide),
    hWord 3386 MAGIC_WORD1.toNat 0x8c#32 (by decide) (by decide) hW.1.1.1.2 (by decide),
    hWord 3387 924 0x90#32 (by decide) (by decide) hW.1.1.2 (by decide),
    hWord 3388 2 0x94#32 (by decide) (by decide) hW.1.2 (by decide),
    hWord 3389 1 0x98#32 (by decide) (by decide) hW.2 (by decide)⟩
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hSig
  intro i hi
  have hA : 0x611f_f42c#32 + 48#32 + 0x04#32 + BitVec.ofNat 32 i =
    BitVec.ofNat 32 (0x611f_f460 + i) := by
    apply BitVec.eq_of_toNat_eq
    have hB : (0x611f_f42c#32 + 48#32 + 0x04#32 : BitVec 32).toNat = 0x611f_f460 := by decide
    rw [bv32_add_ofNat_toNat (by omega), hB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hA]
  exact p2_memLoadU8_of_get? (p2_dmem_get?_of_fSram (by
    decide : RX_SRAM_HI_BASE.toNat =
    0x611f_c000)
    (by change _ ≤ _ ∧ _ < 0x611f_c000 + 4 * 4096; omega) (by decide) hM.2.2.2.2.2 (hSig i hi))

/-- Extract `memLoadSig64 st.dmem 0x611f_f714#32 vexStage1SigHeader.signature` from `FStateMatches`.
-/
theorem val_memLoadSig64_of_fState {t0 : Nat} {fs : FState} {st : MmioState 32}
    (hM : FStateMatches t0 fs st)
    (hChk : ((List.range 64).all fun i =>
      fSramByte? 6 0x611f_c000 fs.sramHi (0x611f_f714 + i) ==
        some (UInt8.ofBitVec (vexStage1SigHeader.signature.extractLsb' (8 * i) 8))) = true) :
    memLoadSig64 st.mach.data.dmem 0x611f_f714#32 vexStage1SigHeader.signature := by
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hChk
  intro i hi
  have hA : 0x611f_f714#32 + BitVec.ofNat 32 i = BitVec.ofNat 32 (0x611f_f714 + i) := by
    apply BitVec.eq_of_toNat_eq
    have hB : (0x611f_f714#32 : BitVec 32).toNat = 0x611f_f714 := by decide
    rw [bv32_add_ofNat_toNat (by omega), hB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hA]
  exact p2_memLoadU8_of_get? (p2_dmem_get?_of_fSram (by
    decide : RX_SRAM_HI_BASE.toNat =
    0x611f_c000)
    (by change _ ≤ _ ∧ _ < 0x611f_c000 + 4 * 4096; omega) (by decide) hM.2.2.2.2.2 (hChk i hi))

private theorem val_wordListToBytesLE_drop :
    ∀ (k : Nat) (ws : List (BitVec 32)),
      (wordListToBytesLE ws).drop (4 * k) = wordListToBytesLE (ws.drop k)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: ws => by
    have h4 : 4 * (k + 1) = 4 + 4 * k := by omega
    rw [h4, ← List.drop_drop]; exact val_wordListToBytesLE_drop k ws

theorem valExpectedHasherBytes_eq :
    sha512HasherStateBytesWithPad vexStage1SignedPayloadBytes valPad1 valPad2 =
      valExpectedHasherBytes := by
  have hTail : vexStage1SignedPayloadBytes.drop 896 =
      [ 0x93, 0xd5, 0xff, 0x00, 0x93, 0xd5, 0xf5, 0x00, 0x33, 0x05, 0xb5, 0x00, 0x13, 0x08, 0x05,
        0x00
      , 0x13, 0x0e, 0x10, 0x00, 0x13, 0x0b, 0x10, 0x00, 0x63, 0x00, 0x00, 0x00 ] := by
    unfold vexStage1SignedPayloadBytes
    rw [show (896 : Nat) = 4 * 224 by decide, val_wordListToBytesLE_drop]
    decide
  unfold sha512HasherStateBytesWithPad
  dsimp only
  rw [vexStage1SignedPayloadBytes_length]
  change _ ++ _ ++ _ ++ _ ++ _ ++ vexStage1SignedPayloadBytes.drop 896 ++ _ ++ _ ++ _ = _
  rw [hTail]; decide

/-- Extract `dmem.get? (0x611f_f754 + i) = some (sha512HasherStateBytesWithPad ...)[i]` from
`FStateMatches`
checking only the `42` aligned words `hi[3541..3582]` (`rfl` in < 1 ms, zero `maxRecDepth`!). -/
theorem val_hasher_of_fState_words {t0 : Nat} {fs : FState} {st : MmioState 32}
    (hM : FStateMatches t0 fs st)
    (hChk : ((List.range 42).all fun j =>
      fs.sramHi.get 6 (3541 + j) == valExpectedHasherWords.getD j 0) = true) :
    ∀ (i : Nat)
      (hi : i < (sha512HasherStateBytesWithPad vexStage1SignedPayloadBytes valPad1 valPad2).length),
      st.mach.data.dmem.get? (0x611f_f754#32 + BitVec.ofNat 32 i) =
        some ((sha512HasherStateBytesWithPad vexStage1SignedPayloadBytes valPad1 valPad2)[i]) := by
  have hWordsBytes : ((List.range 42).all fun j =>
      let w := valExpectedHasherWords.getD j 0
      (w < FUnk) &&
      (UInt8.ofNat (w % 256) == valExpectedHasherBytes.getD (4 * j) 0) &&
      (UInt8.ofNat ((w >>> 8) % 256) == valExpectedHasherBytes.getD (4 * j + 1) 0) &&
      (UInt8.ofNat ((w >>> 16) % 256) == valExpectedHasherBytes.getD (4 * j + 2) 0) &&
      (UInt8.ofNat ((w >>> 24) % 256) == valExpectedHasherBytes.getD (4 * j + 3) 0)) = true := rfl
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hChk hWordsBytes
  have hLen : valExpectedHasherBytes.length = 168 := rfl
  rw [valExpectedHasherBytes_eq]
  intro i hi
  have hi168 : i < 168 := by omega
  have hj : i / 4 < 42 := by omega
  have hW := hChk (i / 4) hj
  have hWB := hWordsBytes (i / 4) hj
  have hByte : fSramByte? 6 0x611f_c000 fs.sramHi (0x611f_f754 + i) =
    some (valExpectedHasherBytes.getD i 0) := by
    unfold fSramByte?
    have hIdx : (0x611f_f754 + i - 0x611f_c000) / 4 = 3541 + i / 4 := by omega
    have hRem : (0x611f_f754 + i - 0x611f_c000) % 4 = i % 4 := by omega
    simp only [hIdx, hRem, hW, hWB.1.1.1.1, ↓reduceIte, Option.some.injEq]
    have hCases : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases hCases with h0 | h1 | h2 | h3
    · rw [h0]; simpa [show 4 * (i / 4) = i by omega] using hWB.1.1.1.2
    · rw [h1]; simpa [show 4 * (i / 4) + 1 = i by omega] using hWB.1.1.2
    · rw [h2]; simpa [show 4 * (i / 4) + 2 = i by omega] using hWB.1.2
    · rw [h3]; simpa [show 4 * (i / 4) + 3 = i by omega] using hWB.2
  have hA : 0x611f_f754#32 + BitVec.ofNat 32 i = BitVec.ofNat 32 (0x611f_f754 + i) := by
    apply BitVec.eq_of_toNat_eq
    have hB : (0x611f_f754#32 : BitVec 32).toNat = 0x611f_f754 := by decide
    rw [bv32_add_ofNat_toNat (by omega), hB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hA]
  have hG := p2_dmem_get?_of_fSram (by decide : RX_SRAM_HI_BASE.toNat = 0x611f_c000)
    (by change _ ≤ _ ∧ _ < 0x611f_c000 + 4 * 4096; omega) (by decide) hM.2.2.2.2.2 hByte
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hG

/-- Extract `dmem.get? (0x611f_f754 + i) = some (sha512HasherStateBytesWithPad ...)[i]` from
`FStateMatches`
using the pre-evaluated `valExpectedHasherBytes` (instant `decide`, zero `maxRecDepth`!). -/
theorem val_hasher_of_fState_fast {t0 : Nat} {fs : FState} {st : MmioState 32}
    (hM : FStateMatches t0 fs st)
    (hChk : ((List.range 168).all fun i =>
      fSramByte? 6 0x611f_c000 fs.sramHi (0x611f_f754 + i) ==
        some (valExpectedHasherBytes.getD i 0)) = true) :
    ∀ (i : Nat)
      (hi : i < (sha512HasherStateBytesWithPad vexStage1SignedPayloadBytes valPad1 valPad2).length),
      st.mach.data.dmem.get? (0x611f_f754#32 + BitVec.ofNat 32 i) =
        some ((sha512HasherStateBytesWithPad vexStage1SignedPayloadBytes valPad1 valPad2)[i]) := by
  have hLen : valExpectedHasherBytes.length = 168 := rfl
  rw [valExpectedHasherBytes_eq]
  have hBytes := p2_sramHi_bytes_of_fState (baseAddr := 0x611f_f754) (bs := valExpectedHasherBytes)
    hM (by rw [hLen]; decide) (by rw [hLen]; exact hChk)
  intro i hi
  have h1 := hBytes i hi
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h1

/-- Extract `dmem.get? (0x611f_f754 + i) = some (sha512HasherStateBytesWithPad ...)[i]` from
`FStateMatches`. -/
theorem val_hasher_of_fState {t0 : Nat} {fs : FState} {st : MmioState 32}
    (hM : FStateMatches t0 fs st)
    (hChk : ((List.range 168).all fun i =>
      fSramByte? 6 0x611f_c000 fs.sramHi (0x611f_f754 + i) ==
        some
          ((sha512HasherStateBytesWithPad vexStage1SignedPayloadBytes valPad1 valPad2).getD i 0)) =
          true) :
    ∀ (i : Nat)
      (hi : i < (sha512HasherStateBytesWithPad vexStage1SignedPayloadBytes valPad1 valPad2).length),
      st.mach.data.dmem.get? (0x611f_f754#32 + BitVec.ofNat 32 i) =
        some ((sha512HasherStateBytesWithPad vexStage1SignedPayloadBytes valPad1 valPad2)[i]) := by
  have hLen : (sha512HasherStateBytesWithPad vexStage1SignedPayloadBytes valPad1 valPad2).length =
    168 := by
    unfold sha512HasherStateBytesWithPad
    dsimp only
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range, List.length_replicate, List.length_drop, valPad1, valPad2]
    omega
  have hBytes := p2_sramHi_bytes_of_fState (baseAddr := 0x611f_f754)
    (bs := sha512HasherStateBytesWithPad vexStage1SignedPayloadBytes valPad1 valPad2)
    hM (by rw [hLen]; decide) (by rw [hLen]; exact hChk)
  intro i hi
  have h1 := hBytes i hi
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h1

theorem val_hasOrderedMmio_of_subseq {full log req : List (MmioEvent 32)}
    (hOrd : HasOrderedMmio full log) (hSub : valIsSubseq req log = true) :
    HasOrderedMmio full req :=
  val_hasOrderedMmio_subseq_aux log req full hSub hOrd

/-- Prove `d2 = d1` from `NonSramEq d1 d2` + SRAM byte equality `[0x6100_0000, 0x6120_0000)`. -/
theorem val_dmem_eq_of_sram_pres {d1 d2 : Mem 32}
    (hNs : NonSramEq d1 d2)
    (hSram : ∀ a : BitVec 32,
      0x6100_0000 ≤ a.toNat → a.toNat < 0x6120_0000 → d2.get? a = d1.get? a) :
    d2 = d1 := by
  apply Std.ExtHashMap.ext_getElem?
  intro a
  change d2.get? a = d1.get? a
  by_cases hIn : 0x6100_0000 ≤ a.toNat ∧ a.toNat < 0x6120_0000
  · exact hSram a hIn.1 hIn.2
  · exact hNs a (fun ⟨h1, h2⟩ => hIn ⟨h1, h2⟩)

/-- Carve a 4-byte SRAM span at `base` into `Eq (bs.At base) ⋆ R` (for `hRevSlotSep`). -/
theorem val_carve_sram_word4 (dmem : Mem 32) (base : BitVec 32)
    (hSr : SramMapped dmem) (hSpan : InSramSpan base 4) :
    ∃ (bs : List UInt8) (R : Mem 32 → Prop), bs.length = 4 ∧ dmem =⋆ Eq (bs.At base) ⋆ R := by
  have hB : ∀ i < 4, ∃ b, dmem.get? (base + BitVec.ofNat 32 i) = some b := fun i hi => by
    have hNW : base.toNat + i < 2 ^ 32 := by have := sram_top_lt_pow32; have := hSpan.2; omega
    have hTo : (base + BitVec.ofNat 32 i).toNat = base.toNat + i := bv32_add_ofNat_toNat hNW
    exact hSr _ (by have := hSpan.1; omega) (by have := hSpan.2; omega)
  obtain ⟨b0, hb0⟩ := hB 0 (by decide)
  obtain ⟨b1, hb1⟩ := hB 1 (by decide)
  obtain ⟨b2, hb2⟩ := hB 2 (by decide)
  obtain ⟨b3, hb3⟩ := hB 3 (by decide)
  let fn : Nat → UInt8 := fun i => match i with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
  obtain ⟨r, hSep, _, _⟩ := cw_mem_carve_byte dmem base 4 fn (by decide)
    (fun i hi => by
      have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;> assumption)
  have hAt : (CryptoRegionV2.byte base 4 fn).asSep = Eq ([b0, b1, b2, b3].At base) := by
    unfold CryptoRegionV2.asSep; congr 1
  exact ⟨[b0, b1, b2, b3], Eq r, rfl, hAt ▸ hSep⟩

/-- Carve 5 consecutive 4-byte SRAM spans at `base` (for `hPackSep`). -/
theorem val_carve_sram_5words (dmem : Mem 32) (base : BitVec 32)
    (hSr : SramMapped dmem) (hSpan : InSramSpan base 20) :
    ∃ (b0 b1 b2 b3 b4 : List UInt8) (R : Mem 32 → Prop),
      (b0.length = 4 ∧ b1.length = 4 ∧ b2.length = 4 ∧ b3.length = 4 ∧ b4.length = 4) ∧
      dmem =⋆ Eq (b0.At base) ⋆ (Eq (b1.At (base + 4#32)) ⋆
        (Eq (b2.At (base + 8#32)) ⋆
          (Eq (b3.At (base + 12#32)) ⋆ (Eq (b4.At (base + 16#32)) ⋆ R)))) := by
  have hNW20 : base.toNat + 20 ≤ 2 ^ 32 := by have := sram_top_lt_pow32; have := hSpan.2; omega
  have hB : ∀ i < 20, ∃ b, dmem.get? (base + BitVec.ofNat 32 i) = some b := fun i hi => by
    have hTo : (base + BitVec.ofNat 32 i).toNat = base.toNat + i := bv32_add_ofNat_toNat (by omega)
    exact hSr _ (by have := hSpan.1; omega) (by have := hSpan.2; omega)
  let g : Nat → UInt8 := fun i => (dmem.get? (base + BitVec.ofNat 32 i)).getD 0
  have hG : ∀ i < 20, dmem.get? (base + BitVec.ofNat 32 i) = some (g i) := fun i hi => by
    obtain ⟨b, hb⟩ := hB i hi; dsimp only [g]; rw [hb]; rfl
  obtain ⟨r, hSep, _, _⟩ := cw_mem_carve_byte dmem base 20 g (by decide) hG
  let bs : List UInt8 := (List.range 20).map g
  have hAt20 : (CryptoRegionV2.byte base 20 g).asSep = Eq (bs.At base) := rfl
  rw [hAt20] at hSep
  let b0 := (List.range 4).map (fun i => g i)
  let b1 := (List.range 4).map (fun i => g (4 + i))
  let b2 := (List.range 4).map (fun i => g (8 + i))
  let b3 := (List.range 4).map (fun i => g (12 + i))
  let b4 := (List.range 4).map (fun i => g (16 + i))
  have hSplit : bs = b0 ++ (b1 ++ (b2 ++ (b3 ++ b4))) := by
    dsimp only [bs, b0, b1, b2, b3, b4]
    change [g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7, g 8, g 9, g 10, g 11, g 12, g 13, g 14, g 15,
      g 16, g 17, g 18, g 19] = _
    rfl
  rw [hSplit] at hSep
  have hL0 : b0.length = 4 := by simp [b0]
  have hL1 : b1.length = 4 := by simp [b1]
  have hL2 : b2.length = 4 := by simp [b2]
  have hL3 : b3.length = 4 := by simp [b3]
  have hL4 : b4.length = 4 := by simp [b4]
  have hE1 :=
    Mem.At_append_sep b0 (b1 ++ (b2 ++ (b3 ++ b4))) base (by simp [hL0, hL1, hL2, hL3, hL4])
  have hE2 := Mem.At_append_sep b1 (b2 ++ (b3 ++ b4)) (base + 4#32) (by simp [hL1, hL2, hL3, hL4])
  have hE3 := Mem.At_append_sep b2 (b3 ++ b4) (base + 8#32) (by simp [hL2, hL3, hL4])
  have hE4 := Mem.At_append_sep b3 b4 (base + 12#32) (by simp [hL3, hL4])
  rw [hL0] at hE1; rw [hL1, BitVec.add_assoc] at hE2; rw [hL2, BitVec.add_assoc] at hE3; rw [hL3,
    BitVec.add_assoc] at hE4
  change Eq ((b1 ++ (b2 ++ (b3 ++ b4))).At (base + 4#32)) = Eq (b1.At (base + 4#32)) ⋆
    Eq ((b2 ++ (b3 ++ b4)).At (base + 8#32)) at hE2
  change Eq ((b2 ++ (b3 ++ b4)).At (base + 8#32)) = Eq (b2.At (base + 8#32)) ⋆
    Eq ((b3 ++ b4).At (base + 12#32)) at hE3
  change Eq ((b3 ++ b4).At (base + 12#32)) = Eq (b3.At (base + 12#32)) ⋆
    Eq (b4.At (base + 16#32)) at hE4
  rw [hE1, hE2, hE3, hE4] at hSep
  refine ⟨b0, b1, b2, b3, b4, Eq r, ⟨hL0, hL1, hL2, hL3, hL4⟩, ?_⟩
  simpa [Std.ExtHashMap.sep_assoc] using hSep

/-- Causal prefix-lift for `Boot0StepsAvoids` (`<= std3`). -/
theorem val_boot0StepsAvoids_env_agree_lt {env1 env2 : MmioEnv 32} {P : BitVec 32 → Prop}
    {n : Nat} {s0 s1 : MmioState 32}
    (h : Boot0StepsAvoids env1 P n s0 s1)
    (hRead : ∀ t, s0.tick ≤ t → t < s0.tick + n → env2.mmioRead t = env1.mmioRead t)
    (hMip : ∀ t, s0.tick ≤ t → t < s0.tick + n → env2.extMip t = env1.extMip t) :
    Boot0StepsAvoids env2 P n s0 s1 :=
  ⟨boot0Steps_env_agree_lt h.1 hRead hMip,
   fun j hj sj hSj => h.2 j hj sj (boot0Steps_env_agree_lt hSj
     (fun t h1 h2 => (hRead t h1 (by omega)).symm)
     (fun t h1 h2 => (hMip t h1 (by omega)).symm))⟩

private theorem val_noRetAvoid_ne_ad70 {p : BitVec 32} (h : valNoRetAvoid p = true) :
    p ≠ 0x6000_ad70#32 := by
  unfold valNoRetAvoid at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h; exact h.1.1.2

private theorem val_noRetAvoid_ne_b66a {p : BitVec 32} (h : valNoRetAvoid p = true) :
    p ≠ 0x6000_b66a#32 := by
  unfold valNoRetAvoid at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h; exact h.2

private theorem val_av_gt0_of_step1_and_noRet {env : MmioEnv 32} {n2 : Nat} {retPc : BitVec 32}
    {st0 st1 stEnd : MmioState 32}
    (h1 : Boot0Steps env 1 st0 st1)
    (h2 : Boot0StepsAvoids env (fun p => valNoRetAvoid p = true) n2 st1 stEnd)
    (hNe : ∀ p, valNoRetAvoid p = true → p ≠ retPc)
    (hEndNe : stEnd.mach.pc ≠ pc64 retPc) :
    ∀ j, 0 < j → j ≤ 1 + n2 → ∀ sj, Boot0Steps env j st0 sj → sj.mach.pc ≠ pc64 retPc := by
  intro j hj1 hj2 sj hSj hPc
  by_cases hJEnd : j = 1 + n2
  · subst hJEnd
    rw [MmioByteSteps.deterministic hSj (boot0Steps_trans h1 h2.1)] at hPc
    exact hEndNe hPc
  · have hSfx := boot0Steps_suffix_of_le h1 hSj (by omega)
    have hAv := h2.2 (j - 1) (by omega) sj hSfx
    have hEq := hNe (pc32 sj) hAv
    exact hEq (by unfold pc32; rw [hPc, pc32_pc64])

/-- **Reusable `DECOMP` `hNoRev` Closure (`<= std3`):** closes `fiveCore_decomp_exec`'s `hNoRev`
hypothesis for ANY of the 5 `DECOMP` sites (`sc1` + `slot0..3`) in 1 call! -/
theorem val_decomp_noRev_core (env : MmioEnv 32) {x : BitVec 32}
    {fsAv : FState} {stAv : MmioState 32}
    {cTag0 cMid cTail : FCache} {f0 n0 f1 n1 f2 n2 f3 n3 spUart : Nat}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x stAv.mach.data.dmem)
    (hM : FStateMatches stAv.tick fsAv stAv)
    (hPc : fsAv.pc = 0x6000_ad70)
    (hSp : fsAv.regs.get 2 = 0x611f_f42c)
    (hSpUartLt : spUart < FUnk)
    (hC0 : FCacheValid valNoRetAvoid cTag0)
    (hC1 : FCacheValid valNoRetAvoid cMid)
    (hC2 : FCacheValid valNoRetAvoid cTail)
    (hTag0 : ((fRun cTag0 x (p2FMmio none) f0 n0
        { fsAv with pc := 0x6000_ad74, dt := 0, regs := fsAv.regs.set 20 0 }).map fun s =>
      (s.pc == 0x6000_2202) && (s.regs.get 2 == spUart) && (s.regs.get 9 == 0x4004_2000) &&
      (s.regs.get 19 == 0x6100_0000) && (s.regs.get 20 == 1)) = some true)
    (hMid : ∃ sMid, fRun cMid x (p2FMmio none) f1 n1
        { fsAv with pc := 0x6000_ad78, dt := 0, regs := fsAv.regs.set 20 FUnk } = some sMid ∧
      sMid.pc = 0x6000_ae36 ∧
      ((fRun cTail x (p2FMmio none) f2 n2
        { sMid with
          dt := 0,
          regs := sMid.regs.set 20 0 }).map fun s =>
        (s.pc == 0x6000_2202) && (s.regs.get 2 == spUart) && (s.regs.get 9 == 0x4004_2000) &&
        (s.regs.get 19 == 0x6100_0000) && (s.regs.get 20 == 1)) = some true ∧
      ((fRun cTail x (p2FMmio none) f3 n3
          { sMid with pc := 0x6000_ae3a, dt := 0, regs := sMid.regs.set 20 FUnk }).map fun s =>
        (s.pc == 0x6000_af76) && (s.regs.get 8 == 0x4002_b000) && (s.regs.get 10 == 4)) = some true)
    (hUartNz : ((fRun valUartCache x (p2FMmio none) 5 16 (valUartInitNz spUart)).map fun s =>
      (s.pc == 0x6000_221c) && (s.regs.get 12 == 0x5001_f000)) = some true) :
    ∀ m ≥ 1, ∀ s2, Boot0Steps env m stAv s2 → s2.mach.pc = pc64 0x6000_ad70#32 →
      s2.mmioLog ≠ stAv.mmioLog := by
  have hDecLw : boot0FetchDecode 0x6000_ad70#32 = some (4, ⟨.LW .s4 ⟨.sp, .int64 1040⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDecBeq1 : boot0FetchDecode 0x6000_ad74#32 = some (4, ⟨.BEQ .s4 .x0 (.int64 158)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDecBeq2 : boot0FetchDecode 0x6000_ae36#32 = some (4, ⟨.BEQ .s4 .x0 (.int64 3304)⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hDecSw : boot0FetchDecode 0x6000_af76#32 = some (2, ⟨.SW .a0 ⟨.s0, .int64 20⟩⟩) :=
    boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)
  have hSp' : fsAv.regs.get Reg.sp.toFin.val = 0x611f_f42c := hSp
  have hI1040 : ((1040 : Int64).toBitVec.setWidth 32).toNat = 1040 := rfl
  obtain ⟨st1, v, hB1, _, hL1, hInv1, _, _, hRd1, hM1U, hM1Z⟩ :=
    p2_step_lw_sram_any env (avoidP := fun _ => True) 0x6000_ad70#32 .s4 .sp 1040
      hDecLw trivial hInv hM hPc (by rw [hSp']; decide)
      (by rw [hSp', hI1040]; decide) (by rw [hSp', hI1040]; decide)
  have hS4Idx : Reg.s4.toFin.val = 20 := by decide
  have hPc74 : ((0x6000_ad70#32 : BitVec 32).toNat + 4) % FUnk = 0x6000_ad74 := by decide
  by_cases hv : v = 0#32
  · have hM1' : FStateMatches st1.tick
      { fsAv with
        pc := 0x6000_ad74, dt := 0,
        regs := fsAv.regs.set 20 0 } st1 := by
      have h1 := hM1Z hv
      refine ⟨show 0x6000_ad74 < FUnk by decide, by rw [h1.2.1, hPc74], (Nat.add_zero _).symm,
        by simpa only [hS4Idx] using h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2⟩
    cases hR0 : fRun cTag0 x (p2FMmio none) f0 n0
        { fsAv with pc := 0x6000_ad74, dt := 0, regs := fsAv.regs.set 20 0 } with
    | none => rw [hR0] at hTag0; cases hTag0
    | some s0 =>
      rw [hR0] at hTag0
      simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at hTag0
      obtain ⟨st2, hB2, hInv2, _, _, _, hM2⟩ :=
        fRun_sound env f0 n0 hC0 (p2FMmio_none_agrees env st1.tick hNd) hInv1 hM1' hR0
      obtain ⟨nU, stHit, hnU, hBU, hLU⟩ :=
        val_uart_putc_hits_mmio env spUart hNd hInv2 hM2 hTag0.1.1.1.1 hTag0.1.1.1.2 hSpUartLt
          hTag0.1.1.2 hTag0.1.2 hTag0.2 hUartNz
      have hB2U := boot0StepsAvoids_trans hB2 hBU
      obtain ⟨p2, hp2⟩ := MmioByteSteps.log_extends hB2.1
      intro m hm s2 hS2 hPc2 hLog2
      have hLenHit : stAv.mmioLog.length < stHit.mmioLog.length := by
        rw [← hL1]; rw [hp2] at hLU; simp at hLU; omega
      by_cases hLt : m < 1 + (n0 + nU)
      · have hSfx := boot0Steps_suffix_of_le hB1.1 hS2 (by omega)
        have hAv := hB2U.2 (m - 1) (by omega) s2 hSfx
        exact val_noRetAvoid_ne_ad70 hAv (by unfold pc32; rw [hPc2, pc32_pc64])
      · obtain ⟨pSfx, hpSfx⟩ :=
          MmioByteSteps.log_extends
          (boot0Steps_suffix_of_le (boot0Steps_trans hB1.1 hB2U.1) hS2 (by omega))
        rw [hpSfx] at hLog2; have := congrArg List.length hLog2; simp at this; omega
  · have hM1U' : FStateMatches st1.tick
      { fsAv with
        pc := 0x6000_ad74, dt := 0,
        regs := fsAv.regs.set 20 FUnk } st1 :=
      ⟨show 0x6000_ad74 < FUnk by decide, by rw [hM1U.2.1, hPc74], (Nat.add_zero _).symm,
        by simpa only [hS4Idx] using hM1U.2.2.2.1, hM1U.2.2.2.2.1, hM1U.2.2.2.2.2⟩
    have hS4Ne : st1.mach.data.regs.get .s4 ≠ 0#32 := by rw [hRd1 (by decide)]; exact hv
    obtain ⟨st2, hB2, _, _, hL2, hInv2, _, _, hM2⟩ :=
      p2_step_beq_x0_ne env (avoidP := fun p => valNoRetAvoid p = true) 0x6000_ad74#32 .s4 158
        hDecBeq1 (by decide) hInv1 hM1U' rfl hS4Ne
    have hPc78 : ((0x6000_ad74#32 : BitVec 32).toNat + 4) % FUnk = 0x6000_ad78 := by decide
    have hM2' : FStateMatches st2.tick
      { fsAv with
        pc := 0x6000_ad78, dt := 0,
        regs := fsAv.regs.set 20 FUnk } st2 :=
      ⟨show 0x6000_ad78 < FUnk by decide, by rw [hM2.2.1, hPc78], (Nat.add_zero _).symm,
        hM2.2.2.2.1, hM2.2.2.2.2.1, hM2.2.2.2.2.2⟩
    obtain ⟨sMid, hRMid, hMidPc, hAeZ, hAeNz⟩ := hMid
    obtain ⟨st3, hB3, hInv3, _, _, _, hM3⟩ :=
      fRun_sound env f1 n1 hC1 (p2FMmio_none_agrees env st2.tick hNd) hInv2 hM2' hRMid
    have hB23 := boot0StepsAvoids_trans hB2 hB3
    obtain ⟨p3, hp3⟩ := MmioByteSteps.log_extends hB3.1
    by_cases hS4_3 : st3.mach.data.regs.get .s4 = 0#32
    · have hM3Z : FStateMatches st3.tick { sMid with dt := 0, regs := sMid.regs.set 20 0 } st3 := by
        refine ⟨hM3.1, hM3.2.1, (Nat.add_zero _).symm, fun r hlt => ?_, hM3.2.2.2.2.1,
          hM3.2.2.2.2.2⟩
        rw [fr32_get_set _ 20 r.toFin.val 0 (by decide) r.toFin.isLt] at hlt ⊢
        by_cases h0 : r.toFin.val = 0
        · have hrx : r = .x0 :=
            Reg.toFin_inj.mp (Fin.ext h0); subst hrx; simp only [h0,
            ↓reduceIte]; exact regFile_get_x0 _
        · simp only [h0, ↓reduceIte] at hlt ⊢
          by_cases h20 : r.toFin.val = 20
          · have hrx : r = .s4 :=
              Reg.toFin_inj.mp (Fin.ext h20); subst hrx; simp only [h20, ↓reduceIte]; exact hS4_3
          · simp only [h20, ↓reduceIte] at hlt ⊢; exact hM3.2.2.2.1 r hlt
      cases hR2 : fRun cTail x (p2FMmio none) f2 n2
        { sMid with
          dt := 0,
          regs := sMid.regs.set 20 0 } with
      | none => rw [hR2] at hAeZ; cases hAeZ
      | some sZ =>
        rw [hR2] at hAeZ
        simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at hAeZ
        obtain ⟨st4, hB4, hInv4, _, _, _, hM4⟩ :=
          fRun_sound env f2 n2 hC2 (p2FMmio_none_agrees env st3.tick hNd) hInv3 hM3Z hR2
        obtain ⟨nU, stHit, hnU, hBU, hLU⟩ :=
          val_uart_putc_hits_mmio env spUart hNd hInv4 hM4 hAeZ.1.1.1.1 hAeZ.1.1.1.2 hSpUartLt
            hAeZ.1.1.2 hAeZ.1.2 hAeZ.2 hUartNz
        have hBAll := boot0StepsAvoids_trans hB23 (boot0StepsAvoids_trans hB4 hBU)
        obtain ⟨p4, hp4⟩ := MmioByteSteps.log_extends hB4.1
        have hLenHit : stAv.mmioLog.length < stHit.mmioLog.length := by
          rw [hp4, hp3, hL2, hL1] at hLU; simp at hLU; omega
        intro m hm s2 hS2 hPc2 hLog2
        by_cases hLt : m < 1 + ((1 + n1) + (n2 + nU))
        · have hSfx := boot0Steps_suffix_of_le hB1.1 hS2 (by omega)
          exact val_noRetAvoid_ne_ad70 (hBAll.2 (m - 1) (by omega) s2 hSfx)
            (by unfold pc32; rw [hPc2, pc32_pc64])
        · obtain ⟨pSfx, hpSfx⟩ :=
            MmioByteSteps.log_extends
            (boot0Steps_suffix_of_le (boot0Steps_trans hB1.1 hBAll.1) hS2 (by omega))
          rw [hpSfx] at hLog2; have := congrArg List.length hLog2; simp at this; omega
    · obtain ⟨st4, hB4, _, _, hL4, hInv4, _, _, hM4⟩ :=
        p2_step_beq_x0_ne env (avoidP := fun p => valNoRetAvoid p = true) 0x6000_ae36#32 .s4 3304
          hDecBeq2 (by decide) hInv3 hM3 hMidPc hS4_3
      have hPc3a : ((0x6000_ae36#32 : BitVec 32).toNat + 4) % FUnk = 0x6000_ae3a := by decide
      have hM4' : FStateMatches st4.tick
        { sMid with
          pc := 0x6000_ae3a, dt := 0,
          regs := sMid.regs.set 20 FUnk } st4 := by
        refine ⟨show 0x6000_ae3a < FUnk by decide, by rw [hM4.2.1, hPc3a], (Nat.add_zero _).symm,
          fun r hlt => ?_, hM4.2.2.2.2.1, hM4.2.2.2.2.2⟩
        rw [fr32_get_set _ 20 r.toFin.val FUnk (by decide) r.toFin.isLt] at hlt ⊢
        by_cases h0 : r.toFin.val = 0
        · have hrx : r = .x0 :=
            Reg.toFin_inj.mp (Fin.ext h0); subst hrx; simp only [h0,
            ↓reduceIte]; exact regFile_get_x0 _
        · simp only [h0, ↓reduceIte] at hlt ⊢
          by_cases h20 : r.toFin.val = 20
          · simp only [h20, ↓reduceIte] at hlt; omega
          · simp only [h20, ↓reduceIte] at hlt ⊢; exact hM4.2.2.2.1 r hlt
      cases hR3 : fRun cTail x (p2FMmio none) f3 n3
          { sMid with pc := 0x6000_ae3a, dt := 0, regs := sMid.regs.set 20 FUnk } with
      | none => rw [hR3] at hAeNz; cases hAeNz
      | some sNz =>
        rw [hR3] at hAeNz
        simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at hAeNz
        obtain ⟨st5, hB5, hInv5, _, _, _, hM5⟩ :=
          fRun_sound env f3 n3 hC2 (p2FMmio_none_agrees env st4.tick hNd) hInv4 hM4' hR3
        have hS0_5 : sNz.regs.get Reg.s0.toFin.val = 0x4002_b000 := hAeNz.1.2
        have hA0_5 : sNz.regs.get Reg.a0.toFin.val = 4 := hAeNz.2
        have hI20 : ((20 : Int64).toBitVec.setWidth 32).toNat = 20 := rfl
        obtain ⟨stHit, hBHit, hLHit⟩ :=
          p2_step_mmio_sw_log env (avoidP := fun p => valNoRetAvoid p =
            true) 0x6000_af76#32 .a0 .s0 20
            hDecSw (by decide) hInv5 hM5 hAeNz.1.1 (by rw [hS0_5]; decide) (by rw [hA0_5]; decide)
            (by rw [hS0_5, hI20]; decide) (by rw [hS0_5, hI20]; decide)
        have hBAll :=
          boot0StepsAvoids_trans hB23
          (boot0StepsAvoids_trans hB4 (boot0StepsAvoids_trans hB5 hBHit))
        obtain ⟨p5, hp5⟩ := MmioByteSteps.log_extends hB5.1
        have hLenHit : stAv.mmioLog.length < stHit.mmioLog.length := by
          rw [hLHit, hp5, hL4, hp3, hL2, hL1]; simp; omega
        intro m hm s2 hS2 hPc2 hLog2
        by_cases hLt : m < 1 + ((1 + n1) + (1 + (n3 + 1)))
        · have hSfx := boot0Steps_suffix_of_le hB1.1 hS2 (by omega)
          exact val_noRetAvoid_ne_ad70 (hBAll.2 (m - 1) (by omega) s2 hSfx)
            (by unfold pc32; rw [hPc2, pc32_pc64])
        · obtain ⟨pSfx, hpSfx⟩ :=
            MmioByteSteps.log_extends
            (boot0Steps_suffix_of_le (boot0Steps_trans hB1.1 hBAll.1) hS2 (by omega))
          rw [hpSfx] at hLog2; have := congrArg List.length hLog2; simp at this; omega

/-- **Reusable `VERIFY_PH` (`a0 = 0` → `BOOT1_START`) Contradiction Core (`<= std3`):**
For Slots `0, 1, 2`, if `st` at `0x6000_b66a` had `a0 = 0#32`, running 1 step (`b66a → bbe0`) +
`n2` `valNoRetAvoid` steps reaches `BOOT1_START` (`0x6002_0000`, permanently stuck), proving NO
`m ≥ 1` revisit to `0x6000_b66a` exists! -/
theorem val_b66a_a0_zero_noRev (env : MmioEnv 32) {x : BitVec 32}
    {fs : FState} {st : MmioState 32} {cRest : FCache} {fuel n2 : Nat}
    (hNd : EnvNonDigestEq env fiveCoreBaseEnv)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : FStateMatches st.tick fs st)
    (hC : FCacheValid valNoRetAvoid cRest)
    (hStep1 : ∃ s1, fRun valB66aStepCache x (p2FMmio none) 2 1 fs = some s1 ∧
      ((fRun cRest x (p2FMmio none) fuel n2 s1).map fun s => s.pc == 0x6002_0000) = some true) :
    ∀ m ≥ 1, ∀ s2, Boot0Steps env m st s2 → s2.mach.pc ≠ pc64 0x6000_b66a#32 := by
  obtain ⟨s1, hR1, hR2Map⟩ := hStep1
  cases hR2 : fRun cRest x (p2FMmio none) fuel n2 s1 with
  | none => rw [hR2] at hR2Map; cases hR2Map
  | some sEnd =>
    rw [hR2] at hR2Map; simp only [Option.map_some, Option.some.injEq, beq_iff_eq] at hR2Map
    have hEnv := p2FMmio_none_agrees env st.tick hNd
    obtain ⟨st1, hB1, hInv1, _, _, _, hM1⟩ :=
      fRun_sound env 2 1 valB66aStepCache_valid hEnv hInv hM hR1
    obtain ⟨stEnd, hB2, _, _, _, _, hMEnd⟩ := fRun_sound env fuel n2 hC hEnv hInv1 hM1 hR2
    have hBoot1 : stEnd.mach.pc = pc64 BOOT1_START := by rw [hMEnd.2.1, hR2Map]; rfl
    exact val_noRev_of_boot1 (boot0Steps_trans hB1.1 hB2.1)
      (val_av_gt0_of_step1_and_noRet hB1.1 hB2 (fun _ => val_noRetAvoid_ne_b66a)
        (by rw [hBoot1]; decide))
      hBoot1

end -- public section

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.val_uart_putc_hits_mmio'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms val_uart_putc_hits_mmio

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.val_memHasSigHeader_of_fState'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms val_memHasSigHeader_of_fState

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
