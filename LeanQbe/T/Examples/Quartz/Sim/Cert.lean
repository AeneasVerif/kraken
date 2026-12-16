/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Examples.Quartz.Sim.SimIR
public import LeanQbe.T.Examples.Quartz.Sim.FrontendQuartz
public import LeanQbe.T.Examples.Quartz.Sim.LimbSpec
public import LeanQbe.T.Examples.Quartz.Sim.LowerTFlat
public import LeanQbe.T.Examples.Quartz.Sim.StepSound
public import LeanQbe.T.Examples.Quartz.Sim.TraceSound
public import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.Logic.BytesWord
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.Tactic
import LeanQbe.T.Logic.FrameCalc.HypFrameSyntax
meta import LeanQbe.T.Logic.FrameCalc.HypFrameSyntax
meta import LeanQbe.T.MainCertInlineMeta
meta import LeanQbe.T.Examples.Quartz.Sim.FrontendQuartz
meta import LeanQbe.T.Examples.Quartz.Sim.LowerTFlat
meta import LeanQbe.T.Examples.Quartz.Sim.TraceSound

/-!
# Arch-Free Verified Native Simulator Unit & Dual-Arch Certificate Bundle (`Quartz.Sim.Cert`)

Zero-ISA (`0` `Amd64`, `0` `Arm64`, `0` `Kraken.{X64,AArch64}` imports, `<= std3`, `0` `sorry`)
verified Quartz hardware canary simulator packaged as a closed `QbeUnit`, `NativeProc`, and
`DualArchQuartzSimCert` (`ArchClaimBundle.DualArchCert`):

1. **`qSerdesBer` (`QSeqModule (.bits 16) (.bits 16) (.bits 16)`):**
   Single-clock (`≤ 64b` single-limb) 16-bit SerDes PRBS/BER + clockless `safe_kill` + ICG
   canary RTL exercising `WordOp` lowering (`const, extract, concat, xor, not, add, shl, lshr,
   ite`), with machine-checked `qSerdesBer_wf` and 0-cycle `qSerdesBer_safeKill_clamps`.
   (Saturating 32-bit BER safety is proved separately on `qSigelinkCanaryCore` in
   `SerdesCanaryVerified.lean`.)
2. **`serdesPhase4Sim` (`SimModule [64] [32, 32] [32, 1]`)**:
   64-bit input multi-domain (`clk` AON + `gclk` split-bank ICG) + non-zero `AsyncReset`
   (`0xACE1_1234`, matching `latchReset`) + clockless T2 `uio_oe` `SimModule` proved at the
   QBE-IR `Func.wp` layer (`serdesPhase4_all_kernels_sound`) across `compileSimEvalComb`,
   `compileSimApplyAsyncResets`, and `compileSimTickMask`.
3. **`quartzSimCanaryUnit` (`QbeUnit`) & `quartzSimCanaryProc` (`NativeProc`)**:
   Uniformly materialized `TFlatFn` module (`canaryTickTf`, `canaryRunTraceTf`,
   `canarySimEntryTf`) compiling `simOfQSeq qSerdesBer` (`"qz_canary_tick"`), pairing it with
   `mkSimRunTraceFn` (`"qz_canary_trace"`), and exporting the 4-argument C-ABI byte-buffer
   runner `"qz_canary_sim"` (`NativeAbi.buf1_2Scr 40 8 40`), certified end-to-end against 4
   cycles of `qSerdesBer.outAt` and `qSerdesBer.stateAt`.
4. **`DualArchQuartzSimCert`**:
   Extends `ArchClaimBundle.DualArchCert` to certify simultaneous `x86-64` (`x64ByteSem`) and
   `AArch64` (`arm64ByteSem`) machine-code specifications, cross-architecture observational
   identity (`obsX = obsA`), and dual-arch totality for `quartzSimCanaryUnit`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Quartz.Sim

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend

/-! ## 1. Phase 4 Multi-Domain / Async-Reset / Split-Bank ICG Canary (`serdesPhase4Sim`) -/

@[expose] public section

/-- Phase 4 64-bit multi-domain (`clk` AON + `gclk` split-bank ICG) + non-zero `AsyncReset`
(`0xACE1_1234`) + clockless T2 `uio_oe` `SimModule` canary. -/
def serdesPhase4Sim : SimModule [64] [32, 32] [32, 1] where
  name := "qz_serdes_phase4"
  latchReset :=
    Array.ofFn (fun (i : Fin 32) =>
      if ((0xACE11234 >>> i.val) &&& 1) == 1 then .one else .zero) ++
    Array.replicate 32 .zero
  stmts := #[
    .extract 64 0 1 0,
    .extract 64 1 1 0,
    .extract 64 2 1 0,
    .extract 64 32 32 0,
    .const 32 0x9E3779B9#32,
    .const 32 1#32,
    .const 32 0#32,
    .lshr 32 32 1 8,
    .xor 32 10 7,
    .add 32 2 8,
    .xor 32 1 6,
    .ite 32 4 9 13,
    .not 1 4
  ]
  domains := #[
    { id := 0, name := "clk", edge := .pos, icgEnSlot? := none },
    { id := 1, name := "gclk", edge := .pos, icgEnSlot? := some 5 }
  ]
  regs := #[
    { name := "prbs_q", width := 32, domainId := 0, nextSlot := 11
    , asyncReset? := some { rstSlot := 3, activeLow := true, resetValNat := 0xACE11234 } },
    { name := "ber_cnt_q", width := 32, domainId := 1, nextSlot := 12
    , asyncReset? := none }
  ]
  inPorts := #[{ name := "in_word", width := 64, slot := 0 }]
  outPorts := #[
    { name := "tx_out", width := 32, slot := 14 },
    { name := "uio_oe", width := 1, slot := 15 }
  ]
  badSlots := #[]
  blackboxes := #[]
  debugSignals := #[]

/-! ## 2. Lowered QBE-IR Functions & Byte-Buffer C-ABI Module (`quartzSimCanaryMod`) -/

end

run_cmd Lean.Elab.Command.liftCoreM do
  match compileSimTickMask "qz_canary_tick" canarySim with
  | .ok tf =>
    LeanQbe.T.addCertDef `LeanQbe.T.Examples.Quartz.Sim.canaryTickTf
      (Lean.mkConst ``LeanQbe.T.TFlatFn) (LeanQbe.T.InlineMeta.tflatFnToExpr tf)
  | .error e => Lean.throwError e
  let traceFn := mkSimRunTraceFn "qz_canary_trace" "qz_canary_tick" 1 1 1#64
  let traceTf : LeanQbe.T.TFlatFn :=
    ⟨traceFn.name, traceFn.as, traceFn.rs, LeanQbe.T.reifyFunc traceFn.body⟩
  LeanQbe.T.addCertDef `LeanQbe.T.Examples.Quartz.Sim.canaryRunTraceTf
    (Lean.mkConst ``LeanQbe.T.TFlatFn) (LeanQbe.T.InlineMeta.tflatFnToExpr traceTf)
  let entryTf : LeanQbe.T.TFlatFn :=
    ⟨"qz_canary_sim", [LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i64, LeanQbe.T.i64],
     [LeanQbe.T.i64], LeanQbe.T.reifyFunc canarySimEntryBody⟩
  LeanQbe.T.addCertDef `LeanQbe.T.Examples.Quartz.Sim.canarySimEntryTf
    (Lean.mkConst ``LeanQbe.T.TFlatFn) (LeanQbe.T.InlineMeta.tflatFnToExpr entryTf)

@[expose] public section

/-- Lowered single-step `Fn` (`"qz_canary_tick"`). -/
def canaryTickFn : Fn :=
  canaryTickTf.toFn

/-- Materialized multi-cycle trace runner `Fn` (`"qz_canary_trace"`). -/
def canaryRunTraceFn : Fn :=
  canaryRunTraceTf.toFn

/-- Materialized exported `Fn` `"qz_canary_sim"`. -/
def canarySimEntryFn : Fn :=
  canarySimEntryTf.toFn

/-- Complete 3-function QBE module for the verified SerDes canary simulator (all 3 functions
uniformly materialized as `TFlatFn.toFn` for fast `decodeFlatSliceExpr` certification). -/
def quartzSimCanaryMod : Module :=
  ⟨[canaryTickFn, canaryRunTraceFn, canarySimEntryFn], [], [], []⟩

/-! ## 3. Byte-Buffer ABI, Domain, & `QSeqModule`-Refining `NativePost` -/

/-- Decode `n` little-endian 64-bit limbs from a byte list. -/
def decodeBytes64 : Nat → List UInt8 → List (BitVec 64)
  | 0, _ => []
  | n + 1, bs => BitVec.ofInt 64 (Int.ofBytes (bs.take 8)) :: decodeBytes64 n (bs.drop 8)

/-- Canonical `u16`-in-`u64` limb predicate: each of the 5 words satisfies `< 65536`. -/
def canaryWordsCanon16 : List (BitVec 64) → Bool
  | [w0, w1, w2, w3, w4] =>
    ((BitVec.ult w0 65536#64 && BitVec.ult w1 65536#64) &&
     (BitVec.ult w2 65536#64 && BitVec.ult w3 65536#64)) &&
    BitVec.ult w4 65536#64
  | _ => false

/-- Build a 4-cycle `BitVec 16` input stream from four 64-bit limb words. -/
def serdesInputs4 (i0 i1 i2 i3 : BitVec 64) : Nat → BitVec 16
  | 0 => decode64 16 i0
  | 1 => decode64 16 i1
  | 2 => decode64 16 i2
  | _ => decode64 16 i3

/-- Expected 5-word (`40`-byte) simulator output `[out0, out1, out2, out3, state4]` computed
directly from `qSerdesBer : QSeqModule`. -/
def serdesExpectedWords (inWords : List (BitVec 64)) : List (BitVec 64) :=
  let s0 := decode64 16 (inWords.getD 0 0#64)
  let tr := serdesInputs4
    (inWords.getD 1 0#64) (inWords.getD 2 0#64)
    (inWords.getD 3 0#64) (inWords.getD 4 0#64)
  [ encode64 (qSerdesBer.outAt s0 tr 0)
  , encode64 (qSerdesBer.outAt s0 tr 1)
  , encode64 (qSerdesBer.outAt s0 tr 2)
  , encode64 (qSerdesBer.outAt s0 tr 3)
  , encode64 (qSerdesBer.stateAt s0 tr 4) ]

/-- 4-argument C-ABI `(outPtr, inPtr, inLen, workPtr) -> rc` with `40`-byte output readback and
`8`-byte state working scratch. -/
def quartzSimCanaryAbi : NativeAbi :=
  NativeAbi.buf1_2Scr 40 8 40

/-- Standard arena domain for `quartzSimCanaryAbi`. -/
def quartzSimCanaryDom : NativeDom :=
  nativeArenaDom quartzSimCanaryAbi maxNativeArenaBytes

/-- Exact `QSeqModule`-level postcondition for `"qz_canary_sim"`:
- Always returns `40` output bytes and `rc ∈ {0, 1}`.
- `rc = 0` leaves `outs[0]!` zeroed (`List.replicate 40 0`).
- `rc = 1 ↔ ins[0].length = 40 ∧ canaryWordsCanon16 (decodeBytes64 5 ins[0]) = true`, and
  `outs[0]!` equals the little-endian serialization of the 4-cycle `qSerdesBer.outAt` trace
  followed by `qSerdesBer.stateAt ... 4`. -/
def quartzSimCanaryPost : NativePost := fun ins obs =>
  obs.outs.size = 1 ∧
  obs.outs[0]!.length = 40 ∧
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 0#64 → obs.outs[0]! = List.replicate 40 0) ∧
  ((h : 0 < ins.size) →
    (obs.rc = 1#64 ↔
      (ins[0]).length = 40 ∧ canaryWordsCanon16 (decodeBytes64 5 (ins[0])) = true)) ∧
  (obs.rc = 1#64 → (h : 0 < ins.size) →
    obs.outs[0]! = limbsToBytes (serdesExpectedWords (decodeBytes64 5 (ins[0]))))

/-- Separation-logic contract for `canarySimEntryFn` in `quartzSimCanaryEnv`. -/
def canarySimEntrySpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (outPtr, inPtr, inLen, workPtr, ()) m Q _ =>
    ∃ (inBs : List UInt8) (R : Mem 64 → Prop),
      inBs.length ≤ maxNativeArenaBytes ∧
      inLen = BitVec.ofNat 64 inBs.length ∧
      (Eq (inBs.At inPtr) ⋆ Eq ((List.replicate 40 0).At outPtr) ⋆
        Eq ((List.replicate 8 0).At workPtr) ⋆ R) m ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (R' : Mem 64 → Prop) (m' : Mem 64),
        outBs.length = 40 →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 0#64 → outBs = List.replicate 40 0) →
        (rc = 1#64 ↔ inBs.length = 40 ∧ canaryWordsCanon16 (decodeBytes64 5 inBs) = true) →
        (rc = 1#64 → outBs = limbsToBytes (serdesExpectedWords (decodeBytes64 5 inBs))) →
        (Eq (outBs.At outPtr) ⋆ R') m' →
        Q (rc, ()) m'

/-- Module contract environment for `quartzSimCanaryMod`. -/
def quartzSimCanaryEnv : Env
  | "qz_canary_tick", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      simTickMaskSpec canarySim
  | "qz_canary_trace", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      simRunTraceSpec canarySim 1#64
  | "qz_canary_sim", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      canarySimEntrySpec
  | _, _, _ => fun _ _ _ _ => False

end

/-! ## 4. Hardware Safety, Phase 4 Proofs, `ModuleOk`, `QbeCallSpec`, & `DualArchCert` -/

public section

/-- `qSerdesBer` is closed PHOAS well-formed (`0` axioms). -/
theorem qSerdesBer_wf : qSerdesBer.Wf := by
  quartz_wf

/-- **0-Cycle Clockless `safe_kill` Tri-State Clamp (`<= std3`):**
Whenever `safeKill` (`inp[1:1]`) is `1#1`, `qSerdesBer` immediately clamps `txClamped`
(`out[7:0]`) to `0#8` and `uioOe` (`out[15]`) to `0#1` across all register states `st`. -/
theorem qSerdesBer_safeKill_clamps (st inp : BitVec 16)
    (hkill : inp.extractLsb' 1 1 = 1#1) :
    let out := (qSerdesBer.stepFn st inp).2
    out.extractLsb' 0 8 = 0#8 ∧ out.extractLsb' 15 1 = 0#1 := by
  dsimp only
  simp only [QSeqModule.stepFn, qSerdesBer, qSerdesBerStep, QFns.interp,
    QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get, hkill]
  have h1 : (1#1 != 0#1) = true := rfl
  have h0 : ((1#1 : BitVec 1) == 0#1) = false := rfl
  simp only [h1, h0, ↓reduceIte]
  generalize st.extractLsb' 8 7 = mid
  revert mid
  decide

theorem canarySim_checkLe64 : checkSimModuleLe64 canarySim = true := by
  t_kernel_rfl

theorem canaryTick_compile_ok :
    compileSimTickMask "qz_canary_tick" canarySim = .ok canaryTickTf := by
  t_kernel_rfl

theorem serdesPhase4_checkLe64 : checkSimModuleLe64 serdesPhase4Sim = true := by
  t_kernel_rfl

/-- Phase 4 canary lowering: all three clockless / async-reset / multi-domain ICG kernels compile
cleanly and satisfy `StepSound` (`<= std3`). -/
theorem serdesPhase4_all_kernels_sound (Γ : Env) :
    ∃ (tfComb tfRst tfTick : LeanQbe.T.TFlatFn),
      compileSimEvalComb "qz_p4_comb" serdesPhase4Sim = .ok tfComb ∧
      compileSimApplyAsyncResets "qz_p4_arst" serdesPhase4Sim = .ok tfRst ∧
      compileSimTickMask "qz_p4_tick" serdesPhase4Sim = .ok tfTick ∧
      (∃ (has : tfComb.toFn.as = [i64, i64, i64]) (hrs : tfComb.toFn.rs = [i64]),
        ∀ xs m Q X, simEvalCombSpec serdesPhase4Sim (has ▸ xs) m (hrs ▸ Q) X →
          Func.wp Γ tfComb.toFn.body xs m Q X) ∧
      (∃ (has : tfRst.toFn.as = [i64, i64]) (hrs : tfRst.toFn.rs = [i64]),
        ∀ xs m Q X, simApplyAsyncResetsSpec serdesPhase4Sim (has ▸ xs) m (hrs ▸ Q) X →
          Func.wp Γ tfRst.toFn.body xs m Q X) ∧
      (∃ (has : tfTick.toFn.as = [i64, i64, i64, i64]) (hrs : tfTick.toFn.rs = [i64]),
        ∀ xs m Q X, simTickMaskSpec serdesPhase4Sim (has ▸ xs) m (hrs ▸ Q) X →
          Func.wp Γ tfTick.toFn.body xs m Q X) := by
  cases hc : compileSimEvalComb "qz_p4_comb" serdesPhase4Sim with
  | error _ =>
    exfalso
    have hok : (compileSimEvalComb "qz_p4_comb" serdesPhase4Sim).isOk = true := by t_kernel_rfl
    rw [hc] at hok; cases hok
  | ok tfComb =>
    cases hr : compileSimApplyAsyncResets "qz_p4_arst" serdesPhase4Sim with
    | error _ =>
      exfalso
      have hok : (compileSimApplyAsyncResets "qz_p4_arst" serdesPhase4Sim).isOk = true := by
        t_kernel_rfl
      rw [hr] at hok; cases hok
    | ok tfRst =>
      cases ht : compileSimTickMask "qz_p4_tick" serdesPhase4Sim with
      | error _ =>
        exfalso
        have hok : (compileSimTickMask "qz_p4_tick" serdesPhase4Sim).isOk = true := by t_kernel_rfl
        rw [ht] at hok; cases hok
      | ok tfTick =>
        exact ⟨tfComb, tfRst, tfTick, rfl, rfl, rfl,
          evalComb_wp_refines_simModule serdesPhase4_checkLe64 hc Γ,
          applyAsyncResets_wp_refines_simModule serdesPhase4_checkLe64 hr Γ,
          tickMask_wp_refines_simModule serdesPhase4_checkLe64 ht Γ⟩

/-! ### Byte-to-`array64` Marshaling & Canonical `u16` Limb Lemmas -/

private theorem limbsToBytes_eq_wordsToBytes64 :
    ∀ xs : List (BitVec 64), limbsToBytes xs = BytesWord.wordsToBytes64 xs
  | [] => rfl
  | x :: rest => by
    change Int.toBytes 8 x.toInt ++ limbsToBytes rest =
      BytesWord.u64ToBytesLE x ++ BytesWord.wordsToBytes64 rest
    rw [BytesWord.int_toBytes8_eq_u64ToBytesLE, limbsToBytes_eq_wordsToBytes64 rest]

private theorem array64_eq_limbsToBytes_At (p : BitVec 64) (xs : List (BitVec 64))
    (h : 8 * xs.length ≤ 2 ^ 64) :
    array64 p xs = Eq ((limbsToBytes xs).At p) := by
  rw [limbsToBytes_eq_wordsToBytes64, BytesWord.array64_eq_bytes_wordsToBytes64 p xs h]
  rfl

private theorem toBytes_ofInt64_eq (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod 8, ← Int.toBytes_emod 8 x]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 64 := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ 64 : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt 64 x).msb
  · simp
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl,
      Int.sub_emod_right, Int.emod_emod]

private theorem limbsToBytes_decodeBytes64 :
    ∀ (n : Nat) (bs : List UInt8),
      bs.length = 8 * n → limbsToBytes (decodeBytes64 n bs) = bs
  | 0, bs, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (Nat.mul_zero 8 ▸ hlen)
    subst hnil; rfl
  | n + 1, bs, hlen => by
    have h8 : 8 ≤ bs.length := hlen.symm ▸ Nat.mul_succ 8 n ▸ Nat.le_add_left 8 (8 * n)
    have hlen1 : (bs.take 8).length = 8 := List.length_take_of_le h8
    have hlen2 : (bs.drop 8).length = 8 * n := by
      rw [List.length_drop, hlen, Nat.mul_succ, Nat.add_sub_cancel]
    change Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes (bs.take 8))).toInt ++
        limbsToBytes (decodeBytes64 n (bs.drop 8)) = bs
    rw [limbsToBytes_decodeBytes64 n (bs.drop 8) hlen2, toBytes_ofInt64_eq]
    have htb := Int.toBytes_ofBytes_all (bs.take 8)
    rw [hlen1] at htb
    rw [htb]
    exact List.take_append_drop 8 bs

private theorem decodeBytes64_length (n : Nat) (bs : List UInt8) :
    (decodeBytes64 n bs).length = n := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => simp [decodeBytes64, ih]

private theorem eq_At_to_array64_n {p : BitVec 64} {bs : List UInt8} (n : Nat)
    (hn : 8 * n ≤ 2 ^ 64) (hlen : bs.length = 8 * n) :
    Eq (bs.At p) = array64 p (decodeBytes64 n bs) := by
  rw [array64_eq_limbsToBytes_At p (decodeBytes64 n bs)
    (by rw [decodeBytes64_length]; exact hn), limbsToBytes_decodeBytes64 n bs hlen]

private theorem limbsToBytes_replicate_zero (n : Nat) :
    limbsToBytes (List.replicate n 0#64) = List.replicate (8 * n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Int.toBytes 8 (0#64).toInt ++ limbsToBytes (List.replicate n 0#64) =
      List.replicate (8 * (n + 1)) 0
    have hz : Int.toBytes 8 (0#64).toInt = List.replicate 8 0 := by decide
    have hrep : ∀ a b : Nat,
        List.replicate a (0 : UInt8) ++ List.replicate b 0 = List.replicate (a + b) 0 := by
      intro a b; induction a with
      | zero => simp
      | succ a iha => simp [List.replicate_succ, Nat.succ_add, iha]
    rw [hz, ih, Nat.mul_succ, Nat.add_comm (8 * n) 8, hrep]

private theorem eq_At_zero_array64 (p : BitVec 64) (n : Nat) (hn : 8 * n ≤ 2 ^ 64) :
    Eq ((List.replicate (8 * n) 0).At p) = array64 p (List.replicate n 0#64) := by
  rw [array64_eq_limbsToBytes_At p (List.replicate n 0#64) (by simp; exact hn),
    limbsToBytes_replicate_zero]

private theorem bv64_ofNat_eq_40_iff {len : Nat} (hle : len ≤ maxNativeArenaBytes) :
    BitVec.ofNat 64 len = 40#64 ↔ len = 40 := by
  have hlt : len < 2 ^ 64 := Nat.lt_of_le_of_lt hle (by decide)
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using ht
  · intro h; subst h; rfl

private theorem list5_bv_eq {xs : List (BitVec 64)} (h : xs.length = 5) :
    ∃ x0 x1 x2 x3 x4, xs = [x0, x1, x2, x3, x4] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, x4, rfl⟩

private theorem encode64_decode64_of_ult16 {w : BitVec 64} (h : BitVec.ult w 65536#64 = true) :
    encode64 (decode64 16 w) = w := by
  have hlt : w.toNat < 2 ^ 16 := by
    simp [BitVec.ult] at h
    exact h
  apply BitVec.eq_of_toNat_eq
  simp only [encode64, decode64, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]
  exact Nat.mod_eq_of_lt w.isLt

/-! ### `canarySimEntryFn` `Func.wp` Proof -/

private theorem canarySimEntry_wp (Γ : Env)
    (hTrace : ∀ args m Q X,
      simRunTraceSpec canarySim 1#64 args m Q X →
      Γ "qz_canary_trace" [i64, i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X,
      canarySimEntrySpec args m Q X →
      Func.wp Γ canarySimEntryBody args m Q X := by
  rintro ⟨outPtr, inPtr, inLen, workPtr, ⟨⟩⟩ m Q X ⟨inBs, R, hle, rfl, hm, hQ⟩
  dsimp only [Func.wp, canarySimEntryBody, wp, Op.wp, OpCode.wp,
    liftCmp, CmpOp.evalBits, lift2, op2, vals, Arg.val]
  refine ⟨fun hEq40 => ?_, fun hNe40 => ?_⟩
  · have hEqBv : BitVec.ofNat 64 inBs.length = 40#64 := by simpa using hEq40
    have hlen40 : inBs.length = 40 := (bv64_ofNat_eq_40_iff hle).mp hEqBv
    have hAtIn := eq_At_to_array64_n (p := inPtr) 5 (by decide) hlen40
    obtain ⟨w0, w1, w2, w3, w4, hWords⟩ :=
      list5_bv_eq (decodeBytes64_length 5 inBs)
    have hmIn5 :
        (array64 inPtr [w0, w1, w2, w3, w4] ⋆
          (Eq ((List.replicate 40 0).At outPtr) ⋆
            Eq ((List.replicate 8 0).At workPtr) ⋆ R)) m := by
      rw [← hWords, ← hAtIn]
      fperm hm
    have hmCells :
        (cell64 inPtr w0 ⋆ cell64 (inPtr + 8#64) w1 ⋆
          cell64 (inPtr + 16#64) w2 ⋆ cell64 (inPtr + 24#64) w3 ⋆
          cell64 (inPtr + 32#64) w4 ⋆
          Eq ((List.replicate 40 0).At outPtr) ⋆
          Eq ((List.replicate 8 0).At workPtr) ⋆ R) m := by
      dsimp only [array64_cons, array64_nil] at hmIn5
      have p8 : inPtr + 8 = inPtr + 8#64 := rfl
      have p16 : inPtr + 8#64 + 8 = inPtr + 16#64 := by
        change inPtr + 8#64 + 8#64 = inPtr + 16#64; rw [BitVec.add_assoc]; rfl
      have p24 : inPtr + 16#64 + 8 = inPtr + 24#64 := by
        change inPtr + 16#64 + 8#64 = inPtr + 24#64; rw [BitVec.add_assoc]; rfl
      have p32 : inPtr + 24#64 + 8 = inPtr + 32#64 := by
        change inPtr + 24#64 + 8#64 = inPtr + 32#64; rw [BitVec.add_assoc]; rfl
      rw [p8, p16, p24, p32, sep_emp] at hmIn5
      fperm hmIn5
    refine ⟨w0, loadVal_cell64 (fperm% hmCells : (cell64 inPtr w0 ⋆ _) m), ?_⟩
    try dsimp only [wp, Op.wp, OpCode.wp, lift2, op2, vals, Arg.val]
    refine ⟨w1, loadVal_cell64 (fperm% hmCells : (cell64 (inPtr + 8#64) w1 ⋆ _) m), ?_⟩
    try dsimp only [wp, Op.wp, OpCode.wp, lift2, op2, vals, Arg.val]
    refine ⟨w2, loadVal_cell64 (fperm% hmCells : (cell64 (inPtr + 16#64) w2 ⋆ _) m), ?_⟩
    try dsimp only [wp, Op.wp, OpCode.wp, lift2, op2, vals, Arg.val]
    refine ⟨w3, loadVal_cell64 (fperm% hmCells : (cell64 (inPtr + 24#64) w3 ⋆ _) m), ?_⟩
    try dsimp only [wp, Op.wp, OpCode.wp, lift2, op2, vals, Arg.val]
    refine ⟨w4, loadVal_cell64 (fperm% hmCells : (cell64 (inPtr + 32#64) w4 ⋆ _) m), ?_⟩
    try dsimp only [wp, Op.wp, OpCode.wp, liftCmp, CmpOp.evalBits, lift2, op2, vals, Arg.val]
    have hCanonEq :
        (((BitVec.ult w0 65536#64 && BitVec.ult w1 65536#64) &&
          (BitVec.ult w2 65536#64 && BitVec.ult w3 65536#64)) &&
          BitVec.ult w4 65536#64) =
          canaryWordsCanon16 (decodeBytes64 5 inBs) := by
      rw [hWords]; rfl
    refine ⟨fun hCanon => ?_, fun hNotCanon => ?_⟩
    · have hCanonProp : canaryWordsCanon16 (decodeBytes64 5 inBs) = true :=
        hCanonEq ▸ hCanon
      have hAll5 :
          BitVec.ult w0 65536#64 = true ∧ BitVec.ult w1 65536#64 = true ∧
          BitVec.ult w2 65536#64 = true ∧ BitVec.ult w3 65536#64 = true ∧
          BitVec.ult w4 65536#64 = true := by
        simp only [Bool.and_eq_true] at hCanon
        exact ⟨hCanon.1.1.1, hCanon.1.1.2, hCanon.1.2.1, hCanon.1.2.2, hCanon.2⟩
      rcases hAll5 with ⟨hw0, hw1, hw2, hw3, hw4⟩
      have hAtOut := eq_At_zero_array64 outPtr 5 (by decide)
      have hAtWork := eq_At_zero_array64 workPtr 1 (by decide)
      have hWork1 : array64 workPtr (List.replicate 1 0#64) = cell64 workPtr 0#64 := by
        dsimp only [List.replicate, array64_cons, array64_nil]
        rw [sep_emp]
      have hOutSplit :
          array64 outPtr (List.replicate 5 0#64) =
            (array64 outPtr (List.replicate 4 0#64) ⋆ cell64 (outPtr + 32#64) 0#64) := by
        have h5 : List.replicate 5 (0#64) = List.replicate 4 0#64 ++ [0#64] := rfl
        rw [h5, array64_append]
        have h4 : BitVec.ofNat 64 (8 * (List.replicate 4 (0#64)).length) = 32#64 := rfl
        rw [h4]
        dsimp only [array64_cons, array64_nil]
        rw [sep_emp]
      have hmStore0 :
          (cell64 workPtr 0#64 ⋆
            (cell64 inPtr w0 ⋆ array64 (inPtr + 8#64) [w1, w2, w3, w4] ⋆
              array64 outPtr (List.replicate 4 0#64) ⋆
              cell64 (outPtr + 32#64) 0#64 ⋆ R)) m := by
        rw [hAtOut, hAtWork, hWork1, hOutSplit] at hmCells
        dsimp only [array64_cons, array64_nil]
        have p16 : inPtr + 8#64 + 8 = inPtr + 16#64 := by
          change inPtr + 8#64 + 8#64 = inPtr + 16#64; rw [BitVec.add_assoc]; rfl
        have p24 : inPtr + 16#64 + 8 = inPtr + 24#64 := by
          change inPtr + 16#64 + 8#64 = inPtr + 24#64; rw [BitVec.add_assoc]; rfl
        have p32 : inPtr + 24#64 + 8 = inPtr + 32#64 := by
          change inPtr + 24#64 + 8#64 = inPtr + 32#64; rw [BitVec.add_assoc]; rfl
        rw [p16, p24, p32, sep_emp]
        fperm hmCells
      obtain ⟨hStOk0, hm1⟩ := store_cell64 w0 hmStore0
      refine ⟨hStOk0, ?_⟩
      try dsimp only [wp, Op.wp, OpCode.wp, lift2, op2, vals, Arg.val]
      let s0 := decode64 16 w0
      let inputs := serdesInputs4 w1 w2 w3 w4
      let tr : Nat → BitVecs [16] := fun k => (inputs k, ())
      have hEncIn : encodeTraceInputs64 tr 4 = [w1, w2, w3, w4] := by
        change [encode64 (decode64 16 w1), encode64 (decode64 16 w2),
          encode64 (decode64 16 w3), encode64 (decode64 16 w4)] = [w1, w2, w3, w4]
        rw [encode64_decode64_of_ult16 hw1, encode64_decode64_of_ult16 hw2,
          encode64_decode64_of_ult16 hw3, encode64_decode64_of_ult16 hw4]
      have hWorkCell :
          array64 workPtr (encodeHVec64 (ws := [16]) (s0, ())) = cell64 workPtr w0 := by
        dsimp only [encodeHVec64, s0, array64_cons, array64_nil]
        rw [encode64_decode64_of_ult16 hw0, sep_emp]
      let Rtrace : Mem 64 → Prop :=
        cell64 inPtr w0 ⋆ cell64 (outPtr + 32#64) 0#64 ⋆ R
      have hmTrace :
          (array64 (inPtr + 8#64) (encodeTraceInputs64 tr (4#64).toNat) ⋆
            array64 workPtr (encodeHVec64 (ws := [16]) (s0, ())) ⋆
            array64 outPtr (List.replicate 4 0#64) ⋆ Rtrace)
            (storeMem m i64 workPtr w0) := by
        change (array64 (inPtr + 8#64) (encodeTraceInputs64 tr 4) ⋆
          array64 workPtr (encodeHVec64 (ws := [16]) (s0, ())) ⋆
          array64 outPtr (List.replicate 4 0#64) ⋆ Rtrace) (storeMem m i64 workPtr w0)
        rw [hEncIn, hWorkCell]
        dsimp only [Rtrace]
        fperm hm1
      let Ptrace : Post [i64] := fun _ m2 =>
        (array64 (inPtr + 8#64) (encodeTraceInputs64 tr 4) ⋆
          array64 workPtr
            (encodeHVec64 (canarySim.stateAt (s0, ()) (fun _ => 1) tr 4)) ⋆
          array64 outPtr (encodeTraceOutputs64 canarySim (s0, ()) 1 tr 4) ⋆
          Rtrace) m2
      refine ⟨Ptrace, fun _ _ _ _ => False,
        hTrace (inPtr + 8#64, workPtr, outPtr, 4#64, ()) _ Ptrace (fun _ _ _ _ => False)
          ⟨(s0, ()), tr, List.replicate 4 0#64, Rtrace, rfl, hmTrace, fun m2 hm2 => hm2⟩,
        fun _ m2 hm2 => ?_, fun _ _ _ _ hx => nomatch hx⟩
      try dsimp only [wp, Op.wp, OpCode.wp, lift2, op2, vals, Arg.val]
      dsimp only [Ptrace, Rtrace] at hm2
      have hSt4 :
          canarySim.stateAt (s0, ()) (fun _ => 1) tr 4 =
            (qSerdesBer.stateAt s0 inputs 4, ()) :=
        simOfQSeq_stateAt qSerdesBer qSerdesBer_wf s0 inputs 4
      have hOut0 : (canarySim.runTrace (s0, ()) (fun _ => 1) tr 0).2 =
          (qSerdesBer.outAt s0 inputs 0, ()) :=
        simOfQSeq_outAt qSerdesBer qSerdesBer_wf s0 inputs 0
      have hOut1 : (canarySim.runTrace (s0, ()) (fun _ => 1) tr 1).2 =
          (qSerdesBer.outAt s0 inputs 1, ()) :=
        simOfQSeq_outAt qSerdesBer qSerdesBer_wf s0 inputs 1
      have hOut2 : (canarySim.runTrace (s0, ()) (fun _ => 1) tr 2).2 =
          (qSerdesBer.outAt s0 inputs 2, ()) :=
        simOfQSeq_outAt qSerdesBer qSerdesBer_wf s0 inputs 2
      have hOut3 : (canarySim.runTrace (s0, ()) (fun _ => 1) tr 3).2 =
          (qSerdesBer.outAt s0 inputs 3, ()) :=
        simOfQSeq_outAt qSerdesBer qSerdesBer_wf s0 inputs 3
      let out4 : List (BitVec 64) :=
        [ encode64 (qSerdesBer.outAt s0 inputs 0)
        , encode64 (qSerdesBer.outAt s0 inputs 1)
        , encode64 (qSerdesBer.outAt s0 inputs 2)
        , encode64 (qSerdesBer.outAt s0 inputs 3) ]
      have hEncOuts :
          encodeTraceOutputs64 canarySim (s0, ()) 1 tr 4 = out4 := by
        dsimp only [encodeTraceOutputs64, encodeTraceOutputsFrom64, out4]
        rw [hOut0, hOut1, hOut2, hOut3]
        rfl
      let sEnd64 := encode64 (qSerdesBer.stateAt s0 inputs 4)
      have hWorkEnd :
          array64 workPtr (encodeHVec64 (canarySim.stateAt (s0, ()) (fun _ => 1) tr 4)) =
            cell64 workPtr sEnd64 := by
        rw [hSt4]
        dsimp only [encodeHVec64, sEnd64, array64_cons, array64_nil]
        rw [sep_emp]
      rw [hWorkEnd, hEncOuts] at hm2
      have hmLoadEnd :
          (cell64 workPtr sEnd64 ⋆
            (cell64 (outPtr + 32#64) 0#64 ⋆ array64 outPtr out4 ⋆
              array64 (inPtr + 8#64) (encodeTraceInputs64 tr 4) ⋆
              cell64 inPtr w0 ⋆ R)) m2 := by
        fperm hm2
      refine ⟨sEnd64, loadVal_cell64 hmLoadEnd, ?_⟩
      try dsimp only [wp, Op.wp, OpCode.wp, lift2, op2, vals, Arg.val]
      have hmStoreEnd :
          (cell64 (outPtr + 32#64) 0#64 ⋆
            (array64 outPtr out4 ⋆ cell64 workPtr sEnd64 ⋆
              array64 (inPtr + 8#64) (encodeTraceInputs64 tr 4) ⋆
              cell64 inPtr w0 ⋆ R)) m2 := fperm% hm2
      obtain ⟨hStOkEnd, hm3⟩ := store_cell64 sEnd64 hmStoreEnd
      refine ⟨hStOkEnd, ?_⟩
      try dsimp only [wp, vals, Arg.val]
      let finalWords : List (BitVec 64) := out4 ++ [sEnd64]
      have hOutJoin :
          array64 outPtr finalWords =
            (array64 outPtr out4 ⋆ cell64 (outPtr + 32#64) sEnd64) := by
        dsimp only [finalWords]
        rw [array64_append]
        have h32 : BitVec.ofNat 64 (8 * out4.length) = 32#64 := rfl
        rw [h32]
        dsimp only [array64_cons, array64_nil]
        rw [sep_emp]
      have hExpected : serdesExpectedWords (decodeBytes64 5 inBs) = finalWords := by
        rw [hWords]
        rfl
      have hLen5 : 8 * finalWords.length ≤ 2 ^ 64 := by
        have hfl : finalWords.length = 5 := rfl
        rw [hfl]; decide
      have hmFinal :
          (Eq ((limbsToBytes finalWords).At outPtr) ⋆
            (cell64 workPtr sEnd64 ⋆
              array64 (inPtr + 8#64) (encodeTraceInputs64 tr 4) ⋆
              cell64 inPtr w0 ⋆ R))
            (storeMem m2 i64 (outPtr + 32#64) sEnd64) := by
        rw [← array64_eq_limbsToBytes_At outPtr finalWords hLen5, hOutJoin]
        fperm hm3
      exact hQ 1#64 (limbsToBytes finalWords) _ _
        (by rw [limbsToBytes_length]; rfl)
        (Or.inr rfl)
        (fun h => absurd h (by decide))
        ⟨fun _ => ⟨hlen40, hCanonProp⟩, fun _ => rfl⟩
        (fun _ => by rw [hExpected])
        hmFinal
    · have hNotCanonProp : canaryWordsCanon16 (decodeBytes64 5 inBs) ≠ true := by
        rw [← hCanonEq, hNotCanon]
        decide
      try dsimp only [wp, vals, Arg.val]
      have hmZero :
          (Eq ((List.replicate 40 0).At outPtr) ⋆
            (Eq (inBs.At inPtr) ⋆ Eq ((List.replicate 8 0).At workPtr) ⋆ R)) m := fperm% hm
      exact hQ 0#64 (List.replicate 40 0) _ m
        List.length_replicate
        (Or.inl rfl)
        (fun _ => rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, hc⟩ => absurd hc hNotCanonProp⟩
        (fun h => absurd h (by decide))
        hmZero
  · have hne40 : inBs.length ≠ 40 := by
      intro h40
      have hbv : BitVec.ofNat 64 inBs.length = 40#64 := (bv64_ofNat_eq_40_iff hle).mpr h40
      rw [hbv] at hNe40
      cases hNe40
    try dsimp only [wp, vals, Arg.val]
    have hmZero :
        (Eq ((List.replicate 40 0).At outPtr) ⋆
          (Eq (inBs.At inPtr) ⋆ Eq ((List.replicate 8 0).At workPtr) ⋆ R)) m := fperm% hm
    exact hQ 0#64 (List.replicate 40 0) _ m
      List.length_replicate
      (Or.inl rfl)
      (fun _ => rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hne40⟩
      (fun h => absurd h (by decide))
      hmZero

/-! ### `Fn.Wf`, `ModuleOk`, `QbeUnit`, `QbeCallSpec`, & `NativeProc` -/

private theorem canaryTickFn_wf : canaryTickFn.Wf :=
  (finishSimLFn_wf canaryTick_compile_ok).1

private theorem canaryRunTraceFn_body_eq :
    canaryRunTraceFn.body =
      Func.renorm (mkSimRunTraceFn "qz_canary_trace" "qz_canary_tick" 1 1 1#64).body :=
  rfl

private theorem canarySimEntryFn_body_eq :
    canarySimEntryFn.body = Func.renorm canarySimEntryBody :=
  rfl

private theorem canaryRunTraceFn_wf : canaryRunTraceFn.Wf := by
  unfold Fn.Wf
  rw [canaryRunTraceFn_body_eq]
  exact Func.renorm_wf _

private theorem canarySimEntryBody_wf : canarySimEntryBody.Wf :=
  Func.wf_of_reify rfl

private theorem canarySimEntryFn_wf : canarySimEntryFn.Wf := by
  unfold Fn.Wf
  rw [canarySimEntryFn_body_eq]
  exact Func.renorm_wf _

private theorem quartzSimCanaryMod_acyclic : quartzSimCanaryMod.checkAcyclic = true := by
  t_kernel_rfl

private theorem canaryTickFn_wp_aux :
    ∀ (tf : LeanQbe.T.TFlatFn),
      compileSimTickMask "qz_canary_tick" canarySim = .ok tf →
      ∀ (xs : Tup Val tf.toFn.as) (m : Mem 64) (Q : Post tf.toFn.rs) (X : XPost),
        quartzSimCanaryEnv tf.toFn.name tf.toFn.as tf.toFn.rs xs m Q X →
        Func.wp quartzSimCanaryEnv tf.toFn.body xs m Q X := by
  intro tf hcomp
  obtain ⟨has, hrs, hwp⟩ :=
    tickMask_wp_refines_simModule canarySim_checkLe64 hcomp quartzSimCanaryEnv
  have hname : tf.toFn.name = "qz_canary_tick" := (finishSimLFn_wf hcomp).2.2.1
  rcases tf with ⟨tfName, tfAs, tfRs, tfBody⟩
  dsimp only [TFlatFn.toFn] at has hrs hname hwp ⊢
  subst has; subst hrs; subst hname
  intro xs m Q X hc
  exact hwp xs m Q X hc

/-- Closed `ModuleOk` proof for the 3-function `quartzSimCanaryMod` simulator (`<= std3`). -/
theorem quartzSimCanaryMod_ok : ModuleOk quartzSimCanaryEnv quartzSimCanaryMod :=
  Module.moduleOk_of_checkAcyclic quartzSimCanaryMod_acyclic
    (fun _ h => by
      dsimp only [quartzSimCanaryMod] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact canaryTickFn_wf
      · exact canaryRunTraceFn_wf
      · exact canarySimEntryFn_wf)
    (fun _ h xs m Q X hc => by
      dsimp only [quartzSimCanaryMod] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · dsimp only [canaryTickFn] at xs hc ⊢
        exact canaryTickFn_wp_aux canaryTickTf canaryTick_compile_ok xs m Q X hc
      · rw [canaryRunTraceFn_body_eq]
        exact Func.renorm_spec
          (mkSimRunTraceFn_wf "qz_canary_trace" "qz_canary_tick" 1 1 1#64)
          (simRunTrace_wp "qz_canary_trace" "qz_canary_tick" canarySim 1#64
            quartzSimCanaryEnv (fun _ _ _ _ h => h) xs m Q X hc)
      · rw [canarySimEntryFn_body_eq]
        exact Func.renorm_spec canarySimEntryBody_wf
          (canarySimEntry_wp quartzSimCanaryEnv (fun _ _ _ _ h => h) xs m Q X hc))

end

@[expose] public section

/-- Verified arch-free `QbeUnit` for the SerDes PRBS/BER + `safe_kill` + ICG simulator. -/
def quartzSimCanaryUnit : QbeUnit :=
  ⟨quartzSimCanaryMod, quartzSimCanaryEnv, quartzSimCanaryMod_ok⟩

end

public section

/-- Arch-free `QbeCallSpec` connecting `"qz_canary_sim"` over byte buffers directly to
`qSerdesBer` (`<= std3`). -/
theorem quartzSimCanary_callSpec :
    QbeCallSpec quartzSimCanaryUnit "qz_canary_sim"
      quartzSimCanaryAbi quartzSimCanaryDom quartzSimCanaryPost := by
  refine QbeCallSpec.ofBuf1_2Scr (Nat.le_refl 40)
    (body := canarySimEntryFn.body)
    (by
      dsimp only [quartzSimCanaryUnit, quartzSimCanaryMod, canarySimEntryFn, canarySimEntryTf,
        TFlatFn.toFn, quartzSimCanaryAbi, NativeAbi.buf1_2Scr, NativeAbi.ofBufArgs,
        ofBufArgsList, pushScratchSpec, NativeAbi.ofArgs, nativeSig]
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    (fun _ h => h)
    (fun {ins} _ hi p0 ps0 ps1 R m hle0 _ hm => ?_)
  rw [canarySimEntryFn_body_eq]
  refine Func.renorm_spec canarySimEntryBody_wf ?_
  refine canarySimEntry_wp quartzSimCanaryEnv (fun _ _ _ _ h => h)
    (ps0, p0, BitVec.ofNat 64 (ins[0]).length, ps1, ()) m _ _
    ⟨ins[0], R, hle0, rfl, hm, fun rc outBs R' m' hlen h01 h0eq hiff hval hmOut => ?_⟩
  exact ⟨outBs, R', hlen, hmOut, rfl, hlen, h01, h0eq, fun _ => hiff, fun hrc _ => hval hrc⟩

end

@[expose] public section

/-- Arch-free `NativeProc` for `"qz_canary_sim"`. -/
def quartzSimCanaryProc : NativeProc where
  unit := quartzSimCanaryUnit
  fn := "qz_canary_sim"
  abi := quartzSimCanaryAbi
  dom := quartzSimCanaryDom
  post := quartzSimCanaryPost
  spec := quartzSimCanary_callSpec

/-- Dual-architecture (`x86-64` & `AArch64`) host-free `byteSem` certificate bundle for
`quartzSimCanaryUnit` (`0` `Target` / ISA imports so per-ISA `SimCertX64` and `SimCertArm64`
modules avoid `Target.Directive` public-export collisions). -/
structure DualArchQuartzSimCert (x64Sem arm64Sem : NativeSem) where
  hx64Arch   : x64Sem.arch = .x86_64
  harm64Arch : arm64Sem.arch = .aarch64
  x64Real    : Realization x64Sem quartzSimCanaryUnit
  arm64Real  : Realization arm64Sem quartzSimCanaryUnit
  hx64Sim    : "qz_canary_sim" ∈ x64Real.exports
  harmSim    : "qz_canary_sim" ∈ arm64Real.exports

end

public section

/-- Simultaneous `x86-64` and `AArch64` `CodeImage.Spec` lifted from `quartzSimCanary_callSpec`. -/
theorem DualArchQuartzSimCert.canary_dual_spec {x64Sem arm64Sem : NativeSem}
    (C : DualArchQuartzSimCert x64Sem arm64Sem) :
    C.x64Real.image.Spec x64Sem quartzSimCanaryDom "qz_canary_sim"
      quartzSimCanaryAbi quartzSimCanaryPost ∧
    C.arm64Real.image.Spec arm64Sem quartzSimCanaryDom "qz_canary_sim"
      quartzSimCanaryAbi quartzSimCanaryPost :=
  ⟨C.x64Real.lift C.hx64Sim quartzSimCanary_callSpec,
   C.arm64Real.lift C.harmSim quartzSimCanary_callSpec⟩

private theorem array_size1_eq_u8 {a b : Array (List UInt8)}
    (ha : a.size = 1) (hb : b.size = 1) (h0 : a[0]! = b[0]!) : a = b := by
  rcases a with ⟨la⟩; rcases b with ⟨lb⟩
  rcases la with _ | ⟨x, _ | _⟩ <;> simp at ha
  rcases lb with _ | ⟨y, _ | _⟩ <;> simp at hb
  have hxy : x = y := by simpa using h0
  subst hxy; rfl

/-- **Cross-Architecture Observational Equivalence (`obsX = obsA`, `<= std3`):**
On every domain-admitted byte-buffer input `ins`, any `x86-64` (`x64Sem`) machine-code execution
and any `AArch64` (`arm64Sem`) machine-code execution produce bit-for-bit identical `NativeObs`
(`rc` and `40`-byte trace + final-state buffer). -/
theorem DualArchQuartzSimCert.cross_arch_obs_eq {x64Sem arm64Sem : NativeSem}
    (C : DualArchQuartzSimCert x64Sem arm64Sem)
    {ins : NativeInputs} (hdom : quartzSimCanaryDom ins = true)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "qz_canary_sim" quartzSimCanaryAbi ins obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "qz_canary_sim" quartzSimCanaryAbi ins obsA) :
    obsX = obsA ∧ quartzSimCanaryPost ins obsX := by
  have hds := C.canary_dual_spec
  have hpX := CodeImage.post_of_returns hds.1 hdom hrX
  have hpA := CodeImage.post_of_returns hds.2 hdom hrA
  have hwf := NativeAbi.wellFormed_of_guardDom
    (by simpa [quartzSimCanaryDom, nativeArenaDom] using hdom)
  have hinsPos : 0 < ins.size := by
    simp [NativeAbi.wellFormed, quartzSimCanaryAbi, NativeAbi.buf1_2Scr,
      NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec, NativeAbi.ofArgs] at hwf
    exact hwf.1
  have hiffX := hpX.2.2.2.2.1 hinsPos
  have hiffA := hpA.2.2.2.2.1 hinsPos
  have hrc_eq : obsX.rc = obsA.rc := by
    rcases hpX.2.2.1 with hx0 | hx1 <;> rcases hpA.2.2.1 with ha0 | ha1
    · rw [hx0, ha0]
    · exact absurd (hiffX.mpr (hiffA.mp ha1)) (by rw [hx0]; decide)
    · exact absurd (hiffA.mpr (hiffX.mp hx1)) (by rw [ha0]; decide)
    · rw [hx1, ha1]
  have hout0_eq : obsX.outs[0]! = obsA.outs[0]! := by
    rcases hpX.2.2.1 with hx0 | hx1
    · rw [hpX.2.2.2.1 hx0, hpA.2.2.2.1 (hrc_eq ▸ hx0)]
    · rw [hpX.2.2.2.2.2 hx1 hinsPos, hpA.2.2.2.2.2 (hrc_eq ▸ hx1) hinsPos]
  have hobs : obsX = obsA := by
    have hszX := hpX.1
    have hszA := hpA.1
    rcases obsX with ⟨rc1, outs1⟩; rcases obsA with ⟨rc2, outs2⟩
    dsimp only at hrc_eq hout0_eq hszX hszA
    subst hrc_eq
    exact congrArg (NativeObs.mk rc1) (array_size1_eq_u8 hszX hszA hout0_eq)
  exact ⟨hobs, hpX⟩

/-- **Simultaneous Dual-Arch Totality & `QSeqModule` Refinement (`<= std3`):**
Every domain-admitted byte buffer terminates and returns the exact same `qSerdesBer`-refining
`NativeObs` on BOTH `x86-64` and `AArch64`. -/
theorem DualArchQuartzSimCert.canary_dual_total {x64Sem arm64Sem : NativeSem}
    (C : DualArchQuartzSimCert x64Sem arm64Sem)
    {ins : NativeInputs} (hdom : quartzSimCanaryDom ins = true) :
    ∃ obs : NativeObs,
      quartzSimCanaryPost ins obs ∧
      C.x64Real.image.Returns x64Sem "qz_canary_sim" quartzSimCanaryAbi ins obs ∧
      C.arm64Real.image.Returns arm64Sem "qz_canary_sim" quartzSimCanaryAbi ins obs := by
  obtain ⟨obsX, hretX, _, hpX⟩ := C.x64Real.exists_returns (P := quartzSimCanaryProc) C.hx64Sim hdom
  obtain ⟨obsA, hretA, _, _⟩ := C.arm64Real.exists_returns (P := quartzSimCanaryProc) C.harmSim hdom
  have heq := (C.cross_arch_obs_eq hdom hretX hretA).1
  subst heq
  exact ⟨obsX, hpX, hretX, hretA⟩

/-- Domain admission for any `40`-byte input `SizedBytes` (`5` `u64` words). -/
theorem quartzSimCanaryDom_sized40 (raw : Nat) :
    quartzSimCanaryDom (sizedInputs #[SizedBytes.ofNat 40 raw]) = true := by
  have hlen : (SizedBytes.ofNat 40 raw).toList.length = 40 := SizedBytes.toList_length _
  simp [quartzSimCanaryDom, nativeArenaDom, NativeAbi.guardDom, quartzSimCanaryAbi,
    NativeAbi.buf1_2Scr, NativeAbi.ofBufArgs, ofBufArgsList, pushScratchSpec,
    NativeAbi.ofArgs, NativeAbi.wellFormed, NativeAbi.outsWellFormed,
    sizedInputs, hlen, maxNativeArenaBytes]

#assert_std3 qSerdesBer_wf
#assert_std3 qSerdesBer_safeKill_clamps
#assert_std3 serdesPhase4_all_kernels_sound
#assert_std3 quartzSimCanaryMod_ok
#assert_std3 quartzSimCanary_callSpec
#assert_std3 DualArchQuartzSimCert.canary_dual_spec
#assert_std3 DualArchQuartzSimCert.cross_arch_obs_eq
#assert_std3 DualArchQuartzSimCert.canary_dual_total

end

end LeanQbe.T.Examples.Quartz.Sim
