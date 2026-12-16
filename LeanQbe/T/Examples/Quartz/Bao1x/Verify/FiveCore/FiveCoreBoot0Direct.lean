/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0Loops
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0CryptoCerts

/-!
# Crypto PC Predicate & Cache-Free Direct Reflective Executor (`FiveCoreBoot0Direct`)

Strictly Tier-0 (`<= std3`, `[propext, Classical.choice, Quot.sound]`, zero
`sorry`/`native_decide`/`bv_decide`/`axiom`/`unsafe`) providing:
1. `isCryptoPcB` and `isCryptoPcB_disjoint` (strictly disjoint from all non-crypto return sites,
   trap vectors, and early-init checkpoints).
2. `rxStepDirect` / `rxRunDirect` / `rxRunDirect_sound`: SRAM-first cache-free direct reflective
   executor over `boot0FetchDecodeFast` (zero instruction-table bloat).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public section

/-- Boolean predicate covering all PCs executed inside `VERIFY_PH`, `VERIFY_ST`, and `DECOMP`
(`0x6000_6c72..0x6000_7000` and `0x6000_df28..0x6001_4004`). -/
def isCryptoPcB (pc : BitVec 32) : Bool :=
  let n := pc.toNat
  (0x6000_6c72 ≤ n && n < 0x6000_7000) || (0x6000_df28 ≤ n && n < 0x6001_4004)

/-- SRAM-first fast-path memory executor for `LW`/`SW` (semantically identical to `rxExecMem`). -/
def rxFastExecMem (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (nextPc : BitVec 32) (op : Operation) (s : RxState) : Option RxState :=
  let r := s.regs
  match op with
  | .LW rd ⟨b, .int64 imm⟩ =>
    match r.get b with
    | none => none
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      let n := addr.toNat
      if 0x6100_0000 ≤ n && n < 0x6120_0000 then
        if !isAligned .W32 addr then none
        else match rxSramLoad s.sramLo s.sramHi addr .W32 with
          | some ov => some { s with pc := nextPc, dt := s.dt + 1, regs := r.set rd ov }
          | none => none
      else rxExecMem seed mmioVal nextPc op s
  | .SW rs2 ⟨b, .int64 imm⟩ =>
    match r.get b with
    | none => none
    | some base =>
      let addr := base + imm.toBitVec.setWidth 32
      let n := addr.toNat
      if 0x6100_0000 ≤ n && n < 0x6120_0000 then
        if !isAligned .W32 addr then none
        else match rxSramStore s.sramLo s.sramHi addr .W32 (r.get rs2) with
          | some (sLo', sHi') =>
            some { s with pc := nextPc, dt := s.dt + 1, sramLo := sLo', sramHi := sHi' }
          | none => none
      else rxExecMem seed mmioVal nextPc op s
  | _ => rxExecMem seed mmioVal nextPc op s

/-- Cache-free 1-step reflective executor calling `boot0FetchDecodeFast` directly. -/
def rxStepDirect (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (avoidB : BitVec 32 → Bool) (s : RxState) : Option RxState :=
  let n := s.pc.toNat
  if !(avoidB s.pc && 0x6000_0000 ≤ n && n < 0x6000_0000 + 0x14004 && n % 2 == 0) then none
  else match boot0FetchDecodeFast s.pc with
    | none => none
    | some (sz, ins) =>
      let nextPc := s.pc + BitVec.ofNat 32 sz
      match ins.op with
      | .LW _ _ | .SW _ _ => rxFastExecMem seed mmioVal nextPc ins.op s
      | _ => rxExecOp seed mmioVal sz ins.op s

/-- Cache-free `n`-step direct reflective executor. -/
def rxRunDirect (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (avoidB : BitVec 32 → Bool) : Nat → RxState → Option RxState
  | 0, s => some s
  | n + 1, s =>
    match rxStepDirect seed mmioVal avoidB s with
    | none => none
    | some s1 => rxRunDirect seed mmioVal avoidB n s1

end -- @[expose] public section

public theorem isCryptoPcB_disjoint {p : BitVec 32} (h : isCryptoPcB p = true) :
    p ≠ 0x6000_ad70#32 ∧ p ≠ 0x6000_b66a#32 ∧ p ≠ 0x6000_b5c4#32 ∧
    p ≠ 0x6000_22cc#32 ∧ p ≠ 0x6000_0458#32 ∧ p ≠ 0x6000_2c18#32 ∧
    p ≠ 0x6000_3344#32 ∧ p ≠ 0x6000_3eb4#32 ∧ p ≠ 0x6000_44b4#32 := by
  unfold isCryptoPcB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro hEq; subst hEq; simp only [BitVec.toNat_ofNat] at h; omega

private theorem rxFastExecMem_eq (seed : BitVec 32)
    (mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32))
    (sz : Nat) (op : Operation) (s : RxState)
    (hOp : (∃ rd dst, op = .LW rd dst) ∨ (∃ rs2 dst, op = .SW rs2 dst)) :
    rxFastExecMem seed mmioVal (s.pc + BitVec.ofNat 32 sz) op s =
      rxExecOp seed mmioVal sz op s := by
  have hSramNotUnm : ∀ a : BitVec 32,
      0x6100_0000 ≤ a.toNat → a.toNat < 0x6120_0000 → realUnmappedAddrB a = false := by
    intro a h1 h2; unfold realUnmappedAddrB
    simp [h1, h2]
  have hSramNotRo : ∀ a : BitVec 32,
      0x6100_0000 ≤ a.toNat → a.toNat < 0x6120_0000 → rxReadRo seed a .W32 = none := by
    intro a h1 h2
    have hB : rxReadRoByte seed a = none := by
      unfold rxReadRoByte rxReadRoByteGen; dsimp only
      have c1 : (0x6000_0000 ≤ a.toNat && a.toNat < 0x6000_0000 + 93296) = false := by
        rw [decide_eq_false (show ¬(a.toNat < 0x6000_0000 + 93296) by omega), Bool.and_false]
      have c2 : (0x6002_0000 ≤ a.toNat && a.toNat < 0x6002_0000 + 1056) = false := by
        rw [decide_eq_false (show ¬(a.toNat < 0x6002_0000 + 1056) by omega), Bool.and_false]
      have c3 : (0x6002_0500 ≤ a.toNat && a.toNat < 0x6002_0504) = false := by
        rw [decide_eq_false (show ¬(a.toNat < 0x6002_0504) by omega), Bool.and_false]
      have c4 : (0x603d_a000 ≤ a.toNat && a.toNat < 0x603d_b000) = false := by
        rw [decide_eq_false (show ¬(a.toNat < 0x603d_b000) by omega), Bool.and_false]
      rw [c1, c2, c3, c4]; rfl
    unfold rxReadRo; dsimp only; rw [hB]
  rcases hOp with ⟨rd, ⟨b, off⟩, rfl⟩ | ⟨rs2, ⟨b, off⟩, rfl⟩
  · cases off with
    | int64 imm =>
      have hRx : rxExecOp seed mmioVal sz (.LW rd ⟨b, .int64 imm⟩) s =
          rxExecMem seed mmioVal (s.pc + BitVec.ofNat 32 sz) (.LW rd ⟨b, .int64 imm⟩) s := rfl
      rw [hRx]; unfold rxFastExecMem; dsimp only
      cases hb : s.regs.get b with
      | none => unfold rxExecMem; dsimp only; rw [hb]
      | some base =>
        let addr := base + imm.toBitVec.setWidth 32
        change (if (0x6100_0000 ≤ addr.toNat && addr.toNat < 0x6120_0000) = true then _ else _) = _
        cases hSr : (0x6100_0000 ≤ addr.toNat && addr.toNat < 0x6120_0000) with
        | false => rfl
        | true =>
          have hSr' : 0x6100_0000 ≤ addr.toNat ∧ addr.toNat < 0x6120_0000 := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hSr; exact hSr
          unfold rxExecMem; dsimp only; rw [hb]; dsimp only
          change (if (!isAligned .W32 addr) = true then none else _) =
            (if (!isAligned .W32 addr) = true then none
             else if realUnmappedAddrB addr = true then _
             else match rxReadRo seed addr .W32 with | some v => _ | none => _)
          cases isAligned .W32 addr with
          | false => rfl
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              hSramNotUnm addr hSr'.1 hSr'.2, hSramNotRo addr hSr'.1 hSr'.2]
            cases rxSramLoad s.sramLo s.sramHi addr .W32 with
            | none => rfl
            | some ov =>
              have hId : ov.map (rxSextVal .W32 false) = ov := by cases ov <;> rfl
              dsimp only; rw [hId]
    | _ => rfl
  · cases off with
    | int64 imm =>
      have hRx : rxExecOp seed mmioVal sz (.SW rs2 ⟨b, .int64 imm⟩) s =
          rxExecMem seed mmioVal (s.pc + BitVec.ofNat 32 sz) (.SW rs2 ⟨b, .int64 imm⟩) s := rfl
      rw [hRx]; unfold rxFastExecMem; dsimp only
      cases hb : s.regs.get b with
      | none => unfold rxExecMem; dsimp only; rw [hb]
      | some base =>
        let addr := base + imm.toBitVec.setWidth 32
        change (if (0x6100_0000 ≤ addr.toNat && addr.toNat < 0x6120_0000) = true then _ else _) = _
        cases hSr : (0x6100_0000 ≤ addr.toNat && addr.toNat < 0x6120_0000) with
        | false => rfl
        | true =>
          have hSr' : 0x6100_0000 ≤ addr.toNat ∧ addr.toNat < 0x6120_0000 := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hSr; exact hSr
          unfold rxExecMem; dsimp only; rw [hb]; dsimp only
          change (if (!isAligned .W32 addr) = true then none else _) =
            (if (!isAligned .W32 addr) = true then none
             else if realUnmappedAddrB addr = true then _ else _)
          cases isAligned .W32 addr with
          | false => rfl
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              hSramNotUnm addr hSr'.1 hSr'.2]; rfl
    | _ => rfl

private theorem rxStepDirect_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32)}
    {avoidB : BitVec 32 → Bool} {s s' : RxState} {st : MmioState 32}
    (hEnv : RxEnvAgrees t0 env mmioVal)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : RxStateMatches t0 s st)
    (hStep : rxStepDirect x mmioVal avoidB s = some s') :
    avoidB s.pc = true ∧
    ∃ st', Boot0Step env st st' ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      Boot0NoBioMmio st st' ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      RxStateMatches t0 s' st' := by
  unfold rxStepDirect at hStep; dsimp only at hStep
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
    cases hF : boot0FetchDecodeFast s.pc with
    | none => rw [hF] at hStep; cases hStep
    | some p =>
      rcases p with ⟨sz, ⟨op⟩⟩
      rw [hF] at hStep; dsimp only at hStep
      have hB0 : BOOT0_START.toNat = 0x6000_0000 := by decide
      have hd : boot0FetchDecode s.pc = some (sz, ⟨op⟩) :=
        boot0FetchDecode_of_fast (by omega) (by omega) hEv hF
      have hEx : rxExecOp x mmioVal sz op s = some s' := by
        cases op with
        | LW rd dst =>
          rw [rxFastExecMem_eq x mmioVal sz _ s (Or.inl ⟨rd, dst, rfl⟩)] at hStep; exact hStep
        | SW rs2 dst =>
          rw [rxFastExecMem_eq x mmioVal sz _ s (Or.inr ⟨rs2, dst, rfl⟩)] at hStep; exact hStep
        | _ => exact hStep
      exact ⟨hAv, rxExecOp_sound env hEnv hInv hM hd hEx⟩

public theorem rxRunDirect_sound (env : MmioEnv 32) {t0 : Nat} {x : BitVec 32}
    {mmioVal : Nat → BitVec 32 → Nat → Option (BitVec 32)}
    {avoidB : BitVec 32 → Bool} :
    ∀ (n : Nat) {s s' : RxState} {st : MmioState 32},
      RxEnvAgrees t0 env mmioVal →
      FiveCoreRealMemInv x st.mach.data.dmem →
      RxStateMatches t0 s st →
      rxRunDirect x mmioVal avoidB n s = some s' →
      ∃ st', Boot0StepsAvoids env (fun p => avoidB p = true) n st st' ∧
        FiveCoreRealMemInv x st'.mach.data.dmem ∧
        NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        Boot0NoBioMmio st st' ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        RxStateMatches t0 s' st'
  | 0, s, s', st, _, hInv, hM, hRun => by
    unfold rxRunDirect at hRun; have hEq := Option.some.inj hRun; subst hEq
    exact ⟨st, ⟨.refl (cfg := bao1xCfg) st, fun _ hj => by omega⟩, hInv, nonSramEq_refl _,
      boot0NoBioMmio_refl _, IrqCsrsEq.refl _, hM⟩
  | n + 1, s, s', st, hEnv, hInv, hM, hRun => by
    unfold rxRunDirect at hRun
    cases h1 : rxStepDirect x mmioVal avoidB s with
    | none => rw [h1] at hRun; cases hRun
    | some s1 =>
      rw [h1] at hRun
      obtain ⟨hAv, st1, hSt1, hInv1, hNs1, hNb1, hIrq1, hM1⟩ :=
        rxStepDirect_sound env hEnv hInv hM h1
      obtain ⟨st2, hRest, hInv2, hNs2, hNb2, hIrq2, hM2⟩ :=
        rxRunDirect_sound env n hEnv hInv1 hM1 hRun
      have hOne : Boot0StepsAvoids env (fun p => avoidB p = true) 1 st st1 := by
        refine ⟨.step hSt1 (.refl (cfg := bao1xCfg) st1), fun j hj sj hsj => ?_⟩
        have hj0 : j = 0 := by omega
        subst hj0
        have hEq := MmioByteSteps.deterministic hsj (.refl (cfg := bao1xCfg) st)
        subst hEq; unfold pc32; rw [hM.1, pc32_pc64]; exact hAv
      have hAll := boot0StepsAvoids_trans hOne hRest
      rw [Nat.add_comm 1 n] at hAll
      exact ⟨st2, hAll, hInv2, nonSramEq_trans hNs1 hNs2,
        boot0NoBioMmio_trans_steps hOne.1 hRest.1 hNb1 hNb2, hIrq1.trans hIrq2, hM2⟩

/-! ## Tier-0 Axiom Hygiene Guards (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.rxRunDirect_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rxRunDirect_sound

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
