/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core01SgMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core01CombStep0
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 1 (`p256_4core_c1`) SafeGCD Mod-`n` Update (`Ecdsa4Bio.Core1SgUpdate`)

Verifies Core 1's 100% pure SafeGCD mod-`n` update routine `sg_update_de_n` (`0x0518..0x05fa`)
over `CoreIoExec` + `BioKrakenRelScratch` with exact secret-independent `LeakTrace` and PC trace,
linked to `Core01SgMath.sgUpdateDeNWords` / `evalWords32_sgUpdateDeNWords`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C1

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C01

@[expose] public section

/-- `.rodata` address of `const_KN4` on Core 1 (`0x0aac`). -/
def c1ConstKN4Addr : BitVec 32 := 0x0aac#32

def c1SgMacOffs : List Nat :=
  [0x520, 0x522, 0x524, 0x528, 0x52c, 0x530, 0x534, 0x536, 0x538, 0x53c, 0x53e, 0x540,
   0x544, 0x548, 0x54a, 0x54c, 0x54e, 0x550, 0x554, 0x556, 0x558]

def c1SgMulOffs : List Nat :=
  [0x56a, 0x56c, 0x570, 0x574, 0x578, 0x57a, 0x57c, 0x580, 0x582, 0x584, 0x588, 0x58c,
   0x58e, 0x590, 0x592, 0x594, 0x596]

def c1SgPropOffs : List Nat :=
  [0x59c, 0x5a0, 0x5a2, 0x5a4, 0x5a8, 0x5ac, 0x5ae, 0x5b0, 0x5b2]

def c1SgQstepOffs : List Nat :=
  [0x5dc, 0x5e0, 0x5e2, 0x5e4, 0x5e8, 0x5ea, 0x5ec, 0x5f0, 0x5f2, 0x5f4, 0x5f6, 0x5f8]

def c1SgFoldPassOffs : List Nat :=
  [0x55e, 0x560, 0x564, 0x566, 0x568] ++
  (List.replicate 4 c1SgMulOffs).flatten ++
  [0x59a] ++
  (List.replicate 2 c1SgPropOffs).flatten ++
  [0x5b6, 0x5ba, 0x5be, 0x5c2, 0x5c4, 0x5c6] ++ c1SgQstepOffs ++
  [0x5ca, 0x5cc, 0x5ce] ++ c1SgQstepOffs ++
  [0x5d2, 0x5d4, 0x5d6]

/-- Exact secret-independent PC trace of `sg_update_de_n` (`0x518..0x5fa`). -/
def c1SgUpdateDeNPcs : List (BitVec 32) :=
  ([0x518, 0x51a, 0x51e] ++ (List.replicate 8 c1SgMacOffs).flatten ++ [0x55c] ++
   (List.replicate 2 c1SgFoldPassOffs).flatten ++ [0x5da]).map (BitVec.ofNat 32)

private theorem effects_all_mono {Data : Type} {addrW : Nat} {P Q : MachineState Data → Prop}
    {e : Effects Data addrW} (h : Effects.All P e) (himp : ∀ s, P s → Q s) :
    Effects.All Q e := by
  induction e with
  | done s => exact himp s h
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ => exact h
  | undefined _ ih => intro a; exact ih a (h a)
  | require_read_access _ _ ih => exact ih () h
  | require_write_access _ _ ih => exact ih () h
  | require_exec_access _ _ ih => exact ih () h

/-- Generic `byteStepCT` leak-trace prefix helper (first-order in `Q`): prepends `tr` to any pure
`Eventually` starting from empty leak trace. -/
theorem byteStepCT_leak_prefix {img : ByteArray} {base : BitVec 32}
    {Q : MachineStateCT 32 → Prop} (tr : LeakTrace 32) {ms : MachineState 32}
    (h : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q ⟨ms, []⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base)
      (fun st => ∃ tr', st.leak = tr ++ tr' ∧ Q ⟨st.ms, tr'⟩) ⟨ms, tr⟩ := by
  suffices ∀ (st₀ : MachineStateCT 32) (tr : LeakTrace 32),
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base) Q st₀ →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img base)
        (fun st => ∃ tr', st.leak = tr ++ tr' ∧ Q ⟨st.ms, tr'⟩) ⟨st₀.ms, tr ++ st₀.leak⟩ by
    simpa only [List.append_nil] using this ⟨ms, []⟩ tr h
  intro st₀ tr hev
  induction hev with
  | done st hq => exact .done _ ⟨st.leak, rfl, hq⟩
  | step st mid hstep _ ih =>
    have h1 := (byteStepCT_iff_byteStep1_delta ..).mp hstep
    let Δ := byteStepDelta Config.rv32imc CtProfile.bao1x img base st.ms
    refine .step _ (fun st' => ∃ ms', st' = ⟨ms', tr ++ st.leak ++ Δ⟩ ∧ mid ⟨ms', st.leak ++ Δ⟩)
      ((byteStepCT_iff_byteStep1_delta ..).mpr ?_) ?_
    · unfold byteStep1 at h1 ⊢
      exact effects_all_mono h1 fun ms' hm => ⟨ms', rfl, hm⟩
    · rintro st' ⟨ms', rfl, hm⟩
      simpa only [List.append_assoc] using ih ⟨ms', st.leak ++ Δ⟩ hm

/-- Clean 1-step `RegFile.get (rf.set rd v)` simplifier for concrete register chains. -/
theorem rf_get_set (rf : RegFile 32) (rd r : Reg) (v : BitVec 32) :
    (rf.set rd v).get r = if r = rd then (if rd = .x0 then 0#32 else v) else rf.get r := by
  by_cases h : r = rd
  · subst h
    by_cases h0 : r = .x0
    · subst h0; simp only [↓reduceIte, RegFile.get_x0]
    · simp only [↓reduceIte, h0, RegFile.get_set_same _ h0]
  · simp only [h, ↓reduceIte, RegFile.get_set_of_ne _ (Ne.symm h)]

private def c1SgMacIterLeak (dstA dA eA : BitVec 32) (taken : Bool) : LeakTrace 32 :=
  [.fetch 0x520#32 2, .load dA .W32, .fetch 0x522#32 2, .load eA .W32,
   .fetch 0x524#32 4, .fetch 0x528#32 4, .fetch 0x52c#32 4, .fetch 0x530#32 4,
   .fetch 0x534#32 2, .fetch 0x536#32 2, .fetch 0x538#32 4, .fetch 0x53c#32 2,
   .fetch 0x53e#32 2, .fetch 0x540#32 4, .fetch 0x544#32 4, .fetch 0x548#32 2,
   .fetch 0x54a#32 2, .fetch 0x54c#32 2, .fetch 0x54e#32 2,
   .fetch 0x550#32 4, .store dstA .W32, .fetch 0x554#32 2, .fetch 0x556#32 2,
   .fetch 0x558#32 4, .branch taken]

private noncomputable def c1SgMacLoopLeak : Nat → BitVec 32 → BitVec 32 → BitVec 32 → LeakTrace 32
  | 0, _, _, _ => []
  | 1, dstA, dA, eA => c1SgMacIterLeak dstA dA eA false
  | n + 2, dstA, dA, eA =>
    c1SgMacIterLeak dstA dA eA true ++ c1SgMacLoopLeak (n + 1) (dstA + 4#32) (dA + 4#32) (eA + 4#32)

private def c1SgMulIterLeak (wA kA : BitVec 32) (taken : Bool) : LeakTrace 32 :=
  [.fetch 0x56a#32 2, .load kA .W32, .fetch 0x56c#32 4, .fetch 0x570#32 4,
   .fetch 0x574#32 4, .fetch 0x578#32 2, .load wA .W32, .fetch 0x57a#32 2,
   .fetch 0x57c#32 4, .fetch 0x580#32 2, .fetch 0x582#32 2, .store wA .W32,
   .fetch 0x584#32 4, .fetch 0x588#32 4, .fetch 0x58c#32 2, .fetch 0x58e#32 2,
   .fetch 0x590#32 2, .fetch 0x592#32 2, .fetch 0x594#32 2, .fetch 0x596#32 4, .branch taken]

private noncomputable def c1SgMulLoopLeak : Nat → BitVec 32 → BitVec 32 → LeakTrace 32
  | 0, _, _ => []
  | 1, wA, kA => c1SgMulIterLeak wA kA false
  | n + 2, wA, kA => c1SgMulIterLeak wA kA true ++ c1SgMulLoopLeak (n + 1) (wA + 4#32) (kA + 4#32)

private def c1SgPropIterLeak (wA : BitVec 32) (taken : Bool) : LeakTrace 32 :=
  [.fetch 0x59c#32 4, .fetch 0x5a0#32 2, .load wA .W32, .fetch 0x5a2#32 2,
   .fetch 0x5a4#32 4, .fetch 0x5a8#32 4, .fetch 0x5ac#32 2, .store wA .W32,
   .fetch 0x5ae#32 2, .fetch 0x5b0#32 2, .fetch 0x5b2#32 4, .branch taken]

private def c1SgQstepLeak (wA retPc : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x5dc#32 4, .fetch 0x5e0#32 2, .load wA .W32, .fetch 0x5e2#32 2,
   .fetch 0x5e4#32 4, .fetch 0x5e8#32 2, .fetch 0x5ea#32 2, .fetch 0x5ec#32 4,
   .fetch 0x5f0#32 2, .fetch 0x5f2#32 2, .fetch 0x5f4#32 2, .store wA .W32,
   .fetch 0x5f6#32 2, .fetch 0x5f8#32 2, .jalr retPc]

private noncomputable def c1SgFoldPassLeak (dst : BitVec 32) (taken : Bool) : LeakTrace 32 :=
  [.fetch 0x55e#32 2, .fetch 0x560#32 4, .fetch 0x564#32 2, .fetch 0x566#32 2, .fetch 0x568#32 2] ++
  c1SgMulLoopLeak 4 dst c1ConstKN4Addr ++
  [.fetch 0x59a#32 2] ++
  c1SgPropIterLeak (dst + 16#32) true ++ c1SgPropIterLeak (dst + 20#32) false ++
  [.fetch 0x5b6#32 4, .fetch 0x5ba#32 4, .fetch 0x5be#32 4, .fetch 0x5c2#32 2, .fetch 0x5c4#32 2,
   .fetch 0x5c6#32 4, .jump] ++ c1SgQstepLeak (dst + 24#32) 0x5ca#32 ++
  [.fetch 0x5ca#32 2, .fetch 0x5cc#32 2, .fetch 0x5ce#32 4, .jump] ++
  c1SgQstepLeak (dst + 28#32) 0x5d2#32 ++
  [.fetch 0x5d2#32 2, .fetch 0x5d4#32 2, .fetch 0x5d6#32 4, .branch taken]

private noncomputable def c1SgUpdateDeNLeak (dst dPtr ePtr retAddr : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x518#32 2, .fetch 0x51a#32 4, .fetch 0x51e#32 2] ++
  c1SgMacLoopLeak 8 dst dPtr ePtr ++
  [.fetch 0x55c#32 2] ++
  c1SgFoldPassLeak dst true ++ c1SgFoldPassLeak dst false ++
  [.fetch 0x5da#32 2, .jalr retAddr]

private theorem fetchPcs_c1SgUpdateDeNLeak (dst dPtr ePtr retAddr : BitVec 32) :
    fetchPcsOfLeak (c1SgUpdateDeNLeak dst dPtr ePtr retAddr) = c1SgUpdateDeNPcs := by
  simp only [c1SgUpdateDeNLeak, c1SgMacLoopLeak, c1SgMacIterLeak, c1SgFoldPassLeak,
    c1SgMulLoopLeak, c1SgMulIterLeak, c1SgPropIterLeak, c1SgQstepLeak,
    fetchPcsOfLeak_append, fetchPcsOfLeak, c1SgUpdateDeNPcs, c1SgMacOffs, c1SgFoldPassOffs,
    c1SgMulOffs, c1SgPropOffs, c1SgQstepOffs]
  decide +kernel

private theorem c1_sgN_checks :
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x518)
      [(2, ⟨.ADDI .t0 .x0 (.int64 0)⟩), (4, ⟨.ADDI .t2 .a0 (.int64 0)⟩),
       (2, ⟨.ADDI .t1 .x0 (.int64 8)⟩)] = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x520)
      [(2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩), (2, ⟨.LW .a4 ⟨.a2, .int64 0⟩⟩),
       (4, ⟨.MUL .a5 .s0 .a3⟩), (4, ⟨.MULHSU .gp .s0 .a3⟩),
       (4, ⟨.MUL .a3 .s1 .a4⟩), (4, ⟨.MULHSU .tp .s1 .a4⟩),
       (2, ⟨.ADD .a5 .a5 .a3⟩), (2, ⟨.ADDI .a1 .a1 (.int64 4)⟩),
       (4, ⟨.SLTU .a3 .a5 .a3⟩), (2, ⟨.ADD .a5 .a5 .t0⟩),
       (2, ⟨.ADDI .a2 .a2 (.int64 4)⟩), (4, ⟨.SLTU .a4 .a5 .t0⟩),
       (4, ⟨.SRAI .t0 .t0 31⟩), (2, ⟨.ADD .gp .gp .tp⟩),
       (2, ⟨.ADD .t0 .t0 .gp⟩), (2, ⟨.ADD .t0 .t0 .a3⟩), (2, ⟨.ADD .t0 .t0 .a4⟩),
       (4, ⟨.SW .a5 ⟨.t2, .int64 0⟩⟩), (2, ⟨.ADDI .t2 .t2 (.int64 4)⟩),
       (2, ⟨.ADDI .t1 .t1 (.int64 (-1))⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x558) =
      some (4, ⟨.BNE .t1 .x0 (.int64 (-56))⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x55c)
      [(2, ⟨.ADDI .s11 .x0 (.int64 2)⟩)] = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x55e)
      [(2, ⟨.LUI .a1 (.int64 1)⟩), (4, ⟨.ADDI .a1 .a1 (.int64 (-1364))⟩),
       (2, ⟨.ADD .a2 .x0 .a0⟩), (2, ⟨.ADDI .t1 .x0 (.int64 0)⟩),
       (2, ⟨.ADDI .s10 .x0 (.int64 4)⟩)] = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x56a)
      [(2, ⟨.LW .a4 ⟨.a1, .int64 0⟩⟩), (4, ⟨.MUL .a5 .t0 .a4⟩),
       (4, ⟨.MULHSU .gp .t0 .a4⟩), (4, ⟨.SRAI .t2 .t1 31⟩),
       (2, ⟨.LW .a3 ⟨.a2, .int64 0⟩⟩), (2, ⟨.ADD .a3 .a3 .a5⟩),
       (4, ⟨.SLTU .a4 .a3 .a5⟩), (2, ⟨.ADD .a3 .a3 .t1⟩),
       (2, ⟨.SW .a3 ⟨.a2, .int64 0⟩⟩), (4, ⟨.SLTU .a5 .a3 .t1⟩),
       (4, ⟨.ADD .t1 .t2 .gp⟩), (2, ⟨.ADD .t1 .t1 .a4⟩), (2, ⟨.ADD .t1 .t1 .a5⟩),
       (2, ⟨.ADDI .a1 .a1 (.int64 4)⟩), (2, ⟨.ADDI .a2 .a2 (.int64 4)⟩),
       (2, ⟨.ADDI .s10 .s10 (.int64 (-1))⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x596) =
      some (4, ⟨.BNE .s10 .x0 (.int64 (-44))⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x59a)
      [(2, ⟨.ADDI .s10 .x0 (.int64 2)⟩)] = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x59c)
      [(4, ⟨.SRAI .t2 .t1 31⟩), (2, ⟨.LW .a3 ⟨.a2, .int64 0⟩⟩),
       (2, ⟨.ADD .a3 .a3 .t1⟩), (4, ⟨.SLTU .a4 .a3 .t1⟩),
       (4, ⟨.ADD .t1 .t2 .a4⟩), (2, ⟨.SW .a3 ⟨.a2, .int64 0⟩⟩),
       (2, ⟨.ADDI .a2 .a2 (.int64 4)⟩), (2, ⟨.ADDI .s10 .s10 (.int64 (-1))⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x5b2) =
      some (4, ⟨.BNE .s10 .x0 (.int64 (-22))⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x5b6)
      [(4, ⟨.SRAI .gp .t0 31⟩), (4, ⟨.SUB .a5 .x0 .t0⟩),
       (4, ⟨.SRAI .tp .a5 31⟩), (2, ⟨.ADD .a3 .x0 .a5⟩),
       (2, ⟨.ADD .a4 .x0 .tp⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x5c6) =
      some (4, ⟨.JAL .s10 (.int64 22)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x5ca)
      [(2, ⟨.ADD .a3 .x0 .t0⟩), (2, ⟨.ADD .a4 .x0 .gp⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x5ce) =
      some (4, ⟨.JAL .s10 (.int64 14)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x5d2)
      [(2, ⟨.ADD .t0 .x0 .t1⟩), (2, ⟨.ADDI .s11 .s11 (.int64 (-1))⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x5d6) =
      some (4, ⟨.BNE .s11 .x0 (.int64 (-120))⟩) ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x5da) =
      some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x5dc)
      [(4, ⟨.SRAI .t2 .t1 31⟩), (2, ⟨.LW .a1 ⟨.a2, .int64 0⟩⟩),
       (2, ⟨.ADD .a1 .a1 .t1⟩), (4, ⟨.SLTU .t1 .a1 .t1⟩),
       (2, ⟨.ADD .t1 .t1 .t2⟩), (2, ⟨.ADD .a1 .a1 .a3⟩),
       (4, ⟨.SLTU .t2 .a1 .a3⟩), (2, ⟨.ADD .t1 .t1 .a4⟩),
       (2, ⟨.ADD .t1 .t1 .t2⟩), (2, ⟨.SW .a1 ⟨.a2, .int64 0⟩⟩),
       (2, ⟨.ADDI .a2 .a2 (.int64 4)⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x5f8) =
      some (2, ⟨.JALR .x0 .s10 (.int64 0)⟩) ∧
    c1SgUpdateDeNPcs.all (checkPurePcAt (c01TextWords 1) 0#32) = true :=
  ⟨c01_sl_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   by decide +kernel⟩

private theorem sep_3words_cons (A B C A' B' C' R : Mem 32 → Prop) :
    ((A ⋆ A') ⋆ (B ⋆ B') ⋆ (C ⋆ C') ⋆ R) =
    (A ⋆ B ⋆ C ⋆ (A' ⋆ B' ⋆ C' ⋆ R)) := by
  simp only [Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm_l B' C, Std.ExtHashMap.sep_comm_l A' B,
    Std.ExtHashMap.sep_comm_l A' C]

private theorem sep_2words_cons (A B A' B' R : Mem 32 → Prop) :
    ((A ⋆ A') ⋆ (B ⋆ B') ⋆ R) = (A ⋆ B ⋆ (A' ⋆ B' ⋆ R)) := by
  simp only [Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm_l A' B]

private theorem sep_2words_rot (A B A' B' R : Mem 32 → Prop) :
    (A ⋆ B ⋆ (A' ⋆ B' ⋆ R)) = (A' ⋆ B' ⋆ (A ⋆ B ⋆ R)) := by
  simp only [Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm_l B A', Std.ExtHashMap.sep_comm_l A A',
    Std.ExtHashMap.sep_comm_l B B', Std.ExtHashMap.sep_comm_l A B']

private theorem c1_sg_mac_step {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {dstA dA eA u v d e old c : BitVec 32} {cnt : Nat} {R : Mem 32 → Prop}
    (hcnt : 0 < cnt ∧ cnt ≤ 8)
    (ha1 : rf.get .a1 = dA) (ha2 : rf.get .a2 = eA) (ht2 : rf.get .t2 = dstA)
    (hs0 : rf.get .s0 = u) (hs1 : rf.get .s1 = v) (ht0 : rf.get .t0 = c)
    (ht1 : rf.get .t1 = BitVec.ofNat 32 cnt)
    (halDst : isAligned .W32 dstA = true) (halD : isAligned .W32 dA = true)
    (halE : isAligned .W32 eA = true)
    (hmem : (Eq ((UInt32.ofBitVec old).At dstA) ⋆ Eq ((UInt32.ofBitVec d).At dA) ⋆
      Eq ((UInt32.ofBitVec e).At eA) ⋆ R) dm) :
    let r := sgMacLimb u v d e c
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
      (fun st => st.ms.pc = pcAt 0#32 (if cnt = 1 then 0x55c else 0x520) ∧
        (Eq ((UInt32.ofBitVec r.1).At dstA) ⋆ Eq ((UInt32.ofBitVec d).At dA) ⋆
          Eq ((UInt32.ofBitVec e).At eA) ⋆ R) st.ms.data.dmem ∧
        st.ms.data.regs.get .a0 = rf.get .a0 ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
        st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = u ∧
        st.ms.data.regs.get .s1 = v ∧ st.ms.data.regs.get .a1 = dA + 4#32 ∧
        st.ms.data.regs.get .a2 = eA + 4#32 ∧ st.ms.data.regs.get .t2 = dstA + 4#32 ∧
        st.ms.data.regs.get .t0 = r.2 ∧ st.ms.data.regs.get .t1 = BitVec.ofNat 32 (cnt - 1) ∧
        st.leak = c1SgMacIterLeak dstA dA eA (decide (cnt ≠ 1)))
      ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x520⟩, []⟩ := by
  obtain ⟨_, hcBody, hfdBne, _⟩ := c1_sgN_checks
  have hS : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
      (fun st => st.ms.pc = pcAt 0#32 0x558 ∧
        (Eq ((UInt32.ofBitVec (sgMacLimb u v d e c).1).At dstA) ⋆
          Eq ((UInt32.ofBitVec d).At dA) ⋆ Eq ((UInt32.ofBitVec e).At eA) ⋆ R) st.ms.data.dmem ∧
        st.ms.data.regs.get .a0 = rf.get .a0 ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
        st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = u ∧
        st.ms.data.regs.get .s1 = v ∧ st.ms.data.regs.get .a1 = dA + 4#32 ∧
        st.ms.data.regs.get .a2 = eA + 4#32 ∧ st.ms.data.regs.get .t2 = dstA + 4#32 ∧
        st.ms.data.regs.get .t0 = (sgMacLimb u v d e c).2 ∧
        st.ms.data.regs.get .t1 = BitVec.ofNat 32 (cnt - 1) ∧
        st.leak = (c1SgMacIterLeak dstA dA eA false).take 23)
      ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x520⟩, []⟩ :=
    straightLineBlock_sound (cfg := Config.rv32imc) hcBody (by
      have hmemD : (Eq ((UInt32.ofBitVec d).At dA) ⋆
          (Eq ((UInt32.ofBitVec old).At dstA) ⋆ Eq ((UInt32.ofBitVec e).At eA) ⋆ R)) dm := by
        simp only [Std.ExtHashMap.sep_assoc] at hmem ⊢
        rwa [Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec old).At dstA))] at hmem
      have hmemE : (Eq ((UInt32.ofBitVec e).At eA) ⋆
          (Eq ((UInt32.ofBitVec old).At dstA) ⋆ Eq ((UInt32.ofBitVec d).At dA) ⋆ R)) dm := by
        simp only [Std.ExtHashMap.sep_assoc] at hmem ⊢
        rw [Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec d).At dA)),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec old).At dstA))] at hmem
        exact hmem
      refine sl_lw (a := dA) (v := d) (R := _) (by rw [ha1]; exact BitVec.add_zero _) hmemD halD
        fun r1 hr1 => ?_
      refine sl_lw (a := eA) (v := e) (R := _)
        (by simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ha2]; exact BitVec.add_zero _)
        hmemE halE fun r2 hr2 => ?_
      refine sl_mul (v := u * d) (by
        simp only [hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hs0]) fun r3 hr3 => ?_
      refine sl_mulhsu (v := rvMulhsu u d) (by
        simp only [hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hs0]) fun r4 hr4 => ?_
      refine sl_mul (v := v * e) (by
        simp only [hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hs1]) fun r5 hr5 => ?_
      refine sl_mulhsu (v := rvMulhsu v e) (by
        simp only [hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hs1])
        fun r6 hr6 => ?_
      let s1 := u * d + v * e
      refine sl_add (v := s1) (by
        simp only [hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte]; rfl)
        fun r7 hr7 => ?_
      refine sl_addi (v := dA + 4#32) (by
        simp only [hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ha1]
        rfl) fun r8 hr8 => ?_
      let c1 : BitVec 32 := if s1.ult (v * e) then 1#32 else 0#32
      refine sl_sltu (v := c1) (by
        simp only [hr8, hr7, hr6, hr5, rf_get_set, reduceCtorEq, ↓reduceIte]; rfl) fun r9 hr9 => ?_
      let out := s1 + c
      refine sl_add (v := out) (by
        simp only [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq,
          ↓reduceIte, ht0]; rfl) fun r10 hr10 => ?_
      refine sl_addi (v := eA + 4#32) (by
        simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq,
          ↓reduceIte, ha2]; rfl) fun r11 hr11 => ?_
      let c2 : BitVec 32 := if out.ult c then 1#32 else 0#32
      refine sl_sltu (v := c2) (by
        simp only [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set,
          reduceCtorEq, ↓reduceIte, ht0]; rfl) fun r12 hr12 => ?_
      refine sl_srai (v := c.sshiftRight 31) (by
        decide) (by
        simp only [hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set,
          reduceCtorEq, ↓reduceIte, ht0]) fun r13 hr13 => ?_
      refine sl_add (v := rvMulhsu u d + rvMulhsu v e) (by
        simp only [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, rf_get_set, reduceCtorEq,
          ↓reduceIte]) fun r14 hr14 => ?_
      refine sl_add (v := c.sshiftRight 31 + (rvMulhsu u d + rvMulhsu v e)) (by
        simp only [hr14, hr13, rf_get_set, reduceCtorEq, ↓reduceIte]) fun r15 hr15 => ?_
      refine sl_add (v := (c.sshiftRight 31 + (rvMulhsu u d + rvMulhsu v e)) + c1) (by
        simp only [hr15, hr14, hr13, hr12, hr11, hr10, hr9, rf_get_set, reduceCtorEq, ↓reduceIte])
        fun r16 hr16 => ?_
      refine sl_add (v := ((c.sshiftRight 31 + (rvMulhsu u d + rvMulhsu v e)) + c1) + c2) (by
        simp only [hr16, hr15, hr14, hr13, hr12, rf_get_set, reduceCtorEq, ↓reduceIte])
        fun r17 hr17 => ?_
      refine sl_sw (a := dstA) (val := out) (old := old)
        (R := Eq ((UInt32.ofBitVec d).At dA) ⋆ Eq ((UInt32.ofBitVec e).At eA) ⋆ R)
        (by simp only [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5,
              hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte,
                ht2]; exact BitVec.add_zero _)
        (by simp only [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, rf_get_set, reduceCtorEq,
              ↓reduceIte]) (by simpa only [Std.ExtHashMap.sep_assoc] using hmem) halDst
        fun dm' hdm' => ?_
      refine sl_addi (v := dstA + 4#32) (by
        simp only [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5,
          hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ht2]; rfl) fun r18 hr18 => ?_
      have hcntSub : BitVec.ofNat 32 cnt + (-1#32) = BitVec.ofNat 32 (cnt - 1) := by
        have h8 : cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4 ∨ cnt = 5 ∨ cnt = 6 ∨ cnt = 7 ∨ cnt = 8 :=
          by
          omega
        rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
      refine sl_addi (v := BitVec.ofNat 32 (cnt - 1)) (by
        simp only [hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6,
          hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ht1]; exact hcntSub)
        fun r19 hr19 => ?_
      refine ⟨by congr 1, by simpa only [sgMacLimb, Std.ExtHashMap.sep_assoc] using hdm',
        by simp only [hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8,
          hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8,
          hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8,
          hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8,
          hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hs0],
        by simp only [hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8,
          hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hs1],
        by simp only [hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8,
          rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, rf_get_set,
          reduceCtorEq, ↓reduceIte],
        by simp only [hr19, hr18, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr19, hr18, hr17, rf_get_set, reduceCtorEq, ↓reduceIte]; rfl,
        by simp only [hr19, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp [c1SgMacIterLeak, List.take, BitVec.zero_add]⟩)
  refine eventually_trans _ _ _ _ hS fun st ⟨hp, hdm, ha0, hsp, hra, hs0', hs1', ha1', ha2',
      ht2', ht0', ht1', hl⟩ => ?_
  rcases st with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
  dsimp only at hp hdm ha0 hsp hra hs0' hs1' ha1' ha2' ht2' ht0' ht1' hl
  rw [hp, hl]
  refine byteStepCT_bne_step (tgtOff := 0x520) hfdBne (by decide +kernel) (by decide +kernel)
    (fun hNe => ?_) (fun hEq => ?_)
  · have hne : cnt ≠ 1 := by
      intro h1; subst h1; apply hNe; rw [ht1', RegFile.get_x0]
    refine .done _ ⟨by simp [hne], hdm, ha0, hsp, hra, hs0', hs1', ha1', ha2', ht2', ht0', ht1', ?_⟩
    simp [c1SgMacIterLeak, List.take, hne, BitVec.zero_add]
  · have h1 : cnt = 1 := by
      rw [ht1', RegFile.get_x0] at hEq
      have := congrArg BitVec.toNat hEq; simp at this; omega
    subst h1
    refine .done _ ⟨rfl, hdm, ha0, hsp, hra, hs0', hs1', ha1', ha2', ht2', ht0', ht1', ?_⟩
    simp [c1SgMacIterLeak, List.take, BitVec.zero_add]

private theorem c1_sg_mac_loop_ev (n : Nat) (hn : 0 < n ∧ n ≤ 8)
    {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {dstA dA eA u v c : BitVec 32} {olds ds es : List (BitVec 32)} {R : Mem 32 → Prop}
    (ho : olds.length = n) (hd : ds.length = n) (he : es.length = n)
    (ha1 : rf.get .a1 = dA) (ha2 : rf.get .a2 = eA) (ht2 : rf.get .t2 = dstA)
    (hs0 : rf.get .s0 = u) (hs1 : rf.get .s1 = v) (ht0 : rf.get .t0 = c)
    (ht1 : rf.get .t1 = BitVec.ofNat 32 n)
    (halDst : isAligned .W32 dstA = true) (halD : isAligned .W32 dA = true)
    (halE : isAligned .W32 eA = true)
    (hmem : (WordsAt dstA olds ⋆ WordsAt dA ds ⋆ WordsAt eA es ⋆ R) dm) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 0x55c ∧
        (WordsAt dstA (sgMacGo u v ds es c).1 ⋆ WordsAt dA ds ⋆ WordsAt eA es ⋆ R) st.ms.data.dmem ∧
        st.ms.data.regs.get .a0 = rf.get .a0 ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
        st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = u ∧
        st.ms.data.regs.get .s1 = v ∧ st.ms.data.regs.get .t0 = (sgMacGo u v ds es c).2) ∧
        st.leak = c1SgMacLoopLeak n dstA dA eA)
      ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x520⟩, []⟩ := by
  induction n generalizing rf dm csrs dstA dA eA c olds ds es R with
  | zero => omega
  | succ k ih =>
    match olds, ho, ds, hd, es, he with
    | o :: os, ho', d :: dtl, hd', e :: etl, he' =>
      have hmem' : (Eq ((UInt32.ofBitVec o).At dstA) ⋆ Eq ((UInt32.ofBitVec d).At dA) ⋆
          Eq ((UInt32.ofBitVec e).At eA) ⋆
          (WordsAt (dstA + 4#32) os ⋆ WordsAt (dA + 4#32) dtl ⋆ WordsAt (eA + 4#32) etl ⋆ R)) dm :=
            by
        unfold WordsAt at hmem; rw [sep_3words_cons] at hmem; exact hmem
      refine eventually_trans _ _ _ _
        (c1_sg_mac_step (cnt := k + 1) hn ha1 ha2 ht2 hs0 hs1 ht0 ht1 halDst halD halE hmem')
        fun st1 ⟨hp1, hdm1, ha01, hsp1, hra1, hs01, hs11, ha11, ha21, ht21, ht01, ht11, hl1⟩ => ?_
      rcases st1 with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
      dsimp only at hp1 hdm1 ha01 hsp1 hra1 hs01 hs11 ha11 ha21 ht21 ht01 ht11 hl1
      cases k with
      | zero =>
        match os, ho', dtl, hd', etl, he' with
        | [], _, [], _, [], _ =>
          have hdmF : (WordsAt dstA (sgMacGo u v [d] [e] c).1 ⋆ WordsAt dA [d] ⋆ WordsAt eA [e] ⋆
            R) dm1 := by
            unfold sgMacGo WordsAt; rw [sep_3words_cons]; exact hdm1
          refine .done _ ⟨⟨by simpa using hp1, hdmF, ha01, hsp1, hra1, hs01, hs11, ht01⟩, by
            simpa [c1SgMacLoopLeak] using hl1⟩
      | succ m =>
        have hmem2 : (WordsAt (dstA + 4#32) os ⋆ WordsAt (dA + 4#32) dtl ⋆ WordsAt (eA + 4#32) etl ⋆
            (Eq ((UInt32.ofBitVec (sgMacLimb u v d e c).1).At dstA) ⋆
             Eq ((UInt32.ofBitVec d).At dA) ⋆ Eq ((UInt32.ofBitVec e).At eA) ⋆ R)) dm1 := by
          simp only [Std.ExtHashMap.sep_assoc] at hdm1 ⊢
          rw [Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec e).At eA)) (WordsAt (dstA + 4#32) os),
            Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec d).At dA)) (WordsAt (dstA + 4#32) os),
            Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec (sgMacLimb u v d e c).1).At dstA))
              (WordsAt (dstA + 4#32) os),
            Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec e).At eA)) (WordsAt (dA + 4#32) dtl),
            Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec d).At dA)) (WordsAt (dA + 4#32) dtl),
            Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec (sgMacLimb u v d e c).1).At dstA))
              (WordsAt (dA + 4#32) dtl),
            Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec e).At eA)) (WordsAt (eA + 4#32) etl),
            Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec d).At dA)) (WordsAt (eA + 4#32) etl),
            Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec (sgMacLimb u v d e c).1).At dstA))
              (WordsAt (eA + 4#32) etl)] at hdm1
          exact hdm1
        have hp1' : pc1 = pcAt 0#32 0x520 := by simpa using hp1
        rw [hp1', hl1]
        have hSub := ih (csrs := csrs1) (by omega) (by simp_all) (by simp_all) (by simp_all)
          ha11 ha21 ht21 hs01 hs11 ht01 (by
            simpa using ht11) (isAligned_w32_add halDst 4 (by
            decide))
          (isAligned_w32_add halD 4 (by decide)) (isAligned_w32_add halE 4 (by decide)) hmem2
        refine eventually_trans _ _ _ _ (byteStepCT_leak_prefix _ hSub)
          fun st2 ⟨tr', htr', ⟨hp2, hdm2, ha02, hsp2, hra2, hs02, hs12, ht02⟩, hl2⟩ => ?_
        have hdmF : (WordsAt dstA (sgMacGo u v (d :: dtl) (e :: etl) c).1 ⋆
            WordsAt dA (d :: dtl) ⋆ WordsAt eA (e :: etl) ⋆ R) st2.ms.data.dmem := by
          unfold sgMacGo WordsAt; rw [sep_3words_cons]
          simp only [Std.ExtHashMap.sep_assoc] at hdm2 ⊢
          rw [Std.ExtHashMap.sep_comm_l (WordsAt (eA + 4#32) _)
                (Eq ((UInt32.ofBitVec (sgMacLimb u v d e c).1).At dstA)),
              Std.ExtHashMap.sep_comm_l (WordsAt (dA + 4#32) _)
                (Eq ((UInt32.ofBitVec (sgMacLimb u v d e c).1).At dstA)),
              Std.ExtHashMap.sep_comm_l (WordsAt (dstA + 4#32) _)
                (Eq ((UInt32.ofBitVec (sgMacLimb u v d e c).1).At dstA)),
              Std.ExtHashMap.sep_comm_l (WordsAt (eA + 4#32) _) (Eq ((UInt32.ofBitVec d).At dA)),
              Std.ExtHashMap.sep_comm_l (WordsAt (dA + 4#32) _) (Eq ((UInt32.ofBitVec d).At dA)),
              Std.ExtHashMap.sep_comm_l (WordsAt (dstA + 4#32) _) (Eq ((UInt32.ofBitVec d).At dA)),
              Std.ExtHashMap.sep_comm_l (WordsAt (eA + 4#32) _) (Eq ((UInt32.ofBitVec e).At eA)),
              Std.ExtHashMap.sep_comm_l (WordsAt (dA + 4#32) _) (Eq ((UInt32.ofBitVec e).At eA)),
              Std.ExtHashMap.sep_comm_l (WordsAt (dstA + 4#32) _) (Eq ((UInt32.ofBitVec e).At eA))]
            at hdm2
          exact hdm2
        exact .done _ ⟨⟨hp2, hdmF, ha02.trans ha01, hsp2.trans hsp1, hra2.trans hra1, hs02, hs12,
          ht02⟩, by dsimp only at hl2; rw [htr', hl2]; simp [c1SgMacLoopLeak]⟩

private theorem c1_sg_mulq_step {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {kA wA q k w c : BitVec 32} {cnt : Nat} {R : Mem 32 → Prop}
    (hcnt : 0 < cnt ∧ cnt ≤ 4)
    (ha1 : rf.get .a1 = kA) (ha2 : rf.get .a2 = wA) (ht0 : rf.get .t0 = q)
    (ht1 : rf.get .t1 = c) (hs10 : rf.get .s10 = BitVec.ofNat 32 cnt)
    (halK : isAligned .W32 kA = true) (halW : isAligned .W32 wA = true)
    (hmem : (Eq ((UInt32.ofBitVec w).At wA) ⋆ Eq ((UInt32.ofBitVec k).At kA) ⋆ R) dm) :
    let r := sgMulQ1 w c q k
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
      (fun st => st.ms.pc = pcAt 0#32 (if cnt = 1 then 0x59a else 0x56a) ∧
        (Eq ((UInt32.ofBitVec r.1).At wA) ⋆ Eq ((UInt32.ofBitVec k).At kA) ⋆ R) st.ms.data.dmem ∧
        st.ms.data.regs.get .a0 = rf.get .a0 ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
        st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = rf.get .s0 ∧
        st.ms.data.regs.get .s1 = rf.get .s1 ∧ st.ms.data.regs.get .s11 = rf.get .s11 ∧
        st.ms.data.regs.get .t0 = q ∧ st.ms.data.regs.get .a1 = kA + 4#32 ∧
        st.ms.data.regs.get .a2 = wA + 4#32 ∧ st.ms.data.regs.get .t1 = r.2 ∧
        st.ms.data.regs.get .s10 = BitVec.ofNat 32 (cnt - 1) ∧
        st.leak = c1SgMulIterLeak wA kA (decide (cnt ≠ 1)))
      ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x56a⟩, []⟩ := by
  obtain ⟨_, _, _, _, _, hcBody, hfdBne, _⟩ := c1_sgN_checks
  have hS : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
      (fun st => st.ms.pc = pcAt 0#32 0x596 ∧
        (Eq ((UInt32.ofBitVec (sgMulQ1 w c q k).1).At wA) ⋆
          Eq ((UInt32.ofBitVec k).At kA) ⋆ R) st.ms.data.dmem ∧
        st.ms.data.regs.get .a0 = rf.get .a0 ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
        st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = rf.get .s0 ∧
        st.ms.data.regs.get .s1 = rf.get .s1 ∧ st.ms.data.regs.get .s11 = rf.get .s11 ∧
        st.ms.data.regs.get .t0 = q ∧ st.ms.data.regs.get .a1 = kA + 4#32 ∧
        st.ms.data.regs.get .a2 = wA + 4#32 ∧ st.ms.data.regs.get .t1 = (sgMulQ1 w c q k).2 ∧
        st.ms.data.regs.get .s10 = BitVec.ofNat 32 (cnt - 1) ∧
        st.leak = (c1SgMulIterLeak wA kA false).take 19)
      ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x56a⟩, []⟩ :=
    straightLineBlock_sound (cfg := Config.rv32imc) hcBody (by
      have hmemK : (Eq ((UInt32.ofBitVec k).At kA) ⋆ (Eq ((UInt32.ofBitVec w).At wA) ⋆ R)) dm := by
        simp only [Std.ExtHashMap.sep_assoc] at hmem ⊢
        rwa [Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w).At wA))] at hmem
      refine sl_lw (a := kA) (v := k) (R := _) (by rw [ha1]; exact BitVec.add_zero _) hmemK halK
        fun r1 hr1 => ?_
      refine sl_mul (v := q * k) (by
        simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ht0]) fun r2 hr2 => ?_
      refine sl_mulhsu (v := rvMulhsu q k) (by
        simp only [hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ht0]) fun r3 hr3 => ?_
      refine sl_srai (v := c.sshiftRight 31) (by decide) (by
        simp only [hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ht1]) fun r4 hr4 => ?_
      refine sl_lw (a := wA) (v := w) (R := Eq ((UInt32.ofBitVec k).At kA) ⋆ R)
        (by simp only [hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ha2]
            exact BitVec.add_zero _)
        (by simpa only [Std.ExtHashMap.sep_assoc] using hmem) halW fun r5 hr5 => ?_
      let w1 := w + q * k
      refine sl_add (v := w1) (by
        simp only [hr5, hr4, hr3, hr2, rf_get_set, reduceCtorEq, ↓reduceIte]; rfl) fun r6 hr6 => ?_
      let cy1 : BitVec 32 := if w1.ult (q * k) then 1#32 else 0#32
      refine sl_sltu (v := cy1) (by
        simp only [hr6, hr5, hr4, hr3, hr2, rf_get_set, reduceCtorEq, ↓reduceIte]; rfl)
        fun r7 hr7 => ?_
      let w2 := w1 + c
      refine sl_add (v := w2) (by
        simp only [hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte,
          ht1]; rfl)
        fun r8 hr8 => ?_
      refine sl_sw (a := wA) (val := w2) (old := w) (R := Eq ((UInt32.ofBitVec k).At kA) ⋆ R)
        (by simp only [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq,
              ↓reduceIte, ha2]; exact BitVec.add_zero _)
        (by simp only [hr8, rf_get_set, reduceCtorEq, ↓reduceIte])
        (by simpa only [Std.ExtHashMap.sep_assoc] using hmem) halW fun dm' hdm' => ?_
      let cy2 : BitVec 32 := if w2.ult c then 1#32 else 0#32
      refine sl_sltu (v := cy2) (by
        simp only [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte,
          ht1]; rfl) fun r9 hr9 => ?_
      refine sl_add (v := c.sshiftRight 31 + rvMulhsu q k) (by
        simp only [hr9, hr8, hr7, hr6, hr5, hr4, hr3, rf_get_set, reduceCtorEq, ↓reduceIte])
        fun r10 hr10 => ?_
      refine sl_add (v := (c.sshiftRight 31 + rvMulhsu q k) + cy1) (by
        simp only [hr10, hr9, hr8, hr7, rf_get_set, reduceCtorEq, ↓reduceIte]) fun r11 hr11 => ?_
      refine sl_add (v := ((c.sshiftRight 31 + rvMulhsu q k) + cy1) + cy2) (by
        simp only [hr11, hr10, hr9, rf_get_set, reduceCtorEq, ↓reduceIte]) fun r12 hr12 => ?_
      refine sl_addi (v := kA + 4#32) (by
        simp only [hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set,
          reduceCtorEq, ↓reduceIte, ha1]; rfl) fun r13 hr13 => ?_
      refine sl_addi (v := wA + 4#32) (by
        simp only [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set,
          reduceCtorEq, ↓reduceIte, ha2]; rfl) fun r14 hr14 => ?_
      have hcntSub : BitVec.ofNat 32 cnt + (-1#32) = BitVec.ofNat 32 (cnt - 1) := by
        have h4 : cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4 := by omega
        rcases h4 with rfl | rfl | rfl | rfl <;> decide +kernel
      refine sl_addi (v := BitVec.ofNat 32 (cnt - 1)) (by
        simp only [hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1,
          rf_get_set, reduceCtorEq, ↓reduceIte, hs10]; exact hcntSub) fun r15 hr15 => ?_
      refine ⟨by congr 1, by simpa only [sgMulQ1, Std.ExtHashMap.sep_assoc] using hdm',
        by simp only [hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2,
          hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2,
          hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2,
          hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2,
          hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2,
          hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2,
          hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2,
          hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ht0],
        by simp only [hr15, hr14, hr13, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr15, hr14, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr15, hr14, hr13, hr12, rf_get_set, reduceCtorEq, ↓reduceIte]; rfl,
        by simp only [hr15, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp [c1SgMulIterLeak, List.take, BitVec.zero_add]⟩)
  refine eventually_trans _ _ _ _ hS fun st ⟨hp, hdm, ha0, hsp, hra, hs0, hs1, hs11, ht0', ha1',
      ha2', ht1', hs10', hl⟩ => ?_
  rcases st with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
  dsimp only at hp hdm ha0 hsp hra hs0 hs1 hs11 ht0' ha1' ha2' ht1' hs10' hl
  rw [hp, hl]
  refine byteStepCT_bne_step (tgtOff := 0x56a) hfdBne (by decide +kernel) (by decide +kernel)
    (fun hNe => ?_) (fun hEq => ?_)
  · have hne : cnt ≠ 1 := by
      intro h1; subst h1; apply hNe; rw [hs10', RegFile.get_x0]
    refine .done _ ⟨by simp [hne], hdm, ha0, hsp, hra, hs0, hs1, hs11, ht0', ha1', ha2', ht1',
      hs10', ?_⟩
    simp [c1SgMulIterLeak, List.take, hne, BitVec.zero_add]
  · have h1 : cnt = 1 := by
      rw [hs10', RegFile.get_x0] at hEq
      have := congrArg BitVec.toNat hEq; simp at this; omega
    subst h1
    refine .done _ ⟨rfl, hdm, ha0, hsp, hra, hs0, hs1, hs11, ht0', ha1', ha2', ht1', hs10', ?_⟩
    simp [c1SgMulIterLeak, List.take, BitVec.zero_add]

private def sgMulQGo (q : BitVec 32) : List (BitVec 32) → List (BitVec 32) → BitVec 32 →
    List (BitVec 32) × BitVec 32
  | [], _, c => ([], c)
  | _, [], c => ([], c)
  | w :: ws, k :: ks, c =>
    let r := sgMulQ1 w c q k
    let tl := sgMulQGo q ws ks r.2
    (r.1 :: tl.1, tl.2)

private theorem c1_sg_mulq_loop_ev (n : Nat) (hn : 0 < n ∧ n ≤ 4)
    {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {wA kA q c : BitVec 32} {ws ks : List (BitVec 32)} {R : Mem 32 → Prop}
    (hws : ws.length = n) (hks : ks.length = n)
    (ha1 : rf.get .a1 = kA) (ha2 : rf.get .a2 = wA) (ht0 : rf.get .t0 = q)
    (ht1 : rf.get .t1 = c) (hs10 : rf.get .s10 = BitVec.ofNat 32 n)
    (halK : isAligned .W32 kA = true) (halW : isAligned .W32 wA = true)
    (hmem : (WordsAt wA ws ⋆ WordsAt kA ks ⋆ R) dm) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 0x59a ∧
        (WordsAt wA (sgMulQGo q ws ks c).1 ⋆ WordsAt kA ks ⋆ R) st.ms.data.dmem ∧
        st.ms.data.regs.get .a0 = rf.get .a0 ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
        st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = rf.get .s0 ∧
        st.ms.data.regs.get .s1 = rf.get .s1 ∧ st.ms.data.regs.get .s11 = rf.get .s11 ∧
        st.ms.data.regs.get .t0 = q ∧ st.ms.data.regs.get .a2 = wA + BitVec.ofNat 32 (4 * n) ∧
        st.ms.data.regs.get .t1 = (sgMulQGo q ws ks c).2) ∧ st.leak = c1SgMulLoopLeak n wA kA)
      ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x56a⟩, []⟩ := by
  induction n generalizing rf dm csrs wA kA c ws ks R with
  | zero => omega
  | succ k ih =>
    match ws, hws, ks, hks with
    | w :: wtl, hws', kv :: ktl, hks' =>
      have hmem' : (Eq ((UInt32.ofBitVec w).At wA) ⋆ Eq ((UInt32.ofBitVec kv).At kA) ⋆
          (WordsAt (wA + 4#32) wtl ⋆ WordsAt (kA + 4#32) ktl ⋆ R)) dm := by
        unfold WordsAt at hmem; rw [sep_2words_cons] at hmem; exact hmem
      refine eventually_trans _ _ _ _
        (c1_sg_mulq_step (cnt := k + 1) hn ha1 ha2 ht0 ht1 hs10 halK halW hmem')
        fun st1 ⟨hp1, hdm1, ha01, hsp1, hra1, hs01, hs11, hs111, ht01, ha11, ha21, ht11, hs101,
          hl1⟩ => ?_
      rcases st1 with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
      dsimp only at hp1 hdm1 ha01 hsp1 hra1 hs01 hs11 hs111 ht01 ha11 ha21 ht11 hs101 hl1
      cases k with
      | zero =>
        match wtl, hws', ktl, hks' with
        | [], _, [], _ =>
          have hdmF : (WordsAt wA (sgMulQGo q [w] [kv] c).1 ⋆ WordsAt kA [kv] ⋆ R) dm1 := by
            unfold sgMulQGo WordsAt; rw [sep_2words_cons]; exact hdm1
          refine .done _ ⟨⟨by simpa using hp1, hdmF, ha01, hsp1, hra1, hs01, hs11, hs111, ht01,
            ha21,
            ht11⟩, by simpa [c1SgMulLoopLeak] using hl1⟩
      | succ m =>
        have hmem2 : (WordsAt (wA + 4#32) wtl ⋆ WordsAt (kA + 4#32) ktl ⋆
            (Eq ((UInt32.ofBitVec (sgMulQ1 w c q kv).1).At wA) ⋆
             Eq ((UInt32.ofBitVec kv).At kA) ⋆ R)) dm1 := by
          rwa [sep_2words_rot] at hdm1
        have hp1' : pc1 = pcAt 0#32 0x56a := by simpa using hp1
        rw [hp1', hl1]
        have hSub := ih (csrs := csrs1) (by omega) (by simp_all) (by simp_all) ha11 ha21 ht01 ht11
          (by simpa using hs101) (isAligned_w32_add halK 4 (by decide))
          (isAligned_w32_add halW 4 (by decide)) hmem2
        refine eventually_trans _ _ _ _ (byteStepCT_leak_prefix _ hSub)
          fun st2 ⟨tr', htr', ⟨hp2, hdm2, ha02, hsp2, hra2, hs02, hs12, hs112, ht02, ha22, ht12⟩,
            hl2⟩ => ?_
        have hdmF : (WordsAt wA (sgMulQGo q (w :: wtl) (kv :: ktl) c).1 ⋆
            WordsAt kA (kv :: ktl) ⋆ R) st2.ms.data.dmem := by
          unfold sgMulQGo WordsAt; rw [sep_2words_cons, sep_2words_rot]; exact hdm2
        have ha2Eq : wA + 4#32 + BitVec.ofNat 32 (4 * (m + 1)) =
            wA + BitVec.ofNat 32 (4 * (m + 2)) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          have h4 : (4#32 : BitVec 32).toNat = 4 := rfl
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h4]; omega
        exact .done _ ⟨⟨hp2, hdmF, ha02.trans ha01, hsp2.trans hsp1, hra2.trans hra1,
          hs02.trans hs01, hs12.trans hs11, hs112.trans hs111, ht02, ha22.trans ha2Eq, ht12⟩,
          by dsimp only at hl2; rw [htr', hl2]; simp [c1SgMulLoopLeak]⟩

private theorem c1_sg_prop_step {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {wA w c : BitVec 32} {cnt : Nat} {R : Mem 32 → Prop}
    (hcnt : 0 < cnt ∧ cnt ≤ 2)
    (ha2 : rf.get .a2 = wA) (ht1 : rf.get .t1 = c) (hs10 : rf.get .s10 = BitVec.ofNat 32 cnt)
    (halW : isAligned .W32 wA = true)
    (hmem : (Eq ((UInt32.ofBitVec w).At wA) ⋆ R) dm) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 (if cnt = 1 then 0x5b6 else 0x59c) ∧
        (Eq ((UInt32.ofBitVec (sgProp1 w c).1).At wA) ⋆ R) st.ms.data.dmem ∧
        st.ms.data.regs.get .a0 = rf.get .a0 ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
        st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = rf.get .s0 ∧
        st.ms.data.regs.get .s1 = rf.get .s1 ∧ st.ms.data.regs.get .s11 = rf.get .s11 ∧
        st.ms.data.regs.get .t0 = rf.get .t0 ∧ st.ms.data.regs.get .a2 = wA + 4#32 ∧
        st.ms.data.regs.get .t1 = (sgProp1 w c).2 ∧
        st.ms.data.regs.get .s10 = BitVec.ofNat 32 (cnt - 1)) ∧
        st.leak = c1SgPropIterLeak wA (decide (cnt ≠ 1)))
      ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x59c⟩, []⟩ := by
  obtain ⟨_, _, _, _, _, _, _, _, hcBody, hfdBne, _⟩ := c1_sgN_checks
  have hS : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
      (fun st => st.ms.pc = pcAt 0#32 0x5b2 ∧
        (Eq ((UInt32.ofBitVec (sgProp1 w c).1).At wA) ⋆ R) st.ms.data.dmem ∧
        st.ms.data.regs.get .a0 = rf.get .a0 ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
        st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = rf.get .s0 ∧
        st.ms.data.regs.get .s1 = rf.get .s1 ∧ st.ms.data.regs.get .s11 = rf.get .s11 ∧
        st.ms.data.regs.get .t0 = rf.get .t0 ∧ st.ms.data.regs.get .a2 = wA + 4#32 ∧
        st.ms.data.regs.get .t1 = (sgProp1 w c).2 ∧
        st.ms.data.regs.get .s10 = BitVec.ofNat 32 (cnt - 1) ∧
        st.leak = (c1SgPropIterLeak wA false).take 10)
      ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x59c⟩, []⟩ :=
    straightLineBlock_sound (cfg := Config.rv32imc) hcBody (by
      refine sl_srai (v := c.sshiftRight 31) (by decide) (by rw [ht1]) fun r1 hr1 => ?_
      refine sl_lw (a := wA) (v := w) (R := R)
        (by simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ha2]; exact BitVec.add_zero _)
        hmem halW fun r2 hr2 => ?_
      refine sl_add (v := w + c) (by
        simp only [hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ht1]) fun r3 hr3 => ?_
      let cy : BitVec 32 := if (w + c).ult c then 1#32 else 0#32
      refine sl_sltu (v := cy) (by
        simp only [hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ht1]; rfl) fun r4 hr4 => ?_
      refine sl_add (v := c.sshiftRight 31 + cy) (by
        simp only [hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte]) fun r5 hr5 => ?_
      refine sl_sw (a := wA) (val := w + c) (old := w) (R := R)
        (by simp only [hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ha2]
            exact BitVec.add_zero _)
        (by simp only [hr5, hr4, hr3, rf_get_set, reduceCtorEq, ↓reduceIte]) hmem halW
        fun dm' hdm' => ?_
      refine sl_addi (v := wA + 4#32) (by
        simp only [hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ha2]; rfl)
        fun r6 hr6 => ?_
      have hcntSub : BitVec.ofNat 32 cnt + (-1#32) = BitVec.ofNat 32 (cnt - 1) := by
        have h2 : cnt = 1 ∨ cnt = 2 := by omega
        rcases h2 with rfl | rfl <;> decide +kernel
      refine sl_addi (v := BitVec.ofNat 32 (cnt - 1)) (by
        simp only [hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hs10]
        exact hcntSub) fun r7 hr7 => ?_
      refine ⟨by congr 1, hdm',
        by simp only [hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr7, hr6, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr7, hr6, hr5, rf_get_set, reduceCtorEq, ↓reduceIte]; rfl,
        by simp only [hr7, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp [c1SgPropIterLeak, List.take, BitVec.zero_add]⟩)
  refine eventually_trans _ _ _ _ hS fun st ⟨hp, hdm, ha0, hsp, hra, hs0, hs1, hs11, ht0, ha2',
      ht1', hs10', hl⟩ => ?_
  rcases st with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
  dsimp only at hp hdm ha0 hsp hra hs0 hs1 hs11 ht0 ha2' ht1' hs10' hl
  rw [hp, hl]
  refine byteStepCT_bne_step (tgtOff := 0x59c) hfdBne (by decide +kernel) (by decide +kernel)
    (fun hNe => ?_) (fun hEq => ?_)
  · have hne : cnt ≠ 1 := by
      intro h1; subst h1; apply hNe; rw [hs10', RegFile.get_x0]
    refine .done _ ⟨⟨by simp [hne], hdm, ha0, hsp, hra, hs0, hs1, hs11, ht0, ha2', ht1', hs10'⟩, ?_⟩
    simp [c1SgPropIterLeak, List.take, hne, BitVec.zero_add]
  · have h1 : cnt = 1 := by
      rw [hs10', RegFile.get_x0] at hEq
      have := congrArg BitVec.toNat hEq; simp at this; omega
    subst h1
    refine .done _ ⟨⟨rfl, hdm, ha0, hsp, hra, hs0, hs1, hs11, ht0, ha2', ht1', hs10'⟩, ?_⟩
    simp [c1SgPropIterLeak, List.take, BitVec.zero_add]

private theorem c1_sg_qstep_ev {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {wA w c q retPc : BitVec 32} {R : Mem 32 → Prop}
    (ha2 : rf.get .a2 = wA) (ht1 : rf.get .t1 = c) (ha3 : rf.get .a3 = q)
    (ha4 : rf.get .a4 = q.sshiftRight 31) (hs10 : rf.get .s10 = retPc)
    (halRet : retPc.getLsbD 0 = false) (halW : isAligned .W32 wA = true)
    (hmem : (Eq ((UInt32.ofBitVec w).At wA) ⋆ R) dm) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
      (fun st => (st.ms.pc = Int64.ofBitVec (retPc.zeroExtend 64) ∧
        (Eq ((UInt32.ofBitVec (sgAddQ1 w c q).1).At wA) ⋆ R) st.ms.data.dmem ∧
        st.ms.data.regs.get .a0 = rf.get .a0 ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
        st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = rf.get .s0 ∧
        st.ms.data.regs.get .s1 = rf.get .s1 ∧ st.ms.data.regs.get .s11 = rf.get .s11 ∧
        st.ms.data.regs.get .t0 = rf.get .t0 ∧ st.ms.data.regs.get .gp = rf.get .gp ∧
        st.ms.data.regs.get .a2 = wA + 4#32 ∧ st.ms.data.regs.get .t1 = (sgAddQ1 w c q).2) ∧
        st.leak = c1SgQstepLeak wA retPc)
      ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x5dc⟩, []⟩ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcBody, hfdJr, _⟩ := c1_sgN_checks
  have hS : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
      (fun st => st.ms.pc = pcAt 0#32 0x5f8 ∧
        (Eq ((UInt32.ofBitVec (sgAddQ1 w c q).1).At wA) ⋆ R) st.ms.data.dmem ∧
        st.ms.data.regs.get .a0 = rf.get .a0 ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
        st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = rf.get .s0 ∧
        st.ms.data.regs.get .s1 = rf.get .s1 ∧ st.ms.data.regs.get .s11 = rf.get .s11 ∧
        st.ms.data.regs.get .t0 = rf.get .t0 ∧ st.ms.data.regs.get .gp = rf.get .gp ∧
        st.ms.data.regs.get .s10 = retPc ∧ st.ms.data.regs.get .a2 = wA + 4#32 ∧
        st.ms.data.regs.get .t1 = (sgAddQ1 w c q).2 ∧
        st.leak = (c1SgQstepLeak wA retPc).take 13)
      ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x5dc⟩, []⟩ :=
    straightLineBlock_sound (cfg := Config.rv32imc) hcBody (by
      refine sl_srai (v := c.sshiftRight 31) (by decide) (by rw [ht1]) fun r1 hr1 => ?_
      refine sl_lw (a := wA) (v := w) (R := R)
        (by simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ha2]; exact BitVec.add_zero _)
        hmem halW fun r2 hr2 => ?_
      let w1 := w + c
      refine sl_add (v := w1) (by
        simp only [hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ht1]; rfl) fun r3 hr3 => ?_
      let cy1 : BitVec 32 := if w1.ult c then 1#32 else 0#32
      refine sl_sltu (v := cy1) (by
        simp only [hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ht1]; rfl) fun r4 hr4 => ?_
      let c1 := c.sshiftRight 31 + cy1
      refine sl_add (v := c1) (by
        simp only [hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte]
        exact BitVec.add_comm cy1 _) fun r5 hr5 => ?_
      let w2 := w1 + q
      refine sl_add (v := w2) (by
        simp only [hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ha3]; rfl)
        fun r6 hr6 => ?_
      let cy2 : BitVec 32 := if w2.ult q then 1#32 else 0#32
      refine sl_sltu (v := cy2) (by
        simp only [hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ha3]; rfl)
        fun r7 hr7 => ?_
      refine sl_add (v := c1 + q.sshiftRight 31) (by
        simp only [hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ha4])
        fun r8 hr8 => ?_
      refine sl_add (v := (c1 + q.sshiftRight 31) + cy2) (by
        simp only [hr8, hr7, rf_get_set, reduceCtorEq, ↓reduceIte]) fun r9 hr9 => ?_
      refine sl_sw (a := wA) (val := w2) (old := w) (R := R)
        (by simp only [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq,
              ↓reduceIte, ha2]; exact BitVec.add_zero _)
        (by simp only [hr9, hr8, hr7, hr6, rf_get_set, reduceCtorEq, ↓reduceIte]) hmem halW
        fun dm' hdm' => ?_
      refine sl_addi (v := wA + 4#32) (by
        simp only [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq,
          ↓reduceIte, ha2]; rfl) fun r10 hr10 => ?_
      refine ⟨by congr 1, hdm',
        by simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq,
          ↓reduceIte],
        by simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq,
          ↓reduceIte],
        by simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq,
          ↓reduceIte],
        by simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq,
          ↓reduceIte],
        by simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq,
          ↓reduceIte],
        by simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq,
          ↓reduceIte],
        by simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq,
          ↓reduceIte],
        by simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq,
          ↓reduceIte],
        by simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq,
          ↓reduceIte, hs10],
        by simp only [hr10, rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr10, hr9, rf_get_set, reduceCtorEq, ↓reduceIte]; rfl,
        by simp [c1SgQstepLeak, List.take, BitVec.zero_add]⟩)
  refine eventually_trans _ _ _ _ hS fun st ⟨hp, hdm, ha0, hsp, hra, hs0, hs1, hs11, ht0, hgp,
      hs10', ha2', ht1', hl⟩ => ?_
  rcases st with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
  dsimp only at hp hdm ha0 hsp hra hs0 hs1 hs11 ht0 hgp hs10' ha2' ht1' hl
  rw [hp, hl]
  refine byteStepCT_jr_done (linkReg := .s10) (linkVal := retPc) hfdJr hs10' halRet
    ⟨⟨rfl, hdm, ha0, hsp, hra, hs0, hs1, hs11, ht0, hgp, ha2', ht1'⟩,
      by simp [c1SgQstepLeak, List.take, BitVec.zero_add]⟩

private theorem c1_sg_fold_pass_ev {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {dst q : BitVec 32} {ws : List (BitVec 32)} {cnt : Nat} {R : Mem 32 → Prop}
    (hcnt : 0 < cnt ∧ cnt ≤ 2) (hws : ws.length = 8)
    (ha0 : rf.get .a0 = dst) (ht0 : rf.get .t0 = q) (hs11 : rf.get .s11 = BitVec.ofNat 32 cnt)
    (halDst : isAligned .W32 dst = true)
    (hmem : (WordsAt dst ws ⋆ WordsAt c1ConstKN4Addr constKN4Words ⋆ R) dm) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
      (fun st => (st.ms.pc = pcAt 0#32 (if cnt = 1 then 0x5da else 0x55e) ∧
        (WordsAt dst (sgFoldNPass ws q).1 ⋆ WordsAt c1ConstKN4Addr constKN4Words ⋆
          R) st.ms.data.dmem ∧
        st.ms.data.regs.get .a0 = dst ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
        st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = rf.get .s0 ∧
        st.ms.data.regs.get .s1 = rf.get .s1 ∧ st.ms.data.regs.get .t0 = (sgFoldNPass ws q).2 ∧
        st.ms.data.regs.get .s11 = BitVec.ofNat 32 (cnt - 1)) ∧
        st.leak = c1SgFoldPassLeak dst (decide (cnt ≠ 1)))
      ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x55e⟩, []⟩ := by
  match ws, hws with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
    obtain ⟨_, _, _, _, hcHdr, _, _, hcP2, _, _, hcQ0, hfdJ1, hcQ1, hfdJ2, hcEnd, hfdBne, _⟩ :=
      c1_sgN_checks
    have hKnEq : 0x1000#32 + (-1364 : Int64).toBitVec.setWidth 32 = c1ConstKN4Addr := by
      decide +kernel
    have hS0 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
        (fun st => st.ms.pc = pcAt 0#32 0x56a ∧ st.ms.data.dmem = dm ∧
          st.ms.data.regs.get .a0 = dst ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
          st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = rf.get .s0 ∧
          st.ms.data.regs.get .s1 = rf.get .s1 ∧ st.ms.data.regs.get .s11 = BitVec.ofNat 32 cnt ∧
          st.ms.data.regs.get .t0 = q ∧ st.ms.data.regs.get .a1 = c1ConstKN4Addr ∧
          st.ms.data.regs.get .a2 = dst ∧ st.ms.data.regs.get .t1 = 0#32 ∧
          st.ms.data.regs.get .s10 = 4#32 ∧
          st.leak = [.fetch 0x55e#32 2, .fetch 0x560#32 4, .fetch 0x564#32 2,
            .fetch 0x566#32 2, .fetch 0x568#32 2])
        ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x55e⟩, []⟩ :=
      straightLineBlock_sound (cfg := Config.rv32imc) hcHdr (by
        refine sl_lui (v := 0x1000#32) (by decide) fun r1 hr1 => ?_
        refine sl_addi (v := c1ConstKN4Addr) (by
          simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte]; exact hKnEq) fun r2 hr2 => ?_
        refine sl_add (v := dst) (by
          rw [RegFile.get_x0, BitVec.zero_add]
          simp only [hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ha0]) fun r3 hr3 => ?_
        refine sl_addi (v := 0#32) (by rw [RegFile.get_x0]; rfl) fun r4 hr4 => ?_
        refine sl_addi (v := 4#32) (by rw [RegFile.get_x0]; rfl) fun r5 hr5 => ?_
        refine ⟨by congr 1, rfl,
          by simp only [hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ha0],
          by simp only [hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp only [hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp only [hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp only [hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp only [hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hs11],
          by simp only [hr5, hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ht0],
          by simp only [hr5, hr4, hr3, hr2, rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp only [hr5, hr4, hr3, rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp only [hr5, hr4, rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp only [hr5, rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp [BitVec.zero_add]⟩)
    let r0 := sgMulQ1 w0 0#32 q 0x039cdaaf#32
    let r1 := sgMulQ1 w1 r0.2 q 0x0c46353d#32
    let r2 := sgMulQ1 w2 r1.2 q 0x58e8617b#32
    let r3 := sgMulQ1 w3 r2.2 q 0x43190552#32
    let r4 := sgProp1 w4 r3.2
    let r5 := sgProp1 w5 r4.2
    let r6 := sgAddQ1 w6 r5.2 (-q)
    let r7 := sgAddQ1 w7 r6.2 q
    have halD : ∀ k : Nat, isAligned .W32 (dst + BitVec.ofNat 32 (4 * k)) = true := fun k =>
      isAligned_w32_add halDst (4 * k) (by omega)
    have hadd4 : ∀ (a : BitVec 32) (n : Nat),
        a + BitVec.ofNat 32 n + 4#32 = a + BitVec.ofNat 32 (n + 4) := fun a n => by
      rw [BitVec.add_assoc]
      exact congrArg (a + ·) (BitVec.eq_of_toNat_eq (by
        have h4 : (4#32 : BitVec 32).toNat = 4 := rfl
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, h4, BitVec.toNat_ofNat]; omega))
    refine eventually_trans _ _ _ _ hS0 fun st0 ⟨hp0, hdm0, ha00, hsp0, hra0, hs00, hs10, hs110,
        ht00, ha10, ha20, ht10, hs100, hl0⟩ => ?_
    rcases st0 with ⟨⟨⟨rf0, dm0, csrs0⟩, pc0⟩, tr0⟩
    dsimp only at hp0 hdm0 ha00 hsp0 hra0 hs00 hs10 hs110 ht00 ha10 ha20 ht10 hs100 hl0
    rw [hp0, hdm0, hl0]
    -- Split `WordsAt dst [w0..w7]` = `WordsAt dst [w0..w3] ⋆ WordsAt (dst+16) [w4..w7]`
    have hSplit44 : ∀ (a : BitVec 32) (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 32),
        WordsAt a [x0, x1, x2, x3, x4, x5, x6, x7] =
        (WordsAt a [x0, x1, x2, x3] ⋆ WordsAt (a + 16#32) [x4, x5, x6, x7]) := by
      intro a x0 x1 x2 x3 x4 x5 x6 x7
      have h := wordsAt_append a [x0, x1, x2, x3] [x4, x5, x6, x7] (by simp)
      simpa only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] using h
    have hmemLo : (WordsAt dst [w0, w1, w2, w3] ⋆ WordsAt c1ConstKN4Addr constKN4Words ⋆
        (WordsAt (dst + 16#32) [w4, w5, w6, w7] ⋆ R)) dm := by
      rw [hSplit44] at hmem
      simp only [Std.ExtHashMap.sep_assoc] at hmem ⊢
      rwa [Std.ExtHashMap.sep_comm_l (WordsAt (dst + 16#32) _)] at hmem
    refine eventually_trans _ _ _ _ (byteStepCT_leak_prefix _
      (c1_sg_mulq_loop_ev (csrs := csrs0) 4 (by omega) rfl rfl ha10 ha20 ht00 ht10 hs100
        (by decide) halDst hmemLo))
      fun st4 ⟨tr4', htr4', ⟨hp4, hdm4, ha04, hsp4, hra4, hs04, hs14, hs114, ht04, ha24, ht14⟩,
        hl4⟩ => ?_
    rcases st4 with ⟨⟨⟨rf4, dm4, csrs4⟩, pc4⟩, tr4⟩
    dsimp only at htr4' hp4 hdm4 ha04 hsp4 hra4 hs04 hs14 hs114 ht04 ha24 ht14 hl4
    rw [hp4, htr4', hl4]
    have hP2 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
        (fun st => (st.ms.pc = pcAt 0#32 0x59c ∧ st.ms.data.dmem = dm4 ∧
          st.ms.data.regs.get .a0 = dst ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
          st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = rf.get .s0 ∧
          st.ms.data.regs.get .s1 = rf.get .s1 ∧ st.ms.data.regs.get .s11 = BitVec.ofNat 32 cnt ∧
          st.ms.data.regs.get .t0 = q ∧ st.ms.data.regs.get .a2 = dst + 16#32 ∧
          st.ms.data.regs.get .t1 = r3.2 ∧ st.ms.data.regs.get .s10 = 2#32) ∧
          st.leak = [.fetch 0x59a#32 2])
        ⟨⟨⟨rf4, dm4, csrs4⟩, pcAt 0#32 0x59a⟩, []⟩ :=
      straightLineBlock_sound (cfg := Config.rv32imc) hcP2 (by
        refine sl_addi (v := 2#32) (by rw [RegFile.get_x0]; rfl) fun r' hr' => ?_
        refine ⟨⟨by congr 1, rfl,
          by simp only [hr', rf_get_set, reduceCtorEq, ↓reduceIte, ha04, ha00],
          by simp only [hr', rf_get_set, reduceCtorEq, ↓reduceIte, hsp4, hsp0],
          by simp only [hr', rf_get_set, reduceCtorEq, ↓reduceIte, hra4, hra0],
          by simp only [hr', rf_get_set, reduceCtorEq, ↓reduceIte, hs04, hs00],
          by simp only [hr', rf_get_set, reduceCtorEq, ↓reduceIte, hs14, hs10],
          by simp only [hr', rf_get_set, reduceCtorEq, ↓reduceIte, hs114, hs110],
          by simp only [hr', rf_get_set, reduceCtorEq, ↓reduceIte, ht04],
          by simp only [hr', rf_get_set, reduceCtorEq, ↓reduceIte, ha24],
          by simp only [hr', rf_get_set, reduceCtorEq, ↓reduceIte, ht14]; rfl,
          by simp only [hr', rf_get_set, reduceCtorEq, ↓reduceIte]⟩,
          by simp [BitVec.zero_add]⟩)
    refine eventually_trans _ _ _ _ (byteStepCT_leak_prefix _ hP2)
      fun st5 ⟨tr5', htr5', ⟨hp5, hdm5, ha05, hsp5, hra5, hs05, hs15, hs115, ht05, ha25, ht15,
        hs105⟩, hl5⟩ => ?_
    rcases st5 with ⟨⟨⟨rf5, dm5, csrs5⟩, pc5⟩, tr5⟩
    dsimp only at htr5' hp5 hdm5 ha05 hsp5 hra5 hs05 hs15 hs115 ht05 ha25 ht15 hs105 hl5
    rw [hp5, hdm5, htr5', hl5]
    let Rlo : Mem 32 → Prop :=
      WordsAt dst [r0.1, r1.1, r2.1, r3.1] ⋆ WordsAt c1ConstKN4Addr constKN4Words ⋆ R
    have hm4 : (Eq ((UInt32.ofBitVec w4).At (dst + 16#32)) ⋆
        (Eq ((UInt32.ofBitVec w5).At (dst + 20#32)) ⋆
         Eq ((UInt32.ofBitVec w6).At (dst + 24#32)) ⋆
         Eq ((UInt32.ofBitVec w7).At (dst + 28#32)) ⋆ Rlo)) dm4 := by
      have h47 : WordsAt (dst + 16#32) [w4, w5, w6, w7] =
          (Eq ((UInt32.ofBitVec w4).At (dst + 16#32)) ⋆
           Eq ((UInt32.ofBitVec w5).At (dst + 20#32)) ⋆
           Eq ((UInt32.ofBitVec w6).At (dst + 24#32)) ⋆
           Eq ((UInt32.ofBitVec w7).At (dst + 28#32))) := by
        have h1w : WordsAt (dst + 28#32) [w7] = Eq ((UInt32.ofBitVec w7).At (dst + 28#32)) := by
          rw [wordsAt_eq_words32ToBytes _ _ (by simp)]
          simp only [words32ToBytes, List.append_nil, u32ToLEBytes_eq_toBytes]; rfl
        rw [WordsAt, hadd4 dst 16, show BitVec.ofNat 32 (16 + 4) = 20#32 from rfl,
          WordsAt, hadd4 dst 20, show BitVec.ofNat 32 (20 + 4) = 24#32 from rfl,
          WordsAt, hadd4 dst 24, show BitVec.ofNat 32 (24 + 4) = 28#32 from rfl, h1w]
        simp only [Std.ExtHashMap.sep_assoc]
      change (WordsAt dst [r0.1, r1.1, r2.1, r3.1] ⋆ WordsAt c1ConstKN4Addr constKN4Words ⋆
        (WordsAt (dst + 16#32) [w4, w5, w6, w7] ⋆ R)) dm4 at hdm4
      simp only [Rlo, Std.ExtHashMap.sep_assoc] at hdm4 ⊢
      rw [Std.ExtHashMap.sep_comm_l (WordsAt c1ConstKN4Addr constKN4Words) (WordsAt (dst +
        16#32) _),
          Std.ExtHashMap.sep_comm_l (WordsAt dst _) (WordsAt (dst + 16#32) _), h47] at hdm4
      simpa only [Std.ExtHashMap.sep_assoc] using hdm4
    refine eventually_trans _ _ _ _ (byteStepCT_leak_prefix _
      (c1_sg_prop_step (csrs := csrs5) (cnt := 2) (by omega) ha25 ht15 hs105 (halD 4) hm4))
      fun st6 ⟨tr6', htr6', ⟨hp6, hdm6, ha06, hsp6, hra6, hs06, hs16, hs116, ht06, ha26, ht16,
        hs106⟩, hl6⟩ => ?_
    rcases st6 with ⟨⟨⟨rf6, dm6, csrs6⟩, pc6⟩, tr6⟩
    dsimp only at htr6' hp6 hdm6 ha06 hsp6 hra6 hs06 hs16 hs116 ht06 ha26 ht16 hs106 hl6
    rw [hp6, htr6', hl6]
    rw [hadd4 dst 16] at ha26
    have hm5 : (Eq ((UInt32.ofBitVec w5).At (dst + 20#32)) ⋆
        (Eq ((UInt32.ofBitVec r4.1).At (dst + 16#32)) ⋆
         Eq ((UInt32.ofBitVec w6).At (dst + 24#32)) ⋆
         Eq ((UInt32.ofBitVec w7).At (dst + 28#32)) ⋆ Rlo)) dm6 := by
      simp only [Std.ExtHashMap.sep_assoc] at hdm6 ⊢
      rwa [Std.ExtHashMap.sep_comm_l] at hdm6
    refine eventually_trans _ _ _ _ (byteStepCT_leak_prefix _
      (c1_sg_prop_step (csrs := csrs6) (cnt := 1) (by omega) ha26 ht16 hs106 (halD 5) hm5))
      fun st7 ⟨tr7', htr7', ⟨hp7, hdm7, ha07, hsp7, hra7, hs07, hs17, hs117, ht07, ha27, ht17,
        _⟩, hl7⟩ => ?_
    rcases st7 with ⟨⟨⟨rf7, dm7, csrs7⟩, pc7⟩, tr7⟩
    dsimp only at htr7' hp7 hdm7 ha07 hsp7 hra7 hs07 hs17 hs117 ht07 ha27 ht17 hl7
    rw [hp7, htr7', hl7]
    rw [hadd4 dst 20] at ha27
    have hQ0 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
        (fun st => (st.ms.pc = pcAt 0#32 0x5c6 ∧ st.ms.data.dmem = dm7 ∧
          st.ms.data.regs.get .a0 = dst ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
          st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = rf.get .s0 ∧
          st.ms.data.regs.get .s1 = rf.get .s1 ∧ st.ms.data.regs.get .s11 = BitVec.ofNat 32 cnt ∧
          st.ms.data.regs.get .t0 = q ∧ st.ms.data.regs.get .gp = q.sshiftRight 31 ∧
          st.ms.data.regs.get .a2 = dst + 24#32 ∧ st.ms.data.regs.get .t1 = r5.2 ∧
          st.ms.data.regs.get .a3 = -q ∧ st.ms.data.regs.get .a4 = (-q).sshiftRight 31) ∧
          st.leak = [.fetch 0x5b6#32 4, .fetch 0x5ba#32 4, .fetch 0x5be#32 4,
            .fetch 0x5c2#32 2, .fetch 0x5c4#32 2])
        ⟨⟨⟨rf7, dm7, csrs7⟩, pcAt 0#32 0x5b6⟩, []⟩ :=
      straightLineBlock_sound (cfg := Config.rv32imc) hcQ0 (by
        refine sl_srai (v := q.sshiftRight 31) (by decide) (by rw [ht07, ht06,
          ht05]) fun r'1 hr'1 => ?_
        refine sl_sub (v := -q) (by
          rw [RegFile.get_x0, BitVec.zero_sub]
          simp only [hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, ht07, ht06, ht05])
          fun r'2 hr'2 => ?_
        refine sl_srai (v := (-q).sshiftRight 31) (by decide) (by
          simp only [hr'2, rf_get_set, reduceCtorEq, ↓reduceIte]) fun r'3 hr'3 => ?_
        refine sl_add (v := -q) (by
          rw [RegFile.get_x0, BitVec.zero_add]
          simp only [hr'3, hr'2, rf_get_set, reduceCtorEq, ↓reduceIte]) fun r'4 hr'4 => ?_
        refine sl_add (v := (-q).sshiftRight 31) (by
          rw [RegFile.get_x0, BitVec.zero_add]
          simp only [hr'4, hr'3, rf_get_set, reduceCtorEq, ↓reduceIte]) fun r'5 hr'5 => ?_
        refine ⟨⟨by congr 1, rfl,
          by simp only [hr'5, hr'4, hr'3, hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, ha07,
            ha06, ha05],
          by simp only [hr'5, hr'4, hr'3, hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, hsp7,
            hsp6, hsp5],
          by simp only [hr'5, hr'4, hr'3, hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, hra7,
            hra6, hra5],
          by simp only [hr'5, hr'4, hr'3, hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, hs07,
            hs06, hs05],
          by simp only [hr'5, hr'4, hr'3, hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, hs17,
            hs16, hs15],
          by simp only [hr'5, hr'4, hr'3, hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, hs117,
            hs116, hs115],
          by simp only [hr'5, hr'4, hr'3, hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, ht07,
            ht06, ht05],
          by simp only [hr'5, hr'4, hr'3, hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp only [hr'5, hr'4, hr'3, hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, ha27],
          by simp only [hr'5, hr'4, hr'3, hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte,
            ht17]; rfl,
          by simp only [hr'5, hr'4, rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp only [hr'5, rf_get_set, reduceCtorEq, ↓reduceIte]⟩,
          by simp [BitVec.zero_add]⟩)
    refine eventually_trans _ _ _ _ (byteStepCT_leak_prefix _ hQ0)
      fun st8 ⟨tr8', htr8', ⟨hp8, hdm8, ha08, hsp8, hra8, hs08, hs18, hs118, ht08, hgp8, ha28,
        ht18, ha38, ha48⟩, hl8⟩ => ?_
    rcases st8 with ⟨⟨⟨rf8, dm8, csrs8⟩, pc8⟩, tr8⟩
    dsimp only at htr8' hp8 hdm8 ha08 hsp8 hra8 hs08 hs18 hs118 ht08 hgp8 ha28 ht18 ha38 ha48 hl8
    rw [hp8, hdm8, htr8', hl8]
    refine byteStepCT_jal_step (tgtOff := 0x5dc) hfdJ1 (by decide +kernel) (by decide +kernel) ?_
    have hm6 : (Eq ((UInt32.ofBitVec w6).At (dst + 24#32)) ⋆
        (Eq ((UInt32.ofBitVec r5.1).At (dst + 20#32)) ⋆
         Eq ((UInt32.ofBitVec r4.1).At (dst + 16#32)) ⋆
         Eq ((UInt32.ofBitVec w7).At (dst + 28#32)) ⋆ Rlo)) dm7 := by
      simp only [Std.ExtHashMap.sep_assoc] at hdm7 ⊢
      rw [Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r4.1).At _)) (Eq
        ((UInt32.ofBitVec w6).At _)),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r5.1).At _)) (Eq
            ((UInt32.ofBitVec w6).At _))] at hdm7
      exact hdm7
    refine eventually_trans _ _ _ _ (byteStepCT_leak_prefix _
      (c1_sg_qstep_ev (csrs := csrs8) (c := r5.2) (q := -q) (retPc := 0x5ca#32)
        (by simp only [rf_get_set, reduceCtorEq, ↓reduceIte, ha28])
        (by simp only [rf_get_set, reduceCtorEq, ↓reduceIte, ht18])
        (by simp only [rf_get_set, reduceCtorEq, ↓reduceIte, ha38])
        (by simp only [rf_get_set, reduceCtorEq, ↓reduceIte, ha48])
        (by simp only [rf_get_set, reduceCtorEq, ↓reduceIte]; decide +kernel)
        (by decide) (halD 6) hm6))
      fun st9 ⟨tr9', htr9', ⟨hp9, hdm9, ha09, hsp9, hra9, hs09, hs19, hs119, ht09, hgp9, ha29,
        ht19⟩, hl9⟩ => ?_
    rcases st9 with ⟨⟨⟨rf9, dm9, csrs9⟩, pc9⟩, tr9⟩
    dsimp only at htr9' hp9 hdm9 ha09 hsp9 hra9 hs09 hs19 hs119 ht09 hgp9 ha29 ht19 hl9
    simp only [rf_get_set, reduceCtorEq, ↓reduceIte, ha08, hsp8, hra8, hs08, hs18, hs118, ht08,
      hgp8] at ha09 hsp9 hra9 hs09 hs19 hs119 ht09 hgp9
    rw [hadd4 dst 24] at ha29
    have hp9' : pc9 = pcAt 0#32 0x5ca := by rw [hp9]; unfold pcAt; rw [BitVec.zero_add]
    rw [hp9', htr9', hl9]
    have hQ1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
        (fun st => (st.ms.pc = pcAt 0#32 0x5ce ∧ st.ms.data.dmem = dm9 ∧
          st.ms.data.regs.get .a0 = dst ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
          st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = rf.get .s0 ∧
          st.ms.data.regs.get .s1 = rf.get .s1 ∧ st.ms.data.regs.get .s11 = BitVec.ofNat 32 cnt ∧
          st.ms.data.regs.get .t0 = q ∧ st.ms.data.regs.get .a2 = dst + 28#32 ∧
          st.ms.data.regs.get .t1 = r6.2 ∧ st.ms.data.regs.get .a3 = q ∧
          st.ms.data.regs.get .a4 = q.sshiftRight 31) ∧
          st.leak = [.fetch 0x5ca#32 2, .fetch 0x5cc#32 2])
        ⟨⟨⟨rf9, dm9, csrs9⟩, pcAt 0#32 0x5ca⟩, []⟩ :=
      straightLineBlock_sound (cfg := Config.rv32imc) hcQ1 (by
        refine sl_add (v := q) (by rw [RegFile.get_x0, ht09, BitVec.zero_add]) fun r'1 hr'1 => ?_
        refine sl_add (v := q.sshiftRight 31) (by
          rw [RegFile.get_x0, BitVec.zero_add]
          simp only [hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, hgp9]) fun r'2 hr'2 => ?_
        refine ⟨⟨by congr 1, rfl,
          by simp only [hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, ha09],
          by simp only [hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, hsp9],
          by simp only [hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, hra9],
          by simp only [hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, hs09],
          by simp only [hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, hs19],
          by simp only [hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, hs119],
          by simp only [hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, ht09],
          by simp only [hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, ha29],
          by simp only [hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, ht19]; rfl,
          by simp only [hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp only [hr'2, rf_get_set, reduceCtorEq, ↓reduceIte]⟩,
          by simp [BitVec.zero_add]⟩)
    refine eventually_trans _ _ _ _ (byteStepCT_leak_prefix _ hQ1)
      fun st10 ⟨tr10', htr10', ⟨hp10, hdm10, ha010, hsp10, hra10, hs010, hs110', hs1110, ht010,
        ha210, ht110, ha310, ha410⟩, hl10⟩ => ?_
    rcases st10 with ⟨⟨⟨rf10, dm10, csrs10⟩, pc10⟩, tr10⟩
    dsimp only at htr10' hp10 hdm10 ha010 hsp10 hra10 hs010 hs110' hs1110 ht010 ha210 ht110
    dsimp only at ha310 ha410 hl10
    rw [hp10, hdm10, htr10', hl10]
    refine byteStepCT_jal_step (tgtOff := 0x5dc) hfdJ2 (by decide +kernel) (by decide +kernel) ?_
    have hm7 : (Eq ((UInt32.ofBitVec w7).At (dst + 28#32)) ⋆
        (Eq ((UInt32.ofBitVec r6.1).At (dst + 24#32)) ⋆
         Eq ((UInt32.ofBitVec r5.1).At (dst + 20#32)) ⋆
         Eq ((UInt32.ofBitVec r4.1).At (dst + 16#32)) ⋆ Rlo)) dm9 := by
      simp only [Std.ExtHashMap.sep_assoc] at hdm9 ⊢
      rw [Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r4.1).At _)) (Eq
        ((UInt32.ofBitVec w7).At _)),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r5.1).At _)) (Eq
            ((UInt32.ofBitVec w7).At _)),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r6.1).At _)) (Eq
            ((UInt32.ofBitVec w7).At _))] at hdm9
      exact hdm9
    refine eventually_trans _ _ _ _ (byteStepCT_leak_prefix _
      (c1_sg_qstep_ev (csrs := csrs10) (c := r6.2) (q := q) (retPc := 0x5d2#32)
        (by simp only [rf_get_set, reduceCtorEq, ↓reduceIte, ha210])
        (by simp only [rf_get_set, reduceCtorEq, ↓reduceIte, ht110])
        (by simp only [rf_get_set, reduceCtorEq, ↓reduceIte, ha310])
        (by simp only [rf_get_set, reduceCtorEq, ↓reduceIte, ha410])
        (by simp only [rf_get_set, reduceCtorEq, ↓reduceIte]; decide +kernel)
        (by decide) (halD 7) hm7))
      fun st11 ⟨tr11', htr11', ⟨hp11, hdm11, ha011, hsp11, hra11, hs011, hs111', hs1111, _, _, _,
        ht111⟩, hl11⟩ => ?_
    rcases st11 with ⟨⟨⟨rf11, dm11, csrs11⟩, pc11⟩, tr11⟩
    dsimp only at htr11' hp11 hdm11 ha011 hsp11 hra11 hs011 hs111' hs1111 ht111 hl11
    simp only [rf_get_set, reduceCtorEq, ↓reduceIte, ha010, hsp10, hra10, hs010, hs110',
      hs1110] at ha011 hsp11 hra11 hs011 hs111' hs1111
    have hp11' : pc11 = pcAt 0#32 0x5d2 := by rw [hp11]; unfold pcAt; rw [BitVec.zero_add]
    rw [hp11', htr11', hl11]
    have hEnd : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
        (fun st => (st.ms.pc = pcAt 0#32 0x5d6 ∧ st.ms.data.dmem = dm11 ∧
          st.ms.data.regs.get .a0 = dst ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
          st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = rf.get .s0 ∧
          st.ms.data.regs.get .s1 = rf.get .s1 ∧ st.ms.data.regs.get .t0 = r7.2 ∧
          st.ms.data.regs.get .s11 = BitVec.ofNat 32 (cnt - 1)) ∧
          st.leak = [.fetch 0x5d2#32 2, .fetch 0x5d4#32 2])
        ⟨⟨⟨rf11, dm11, csrs11⟩, pcAt 0#32 0x5d2⟩, []⟩ :=
      straightLineBlock_sound (cfg := Config.rv32imc) hcEnd (by
        refine sl_add (v := r7.2) (by rw [RegFile.get_x0, ht111,
          BitVec.zero_add]) fun r'1 hr'1 => ?_
        have hcntSub : BitVec.ofNat 32 cnt + (-1#32) = BitVec.ofNat 32 (cnt - 1) := by
          have h2 : cnt = 1 ∨ cnt = 2 := by omega
          rcases h2 with rfl | rfl <;> decide +kernel
        refine sl_addi (v := BitVec.ofNat 32 (cnt - 1)) (by
          simp only [hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, hs1111]; exact hcntSub)
          fun r'2 hr'2 => ?_
        refine ⟨⟨by congr 1, rfl,
          by simp only [hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, ha011],
          by simp only [hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, hsp11],
          by simp only [hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, hra11],
          by simp only [hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, hs011],
          by simp only [hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte, hs111'],
          by simp only [hr'2, hr'1, rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp only [hr'2, rf_get_set, reduceCtorEq, ↓reduceIte]⟩,
          by simp [BitVec.zero_add]⟩)
    refine eventually_trans _ _ _ _ (byteStepCT_leak_prefix _ hEnd)
      fun st12 ⟨tr12', htr12', ⟨hp12, hdm12, ha012, hsp12, hra12, hs012, hs112', ht012, hs1112⟩,
        hl12⟩ => ?_
    rcases st12 with ⟨⟨⟨rf12, dm12, csrs12⟩, pc12⟩, tr12⟩
    dsimp only at htr12' hp12 hdm12 ha012 hsp12 hra12 hs012 hs112' ht012 hs1112 hl12
    rw [hp12, hdm12, htr12', hl12]
    have hdmF : (WordsAt dst (sgFoldNPass [w0, w1, w2, w3, w4, w5, w6, w7] q).1 ⋆
        WordsAt c1ConstKN4Addr constKN4Words ⋆ R) dm11 := by
      unfold sgFoldNPass
      simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      rw [hSplit44]
      have h47' : WordsAt (dst + 16#32) [r4.1, r5.1, r6.1, r7.1] =
          (Eq ((UInt32.ofBitVec r4.1).At (dst + 16#32)) ⋆
           Eq ((UInt32.ofBitVec r5.1).At (dst + 20#32)) ⋆
           Eq ((UInt32.ofBitVec r6.1).At (dst + 24#32)) ⋆
           Eq ((UInt32.ofBitVec r7.1).At (dst + 28#32))) := by
        have h1w : WordsAt (dst + 28#32) [r7.1] = Eq ((UInt32.ofBitVec r7.1).At (dst + 28#32)) := by
          rw [wordsAt_eq_words32ToBytes _ _ (by simp)]
          simp only [words32ToBytes, List.append_nil, u32ToLEBytes_eq_toBytes]; rfl
        rw [WordsAt, hadd4 dst 16, show BitVec.ofNat 32 (16 + 4) = 20#32 from rfl,
          WordsAt, hadd4 dst 20, show BitVec.ofNat 32 (20 + 4) = 24#32 from rfl,
          WordsAt, hadd4 dst 24, show BitVec.ofNat 32 (24 + 4) = 28#32 from rfl, h1w]
        simp only [Std.ExtHashMap.sep_assoc]
      rw [h47']
      simp only [Rlo, Std.ExtHashMap.sep_assoc] at hdm11 ⊢
      have hre : ∀ (a7 a6 a5 a4 Lo Kn X : Mem 32 → Prop),
          (a7 ⋆ (a6 ⋆ (a5 ⋆ (a4 ⋆ (Lo ⋆ (Kn ⋆ X)))))) =
          (Lo ⋆ (a4 ⋆ (a5 ⋆ (a6 ⋆ (a7 ⋆ (Kn ⋆ X)))))) := by
        intro a7 a6 a5 a4 Lo Kn X
        rw [Std.ExtHashMap.sep_comm_l a5 a4,
            Std.ExtHashMap.sep_comm_l a6 a4, Std.ExtHashMap.sep_comm_l a6 a5,
            Std.ExtHashMap.sep_comm_l a7 a4, Std.ExtHashMap.sep_comm_l a7 a5,
            Std.ExtHashMap.sep_comm_l a7 a6,
            Std.ExtHashMap.sep_comm_l a7 Lo, Std.ExtHashMap.sep_comm_l a6 Lo,
            Std.ExtHashMap.sep_comm_l a5 Lo, Std.ExtHashMap.sep_comm_l a4 Lo]
      rwa [hre] at hdm11
    refine byteStepCT_bne_step (tgtOff := 0x55e) hfdBne (by decide +kernel) (by decide +kernel)
      (fun hNe => ?_) (fun hEq => ?_)
    · have hne : cnt ≠ 1 := by
        intro h1; subst h1; apply hNe; rw [hs1112, RegFile.get_x0]
      refine .done _ ⟨⟨by simp [hne], hdmF, ha012, hsp12, hra12, hs012, hs112', ht012, hs1112⟩, ?_⟩
      simp [c1SgFoldPassLeak, hne, BitVec.zero_add, List.append_assoc]
    · have h1 : cnt = 1 := by
        rw [hs1112, RegFile.get_x0] at hEq
        have := congrArg BitVec.toNat hEq; simp at this; omega
      subst h1
      refine .done _ ⟨⟨rfl, hdmF, ha012, hsp12, hra12, hs012, hs112', ht012, hs1112⟩, ?_⟩
      simp [c1SgFoldPassLeak, BitVec.zero_add, List.append_assoc]

/-- **Core 1 `sg_update_de_n` (`0x0518..0x05fa`)**: 100% pure SafeGCD mod-`n` update. -/
theorem c1_sg_update_de_n_io
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {dst dPtr ePtr u v sp retAddr : BitVec 32}
    {old ds es : List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 0x518)
    (hOld : old.length = 8) (hD : ds.length = 8) (hE : es.length = 8)
    (ha0 : ks₀.data.regs.get .a0 = dst) (ha1 : ks₀.data.regs.get .a1 = dPtr)
    (ha2 : ks₀.data.regs.get .a2 = ePtr) (hs0 : ks₀.data.regs.get .s0 = u)
    (hs1 : ks₀.data.regs.get .s1 = v) (hsp : ks₀.data.regs.get .sp = sp)
    (hra : ks₀.data.regs.get .ra = retAddr) (halRet : retAddr.getLsbD 0 = false)
    (halDst : isAligned .W32 dst = true) (halD : isAligned .W32 dPtr = true)
    (halE : isAligned .W32 ePtr = true)
    (hmem : (WordsAt dst old ⋆ WordsAt dPtr ds ⋆ WordsAt ePtr es ⋆
      WordsAt c1ConstKN4Addr constKN4Words ⋆ R) ks₀.data.dmem) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c1SgUpdateDeNPcs.length →
        CoreIoExec 1 c₀ sh₀ clks c' sh' [] c1SgUpdateDeNPcs) ∧
      BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
      (WordsAt dst (sgUpdateDeNWords u v ds es) ⋆ WordsAt dPtr ds ⋆ WordsAt ePtr es ⋆
        WordsAt c1ConstKN4Addr constKN4Words ⋆ R) ks'.data.dmem ∧
      ks'.data.regs.get .a0 = dst ∧ ks'.data.regs.get .sp = sp ∧
      ks'.data.regs.get .s0 = u ∧ ks'.data.regs.get .s1 = v ∧
      sh'.fifos = sh₀.fifos ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 1 ks₀.data.dmem sh₀ sh' := by
  obtain ⟨hcPro, _, _, hcLi2, _, _, _, _, _, _, _, _, _, _, _, _, hfdRet, _, _, hPure⟩ :=
    c1_sgN_checks
  obtain ⟨c', sh', ks', hE, hrel', ⟨hpc', hmem', ha0', hsp', hs0', hs1'⟩, hdom', hoff', hfif'⟩ :=
    step_pure_ev (L := c1SgUpdateDeNLeak dst dPtr ePtr retAddr) (pcs := c1SgUpdateDeNPcs)
      (P := fun ks => ks.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
        (WordsAt dst (sgUpdateDeNWords u v ds es) ⋆ WordsAt dPtr ds ⋆ WordsAt ePtr es ⋆
          WordsAt c1ConstKN4Addr constKN4Words ⋆ R) ks.data.dmem ∧
        ks.data.regs.get .a0 = dst ∧ ks.data.regs.get .sp = sp ∧
        ks.data.regs.get .s0 = u ∧ ks.data.regs.get .s1 = v)
      hrel₀ hlocal₀ (fetchPcs_c1SgUpdateDeNLeak dst dPtr ePtr retAddr) hPure (by
        rcases hks0 : ks₀ with ⟨⟨rf0, dm0, csrs0⟩, pc0⟩
        rw [hks0] at hpc₀ ha0 ha1 ha2 hs0 hs1 hsp hra hmem
        dsimp only at hpc₀ ha0 ha1 ha2 hs0 hs1 hsp hra hmem
        subst hpc₀
        have hPro : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 0x520 ∧ st.ms.data.dmem = dm0 ∧
              st.ms.data.regs.get .a0 = dst ∧ st.ms.data.regs.get .sp = sp ∧
              st.ms.data.regs.get .ra = retAddr ∧ st.ms.data.regs.get .s0 = u ∧
              st.ms.data.regs.get .s1 = v ∧ st.ms.data.regs.get .a1 = dPtr ∧
              st.ms.data.regs.get .a2 = ePtr ∧ st.ms.data.regs.get .t2 = dst ∧
              st.ms.data.regs.get .t0 = 0#32 ∧ st.ms.data.regs.get .t1 = 8#32 ∧
              st.leak = [.fetch 0x518#32 2, .fetch 0x51a#32 4, .fetch 0x51e#32 2])
            ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0#32 0x518⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcPro (by
            refine sl_addi (v := 0#32) (by rw [RegFile.get_x0]; rfl) fun r1 hr1 => ?_
            refine sl_addi (v := dst) (by
              simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ha0]; exact BitVec.add_zero _)
              fun r2 hr2 => ?_
            refine sl_addi (v := 8#32) (by rw [RegFile.get_x0]; rfl) fun r3 hr3 => ?_
            refine ⟨by congr 1, rfl,
              by simp only [hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ha0],
              by simp only [hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hsp],
              by simp only [hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hra],
              by simp only [hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hs0],
              by simp only [hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hs1],
              by simp only [hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ha1],
              by simp only [hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ha2],
              by simp only [hr3, hr2, rf_get_set, reduceCtorEq, ↓reduceIte],
              by simp only [hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
              by simp only [hr3, rf_get_set, reduceCtorEq, ↓reduceIte],
              by simp [BitVec.zero_add]⟩)
        refine eventually_trans _ _ _ _ hPro fun st0 ⟨hp0, hdm0, ha00, hsp0, hra0, hs00, hs10,
            ha10, ha20, ht20, ht00, ht10, hl0⟩ => ?_
        rcases st0 with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr0⟩
        dsimp only at hp0 hdm0 ha00 hsp0 hra0 hs00 hs10 ha10 ha20 ht20 ht00 ht10 hl0
        rw [hp0, hdm0, hl0]
        refine eventually_trans _ _ _ _ (byteStepCT_leak_prefix _
          (c1_sg_mac_loop_ev (csrs := csrs1) (R := WordsAt c1ConstKN4Addr constKN4Words ⋆ R) 8
            (by omega) hOld hD hE ha10 ha20 ht20 hs00 hs10 ht00 ht10 halDst halD halE
            (by simpa only [Std.ExtHashMap.sep_assoc] using hmem)))
          fun st1 ⟨tr1', htr1', ⟨hp1, hdm1, ha01, hsp1, hra1, hs01, hs11, ht01⟩, hl1⟩ => ?_
        rcases st1 with ⟨⟨⟨rf2, dm2, csrs2⟩, pc2⟩, tr1⟩
        dsimp only at htr1' hp1 hdm1 ha01 hsp1 hra1 hs01 hs11 ht01 hl1
        rw [hp1, htr1', hl1]
        have hLi2 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
            (fun st => (st.ms.pc = pcAt 0#32 0x55e ∧ st.ms.data.dmem = dm2 ∧
              st.ms.data.regs.get .a0 = dst ∧ st.ms.data.regs.get .sp = sp ∧
              st.ms.data.regs.get .ra = retAddr ∧ st.ms.data.regs.get .s0 = u ∧
              st.ms.data.regs.get .s1 = v ∧ st.ms.data.regs.get .t0 = (sgMac8 u v ds es).2 ∧
              st.ms.data.regs.get .s11 = 2#32) ∧ st.leak = [.fetch 0x55c#32 2])
            ⟨⟨⟨rf2, dm2, csrs2⟩, pcAt 0#32 0x55c⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcLi2 (by
            refine sl_addi (v := 2#32) (by rw [RegFile.get_x0]; rfl) fun r' hr' => ?_
            refine ⟨⟨by congr 1, rfl,
              by simp only [hr', rf_get_set, reduceCtorEq, ↓reduceIte, ha01, ha00],
              by simp only [hr', rf_get_set, reduceCtorEq, ↓reduceIte, hsp1, hsp0],
              by simp only [hr', rf_get_set, reduceCtorEq, ↓reduceIte, hra1, hra0],
              by simp only [hr', rf_get_set, reduceCtorEq, ↓reduceIte, hs01],
              by simp only [hr', rf_get_set, reduceCtorEq, ↓reduceIte, hs11],
              by simp only [hr', rf_get_set, reduceCtorEq, ↓reduceIte, ht01]; rfl,
              by simp only [hr', rf_get_set, reduceCtorEq, ↓reduceIte]⟩,
              by simp [BitVec.zero_add]⟩)
        refine eventually_trans _ _ _ _ (byteStepCT_leak_prefix _ hLi2)
          fun st2 ⟨tr2', htr2', ⟨hp2, hdm2, ha02, hsp2, hra2, hs02, hs12, ht02, hs112⟩, hl2⟩ => ?_
        rcases st2 with ⟨⟨⟨rf3, dm3, csrs3⟩, pc3⟩, tr2⟩
        dsimp only at htr2' hp2 hdm2 ha02 hsp2 hra2 hs02 hs12 ht02 hs112 hl2
        rw [hp2, hdm2, htr2', hl2]
        have hmLen : (sgMac8 u v ds es).1.length = 8 := by
          unfold sgMac8; match ds, hD, es, hE with
          | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl
        have hdmMac : (WordsAt dst (sgMac8 u v ds es).1 ⋆ WordsAt c1ConstKN4Addr constKN4Words ⋆
            (WordsAt dPtr ds ⋆ WordsAt ePtr es ⋆ R)) dm2 := by
          simp only [Std.ExtHashMap.sep_assoc] at hdm1 ⊢
          rw [Std.ExtHashMap.sep_comm_l (WordsAt ePtr es) (WordsAt c1ConstKN4Addr constKN4Words),
              Std.ExtHashMap.sep_comm_l (WordsAt dPtr ds)
                (WordsAt c1ConstKN4Addr constKN4Words)] at hdm1
          exact hdm1
        refine eventually_trans _ _ _ _ (byteStepCT_leak_prefix _
          (c1_sg_fold_pass_ev (csrs := csrs3) (cnt := 2) (by
            omega) hmLen ha02 ht02 hs112 halDst hdmMac))
          fun st3 ⟨tr3', htr3', ⟨hp3, hdm3, ha03, hsp3, hra3, hs03, hs13, ht03, hs113⟩, hl3⟩ => ?_
        rcases st3 with ⟨⟨⟨rf4, dm4, csrs4⟩, pc4⟩, tr3⟩
        dsimp only at htr3' hp3 hdm3 ha03 hsp3 hra3 hs03 hs13 ht03 hs113 hl3
        rw [hp3, htr3', hl3]
        refine eventually_trans _ _ _ _ (byteStepCT_leak_prefix _
          (c1_sg_fold_pass_ev (csrs := csrs4) (cnt := 1) (by
            omega) (by
            unfold sgFoldNPass; rfl) ha03 ht03 hs113
            halDst hdm3))
          fun st4 ⟨tr4', htr4', ⟨hp4, hdm4, ha04, hsp4, hra4, hs04, hs14, _, _⟩, hl4⟩ => ?_
        rcases st4 with ⟨⟨⟨rf5, dm5, csrs5⟩, pc5⟩, tr4⟩
        dsimp only at htr4' hp4 hdm4 ha04 hsp4 hra4 hs04 hs14 hl4
        rw [hp4, htr4', hl4]
        have hdmOut : (WordsAt dst (sgUpdateDeNWords u v ds es) ⋆ WordsAt dPtr ds ⋆
          WordsAt ePtr es ⋆
            WordsAt c1ConstKN4Addr constKN4Words ⋆ R) dm5 := by
          unfold sgUpdateDeNWords
          simp only [Std.ExtHashMap.sep_assoc] at hdm4 ⊢
          rw [Std.ExtHashMap.sep_comm_l (WordsAt c1ConstKN4Addr constKN4Words) (WordsAt dPtr ds),
              Std.ExtHashMap.sep_comm_l (WordsAt c1ConstKN4Addr constKN4Words)
                (WordsAt ePtr es)] at hdm4
          exact hdm4
        refine byteStepCT_jr_done (linkReg := .ra) (linkVal := retAddr) hfdRet
          (hra4.trans (hra3.trans hra2)) halRet
          ⟨⟨rfl, hdmOut, ha04, hsp4.trans (hsp3.trans hsp2), hs04.trans (hs03.trans hs02),
            hs14.trans (hs13.trans hs12)⟩, by
            simp [c1SgUpdateDeNLeak, BitVec.zero_add, List.append_assoc]⟩)
  exact ⟨c', sh', ks', hE, hrel', hpc', hmem', ha0', hsp', hs0', hs1', hfif', hdom', hoff'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C1
