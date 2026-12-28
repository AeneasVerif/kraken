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
# Core 0 (`p256_4core_c0`) SafeGCD Mod-`p` Update (`Ecdsa4Bio.Core0SgUpdate`)

Verifies Core 0's 100% pure SafeGCD mod-`p` update routine `sg_update_de_p` (`0x0554..0x0624`)
over `CoreIoExec` + `BioKrakenRelScratch` with exact secret-independent `LeakTrace` and PC trace,
linked to `Core01SgMath.sgUpdateDePWords` / `evalWords32_sgUpdateDePWords`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C0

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

def c0SgMacOffs : List Nat :=
  [0x55c, 0x55e, 0x560, 0x564, 0x568, 0x56c, 0x570, 0x572, 0x574, 0x578, 0x57a, 0x57c,
   0x580, 0x584, 0x586, 0x588, 0x58a, 0x58c, 0x590, 0x592, 0x594]

def c0SgAddqOffs : List Nat :=
  [0x5dc, 0x5e0, 0x5e2, 0x5e4, 0x5e8, 0x5ec, 0x5ee, 0x5f2, 0x5f4, 0x5f6, 0x5f8, 0x5fa]

def c0SgProp2Offs : List Nat :=
  [0x5fc, 0x600, 0x602, 0x604, 0x608, 0x60c, 0x60e, 0x612, 0x614, 0x616, 0x61a, 0x61e,
   0x620, 0x622]

def c0SgFoldPassOffs : List Nat :=
  [0x59a, 0x59e, 0x5a2, 0x5a6, 0x5a8, 0x5aa, 0x5ae, 0x5b2, 0x5b4, 0x5b8] ++ c0SgProp2Offs ++
  [0x5bc] ++ c0SgAddqOffs ++
  [0x5c0] ++ c0SgProp2Offs ++
  [0x5c4] ++ c0SgAddqOffs ++
  [0x5c8, 0x5ca, 0x5cc] ++ c0SgAddqOffs ++
  [0x5d0, 0x5d2, 0x5d4]

/-- Exact secret-independent PC trace of `sg_update_de_p` (`0x554..0x624`). -/
def c0SgUpdateDePPcs : List (BitVec 32) :=
  ([0x554, 0x556, 0x558] ++ (List.replicate 8 c0SgMacOffs).flatten ++ [0x598] ++
   (List.replicate 2 c0SgFoldPassOffs).flatten ++ [0x5d8]).map (BitVec.ofNat 32)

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

private theorem c0_leak_prefix {img : ByteArray} {base : BitVec 32}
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

private theorem c0_rf_get_set (rf : RegFile 32) (rd r : Reg) (v : BitVec 32) :
    (rf.set rd v).get r = if r = rd then (if rd = .x0 then 0#32 else v) else rf.get r := by
  by_cases h : r = rd
  · subst h
    by_cases h0 : r = .x0
    · subst h0; simp only [↓reduceIte, RegFile.get_x0]
    · simp only [↓reduceIte, h0, RegFile.get_set_same _ h0]
  · simp only [h, ↓reduceIte, RegFile.get_set_of_ne _ (Ne.symm h)]

private theorem bv32_ofNat_add (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]

private theorem hadd4 (a : BitVec 32) (k : Nat) :
    a + BitVec.ofNat 32 k + 4#32 = a + BitVec.ofNat 32 (k + 4) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem aligned4_add4 {a : BitVec 32} (h : isAligned .W32 a = true) :
    isAligned .W32 (a + 4#32) = true := by
  unfold isAligned at h ⊢; wnf_omega

private theorem sep3_reord (a b c A B C X : Mem 32 → Prop) :
    (A ⋆ (B ⋆ (C ⋆ (a ⋆ (b ⋆ (c ⋆ X)))))) = ((a ⋆ A) ⋆ ((b ⋆ B) ⋆ ((c ⋆ C) ⋆ X))) := by
  simp only [Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm_l C a, Std.ExtHashMap.sep_comm_l B a, Std.ExtHashMap.sep_comm_l A a,
      Std.ExtHashMap.sep_comm_l C b, Std.ExtHashMap.sep_comm_l B b, Std.ExtHashMap.sep_comm_l C c]

private theorem sep3_nil (a b c N1 N2 N3 X : Mem 32 → Prop) :
    (a ⋆ (b ⋆ (c ⋆ (N1 ⋆ (N2 ⋆ (N3 ⋆ X)))))) = ((a ⋆ N1) ⋆ ((b ⋆ N2) ⋆ ((c ⋆ N3) ⋆ X))) := by
  simp only [Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm_l c N1, Std.ExtHashMap.sep_comm_l b N1,
      Std.ExtHashMap.sep_comm_l c N2]

private def c0SgMacIterLeak (dstA dA eA : BitVec 32) (taken : Bool) : LeakTrace 32 :=
  [.fetch 0x55c#32 2, .load dA .W32, .fetch 0x55e#32 2, .load eA .W32,
   .fetch 0x560#32 4, .fetch 0x564#32 4, .fetch 0x568#32 4, .fetch 0x56c#32 4,
   .fetch 0x570#32 2, .fetch 0x572#32 2, .fetch 0x574#32 4, .fetch 0x578#32 2,
   .fetch 0x57a#32 2, .fetch 0x57c#32 4, .fetch 0x580#32 4, .fetch 0x584#32 2,
   .fetch 0x586#32 2, .fetch 0x588#32 2, .fetch 0x58a#32 2,
   .fetch 0x58c#32 4, .store dstA .W32,
   .fetch 0x590#32 2, .fetch 0x592#32 2, .fetch 0x594#32 4, .branch taken]

private def c0SgMacLoopLeak : Nat → BitVec 32 → BitVec 32 → BitVec 32 → LeakTrace 32
  | 0, _, _, _ => []
  | k + 1, dstA, dA, eA =>
    c0SgMacIterLeak dstA dA eA (decide (k ≠ 0)) ++
      c0SgMacLoopLeak k (dstA + 4#32) (dA + 4#32) (eA + 4#32)

private def c0SgAddqLeak (ptr retA : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x5dc#32 4, .fetch 0x5e0#32 2, .load ptr .W32, .fetch 0x5e2#32 2,
   .fetch 0x5e4#32 4, .fetch 0x5e8#32 4, .fetch 0x5ec#32 2, .fetch 0x5ee#32 4,
   .fetch 0x5f2#32 2, .fetch 0x5f4#32 2, .fetch 0x5f6#32 2, .store ptr .W32,
   .fetch 0x5f8#32 2, .fetch 0x5fa#32 2, .jalr retA]

private def c0SgProp2Leak (ptr retA : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x5fc#32 4, .fetch 0x600#32 2, .load ptr .W32, .fetch 0x602#32 2,
   .fetch 0x604#32 4, .fetch 0x608#32 4, .fetch 0x60c#32 2, .store ptr .W32,
   .fetch 0x60e#32 4, .fetch 0x612#32 2, .load (ptr + 4#32) .W32, .fetch 0x614#32 2,
   .fetch 0x616#32 4, .fetch 0x61a#32 4, .fetch 0x61e#32 2, .store (ptr + 4#32) .W32,
   .fetch 0x620#32 2, .fetch 0x622#32 2, .jalr retA]

private def c0SgFoldPassLeak (dst : BitVec 32) (taken : Bool) : LeakTrace 32 :=
  [.fetch 0x59a#32 4, .fetch 0x59e#32 4, .fetch 0x5a2#32 4,
   .fetch 0x5a6#32 2, .load dst .W32, .fetch 0x5a8#32 2, .fetch 0x5aa#32 4,
   .fetch 0x5ae#32 4, .fetch 0x5b2#32 2, .store dst .W32,
   .fetch 0x5b4#32 4, .fetch 0x5b8#32 4, .jump] ++
  c0SgProp2Leak (dst + 4#32) 0x5bc#32 ++
  [.fetch 0x5bc#32 4, .jump] ++ c0SgAddqLeak (dst + 12#32) 0x5c0#32 ++
  [.fetch 0x5c0#32 4, .jump] ++ c0SgProp2Leak (dst + 16#32) 0x5c4#32 ++
  [.fetch 0x5c4#32 4, .jump] ++ c0SgAddqLeak (dst + 24#32) 0x5c8#32 ++
  [.fetch 0x5c8#32 2, .fetch 0x5ca#32 2, .fetch 0x5cc#32 4, .jump] ++
  c0SgAddqLeak (dst + 28#32) 0x5d0#32 ++
  [.fetch 0x5d0#32 2, .fetch 0x5d2#32 2, .fetch 0x5d4#32 4, .branch taken]

private def c0SgUpdateDePLeak (dst dPtr ePtr retAddr : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x554#32 2, .fetch 0x556#32 2, .fetch 0x558#32 4] ++
  c0SgMacLoopLeak 8 dst dPtr ePtr ++
  [.fetch 0x598#32 2] ++
  c0SgFoldPassLeak dst true ++
  c0SgFoldPassLeak dst false ++
  [.fetch 0x5d8#32 2, .jalr retAddr]

private theorem fetchPcs_c0SgMacLoop (k : Nat) (dst d e : BitVec 32) :
    fetchPcsOfLeak (c0SgMacLoopLeak k dst d e) =
      (List.replicate k c0SgMacOffs).flatten.map (BitVec.ofNat 32) := by
  induction k generalizing dst d e with
  | zero => rfl
  | succ k ih =>
    simp only [c0SgMacLoopLeak, fetchPcsOfLeak_append, ih, List.replicate_succ, List.flatten_cons,
      List.map_append]
    congr 1

private theorem fetchPcs_c0SgFoldPass (dst : BitVec 32) (taken : Bool) :
    fetchPcsOfLeak (c0SgFoldPassLeak dst taken) = c0SgFoldPassOffs.map (BitVec.ofNat 32) := by
  simp [c0SgFoldPassLeak, c0SgProp2Leak, c0SgAddqLeak, c0SgFoldPassOffs,
    c0SgProp2Offs, c0SgAddqOffs, fetchPcsOfLeak]

private theorem fetchPcs_c0SgUpdateDeP (dst dPtr ePtr retAddr : BitVec 32) :
    fetchPcsOfLeak (c0SgUpdateDePLeak dst dPtr ePtr retAddr) = c0SgUpdateDePPcs := by
  simp only [c0SgUpdateDePLeak, c0SgUpdateDePPcs, fetchPcsOfLeak_append,
    fetchPcs_c0SgMacLoop, fetchPcs_c0SgFoldPass, List.map_append]
  simp [fetchPcsOfLeak, List.append_assoc]

/-! ## 1. Static Decode & Purity Certificates for `sg_update_de_p` (`0x554..0x624`) -/

private def c0SgPureOffs : List Nat :=
  [0x554, 0x556, 0x558, 0x598, 0x59a, 0x59e, 0x5a2, 0x5a6, 0x5a8, 0x5aa, 0x5ae, 0x5b2, 0x5b4,
   0x5b8, 0x5bc, 0x5c0, 0x5c4, 0x5c8, 0x5ca, 0x5cc, 0x5d0, 0x5d2, 0x5d4, 0x5d8] ++
  c0SgMacOffs ++ c0SgAddqOffs ++ c0SgProp2Offs

private theorem c0_sg_checks :
    checkStraightLineBlock Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x554)
      [(2, ⟨.ADDI .t0 .x0 (.int64 0)⟩), (2, ⟨.ADDI .t1 .x0 (.int64 8)⟩),
       (4, ⟨.ADDI .t2 .a0 (.int64 0)⟩)] = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x55c)
      [(2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩), (2, ⟨.LW .a4 ⟨.a2, .int64 0⟩⟩),
       (4, ⟨.MUL .a5 .s0 .a3⟩), (4, ⟨.MULHSU .gp .s0 .a3⟩),
       (4, ⟨.MUL .a3 .s1 .a4⟩), (4, ⟨.MULHSU .tp .s1 .a4⟩),
       (2, ⟨.ADD .a5 .a5 .a3⟩), (2, ⟨.ADDI .a1 .a1 (.int64 4)⟩),
       (4, ⟨.SLTU .a3 .a5 .a3⟩), (2, ⟨.ADD .a5 .a5 .t0⟩),
       (2, ⟨.ADDI .a2 .a2 (.int64 4)⟩), (4, ⟨.SLTU .a4 .a5 .t0⟩),
       (4, ⟨.SRAI .t0 .t0 31⟩), (2, ⟨.ADD .gp .gp .tp⟩),
       (2, ⟨.ADD .t0 .t0 .gp⟩), (2, ⟨.ADD .t0 .t0 .a3⟩),
       (2, ⟨.ADD .t0 .t0 .a4⟩), (4, ⟨.SW .a5 ⟨.t2, .int64 0⟩⟩),
       (2, ⟨.ADDI .t2 .t2 (.int64 4)⟩), (2, ⟨.ADDI .t1 .t1 (.int64 (-1))⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x594) =
      some (4, ⟨.BNE .t1 .x0 (.int64 (-56))⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x598)
      [(2, ⟨.ADDI .s11 .x0 (.int64 2)⟩)] = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x59a)
      [(4, ⟨.SRAI .gp .t0 31⟩), (4, ⟨.SUB .a5 .x0 .t0⟩),
       (4, ⟨.SRAI .tp .a5 31⟩), (2, ⟨.LW .a3 ⟨.a0, .int64 0⟩⟩),
       (2, ⟨.ADD .a3 .a3 .t0⟩), (4, ⟨.SLTU .a4 .a3 .t0⟩),
       (4, ⟨.ADD .t1 .gp .a4⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 0⟩⟩),
       (4, ⟨.ADDI .a1 .a0 (.int64 4)⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x5b8) =
      some (4, ⟨.JAL .s10 (.int64 68)⟩) ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x5bc) =
      some (4, ⟨.JAL .s10 (.int64 32)⟩) ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x5c0) =
      some (4, ⟨.JAL .s10 (.int64 60)⟩) ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x5c4) =
      some (4, ⟨.JAL .s10 (.int64 24)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x5c8)
      [(2, ⟨.ADD .a5 .x0 .t0⟩), (2, ⟨.ADD .tp .x0 .gp⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x5cc) =
      some (4, ⟨.JAL .s10 (.int64 16)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x5d0)
      [(2, ⟨.ADD .t0 .x0 .t1⟩), (2, ⟨.ADDI .s11 .s11 (.int64 (-1))⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x5d4) =
      some (4, ⟨.BNE .s11 .x0 (.int64 (-58))⟩) ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x5d8) =
      some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x5dc)
      [(4, ⟨.SRAI .t2 .t1 31⟩), (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩),
       (2, ⟨.ADD .a3 .a3 .t1⟩), (4, ⟨.SLTU .a4 .a3 .t1⟩),
       (4, ⟨.ADD .t1 .t2 .a4⟩), (2, ⟨.ADD .a3 .a3 .a5⟩),
       (4, ⟨.SLTU .a4 .a3 .a5⟩), (2, ⟨.ADD .t1 .t1 .tp⟩),
       (2, ⟨.ADD .t1 .t1 .a4⟩), (2, ⟨.SW .a3 ⟨.a1, .int64 0⟩⟩),
       (2, ⟨.ADDI .a1 .a1 (.int64 4)⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x5fa) =
      some (2, ⟨.JALR .x0 .s10 (.int64 0)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x5fc)
      [(4, ⟨.SRAI .t2 .t1 31⟩), (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩),
       (2, ⟨.ADD .a3 .a3 .t1⟩), (4, ⟨.SLTU .a4 .a3 .t1⟩),
       (4, ⟨.ADD .t1 .t2 .a4⟩), (2, ⟨.SW .a3 ⟨.a1, .int64 0⟩⟩),
       (4, ⟨.SRAI .t2 .t1 31⟩), (2, ⟨.LW .a3 ⟨.a1, .int64 4⟩⟩),
       (2, ⟨.ADD .a3 .a3 .t1⟩), (4, ⟨.SLTU .a4 .a3 .t1⟩),
       (4, ⟨.ADD .t1 .t2 .a4⟩), (2, ⟨.SW .a3 ⟨.a1, .int64 4⟩⟩),
       (2, ⟨.ADDI .a1 .a1 (.int64 8)⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x622) =
      some (2, ⟨.JALR .x0 .s10 (.int64 0)⟩) ∧
    (c0SgPureOffs.map (BitVec.ofNat 32)).all (checkPurePcAt (c01TextWords 0) 0#32) = true :=
  ⟨c01_sl_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   by decide +kernel⟩

private theorem c0_sg_pure_chk :
    c0SgUpdateDePPcs.all (checkPurePcAt (c01TextWords 0) 0#32) = true := by
  have hall := List.all_eq_true.mp c0_sg_checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hmem : ∀ o, o ∈ [0x554, 0x556, 0x558] ++ (List.replicate 8 c0SgMacOffs).flatten ++ [0x598] ++
      (List.replicate 2 c0SgFoldPassOffs).flatten ++ [0x5d8] → o ∈ c0SgPureOffs := by
    intro o ho
    simp only [List.mem_append, List.mem_flatten, List.mem_replicate] at ho
    have hHead : ∀ x ∈ [0x554, 0x556, 0x558, 0x598, 0x59a, 0x59e, 0x5a2, 0x5a6, 0x5a8, 0x5aa,
        0x5ae, 0x5b2, 0x5b4, 0x5b8, 0x5bc, 0x5c0, 0x5c4, 0x5c8, 0x5ca, 0x5cc, 0x5d0, 0x5d2,
        0x5d4, 0x5d8], x ∈ c0SgPureOffs := fun x hx => by
      simp only [c0SgPureOffs, List.mem_append]; left; left; left; exact hx
    have hMac : ∀ x ∈ c0SgMacOffs, x ∈ c0SgPureOffs := fun x hx => by
      simp only [c0SgPureOffs, List.mem_append]; left; left; right; exact hx
    have hAdd : ∀ x ∈ c0SgAddqOffs, x ∈ c0SgPureOffs := fun x hx => by
      simp only [c0SgPureOffs, List.mem_append]; left; right; exact hx
    have hProp : ∀ x ∈ c0SgProp2Offs, x ∈ c0SgPureOffs := fun x hx => by
      simp only [c0SgPureOffs, List.mem_append]; right; exact hx
    rcases ho with ((((h | ⟨_, ⟨_, rfl⟩, h⟩) | h) | ⟨_, ⟨_, rfl⟩, h⟩) | h)
    · exact hHead o (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; grind)
    · exact hMac o h
    · exact hHead o (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; grind)
    · simp only [c0SgFoldPassOffs, List.mem_append] at h
      rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · exact hHead o (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; grind)
      · exact hProp o h
      · exact hHead o (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; grind)
      · exact hAdd o h
      · exact hHead o (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; grind)
      · exact hProp o h
      · exact hHead o (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; grind)
      · exact hAdd o h
      · exact hHead o (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; grind)
      · exact hAdd o h
      · exact hHead o (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; grind)
    · exact hHead o (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; grind)
  rw [List.all_eq_true]; intro pc hpc
  rcases List.mem_map.mp hpc with ⟨o, ho, rfl⟩
  exact hall (BitVec.ofNat 32 o) (List.mem_map.mpr ⟨o, hmem o ho, rfl⟩)

/-! ## 2. Sub-Routine Lemmas: `.Lsdp_mac`, `.Lsdp_addq`, `.Lsdp_prop2`, Fold Pass -/

private theorem c0_sg_mac_step {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {dstA dA eA u v carry oldW dW eW : BitVec 32} {cnt : Nat} {R : Mem 32 → Prop}
    (hcnt : 0 < cnt ∧ cnt ≤ 8)
    (ha1 : rf.get .a1 = dA) (ha2 : rf.get .a2 = eA) (ht2 : rf.get .t2 = dstA)
    (hs0 : rf.get .s0 = u) (hs1 : rf.get .s1 = v)
    (ht0 : rf.get .t0 = carry) (ht1 : rf.get .t1 = BitVec.ofNat 32 cnt)
    (halDst : isAligned .W32 dstA = true) (halD : isAligned .W32 dA = true)
    (halE : isAligned .W32 eA = true)
    (hmem : (Eq ((UInt32.ofBitVec oldW).At dstA) ⋆ Eq ((UInt32.ofBitVec dW).At dA) ⋆
      Eq ((UInt32.ofBitVec eW).At eA) ⋆ R) dm) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 0) 0#32)
      (fun st =>
        (st.ms.pc = pcAt 0#32 (if cnt = 1 then 0x598 else 0x55c) ∧
         (Eq ((UInt32.ofBitVec (sgMacLimb u v dW eW carry).1).At dstA) ⋆
          Eq ((UInt32.ofBitVec dW).At dA) ⋆ Eq ((UInt32.ofBitVec eW).At eA) ⋆ R)
            st.ms.data.dmem ∧
         st.ms.data.regs.get .a0 = rf.get .a0 ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
         st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = u ∧
         st.ms.data.regs.get .s1 = v ∧
         st.ms.data.regs.get .a1 = dA + 4#32 ∧ st.ms.data.regs.get .a2 = eA + 4#32 ∧
         st.ms.data.regs.get .t2 = dstA + 4#32 ∧
         st.ms.data.regs.get .t0 = (sgMacLimb u v dW eW carry).2 ∧
         st.ms.data.regs.get .t1 = BitVec.ofNat 32 (cnt - 1)) ∧
        st.leak = c0SgMacIterLeak dstA dA eA (decide (cnt ≠ 1)))
      ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x55c⟩, []⟩ := by
  obtain ⟨_, hcBody, hfdBne, _⟩ := c0_sg_checks
  have hmemD : (Eq ((UInt32.ofBitVec dW).At dA) ⋆
      (Eq ((UInt32.ofBitVec oldW).At dstA) ⋆ Eq ((UInt32.ofBitVec eW).At eA) ⋆ R)) dm := by
    simp only [Std.ExtHashMap.sep_assoc] at hmem ⊢
    rwa [Std.ExtHashMap.sep_comm_l] at hmem
  have hmemE : (Eq ((UInt32.ofBitVec eW).At eA) ⋆
      (Eq ((UInt32.ofBitVec oldW).At dstA) ⋆ Eq ((UInt32.ofBitVec dW).At dA) ⋆ R)) dm := by
    simp only [Std.ExtHashMap.sep_assoc] at hmem ⊢
    rw [Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec dW).At dA)) (Eq
      ((UInt32.ofBitVec eW).At eA)),
        Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec oldW).At dstA)) (Eq
          ((UInt32.ofBitVec eW).At eA))] at hmem
    exact hmem
  have hmemDst : (Eq ((UInt32.ofBitVec oldW).At dstA) ⋆
      (Eq ((UInt32.ofBitVec dW).At dA) ⋆ Eq ((UInt32.ofBitVec eW).At eA) ⋆ R)) dm := by
    simpa only [Std.ExtHashMap.sep_assoc] using hmem
  have hcntSub : BitVec.ofNat 32 cnt + (-1#32) = BitVec.ofNat 32 (cnt - 1) := by
    have h8 : cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4 ∨ cnt = 5 ∨ cnt = 6 ∨ cnt = 7 ∨ cnt = 8 := by
      omega
    rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hBody : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 0) 0#32)
      (fun st =>
        st.ms.pc = pcAt 0#32 0x594 ∧
        (Eq ((UInt32.ofBitVec (sgMacLimb u v dW eW carry).1).At dstA) ⋆
          Eq ((UInt32.ofBitVec dW).At dA) ⋆ Eq ((UInt32.ofBitVec eW).At eA) ⋆ R) st.ms.data.dmem ∧
        st.ms.data.regs.get .a0 = rf.get .a0 ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
        st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = u ∧
        st.ms.data.regs.get .s1 = v ∧
        st.ms.data.regs.get .a1 = dA + 4#32 ∧ st.ms.data.regs.get .a2 = eA + 4#32 ∧
        st.ms.data.regs.get .t2 = dstA + 4#32 ∧
        st.ms.data.regs.get .t0 = (sgMacLimb u v dW eW carry).2 ∧
        st.ms.data.regs.get .t1 = BitVec.ofNat 32 (cnt - 1) ∧
        st.leak = (c0SgMacIterLeak dstA dA eA true).take 23)
      ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x55c⟩, []⟩ :=
    straightLineBlock_sound (cfg := Config.rv32imc) hcBody (by
      refine sl_lw (a := dA) (by rw [ha1]; exact BitVec.add_zero _) hmemD halD fun r1 hr1 => ?_
      refine sl_lw (a := eA) (by
        simp only [hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte,
        ha2]; exact BitVec.add_zero _)
        hmemE halE fun r2 hr2 => ?_
      refine sl_mul (v := u * dW) (by
        simp only [hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, hs0]) fun r3 hr3 => ?_
      refine sl_mulhsu (v := rvMulhsu u dW) (by
        simp only [hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, hs0]) fun r4 hr4 => ?_
      refine sl_mul (v := v * eW) (by
        simp only [hr4, hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte,
          hs1]) fun r5 hr5 => ?_
      refine sl_mulhsu (v := rvMulhsu v eW) (by
        simp only [hr5, hr4, hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte,
          hs1]) fun r6 hr6 => ?_
      let s1 := u * dW + v * eW
      refine sl_add (v := s1) (by
        simp only [hr6, hr5, hr4, hr3, c0_rf_get_set, reduceCtorEq,
          ↓reduceIte]; rfl) fun r7 hr7 => ?_
      refine sl_addi (v := dA + 4#32) (by
        simp only [hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte,
          ha1]; rfl)
        fun r8 hr8 => ?_
      let c1 : BitVec 32 := if s1.ult (v * eW) then 1#32 else 0#32
      refine sl_sltu (v := c1) (by
        simp only [hr8, hr7, hr6, hr5, c0_rf_get_set, reduceCtorEq,
          ↓reduceIte]; rfl) fun r9 hr9 => ?_
      let out := s1 + carry
      refine sl_add (v := out) (by
        simp only [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq,
          ↓reduceIte, ht0]; rfl)
        fun r10 hr10 => ?_
      refine sl_addi (v := eA + 4#32) (by
        simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq,
          ↓reduceIte, ha2]; rfl)
        fun r11 hr11 => ?_
      let c2 : BitVec 32 := if out.ult carry then 1#32 else 0#32
      refine sl_sltu (v := c2) (by
        simp only [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte, ht0]; rfl)
        fun r12 hr12 => ?_
      refine sl_srai (v := carry.sshiftRight 31) (by
        decide) (by
        simp only [hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte, ht0])
        fun r13 hr13 => ?_
      refine sl_add (v := rvMulhsu u dW + rvMulhsu v eW) (by
        simp only [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte])
        fun r14 hr14 => ?_
      refine sl_add (v := carry.sshiftRight 31 + (rvMulhsu u dW + rvMulhsu v eW)) (by
        simp only [hr14, hr13, c0_rf_get_set, reduceCtorEq, ↓reduceIte]) fun r15 hr15 => ?_
      refine sl_add (v := (carry.sshiftRight 31 + (rvMulhsu u dW + rvMulhsu v eW)) + c1) (by
        simp only [hr15, hr14, hr13, hr12, hr11, hr10, hr9, c0_rf_get_set, reduceCtorEq,
          ↓reduceIte])
        fun r16 hr16 => ?_
      refine sl_add (v := ((carry.sshiftRight 31 + (rvMulhsu u dW + rvMulhsu v eW)) + c1) + c2) (by
        simp only [hr16, hr15, hr14, hr13, hr12, c0_rf_get_set, reduceCtorEq,
          ↓reduceIte]) fun r17 hr17 => ?_
      refine sl_sw (a := dstA) (val := out)
        (by simp only [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5,
          hr4, hr3, hr2, hr1,
              c0_rf_get_set, reduceCtorEq, ↓reduceIte, ht2]; exact BitVec.add_zero _)
        (by simp only [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, c0_rf_get_set, reduceCtorEq,
          ↓reduceIte])
        hmemDst halDst fun dm1 hdm1 => ?_
      refine sl_addi (v := dstA + 4#32)
        (by simp only [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5,
          hr4, hr3, hr2, hr1,
              c0_rf_get_set, reduceCtorEq, ↓reduceIte, ht2]; rfl) fun r18 hr18 => ?_
      refine sl_addi (v := BitVec.ofNat 32 (cnt - 1))
        (by simp only [hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6,
          hr5, hr4, hr3, hr2, hr1,
              c0_rf_get_set, reduceCtorEq, ↓reduceIte, ht1]; exact hcntSub) fun r19 hr19 => ?_
      refine ⟨by congr 1, by simpa only [sgMacLimb, Std.ExtHashMap.sep_assoc] using hdm1,
        by simp only [hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7,
          hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7,
          hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7,
          hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7,
          hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, hs0],
        by simp only [hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7,
          hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, hs1],
        by simp only [hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8,
          c0_rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr19, hr18, hr17, hr16, hr15, hr14, hr13, hr12, hr11, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte],
        by simp only [hr19, hr18, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr19, hr18, hr17, c0_rf_get_set, reduceCtorEq, ↓reduceIte]; rfl,
        by simp only [hr19, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp [c0SgMacIterLeak, BitVec.zero_add, List.take]⟩)
  refine eventually_trans _ _ _ _ hBody fun st ⟨hp, hdm, ha0', hsp', hra', hs0', hs1', ha1', ha2',
      ht2', ht0', ht1', hl⟩ => ?_
  rcases st with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
  dsimp only at hp hdm ha0' hsp' hra' hs0' hs1' ha1' ha2' ht2' ht0' ht1' hl
  rw [hp, hl]
  refine byteStepCT_bne_step (tgtOff := 0x55c) hfdBne (by decide +kernel) (by decide +kernel)
    (fun hNe => ?_) (fun hEq => ?_)
  · have hne : cnt ≠ 1 := by
      intro h1; subst h1; apply hNe; rw [ht1', RegFile.get_x0]
    refine .done _ ⟨⟨by simp [hne], hdm, ha0', hsp', hra', hs0', hs1', ha1', ha2', ht2', ht0',
      ht1'⟩, ?_⟩
    simp [c0SgMacIterLeak, hne, BitVec.zero_add]
  · have h1 : cnt = 1 := by
      rw [ht1', RegFile.get_x0] at hEq
      have h := congrArg BitVec.toNat hEq
      simp only [BitVec.toNat_ofNat] at h; omega
    refine .done _ ⟨⟨by simp [h1], hdm, ha0', hsp', hra', hs0', hs1', ha1', ha2', ht2', ht0',
      ht1'⟩, ?_⟩
    simp [c0SgMacIterLeak, h1, BitVec.zero_add]

private theorem c0_sg_mac_loop_ev (k : Nat) (hk : 0 < k ∧ k ≤ 8)
    {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {dstA dA eA u v carry : BitVec 32} {olds ds es : List (BitVec 32)} {R : Mem 32 → Prop}
    (ho : olds.length = k) (hd : ds.length = k) (he : es.length = k)
    (ha1 : rf.get .a1 = dA) (ha2 : rf.get .a2 = eA) (ht2 : rf.get .t2 = dstA)
    (hs0 : rf.get .s0 = u) (hs1 : rf.get .s1 = v)
    (ht0 : rf.get .t0 = carry) (ht1 : rf.get .t1 = BitVec.ofNat 32 k)
    (halDst : isAligned .W32 dstA = true) (halD : isAligned .W32 dA = true)
    (halE : isAligned .W32 eA = true)
    (hmem : (WordsAt dstA olds ⋆ WordsAt dA ds ⋆ WordsAt eA es ⋆ R) dm) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 0) 0#32)
      (fun st =>
        (st.ms.pc = pcAt 0#32 0x598 ∧
         (WordsAt dstA (sgMacGo u v ds es carry).1 ⋆ WordsAt dA ds ⋆ WordsAt eA es ⋆ R)
            st.ms.data.dmem ∧
         st.ms.data.regs.get .a0 = rf.get .a0 ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
         st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = u ∧
         st.ms.data.regs.get .s1 = v ∧
         st.ms.data.regs.get .t0 = (sgMacGo u v ds es carry).2) ∧
        st.leak = c0SgMacLoopLeak k dstA dA eA)
      ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x55c⟩, []⟩ := by
  induction k generalizing rf dm csrs dstA dA eA carry olds ds es R with
  | zero => omega
  | succ k ih =>
    rcases olds with _ | ⟨old0, olds⟩; · cases ho
    rcases ds with _ | ⟨d0, ds⟩; · cases hd
    rcases es with _ | ⟨e0, es⟩; · cases he
    simp only [List.length_cons, Nat.succ.injEq] at ho hd he
    let R' : Mem 32 → Prop := WordsAt (dstA + 4#32) olds ⋆ WordsAt (dA + 4#32) ds ⋆
      WordsAt (eA + 4#32) es ⋆ R
    have hmem1 : (Eq ((UInt32.ofBitVec old0).At dstA) ⋆ Eq ((UInt32.ofBitVec d0).At dA) ⋆
        Eq ((UInt32.ofBitVec e0).At eA) ⋆ R') dm := by
      simp only [WordsAt, R', Std.ExtHashMap.sep_assoc] at hmem ⊢
      rw [Std.ExtHashMap.sep_comm_l (WordsAt (dstA + 4#32) olds) (Eq ((UInt32.ofBitVec d0).At dA)),
          Std.ExtHashMap.sep_comm_l (WordsAt (dA + 4#32) ds) (Eq ((UInt32.ofBitVec e0).At eA)),
          Std.ExtHashMap.sep_comm_l (WordsAt (dstA +
            4#32) olds) (Eq ((UInt32.ofBitVec e0).At eA))] at hmem
      exact hmem
    refine eventually_trans _ _ _ _
      (c0_sg_mac_step (csrs := csrs) hk ha1 ha2 ht2 hs0 hs1 ht0 ht1 halDst halD halE hmem1)
      fun st1 ⟨⟨hp1, hdm1, ha01, hsp1, hra1, hs01, hs11, ha11, ha21, ht21, ht01, ht11⟩, hl1⟩ => ?_
    rcases st1 with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
    dsimp only at hp1 hdm1 ha01 hsp1 hra1 hs01 hs11 ha11 ha21 ht21 ht01 ht11 hl1
    cases k with
    | zero =>
      cases olds with
      | cons _ _ => cases ho
      | nil =>
        cases ds with
        | cons _ _ => cases hd
        | nil =>
          cases es with
          | cons _ _ => cases he
          | nil =>
            have hdmF : (WordsAt dstA (sgMacGo u v [d0] [e0] carry).1 ⋆ WordsAt dA [d0] ⋆
                WordsAt eA [e0] ⋆ R) dm1 := by
              have hgoal : (WordsAt dstA (sgMacGo u v [d0] [e0] carry).1 ⋆ WordsAt dA [d0] ⋆
                  WordsAt eA [e0] ⋆ R) =
                  ((Eq ((UInt32.ofBitVec (sgMacLimb u v d0 e0 carry).1).At dstA) ⋆
                    WordsAt (dstA + 4#32) []) ⋆
                   ((Eq ((UInt32.ofBitVec d0).At dA) ⋆ WordsAt (dA + 4#32) []) ⋆
                    ((Eq ((UInt32.ofBitVec e0).At eA) ⋆ WordsAt (eA + 4#32) []) ⋆ R))) := by
                simp only [sgMacGo, WordsAt, Std.ExtHashMap.sep_assoc]
              rw [hgoal, ← sep3_nil]
              simpa only [R', Std.ExtHashMap.sep_assoc] using hdm1
            refine .done _ ⟨⟨by simpa using hp1, hdmF, ha01, hsp1, hra1, hs01, hs11, ht01⟩, ?_⟩
            simp [c0SgMacLoopLeak, hl1]
    | succ k' =>
      have hp1' : pc1 = pcAt 0#32 0x55c := by simpa using hp1
      rw [hp1', hl1]
      let R2 : Mem 32 → Prop := Eq ((UInt32.ofBitVec (sgMacLimb u v d0 e0 carry).1).At dstA) ⋆
        Eq ((UInt32.ofBitVec d0).At dA) ⋆ Eq ((UInt32.ofBitVec e0).At eA) ⋆ R
      have hmem2 : (WordsAt (dstA + 4#32) olds ⋆ WordsAt (dA + 4#32) ds ⋆
          WordsAt (eA + 4#32) es ⋆ R2) dm1 := by
        simp only [R', R2, Std.ExtHashMap.sep_assoc] at hdm1 ⊢
        rw [Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec e0).At eA)) (WordsAt (dstA +
          4#32) olds),
            Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec d0).At dA)) (WordsAt (dstA +
              4#32) olds),
            Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec
              (sgMacLimb u v d0 e0 carry).1).At dstA)) (WordsAt (dstA + 4#32) olds),
            Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec e0).At eA)) (WordsAt (dA + 4#32) ds),
            Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec d0).At dA)) (WordsAt (dA + 4#32) ds),
            Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec
              (sgMacLimb u v d0 e0 carry).1).At dstA)) (WordsAt (dA + 4#32) ds),
            Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec e0).At eA)) (WordsAt (eA + 4#32) es),
            Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec d0).At dA)) (WordsAt (eA + 4#32) es),
            Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec
              (sgMacLimb u v d0 e0 carry).1).At dstA)) (WordsAt (eA + 4#32) es)] at hdm1
        exact hdm1
      have hRec := ih (csrs := csrs1) (R := R2) (by omega) ho hd he ha11 ha21 ht21 hs01 hs11 ht01
        (by simpa using ht11) (aligned4_add4 halDst) (aligned4_add4 halD) (aligned4_add4 halE) hmem2
      refine eventually_trans _ _ _ _ (c0_leak_prefix _ hRec)
        fun st2 ⟨tr2', htr2', ⟨hp2, hdm2, ha02, hsp2, hra2, hs02, hs12, ht02⟩, hl2⟩ => ?_
      have hdmF : (WordsAt dstA (sgMacGo u v (d0 :: ds) (e0 :: es) carry).1 ⋆
          WordsAt dA (d0 :: ds) ⋆ WordsAt eA (e0 :: es) ⋆ R) st2.ms.data.dmem := by
        have hgoal : (WordsAt dstA (sgMacGo u v (d0 :: ds) (e0 :: es) carry).1 ⋆
            WordsAt dA (d0 :: ds) ⋆ WordsAt eA (e0 :: es) ⋆ R) =
            ((Eq ((UInt32.ofBitVec (sgMacLimb u v d0 e0 carry).1).At dstA) ⋆
                WordsAt (dstA + 4#32) (sgMacGo u v ds es (sgMacLimb u v d0 e0 carry).2).1) ⋆
             ((Eq ((UInt32.ofBitVec d0).At dA) ⋆ WordsAt (dA + 4#32) ds) ⋆
              ((Eq ((UInt32.ofBitVec e0).At eA) ⋆ WordsAt (eA + 4#32) es) ⋆ R))) := by
          simp only [sgMacGo, WordsAt, Std.ExtHashMap.sep_assoc]
        rw [hgoal, ← sep3_reord]
        simpa only [R2, Std.ExtHashMap.sep_assoc] using hdm2
      exact .done _ ⟨⟨hp2, hdmF, ha02.trans ha01, hsp2.trans hsp1, hra2.trans hra1, hs02, hs12,
        ht02⟩, by
          dsimp only at hl2; rw [htr2', hl2]
          have hdec : decide (k' + 1 + 1 ≠ 1) = decide (k' + 1 ≠ 0) := by simp
          simp only [c0SgMacLoopLeak, hdec]⟩

/-- `.Lsdp_addq` (`0x5dc..0x5fc`, returns via `jr s10`). -/
private theorem c0_sg_addq_ev {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {ptr c q w retA : BitVec 32} {R : Mem 32 → Prop}
    (ha1 : rf.get .a1 = ptr) (ht1 : rf.get .t1 = c)
    (ha5 : rf.get .a5 = q) (htp : rf.get .tp = q.sshiftRight 31)
    (hs10 : rf.get .s10 = retA) (halRet : retA.getLsbD 0 = false)
    (hal : isAligned .W32 ptr = true)
    (hmem : (Eq ((UInt32.ofBitVec w).At ptr) ⋆ R) dm) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 0) 0#32)
      (fun st =>
        (st.ms.pc = Int64.ofBitVec (retA.zeroExtend 64) ∧
         (Eq ((UInt32.ofBitVec (sgAddQ1 w c q).1).At ptr) ⋆ R) st.ms.data.dmem ∧
         st.ms.data.regs.get .a0 = rf.get .a0 ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
         st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = rf.get .s0 ∧
         st.ms.data.regs.get .s1 = rf.get .s1 ∧ st.ms.data.regs.get .s11 = rf.get .s11 ∧
         st.ms.data.regs.get .t0 = rf.get .t0 ∧ st.ms.data.regs.get .gp = rf.get .gp ∧
         st.ms.data.regs.get .a5 = q ∧ st.ms.data.regs.get .tp = q.sshiftRight 31 ∧
         st.ms.data.regs.get .a1 = ptr + 4#32 ∧
         st.ms.data.regs.get .t1 = (sgAddQ1 w c q).2) ∧
        st.leak = c0SgAddqLeak ptr retA)
      ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x5dc⟩, []⟩ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hcAddq, hfdJr, _⟩ := c0_sg_checks
  let w1 := w + c
  let cy1 : BitVec 32 := if w1.ult c then 1#32 else 0#32
  let c1 := c.sshiftRight 31 + cy1
  let w2 := w1 + q
  let cy2 : BitVec 32 := if w2.ult q then 1#32 else 0#32
  let c2 := (c1 + q.sshiftRight 31) + cy2
  have hBody : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 0) 0#32)
      (fun st =>
        st.ms.pc = pcAt 0#32 0x5fa ∧
        (Eq ((UInt32.ofBitVec (sgAddQ1 w c q).1).At ptr) ⋆ R) st.ms.data.dmem ∧
        st.ms.data.regs.get .a0 = rf.get .a0 ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
        st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = rf.get .s0 ∧
        st.ms.data.regs.get .s1 = rf.get .s1 ∧ st.ms.data.regs.get .s11 = rf.get .s11 ∧
        st.ms.data.regs.get .t0 = rf.get .t0 ∧ st.ms.data.regs.get .gp = rf.get .gp ∧
        st.ms.data.regs.get .a5 = q ∧ st.ms.data.regs.get .tp = q.sshiftRight 31 ∧
        st.ms.data.regs.get .s10 = retA ∧
        st.ms.data.regs.get .a1 = ptr + 4#32 ∧ st.ms.data.regs.get .t1 = (sgAddQ1 w c q).2 ∧
        st.leak = (c0SgAddqLeak ptr retA).take 13)
      ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x5dc⟩, []⟩ :=
    straightLineBlock_sound (cfg := Config.rv32imc) hcAddq (by
      refine sl_srai (v := c.sshiftRight 31) (by decide) (by rw [ht1]) fun r1 hr1 => ?_
      refine sl_lw (a := ptr) (by
        simp only [hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte,
        ha1]; simp)
        hmem hal fun r2 hr2 => ?_
      refine sl_add (v := w1) (by
        simp only [hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, ht1]; rfl) fun r3 hr3 => ?_
      refine sl_sltu (v := cy1) (by
        simp only [hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte,
          ht1]; rfl) fun r4 hr4 => ?_
      refine sl_add (v := c1) (by
        simp only [hr4, hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq,
          ↓reduceIte]; rfl) fun r5 hr5 => ?_
      refine sl_add (v := w2) (by
        simp only [hr5, hr4, hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte,
          ha5]; rfl) fun r6 hr6 => ?_
      refine sl_sltu (v := cy2) (by
        simp only [hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte,
          ha5]; rfl) fun r7 hr7 => ?_
      refine sl_add (v := c1 + q.sshiftRight 31) (by
        simp only [hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, htp])
        fun r8 hr8 => ?_
      refine sl_add (v := c2) (by
        simp only [hr8, hr7, c0_rf_get_set, reduceCtorEq, ↓reduceIte]; rfl) fun r9 hr9 => ?_
      refine sl_sw (a := ptr) (val := w2)
        (by
          simp only [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq,
          ↓reduceIte, ha1]; simp)
        (by simp only [hr9, hr8, hr7, hr6, c0_rf_get_set, reduceCtorEq, ↓reduceIte])
        hmem hal fun dm1 hdm1 => ?_
      refine sl_addi (v := ptr + 4#32)
        (by
          simp only [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq,
          ↓reduceIte, ha1]; rfl)
        fun r10 hr10 => ?_
      refine ⟨by congr 1, hdm1,
        by simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte],
        by simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte],
        by simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte],
        by simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte],
        by simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte],
        by simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte],
        by simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte],
        by simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte],
        by simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte, ha5],
        by simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte, htp],
        by simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte, hs10],
        by simp only [hr10, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr10, hr9, c0_rf_get_set, reduceCtorEq, ↓reduceIte]; rfl,
        by simp [c0SgAddqLeak, BitVec.zero_add, List.take]⟩)
  refine eventually_trans _ _ _ _ hBody fun st ⟨hp, hdm, ha0', hsp', hra', hs0', hs1', hs11',
      ht0', hgp', ha5', htp', hs10', ha1', ht1', hl⟩ => ?_
  rcases st with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
  dsimp only at hp hdm ha0' hsp' hra' hs0' hs1' hs11' ht0' hgp' ha5' htp' hs10' ha1' ht1' hl
  rw [hp, hl]
  refine byteStepCT_jr_done (linkReg := .s10) (linkVal := retA) hfdJr hs10' halRet
    ⟨⟨rfl, hdm, ha0', hsp', hra', hs0', hs1', hs11', ht0', hgp', ha5', htp', ha1', ht1'⟩,
      by simp [c0SgAddqLeak, BitVec.zero_add]⟩

/-- `.Lsdp_prop2` (`0x5fc..0x624`, 2× `sgProp1`, returns via `jr s10`). -/
private theorem c0_sg_prop2_ev {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {ptr c w0 w1 retA : BitVec 32} {R : Mem 32 → Prop}
    (ha1 : rf.get .a1 = ptr) (ht1 : rf.get .t1 = c)
    (hs10 : rf.get .s10 = retA) (halRet : retA.getLsbD 0 = false)
    (hal0 : isAligned .W32 ptr = true)
    (hmem : (Eq ((UInt32.ofBitVec w0).At ptr) ⋆ Eq ((UInt32.ofBitVec w1).At (ptr + 4#32)) ⋆ R) dm) :
    let r0 := sgProp1 w0 c
    let r1 := sgProp1 w1 r0.2
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 0) 0#32)
      (fun st =>
        (st.ms.pc = Int64.ofBitVec (retA.zeroExtend 64) ∧
         (Eq ((UInt32.ofBitVec r0.1).At ptr) ⋆ Eq ((UInt32.ofBitVec r1.1).At (ptr + 4#32)) ⋆ R)
            st.ms.data.dmem ∧
         st.ms.data.regs.get .a0 = rf.get .a0 ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
         st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = rf.get .s0 ∧
         st.ms.data.regs.get .s1 = rf.get .s1 ∧ st.ms.data.regs.get .s11 = rf.get .s11 ∧
         st.ms.data.regs.get .t0 = rf.get .t0 ∧ st.ms.data.regs.get .gp = rf.get .gp ∧
         st.ms.data.regs.get .a5 = rf.get .a5 ∧ st.ms.data.regs.get .tp = rf.get .tp ∧
         st.ms.data.regs.get .a1 = ptr + 8#32 ∧ st.ms.data.regs.get .t1 = r1.2) ∧
        st.leak = c0SgProp2Leak ptr retA)
      ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x5fc⟩, []⟩ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcProp2, hfdJr, _⟩ := c0_sg_checks
  have hal1 : isAligned .W32 (ptr + 4#32) = true := aligned4_add4 hal0
  let o0 := w0 + c
  let cy0 : BitVec 32 := if o0.ult c then 1#32 else 0#32
  let c0 := c.sshiftRight 31 + cy0
  let o1 := w1 + c0
  let cy1 : BitVec 32 := if o1.ult c0 then 1#32 else 0#32
  let c1 := c0.sshiftRight 31 + cy1
  have hmem0 : (Eq ((UInt32.ofBitVec w0).At ptr) ⋆
      (Eq ((UInt32.ofBitVec w1).At (ptr + 4#32)) ⋆ R)) dm := by
    simpa only [Std.ExtHashMap.sep_assoc] using hmem
  have hBody : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 0) 0#32)
      (fun st =>
        st.ms.pc = pcAt 0#32 0x622 ∧
        (Eq ((UInt32.ofBitVec o0).At ptr) ⋆ Eq ((UInt32.ofBitVec o1).At (ptr + 4#32)) ⋆ R)
          st.ms.data.dmem ∧
        st.ms.data.regs.get .a0 = rf.get .a0 ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
        st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = rf.get .s0 ∧
        st.ms.data.regs.get .s1 = rf.get .s1 ∧ st.ms.data.regs.get .s11 = rf.get .s11 ∧
        st.ms.data.regs.get .t0 = rf.get .t0 ∧ st.ms.data.regs.get .gp = rf.get .gp ∧
        st.ms.data.regs.get .a5 = rf.get .a5 ∧ st.ms.data.regs.get .tp = rf.get .tp ∧
        st.ms.data.regs.get .s10 = retA ∧
        st.ms.data.regs.get .a1 = ptr + 8#32 ∧ st.ms.data.regs.get .t1 = c1 ∧
        st.leak = (c0SgProp2Leak ptr retA).take 17)
      ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x5fc⟩, []⟩ :=
    straightLineBlock_sound (cfg := Config.rv32imc) hcProp2 (by
      refine sl_srai (v := c.sshiftRight 31) (by decide) (by rw [ht1]) fun r1 hr1 => ?_
      refine sl_lw (a := ptr) (by
        simp only [hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte,
        ha1]; simp)
        hmem0 hal0 fun r2 hr2 => ?_
      refine sl_add (v := o0) (by
        simp only [hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, ht1]; rfl) fun r3 hr3 => ?_
      refine sl_sltu (v := cy0) (by
        simp only [hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte,
          ht1]; rfl) fun r4 hr4 => ?_
      refine sl_add (v := c0) (by
        simp only [hr4, hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq,
          ↓reduceIte]; rfl) fun r5 hr5 => ?_
      refine sl_sw (a := ptr) (val := o0)
        (by simp only [hr5, hr4, hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, ha1]; simp)
        (by simp only [hr5, hr4, hr3, c0_rf_get_set, reduceCtorEq, ↓reduceIte])
        hmem0 hal0 fun dm1 hdm1 => ?_
      have hdm1' : (Eq ((UInt32.ofBitVec w1).At (ptr + 4#32)) ⋆
          (Eq ((UInt32.ofBitVec o0).At ptr) ⋆ R)) dm1 := by
        rwa [Std.ExtHashMap.sep_comm_l] at hdm1
      refine sl_srai (v := c0.sshiftRight 31) (by decide) (by
        simp only [hr5, c0_rf_get_set, reduceCtorEq, ↓reduceIte]) fun r6 hr6 => ?_
      refine sl_lw (a := ptr + 4#32)
        (by
          simp only [hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte,
          ha1]; rfl)
        hdm1' hal1 fun r7 hr7 => ?_
      refine sl_add (v := o1) (by
        simp only [hr7, hr6, hr5, c0_rf_get_set, reduceCtorEq, ↓reduceIte]; rfl) fun r8 hr8 => ?_
      refine sl_sltu (v := cy1) (by
        simp only [hr8, hr7, hr6, hr5, c0_rf_get_set, reduceCtorEq,
          ↓reduceIte]; rfl) fun r9 hr9 => ?_
      refine sl_add (v := c1) (by
        simp only [hr9, hr8, hr7, hr6, c0_rf_get_set, reduceCtorEq,
          ↓reduceIte]; rfl) fun r10 hr10 => ?_
      refine sl_sw (a := ptr + 4#32) (val := o1)
        (by
          simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte, ha1]; rfl)
        (by simp only [hr10, hr9, hr8, c0_rf_get_set, reduceCtorEq, ↓reduceIte])
        hdm1' hal1 fun dm2 hdm2 => ?_
      refine sl_addi (v := ptr + 8#32)
        (by
          simp only [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte, ha1]; rfl)
        fun r11 hr11 => ?_
      have hdm2' : (Eq ((UInt32.ofBitVec o0).At ptr) ⋆
          Eq ((UInt32.ofBitVec o1).At (ptr + 4#32)) ⋆ R) dm2 := by
        simp only [Std.ExtHashMap.sep_assoc]
        rwa [Std.ExtHashMap.sep_comm_l] at hdm2
      refine ⟨by congr 1, hdm2',
        by simp only [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte],
        by simp only [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte],
        by simp only [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte],
        by simp only [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte],
        by simp only [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte],
        by simp only [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte],
        by simp only [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte],
        by simp only [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte],
        by simp only [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte],
        by simp only [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte],
        by simp only [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0_rf_get_set,
          reduceCtorEq, ↓reduceIte, hs10],
        by simp only [hr11, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp only [hr11, hr10, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
        by simp [c0SgProp2Leak, BitVec.zero_add, List.take]⟩)
  refine eventually_trans _ _ _ _ hBody fun st ⟨hp, hdm, ha0', hsp', hra', hs0', hs1', hs11',
      ht0', hgp', ha5', htp', hs10', ha1', ht1', hl⟩ => ?_
  rcases st with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
  dsimp only at hp hdm ha0' hsp' hra' hs0' hs1' hs11' ht0' hgp' ha5' htp' hs10' ha1' ht1' hl
  rw [hp, hl]
  refine byteStepCT_jr_done (linkReg := .s10) (linkVal := retA) hfdJr hs10' halRet
    ⟨⟨rfl, hdm, ha0', hsp', hra', hs0', hs1', hs11', ht0', hgp', ha5', htp', ha1', ht1'⟩,
      by simp [c0SgProp2Leak, BitVec.zero_add]⟩

private theorem wordsAt_8_eq (dst w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    WordsAt dst [w0, w1, w2, w3, w4, w5, w6, w7] =
      (Eq ((UInt32.ofBitVec w0).At dst) ⋆
       Eq ((UInt32.ofBitVec w1).At (dst + 4#32)) ⋆
       Eq ((UInt32.ofBitVec w2).At (dst + 8#32)) ⋆
       Eq ((UInt32.ofBitVec w3).At (dst + 12#32)) ⋆
       Eq ((UInt32.ofBitVec w4).At (dst + 16#32)) ⋆
       Eq ((UInt32.ofBitVec w5).At (dst + 20#32)) ⋆
       Eq ((UInt32.ofBitVec w6).At (dst + 24#32)) ⋆
       Eq ((UInt32.ofBitVec w7).At (dst + 28#32))) := by
  have h1w : WordsAt (dst + 28#32) [w7] = Eq ((UInt32.ofBitVec w7).At (dst + 28#32)) := by
    rw [wordsAt_eq_words32ToBytes _ _ (by simp)]
    simp only [words32ToBytes, List.append_nil, u32ToLEBytes_eq_toBytes]; rfl
  rw [WordsAt, WordsAt, hadd4 dst 4, show BitVec.ofNat 32 (4 + 4) = 8#32 from rfl,
    WordsAt, hadd4 dst 8, show BitVec.ofNat 32 (8 + 4) = 12#32 from rfl,
    WordsAt, hadd4 dst 12, show BitVec.ofNat 32 (12 + 4) = 16#32 from rfl,
    WordsAt, hadd4 dst 16, show BitVec.ofNat 32 (16 + 4) = 20#32 from rfl,
    WordsAt, hadd4 dst 20, show BitVec.ofNat 32 (20 + 4) = 24#32 from rfl,
    WordsAt, hadd4 dst 24, show BitVec.ofNat 32 (24 + 4) = 28#32 from rfl, h1w]
  simp only [Std.ExtHashMap.sep_assoc]

/-- One full pass of `FAST_SG_DE_P` fold (`0x59a..0x5d8`). -/
private theorem c0_sg_fold_pass_ev {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {dst q : BitVec 32} {ws : List (BitVec 32)} {cnt : Nat} {R : Mem 32 → Prop}
    (hcnt : 0 < cnt ∧ cnt ≤ 2) (hws : ws.length = 8)
    (ha0 : rf.get .a0 = dst) (ht0 : rf.get .t0 = q)
    (hs11 : rf.get .s11 = BitVec.ofNat 32 cnt) (halDst : isAligned .W32 dst = true)
    (hmem : (WordsAt dst ws ⋆ R) dm) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 0) 0#32)
      (fun st =>
        (st.ms.pc = pcAt 0#32 (if cnt = 1 then 0x5d8 else 0x59a) ∧
         (WordsAt dst (sgFoldPPass ws q).1 ⋆ R) st.ms.data.dmem ∧
         st.ms.data.regs.get .a0 = dst ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
         st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = rf.get .s0 ∧
         st.ms.data.regs.get .s1 = rf.get .s1 ∧
         st.ms.data.regs.get .t0 = (sgFoldPPass ws q).2 ∧
         st.ms.data.regs.get .s11 = BitVec.ofNat 32 (cnt - 1)) ∧
        st.leak = c0SgFoldPassLeak dst (decide (cnt ≠ 1)))
      ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x59a⟩, []⟩ := by
  obtain ⟨_, _, _, _, hcHead, hfdP1, hfdA1, hfdP2, hfdA2, hcQpos, hfdA3, hcTail, hfdBne, _⟩ :=
    c0_sg_checks
  match ws, hws with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
    have halD : ∀ k : Nat, isAligned .W32 (dst + BitVec.ofNat 32 (4 * k)) = true := fun k => by
      induction k with
      | zero => simpa using halDst
      | succ k ih =>
        have : dst + BitVec.ofNat 32 (4 * (k + 1)) = dst + BitVec.ofNat 32 (4 * k) + 4#32 := by
          rw [hadd4]; congr 1
        rw [this]; exact aligned4_add4 ih
    let r0 := sgProp1 w0 q
    let r1 := sgProp1 w1 r0.2
    let r2 := sgProp1 w2 r1.2
    let r3 := sgAddQ1 w3 r2.2 (-q)
    let r4 := sgProp1 w4 r3.2
    let r5 := sgProp1 w5 r4.2
    let r6 := sgAddQ1 w6 r5.2 (-q)
    let r7 := sgAddQ1 w7 r6.2 q
    rw [wordsAt_8_eq] at hmem
    have hmem0 : (Eq ((UInt32.ofBitVec w0).At dst) ⋆
        (Eq ((UInt32.ofBitVec w1).At (dst + 4#32)) ⋆ Eq ((UInt32.ofBitVec w2).At (dst + 8#32)) ⋆
         Eq ((UInt32.ofBitVec w3).At (dst + 12#32)) ⋆ Eq ((UInt32.ofBitVec w4).At (dst + 16#32)) ⋆
         Eq ((UInt32.ofBitVec w5).At (dst + 20#32)) ⋆ Eq ((UInt32.ofBitVec w6).At (dst + 24#32)) ⋆
         Eq ((UInt32.ofBitVec w7).At (dst + 28#32)) ⋆ R)) dm := by
      simpa only [Std.ExtHashMap.sep_assoc] using hmem
    have hHead : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 0) 0#32)
        (fun st =>
          st.ms.pc = pcAt 0#32 0x5b8 ∧
          (Eq ((UInt32.ofBitVec r0.1).At dst) ⋆
           (Eq ((UInt32.ofBitVec w1).At (dst + 4#32)) ⋆ Eq ((UInt32.ofBitVec w2).At (dst + 8#32)) ⋆
            Eq ((UInt32.ofBitVec w3).At (dst + 12#32)) ⋆
              Eq ((UInt32.ofBitVec w4).At (dst + 16#32)) ⋆
            Eq ((UInt32.ofBitVec w5).At (dst + 20#32)) ⋆
              Eq ((UInt32.ofBitVec w6).At (dst + 24#32)) ⋆
            Eq ((UInt32.ofBitVec w7).At (dst + 28#32)) ⋆ R)) st.ms.data.dmem ∧
          st.ms.data.regs.get .a0 = dst ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
          st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = rf.get .s0 ∧
          st.ms.data.regs.get .s1 = rf.get .s1 ∧ st.ms.data.regs.get .s11 = BitVec.ofNat 32 cnt ∧
          st.ms.data.regs.get .t0 = q ∧ st.ms.data.regs.get .gp = q.sshiftRight 31 ∧
          st.ms.data.regs.get .a5 = -q ∧ st.ms.data.regs.get .tp = (-q).sshiftRight 31 ∧
          st.ms.data.regs.get .a1 = dst + 4#32 ∧ st.ms.data.regs.get .t1 = r0.2 ∧
          st.leak = [.fetch 0x59a#32 4, .fetch 0x59e#32 4, .fetch 0x5a2#32 4,
            .fetch 0x5a6#32 2, .load dst .W32, .fetch 0x5a8#32 2, .fetch 0x5aa#32 4,
            .fetch 0x5ae#32 4, .fetch 0x5b2#32 2, .store dst .W32, .fetch 0x5b4#32 4])
        ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x59a⟩, []⟩ :=
      straightLineBlock_sound (cfg := Config.rv32imc) hcHead (by
        refine sl_srai (v := q.sshiftRight 31) (by decide) (by rw [ht0]) fun r'1 hr'1 => ?_
        refine sl_sub (v := -q) (by
          rw [RegFile.get_x0, BitVec.zero_sub]
          simp only [hr'1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, ht0]) fun r'2 hr'2 => ?_
        refine sl_srai (v := (-q).sshiftRight 31) (by decide) (by
          simp only [hr'2, c0_rf_get_set, reduceCtorEq, ↓reduceIte]) fun r'3 hr'3 => ?_
        refine sl_lw (a := dst) (by
          simp only [hr'3, hr'2, hr'1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, ha0]; simp)
          hmem0 halDst fun r'4 hr'4 => ?_
        refine sl_add (v := w0 + q) (by
          simp only [hr'4, hr'3, hr'2, hr'1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, ht0])
          fun r'5 hr'5 => ?_
        refine sl_sltu (v := if (w0 + q).ult q then 1#32 else 0#32) (by
          simp only [hr'5, hr'4, hr'3, hr'2, hr'1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, ht0])
          fun r'6 hr'6 => ?_
        refine sl_add (v := r0.2) (by
          simp only [hr'6, hr'5, hr'4, hr'3, hr'2, hr'1, c0_rf_get_set, reduceCtorEq,
            ↓reduceIte]; rfl)
          fun r'7 hr'7 => ?_
        refine sl_sw (a := dst) (val := r0.1)
          (by
            simp only [hr'7, hr'6, hr'5, hr'4, hr'3, hr'2, hr'1, c0_rf_get_set, reduceCtorEq,
            ↓reduceIte, ha0]; simp)
          (by simp only [hr'7, hr'6, hr'5, c0_rf_get_set, reduceCtorEq, ↓reduceIte]; rfl)
          hmem0 halDst fun dm1 hdm1 => ?_
        refine sl_addi (v := dst + 4#32) (by
          simp only [hr'7, hr'6, hr'5, hr'4, hr'3, hr'2, hr'1, c0_rf_get_set, reduceCtorEq,
            ↓reduceIte, ha0]; rfl)
          fun r'8 hr'8 => ?_
        refine ⟨by congr 1, hdm1,
          by simp only [hr'8, hr'7, hr'6, hr'5, hr'4, hr'3, hr'2, hr'1, c0_rf_get_set,
            reduceCtorEq, ↓reduceIte, ha0],
          by simp only [hr'8, hr'7, hr'6, hr'5, hr'4, hr'3, hr'2, hr'1, c0_rf_get_set,
            reduceCtorEq, ↓reduceIte],
          by simp only [hr'8, hr'7, hr'6, hr'5, hr'4, hr'3, hr'2, hr'1, c0_rf_get_set,
            reduceCtorEq, ↓reduceIte],
          by simp only [hr'8, hr'7, hr'6, hr'5, hr'4, hr'3, hr'2, hr'1, c0_rf_get_set,
            reduceCtorEq, ↓reduceIte],
          by simp only [hr'8, hr'7, hr'6, hr'5, hr'4, hr'3, hr'2, hr'1, c0_rf_get_set,
            reduceCtorEq, ↓reduceIte],
          by simp only [hr'8, hr'7, hr'6, hr'5, hr'4, hr'3, hr'2, hr'1, c0_rf_get_set,
            reduceCtorEq, ↓reduceIte, hs11],
          by simp only [hr'8, hr'7, hr'6, hr'5, hr'4, hr'3, hr'2, hr'1, c0_rf_get_set,
            reduceCtorEq, ↓reduceIte, ht0],
          by simp only [hr'8, hr'7, hr'6, hr'5, hr'4, hr'3, hr'2, hr'1, c0_rf_get_set,
            reduceCtorEq, ↓reduceIte],
          by simp only [hr'8, hr'7, hr'6, hr'5, hr'4, hr'3, hr'2, c0_rf_get_set, reduceCtorEq,
            ↓reduceIte],
          by simp only [hr'8, hr'7, hr'6, hr'5, hr'4, hr'3, c0_rf_get_set, reduceCtorEq,
            ↓reduceIte],
          by simp only [hr'8, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp only [hr'8, hr'7, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp [BitVec.zero_add]⟩)
    refine eventually_trans _ _ _ _ hHead fun st1 ⟨hp1, hdm1, ha01, hsp1, hra1, hs01, hs11', hs111,
        ht01, hgp1, ha51, htp1, ha11, ht11, hl1⟩ => ?_
    rcases st1 with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
    dsimp only at hp1 hdm1 ha01 hsp1 hra1 hs01 hs11' hs111 ht01 hgp1 ha51 htp1 ha11 ht11 hl1
    rw [hp1, hl1]
    -- Call 1: jal s10, 0x5fc (prop2 on w1, w2)
    refine byteStepCT_jal_step (tgtOff := 0x5fc) hfdP1 (by decide +kernel) (by decide +kernel) ?_
    have hm12 : (Eq ((UInt32.ofBitVec w1).At (dst + 4#32)) ⋆
        Eq ((UInt32.ofBitVec w2).At (dst + 4#32 + 4#32)) ⋆
        (Eq ((UInt32.ofBitVec r0.1).At dst) ⋆ Eq ((UInt32.ofBitVec w3).At (dst + 12#32)) ⋆
         Eq ((UInt32.ofBitVec w4).At (dst + 16#32)) ⋆ Eq ((UInt32.ofBitVec w5).At (dst + 20#32)) ⋆
         Eq ((UInt32.ofBitVec w6).At (dst + 24#32)) ⋆ Eq ((UInt32.ofBitVec w7).At (dst + 28#32)) ⋆
           R)) dm1 := by
      rw [hadd4 dst 4, show BitVec.ofNat 32 (4 + 4) = 8#32 from rfl]
      simp only [Std.ExtHashMap.sep_assoc] at hdm1 ⊢
      rw [Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r0.1).At dst)) (Eq
        ((UInt32.ofBitVec w1).At (dst + 4#32))),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r0.1).At dst)) (Eq
            ((UInt32.ofBitVec w2).At (dst + 8#32)))] at hdm1
      exact hdm1
    refine eventually_trans _ _ _ _ (c0_leak_prefix _
      (c0_sg_prop2_ev (csrs := csrs1) (c := r0.2) (retA := 0x5bc#32)
        (by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte, ha11])
        (by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte, ht11])
        (by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte]; decide +kernel)
        (by decide +kernel) (halD 1) hm12))
      fun st2 ⟨tr2', htr2', ⟨hp2, hdm2, ha02, hsp2, hra2, hs02, hs12, hs112, ht02, hgp2, ha52,
        htp2, ha12, ht12⟩, hl2⟩ => ?_
    rcases st2 with ⟨⟨⟨rf2, dm2, csrs2⟩, pc2⟩, tr2⟩
    dsimp only at htr2' hp2 hdm2 ha02 hsp2 hra2 hs02 hs12 hs112 ht02 hgp2 ha52 htp2 ha12 ht12 hl2
    rw [show pc2 = pcAt 0#32 0x5bc by rw [hp2]; decide +kernel, htr2', hl2]
    have ha12' : rf2.get .a1 = dst + 12#32 := by
      rw [ha12, BitVec.add_assoc]; congr 1
    -- Call 2: jal s10, 0x5dc (addq -q on w3)
    refine byteStepCT_jal_step (tgtOff := 0x5dc) hfdA1 (by decide +kernel) (by decide +kernel) ?_
    have hm3 : (Eq ((UInt32.ofBitVec w3).At (dst + 12#32)) ⋆
        (Eq ((UInt32.ofBitVec r1.1).At (dst + 4#32)) ⋆ Eq ((UInt32.ofBitVec r2.1).At (dst + 8#32)) ⋆
         Eq ((UInt32.ofBitVec r0.1).At dst) ⋆ Eq ((UInt32.ofBitVec w4).At (dst + 16#32)) ⋆
         Eq ((UInt32.ofBitVec w5).At (dst + 20#32)) ⋆ Eq ((UInt32.ofBitVec w6).At (dst + 24#32)) ⋆
         Eq ((UInt32.ofBitVec w7).At (dst + 28#32)) ⋆ R)) dm2 := by
      rw [hadd4 dst 4, show BitVec.ofNat 32 (4 + 4) = 8#32 from rfl] at hdm2
      simp only [Std.ExtHashMap.sep_assoc] at hdm2 ⊢
      rw [Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r0.1).At dst)) (Eq
        ((UInt32.ofBitVec w3).At (dst + 12#32))),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r2.1).At (dst +
            8#32))) (Eq ((UInt32.ofBitVec w3).At (dst + 12#32))),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r1.1).At (dst +
            4#32))) (Eq ((UInt32.ofBitVec w3).At (dst + 12#32)))] at hdm2
      exact hdm2
    refine eventually_trans _ _ _ _ (c0_leak_prefix _
      (c0_sg_addq_ev (csrs := csrs2) (c := r2.2) (q := -q) (retA := 0x5c0#32)
        (by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte, ha12'])
        (by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte, ht12]; rfl)
        (by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte, ha52, ha51])
        (by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte, htp2, htp1])
        (by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte]; decide +kernel)
        (by decide +kernel) (halD 3) hm3))
      fun st3 ⟨tr3', htr3', ⟨hp3, hdm3, ha03, hsp3, hra3, hs03, hs13, hs113, ht03, hgp3, ha53,
        htp3, ha13, ht13⟩, hl3⟩ => ?_
    rcases st3 with ⟨⟨⟨rf3, dm3, csrs3⟩, pc3⟩, tr3⟩
    dsimp only at htr3' hp3 hdm3 ha03 hsp3 hra3 hs03 hs13 hs113 ht03 hgp3 ha53 htp3 ha13 ht13 hl3
    rw [show pc3 = pcAt 0#32 0x5c0 by rw [hp3]; decide +kernel, htr3', hl3]
    have ha13' : rf3.get .a1 = dst + 16#32 := by
      rw [ha13, hadd4 dst 12]
    -- Call 3: jal s10, 0x5fc (prop2 on w4, w5)
    refine byteStepCT_jal_step (tgtOff := 0x5fc) hfdP2 (by decide +kernel) (by decide +kernel) ?_
    have hm45 : (Eq ((UInt32.ofBitVec w4).At (dst + 16#32)) ⋆
        Eq ((UInt32.ofBitVec w5).At (dst + 16#32 + 4#32)) ⋆
        (Eq ((UInt32.ofBitVec r3.1).At (dst + 12#32)) ⋆
          Eq ((UInt32.ofBitVec r1.1).At (dst + 4#32)) ⋆
         Eq ((UInt32.ofBitVec r2.1).At (dst + 8#32)) ⋆ Eq ((UInt32.ofBitVec r0.1).At dst) ⋆
         Eq ((UInt32.ofBitVec w6).At (dst + 24#32)) ⋆ Eq ((UInt32.ofBitVec w7).At (dst + 28#32)) ⋆
           R)) dm3 := by
      rw [hadd4 dst 16, show BitVec.ofNat 32 (16 + 4) = 20#32 from rfl]
      simp only [Std.ExtHashMap.sep_assoc] at hdm3 ⊢
      rw [Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r0.1).At dst)) (Eq
        ((UInt32.ofBitVec w4).At (dst + 16#32))),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r2.1).At (dst +
            8#32))) (Eq ((UInt32.ofBitVec w4).At (dst + 16#32))),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r1.1).At (dst +
            4#32))) (Eq ((UInt32.ofBitVec w4).At (dst + 16#32))),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r3.1).At (dst +
            12#32))) (Eq ((UInt32.ofBitVec w4).At (dst + 16#32))),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r0.1).At dst)) (Eq
            ((UInt32.ofBitVec w5).At (dst + 20#32))),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r2.1).At (dst +
            8#32))) (Eq ((UInt32.ofBitVec w5).At (dst + 20#32))),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r1.1).At (dst +
            4#32))) (Eq ((UInt32.ofBitVec w5).At (dst + 20#32))),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r3.1).At (dst +
            12#32))) (Eq ((UInt32.ofBitVec w5).At (dst + 20#32)))] at hdm3
      exact hdm3
    refine eventually_trans _ _ _ _ (c0_leak_prefix _
      (c0_sg_prop2_ev (csrs := csrs3) (c := r3.2) (retA := 0x5c4#32)
        (by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte, ha13'])
        (by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte, ht13]; rfl)
        (by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte]; decide +kernel)
        (by decide +kernel) (halD 4) hm45))
      fun st4 ⟨tr4', htr4', ⟨hp4, hdm4, ha04, hsp4, hra4, hs04, hs14, hs114, ht04, hgp4, ha54,
        htp4, ha14, ht14⟩, hl4⟩ => ?_
    rcases st4 with ⟨⟨⟨rf4, dm4, csrs4⟩, pc4⟩, tr4⟩
    dsimp only at htr4' hp4 hdm4 ha04 hsp4 hra4 hs04 hs14 hs114 ht04 hgp4 ha54 htp4 ha14 ht14 hl4
    rw [show pc4 = pcAt 0#32 0x5c4 by rw [hp4]; decide +kernel, htr4', hl4]
    have ha14' : rf4.get .a1 = dst + 24#32 := by
      rw [ha14, BitVec.add_assoc]; congr 1
    -- Call 4: jal s10, 0x5dc (addq -q on w6)
    refine byteStepCT_jal_step (tgtOff := 0x5dc) hfdA2 (by decide +kernel) (by decide +kernel) ?_
    have hm6 : (Eq ((UInt32.ofBitVec w6).At (dst + 24#32)) ⋆
        (Eq ((UInt32.ofBitVec r4.1).At (dst + 16#32)) ⋆
          Eq ((UInt32.ofBitVec r5.1).At (dst + 20#32)) ⋆
         Eq ((UInt32.ofBitVec r3.1).At (dst + 12#32)) ⋆
           Eq ((UInt32.ofBitVec r1.1).At (dst + 4#32)) ⋆
         Eq ((UInt32.ofBitVec r2.1).At (dst + 8#32)) ⋆ Eq ((UInt32.ofBitVec r0.1).At dst) ⋆
         Eq ((UInt32.ofBitVec w7).At (dst + 28#32)) ⋆ R)) dm4 := by
      rw [hadd4 dst 16, show BitVec.ofNat 32 (16 + 4) = 20#32 from rfl] at hdm4
      simp only [Std.ExtHashMap.sep_assoc] at hdm4 ⊢
      rw [Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r0.1).At dst)) (Eq
        ((UInt32.ofBitVec w6).At (dst + 24#32))),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r2.1).At (dst +
            8#32))) (Eq ((UInt32.ofBitVec w6).At (dst + 24#32))),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r1.1).At (dst +
            4#32))) (Eq ((UInt32.ofBitVec w6).At (dst + 24#32))),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r3.1).At (dst +
            12#32))) (Eq ((UInt32.ofBitVec w6).At (dst + 24#32))),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r5.1).At (dst +
            20#32))) (Eq ((UInt32.ofBitVec w6).At (dst + 24#32))),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r4.1).At (dst +
            16#32))) (Eq ((UInt32.ofBitVec w6).At (dst + 24#32)))] at hdm4
      exact hdm4
    refine eventually_trans _ _ _ _ (c0_leak_prefix _
      (c0_sg_addq_ev (csrs := csrs4) (c := r5.2) (q := -q) (retA := 0x5c8#32)
        (by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte, ha14'])
        (by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte, ht14]; rfl)
        (by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte, ha54, ha53])
        (by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte, htp4, htp3])
        (by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte]; decide +kernel)
        (by decide +kernel) (halD 6) hm6))
      fun st5 ⟨tr5', htr5', ⟨hp5, hdm5, ha05, hsp5, hra5, hs05, hs15, hs115, ht05, hgp5, _, _,
        ha15, ht15⟩, hl5⟩ => ?_
    rcases st5 with ⟨⟨⟨rf5, dm5, csrs5⟩, pc5⟩, tr5⟩
    dsimp only at htr5' hp5 hdm5 ha05 hsp5 hra5 hs05 hs15 hs115 ht05 hgp5 ha15 ht15 hl5
    rw [show pc5 = pcAt 0#32 0x5c8 by rw [hp5]; decide +kernel, htr5', hl5]
    have ha15' : rf5.get .a1 = dst + 28#32 := by
      rw [ha15, hadd4 dst 24]
    have ht05' : rf5.get .t0 = q := by
      simp only [ht05, ht04, ht03, ht02, c0_rf_get_set, reduceCtorEq, ↓reduceIte, ht01]
    have hgp5' : rf5.get .gp = q.sshiftRight 31 := by
      simp only [hgp5, hgp4, hgp3, hgp2, c0_rf_get_set, reduceCtorEq, ↓reduceIte, hgp1]
    have hQpos : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 0) 0#32)
        (fun st => (st.ms.pc = pcAt 0#32 0x5cc ∧ st.ms.data.dmem = dm5 ∧
          st.ms.data.regs.get .a0 = rf5.get .a0 ∧ st.ms.data.regs.get .sp = rf5.get .sp ∧
          st.ms.data.regs.get .ra = rf5.get .ra ∧ st.ms.data.regs.get .s0 = rf5.get .s0 ∧
          st.ms.data.regs.get .s1 = rf5.get .s1 ∧ st.ms.data.regs.get .s11 = rf5.get .s11 ∧
          st.ms.data.regs.get .t0 = q ∧ st.ms.data.regs.get .gp = q.sshiftRight 31 ∧
          st.ms.data.regs.get .a1 = dst + 28#32 ∧ st.ms.data.regs.get .t1 = r6.2 ∧
          st.ms.data.regs.get .a5 = q ∧ st.ms.data.regs.get .tp = q.sshiftRight 31) ∧
          st.leak = [.fetch 0x5c8#32 2, .fetch 0x5ca#32 2])
        ⟨⟨⟨rf5, dm5, csrs5⟩, pcAt 0#32 0x5c8⟩, []⟩ :=
      straightLineBlock_sound (cfg := Config.rv32imc) hcQpos (by
        refine sl_add (v := q) (by rw [RegFile.get_x0, BitVec.zero_add, ht05']) fun r'1 hr'1 => ?_
        refine sl_add (v := q.sshiftRight 31) (by
          rw [RegFile.get_x0, BitVec.zero_add]
          simp only [hr'1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, hgp5']) fun r'2 hr'2 => ?_
        refine ⟨⟨by congr 1, rfl,
          by simp only [hr'2, hr'1, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp only [hr'2, hr'1, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp only [hr'2, hr'1, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp only [hr'2, hr'1, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp only [hr'2, hr'1, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp only [hr'2, hr'1, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp only [hr'2, hr'1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, ht05'],
          by simp only [hr'2, hr'1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, hgp5'],
          by simp only [hr'2, hr'1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, ha15'],
          by simp only [hr'2, hr'1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, ht15]; rfl,
          by simp only [hr'2, hr'1, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp only [hr'2, c0_rf_get_set, reduceCtorEq, ↓reduceIte]⟩,
          by simp [BitVec.zero_add]⟩)
    refine eventually_trans _ _ _ _ (c0_leak_prefix _ hQpos)
      fun st6 ⟨tr6', htr6', ⟨hp6, hdm6, ha06, hsp6, hra6, hs06, hs16, hs116, _, _, ha16, ht16,
        ha56, htp6⟩, hl6⟩ => ?_
    rcases st6 with ⟨⟨⟨rf6, dm6, csrs6⟩, pc6⟩, tr6⟩
    dsimp only at htr6' hp6 hdm6 ha06 hsp6 hra6 hs06 hs16 hs116 ha16 ht16 ha56 htp6 hl6
    rw [hp6, hdm6, htr6', hl6]
    -- Call 5: jal s10, 0x5dc (addq +q on w7)
    refine byteStepCT_jal_step (tgtOff := 0x5dc) hfdA3 (by decide +kernel) (by decide +kernel) ?_
    have hm7 : (Eq ((UInt32.ofBitVec w7).At (dst + 28#32)) ⋆
        (Eq ((UInt32.ofBitVec r6.1).At (dst + 24#32)) ⋆
          Eq ((UInt32.ofBitVec r4.1).At (dst + 16#32)) ⋆
         Eq ((UInt32.ofBitVec r5.1).At (dst + 20#32)) ⋆
           Eq ((UInt32.ofBitVec r3.1).At (dst + 12#32)) ⋆
         Eq ((UInt32.ofBitVec r1.1).At (dst + 4#32)) ⋆ Eq ((UInt32.ofBitVec r2.1).At (dst + 8#32)) ⋆
         Eq ((UInt32.ofBitVec r0.1).At dst) ⋆ R)) dm5 := by
      simp only [Std.ExtHashMap.sep_assoc] at hdm5 ⊢
      rw [Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r0.1).At dst)) (Eq
        ((UInt32.ofBitVec w7).At (dst + 28#32))),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r2.1).At (dst +
            8#32))) (Eq ((UInt32.ofBitVec w7).At (dst + 28#32))),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r1.1).At (dst +
            4#32))) (Eq ((UInt32.ofBitVec w7).At (dst + 28#32))),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r3.1).At (dst +
            12#32))) (Eq ((UInt32.ofBitVec w7).At (dst + 28#32))),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r5.1).At (dst +
            20#32))) (Eq ((UInt32.ofBitVec w7).At (dst + 28#32))),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r4.1).At (dst +
            16#32))) (Eq ((UInt32.ofBitVec w7).At (dst + 28#32))),
          Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec r6.1).At (dst +
            24#32))) (Eq ((UInt32.ofBitVec w7).At (dst + 28#32)))] at hdm5
      exact hdm5
    refine eventually_trans _ _ _ _ (c0_leak_prefix _
      (c0_sg_addq_ev (csrs := csrs6) (c := r6.2) (q := q) (retA := 0x5d0#32)
        (by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte, ha16])
        (by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte, ht16])
        (by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte, ha56])
        (by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte, htp6])
        (by simp only [c0_rf_get_set, reduceCtorEq, ↓reduceIte]; decide +kernel)
        (by decide +kernel) (halD 7) hm7))
      fun st7 ⟨tr7', htr7', ⟨hp7, hdm7, ha07, hsp7, hra7, hs07, hs17, hs117, _, _, _, _, _, ht17⟩,
        hl7⟩ => ?_
    rcases st7 with ⟨⟨⟨rf7, dm7, csrs7⟩, pc7⟩, tr7⟩
    dsimp only at htr7' hp7 hdm7 ha07 hsp7 hra7 hs07 hs17 hs117 ht17 hl7
    rw [show pc7 = pcAt 0#32 0x5d0 by rw [hp7]; decide +kernel, htr7', hl7]
    have hcntSub : BitVec.ofNat 32 cnt + (-1#32) = BitVec.ofNat 32 (cnt - 1) := by
      rw [show BitVec.ofNat 32 cnt = BitVec.ofNat 32 (cnt - 1) + 1#32 by
            rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, bv32_ofNat_add]
            exact congrArg (BitVec.ofNat 32) (by omega),
          BitVec.add_assoc, show (1#32 : BitVec 32) + (-1#32) = 0#32 from by decide +kernel,
          BitVec.add_zero]
    have hs117' : rf7.get .s11 = BitVec.ofNat 32 cnt := by
      simp only [hs117, c0_rf_get_set, reduceCtorEq, ↓reduceIte, hs116, hs115, hs114, hs113, hs112,
        hs111]
    have hTail : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 0) 0#32)
        (fun st => (st.ms.pc = pcAt 0#32 0x5d4 ∧ st.ms.data.dmem = dm7 ∧
          st.ms.data.regs.get .a0 = dst ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
          st.ms.data.regs.get .ra = rf.get .ra ∧ st.ms.data.regs.get .s0 = rf.get .s0 ∧
          st.ms.data.regs.get .s1 = rf.get .s1 ∧ st.ms.data.regs.get .t0 = r7.2 ∧
          st.ms.data.regs.get .s11 = BitVec.ofNat 32 (cnt - 1)) ∧
          st.leak = [.fetch 0x5d0#32 2, .fetch 0x5d2#32 2])
        ⟨⟨⟨rf7, dm7, csrs7⟩, pcAt 0#32 0x5d0⟩, []⟩ :=
      straightLineBlock_sound (cfg := Config.rv32imc) hcTail (by
        refine sl_add (v := r7.2) (by rw [RegFile.get_x0, BitVec.zero_add, ht17]) fun r'1 hr'1 => ?_
        refine sl_addi (v := BitVec.ofNat 32 (cnt - 1)) (by
          simp only [hr'1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, hs117']; exact hcntSub)
          fun r'2 hr'2 => ?_
        refine ⟨⟨by congr 1, rfl,
          by simp only [hr'2, hr'1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, ha07, ha06, ha05,
            ha04, ha03, ha02, ha01],
          by simp only [hr'2, hr'1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, hsp7, hsp6, hsp5,
            hsp4, hsp3, hsp2, hsp1],
          by simp only [hr'2, hr'1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, hra7, hra6, hra5,
            hra4, hra3, hra2, hra1],
          by simp only [hr'2, hr'1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, hs07, hs06, hs05,
            hs04, hs03, hs02, hs01],
          by simp only [hr'2, hr'1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, hs17, hs16, hs15,
            hs14, hs13, hs12, hs11'],
          by simp only [hr'2, hr'1, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp only [hr'2, c0_rf_get_set, reduceCtorEq, ↓reduceIte]⟩,
          by simp [BitVec.zero_add]⟩)
    refine eventually_trans _ _ _ _ (c0_leak_prefix _ hTail)
      fun st8 ⟨tr8', htr8', ⟨hp8, hdm8, ha08, hsp8, hra8, hs08, hs18, ht08, hs118⟩, hl8⟩ => ?_
    rcases st8 with ⟨⟨⟨rf8, dm8, csrs8⟩, pc8⟩, tr8⟩
    dsimp only at htr8' hp8 hdm8 ha08 hsp8 hra8 hs08 hs18 ht08 hs118 hl8
    rw [hp8, hdm8, htr8', hl8]
    have hdmF : (WordsAt dst (sgFoldPPass [w0, w1, w2, w3, w4, w5, w6, w7] q).1 ⋆ R) dm7 := by
      unfold sgFoldPPass
      simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      rw [wordsAt_8_eq]
      have hre : ∀ (p7 p6 p4 p5 p3 p1 p2 p0 X : Mem 32 → Prop),
          (p7 ⋆ (p6 ⋆ (p4 ⋆ (p5 ⋆ (p3 ⋆ (p1 ⋆ (p2 ⋆ (p0 ⋆ X)))))))) =
          (p0 ⋆ (p1 ⋆ (p2 ⋆ (p3 ⋆ (p4 ⋆ (p5 ⋆ (p6 ⋆ (p7 ⋆ X)))))))) := by
        intro p7 p6 p4 p5 p3 p1 p2 p0 X
        rw [Std.ExtHashMap.sep_comm_l p2 p0, Std.ExtHashMap.sep_comm_l p1 p0,
            Std.ExtHashMap.sep_comm_l p3 p0, Std.ExtHashMap.sep_comm_l p5 p0,
            Std.ExtHashMap.sep_comm_l p4 p0, Std.ExtHashMap.sep_comm_l p6 p0,
            Std.ExtHashMap.sep_comm_l p7 p0,
            Std.ExtHashMap.sep_comm_l p3 p1, Std.ExtHashMap.sep_comm_l p5 p1,
            Std.ExtHashMap.sep_comm_l p4 p1, Std.ExtHashMap.sep_comm_l p6 p1,
            Std.ExtHashMap.sep_comm_l p7 p1,
            Std.ExtHashMap.sep_comm_l p3 p2, Std.ExtHashMap.sep_comm_l p5 p2,
            Std.ExtHashMap.sep_comm_l p4 p2, Std.ExtHashMap.sep_comm_l p6 p2,
            Std.ExtHashMap.sep_comm_l p7 p2,
            Std.ExtHashMap.sep_comm_l p5 p3, Std.ExtHashMap.sep_comm_l p4 p3,
            Std.ExtHashMap.sep_comm_l p6 p3, Std.ExtHashMap.sep_comm_l p7 p3,
            Std.ExtHashMap.sep_comm_l p6 p4, Std.ExtHashMap.sep_comm_l p7 p4,
            Std.ExtHashMap.sep_comm_l p6 p5, Std.ExtHashMap.sep_comm_l p7 p5,
            Std.ExtHashMap.sep_comm_l p7 p6]
      simp only [Std.ExtHashMap.sep_assoc] at hdm7 ⊢
      rwa [hre] at hdm7
    refine byteStepCT_bne_step (tgtOff := 0x59a) hfdBne (by decide +kernel) (by decide +kernel)
      (fun hNe => ?_) (fun hEq => ?_)
    · have hne : cnt ≠ 1 := by
        intro h1; subst h1; apply hNe; rw [hs118, RegFile.get_x0]
      refine .done _ ⟨⟨by simp [hne], hdmF, ha08, hsp8, hra8, hs08, hs18, ht08, hs118⟩, ?_⟩
      simp [c0SgFoldPassLeak, hne, BitVec.zero_add, List.append_assoc]
    · have h1 : cnt = 1 := by
        rw [hs118, RegFile.get_x0] at hEq
        have h := congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_ofNat] at h; omega
      refine .done _ ⟨⟨by simp [h1], hdmF, ha08, hsp8, hra8, hs08, hs18, ht08, hs118⟩, ?_⟩
      simp [c0SgFoldPassLeak, h1, BitVec.zero_add, List.append_assoc]

/-! ## 3. Top-Level `c0_sg_update_de_p_io` (`0x0554..0x0624`) -/

/-- **Core 0 `sg_update_de_p` (`0x0554..0x0624`)**: 100% pure SafeGCD mod-`p` update over
`CoreIoExec` + `BioKrakenRelScratch`, writing `sgUpdateDePWords u v ds es` to `dst` with exact
secret-independent PC trace `c0SgUpdateDePPcs`. -/
theorem c0_sg_update_de_p_io
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {dst dPtr ePtr u v sp retAddr : BitVec 32}
    {old ds es : List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 0x554)
    (hOld : old.length = 8) (hD : ds.length = 8) (hE : es.length = 8)
    (ha0 : ks₀.data.regs.get .a0 = dst) (ha1 : ks₀.data.regs.get .a1 = dPtr)
    (ha2 : ks₀.data.regs.get .a2 = ePtr) (hs0 : ks₀.data.regs.get .s0 = u)
    (hs1 : ks₀.data.regs.get .s1 = v) (hsp : ks₀.data.regs.get .sp = sp)
    (hra : ks₀.data.regs.get .ra = retAddr) (halRet : retAddr.getLsbD 0 = false)
    (halDst : isAligned .W32 dst = true) (halD : isAligned .W32 dPtr = true)
    (halE : isAligned .W32 ePtr = true)
    (hmem : (WordsAt dst old ⋆ WordsAt dPtr ds ⋆ WordsAt ePtr es ⋆ R) ks₀.data.dmem) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c0SgUpdateDePPcs.length →
        CoreIoExec 0 c₀ sh₀ clks c' sh' [] c0SgUpdateDePPcs) ∧
      BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
      (WordsAt dst (sgUpdateDePWords u v ds es) ⋆ WordsAt dPtr ds ⋆ WordsAt ePtr es ⋆ R)
        ks'.data.dmem ∧
      ks'.data.regs.get .a0 = dst ∧ ks'.data.regs.get .sp = sp ∧
      ks'.data.regs.get .s0 = u ∧ ks'.data.regs.get .s1 = v ∧
      sh'.fifos = sh₀.fifos ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 0 ks₀.data.dmem sh₀ sh' := by
  obtain ⟨hcPro, _, _, hcLi2, _, _, _, _, _, _, _, _, _, hfdRet, _⟩ := c0_sg_checks
  obtain ⟨c', sh', ks', hE, hrel', ⟨hpc', hmem', ha0', hsp', hs0', hs1'⟩, hdom', hoff', hfif'⟩ :=
    step_pure_ev (L := c0SgUpdateDePLeak dst dPtr ePtr retAddr) (pcs := c0SgUpdateDePPcs)
      (P := fun ks => ks.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
        (WordsAt dst (sgUpdateDePWords u v ds es) ⋆ WordsAt dPtr ds ⋆ WordsAt ePtr es ⋆ R)
          ks.data.dmem ∧
        ks.data.regs.get .a0 = dst ∧ ks.data.regs.get .sp = sp ∧
        ks.data.regs.get .s0 = u ∧ ks.data.regs.get .s1 = v)
      hrel₀ hlocal₀ (fetchPcs_c0SgUpdateDeP dst dPtr ePtr retAddr) c0_sg_pure_chk (by
        rcases hks0 : ks₀ with ⟨⟨rf0, dm0, csrs0⟩, p0⟩
        rw [hks0] at hpc₀ ha0 ha1 ha2 hs0 hs1 hsp hra hmem
        dsimp only at hpc₀ ha0 ha1 ha2 hs0 hs1 hsp hra hmem; subst hpc₀
        have hPro : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 0) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 0x55c ∧ st.ms.data.dmem = dm0 ∧
              st.ms.data.regs.get .a0 = dst ∧ st.ms.data.regs.get .sp = sp ∧
              st.ms.data.regs.get .ra = retAddr ∧ st.ms.data.regs.get .s0 = u ∧
              st.ms.data.regs.get .s1 = v ∧ st.ms.data.regs.get .a1 = dPtr ∧
              st.ms.data.regs.get .a2 = ePtr ∧ st.ms.data.regs.get .t2 = dst ∧
              st.ms.data.regs.get .t0 = 0#32 ∧ st.ms.data.regs.get .t1 = 8#32 ∧
              st.leak = [.fetch 0x554#32 2, .fetch 0x556#32 2, .fetch 0x558#32 4])
            ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0#32 0x554⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcPro (by
            refine sl_addi (v := 0#32) (by rw [RegFile.get_x0]; rfl) fun r1 hr1 => ?_
            refine sl_addi (v := 8#32) (by rw [RegFile.get_x0]; rfl) fun r2 hr2 => ?_
            refine sl_addi (v := dst) (by
              simp only [hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte,
                ha0]; simp) fun r3 hr3 => ?_
            refine ⟨by congr 1, rfl,
              by simp only [hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, ha0],
              by simp only [hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, hsp],
              by simp only [hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, hra],
              by simp only [hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, hs0],
              by simp only [hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, hs1],
              by simp only [hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, ha1],
              by simp only [hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte, ha2],
              by simp only [hr3, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
              by simp only [hr3, hr2, hr1, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
              by simp only [hr3, hr2, c0_rf_get_set, reduceCtorEq, ↓reduceIte],
              by simp [BitVec.zero_add]⟩)
        refine eventually_trans _ _ _ _ hPro fun st0 ⟨hp0, hdm0, ha00, hsp0, hra0, hs00, hs10,
            ha10, ha20, ht20, ht00, ht10, hl0⟩ => ?_
        rcases st0 with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr0⟩
        dsimp only at hp0 hdm0 ha00 hsp0 hra0 hs00 hs10 ha10 ha20 ht20 ht00 ht10 hl0
        rw [hp0, hdm0, hl0]
        refine eventually_trans _ _ _ _ (c0_leak_prefix _
          (c0_sg_mac_loop_ev (csrs := csrs1) (R := R) 8 (by omega) hOld hD hE ha10 ha20 ht20
            hs00 hs10 ht00 ht10 halDst halD halE hmem))
          fun st1 ⟨tr1', htr1', ⟨hp1, hdm1, ha01, hsp1, hra1, hs01, hs11, ht01⟩, hl1⟩ => ?_
        rcases st1 with ⟨⟨⟨rf2, dm2, csrs2⟩, pc2⟩, tr1⟩
        dsimp only at htr1' hp1 hdm1 ha01 hsp1 hra1 hs01 hs11 ht01 hl1
        rw [hp1, htr1', hl1]
        have hLi2 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 0) 0#32)
            (fun st => (st.ms.pc = pcAt 0#32 0x59a ∧ st.ms.data.dmem = dm2 ∧
              st.ms.data.regs.get .a0 = dst ∧ st.ms.data.regs.get .sp = sp ∧
              st.ms.data.regs.get .ra = retAddr ∧ st.ms.data.regs.get .s0 = u ∧
              st.ms.data.regs.get .s1 = v ∧ st.ms.data.regs.get .t0 = (sgMac8 u v ds es).2 ∧
              st.ms.data.regs.get .s11 = 2#32) ∧ st.leak = [.fetch 0x598#32 2])
            ⟨⟨⟨rf2, dm2, csrs2⟩, pcAt 0#32 0x598⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcLi2 (by
            refine sl_addi (v := 2#32) (by rw [RegFile.get_x0]; rfl) fun r' hr' => ?_
            refine ⟨⟨by congr 1, rfl,
              by simp only [hr', c0_rf_get_set, reduceCtorEq, ↓reduceIte, ha01, ha00],
              by simp only [hr', c0_rf_get_set, reduceCtorEq, ↓reduceIte, hsp1, hsp0],
              by simp only [hr', c0_rf_get_set, reduceCtorEq, ↓reduceIte, hra1, hra0],
              by simp only [hr', c0_rf_get_set, reduceCtorEq, ↓reduceIte, hs01],
              by simp only [hr', c0_rf_get_set, reduceCtorEq, ↓reduceIte, hs11],
              by simp only [hr', c0_rf_get_set, reduceCtorEq, ↓reduceIte, ht01]; rfl,
              by simp only [hr', c0_rf_get_set, reduceCtorEq, ↓reduceIte]⟩,
              by simp [BitVec.zero_add]⟩)
        refine eventually_trans _ _ _ _ (c0_leak_prefix _ hLi2)
          fun st2 ⟨tr2', htr2', ⟨hp2, hdm2, ha02, hsp2, hra2, hs02, hs12, ht02, hs112⟩, hl2⟩ => ?_
        rcases st2 with ⟨⟨⟨rf3, dm3, csrs3⟩, pc3⟩, tr2⟩
        dsimp only at htr2' hp2 hdm2 ha02 hsp2 hra2 hs02 hs12 ht02 hs112 hl2
        rw [hp2, hdm2, htr2', hl2]
        have hmLen : (sgMac8 u v ds es).1.length = 8 := by
          unfold sgMac8; match ds, hD, es, hE with
          | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl
        have hdmMac : (WordsAt dst (sgMac8 u v ds es).1 ⋆
            (WordsAt dPtr ds ⋆ WordsAt ePtr es ⋆ R)) dm2 := by
          unfold sgMac8; simpa only [Std.ExtHashMap.sep_assoc] using hdm1
        refine eventually_trans _ _ _ _ (c0_leak_prefix _
          (c0_sg_fold_pass_ev (csrs := csrs3) (cnt := 2) (by omega) hmLen ha02 ht02 hs112
            halDst hdmMac))
          fun st3 ⟨tr3', htr3', ⟨hp3, hdm3, ha03, hsp3, hra3, hs03, hs13, ht03, hs113⟩, hl3⟩ => ?_
        rcases st3 with ⟨⟨⟨rf4, dm4, csrs4⟩, pc4⟩, tr3⟩
        dsimp only at htr3' hp3 hdm3 ha03 hsp3 hra3 hs03 hs13 ht03 hs113 hl3
        rw [hp3, htr3', hl3]
        refine eventually_trans _ _ _ _ (c0_leak_prefix _
          (c0_sg_fold_pass_ev (csrs := csrs4) (cnt := 1) (by omega) (by unfold sgFoldPPass; rfl)
            ha03 ht03 hs113 halDst hdm3))
          fun st4 ⟨tr4', htr4', ⟨hp4, hdm4, ha04, hsp4, hra4, hs04, hs14, _, _⟩, hl4⟩ => ?_
        rcases st4 with ⟨⟨⟨rf5, dm5, csrs5⟩, pc5⟩, tr4⟩
        dsimp only at htr4' hp4 hdm4 ha04 hsp4 hra4 hs04 hs14 hl4
        rw [hp4, htr4', hl4]
        refine byteStepCT_jr_done (linkReg := .ra) (linkVal := retAddr) hfdRet
          (hra4.trans (hra3.trans hra2)) halRet
          ⟨⟨rfl, by simpa only [sgUpdateDePWords, Std.ExtHashMap.sep_assoc] using hdm4,
            ha04, hsp4.trans (hsp3.trans hsp2), hs04.trans (hs03.trans hs02),
            hs14.trans (hs13.trans hs12)⟩, by
            simp [c0SgUpdateDePLeak, BitVec.zero_add, List.append_assoc]⟩)
  exact ⟨c', sh', ks', hE, hrel', hpc', hmem', ha0', hsp', hs0', hs1', hfif', hdom', hoff'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C0
