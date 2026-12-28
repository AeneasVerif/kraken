/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core0SgUpdate
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 0 (`p256_4core_c0`) I/O, Freeze, CMOV & Step Subroutines (`Ecdsa4Bio.Core0Subrs`)

Verifies Core 0's remaining subroutines over `CoreIoExec` + `BioKrakenRelScratch`:
- `c0_fe_freeze_io` (`0x0518..0x0554` + `0x005a..0x0074` + `lazy_fold_add_reg` at `0x0164`)
- `c0_pop16_chunk_io` / `c0_pop16_n_io` / `c0_pop16_8_io` (`0x07b8..0x07c6`)
- `c0_push19_chunk_io` / `c0_push19_n_io` / `c0_push19_8_io` (`0x07c6..0x07d4`)
- `c0_ev1_io` (`0x07d4..0x07da`) and `c0_wait_ev_io` (`0x07da..0x07e2`)
- `c0_sg_step_io` (`0x07e2..0x07f4` + `sg_update_de_p`)
- `c0_cmov8_io` (`0x07f4..0x080c`)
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

/-- Constant-time masked 8-word conditional move (`dst[i] := dst[i] ^^^ ((src[i] ^^^ dst[i]) &&&
m)`). -/
def cmovWords (mask : BitVec 32) : List (BitVec 32) → List (BitVec 32) → List (BitVec 32)
  | [], _ => []
  | _, [] => []
  | d :: ds, s :: ss => (d ^^^ ((s ^^^ d) &&& mask)) :: cmovWords mask ds ss

theorem cmovWords_zero (ds ss : List (BitVec 32)) (h : ds.length = ss.length) :
    cmovWords 0#32 ds ss = ds := by
  induction ds generalizing ss with
  | nil => rfl
  | cons d ds ih =>
    cases ss with
    | nil => cases h
    | cons s ss =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [cmovWords, ih ss h]

theorem cmovWords_allOnes (ds ss : List (BitVec 32)) (h : ds.length = ss.length) :
    cmovWords (-1#32) ds ss = ss := by
  induction ds generalizing ss with
  | nil => cases ss <;> first | rfl | cases h
  | cons d ds ih =>
    cases ss with
    | nil => cases h
    | cons s ss =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      have h1 : d ^^^ ((s ^^^ d) &&& (-1#32)) = s := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hall : (-1#32 : BitVec 32) = BitVec.allOnes 32 := by decide +kernel
        rw [hall]; simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_allOnes, hi,
          decide_true, Bool.and_true]
        cases d.getLsbD i <;> cases s.getLsbD i <;> rfl
      simp only [cmovWords, h1, ih ss h]

theorem cmovWords_length (mask : BitVec 32) (ds ss : List (BitVec 32))
    (h : ds.length = ss.length) : (cmovWords mask ds ss).length = ds.length := by
  induction ds generalizing ss with
  | nil => rfl
  | cons d ds ih =>
    cases ss with
    | nil => cases h
    | cons s ss =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [cmovWords, ih ss h]

/-- Exact PC trace of `fe_freeze` (`0x518` → `0x5a..0x74` → `0x51c..0x552` → `0x164`). -/
noncomputable def c0FeFreezePcs : List (BitVec 32) :=
  ([0x518, 0x5a, 0x5c, 0x5e, 0x62, 0x66, 0x68, 0x6a, 0x6e, 0x70, 0x72,
    0x51c, 0x51e, 0x520, 0x524, 0x526, 0x52a, 0x52e, 0x532, 0x534, 0x538, 0x53c,
    0x540, 0x542, 0x544, 0x548, 0x54a, 0x54e, 0x552]).map (BitVec.ofNat 32) ++
  fetchPcsOfLeak (lazyFoldAddLeak 0#32 0#32)

/-- Exact PC trace of `k` iterations of `c0_pop16_n` loop (`0x7ba..0x7c4`). -/
def c0Pop16LoopPcs (k : Nat) : List (BitVec 32) :=
  (List.replicate k ([0x7ba, 0x7be, 0x7c0, 0x7c2].map (BitVec.ofNat 32))).flatten

/-- Exact PC trace of `c0_pop16_n` (`0x7ba..0x7c6`) for `n` words. -/
def c0Pop16NPcs (n : Nat) : List (BitVec 32) := c0Pop16LoopPcs n ++ [0x7c4#32]

/-- Exact PC trace of `c0_pop16_8` (`0x7b8..0x7c6`). -/
def c0Pop16_8Pcs : List (BitVec 32) := 0x7b8#32 :: c0Pop16NPcs 8

/-- Exact PC trace of `k` iterations of `c0_push19_n` loop (`0x7c8..0x7d2`). -/
def c0Push19LoopPcs (k : Nat) : List (BitVec 32) :=
  (List.replicate k ([0x7c8, 0x7cc, 0x7ce, 0x7d0].map (BitVec.ofNat 32))).flatten

/-- Exact PC trace of `c0_push19_n` (`0x7c8..0x7d4`) for `n` words. -/
def c0Push19NPcs (n : Nat) : List (BitVec 32) := c0Push19LoopPcs n ++ [0x7d2#32]

/-- Exact PC trace of `c0_push19_8` (`0x7c6..0x7d4`). -/
def c0Push19_8Pcs : List (BitVec 32) := 0x7c6#32 :: c0Push19NPcs 8

/-- Exact PC trace of `c0_ev1` (`0x7d4..0x7da`). -/
def c0Ev1Pcs : List (BitVec 32) := [0x7d4#32, 0x7d6#32, 0x7d8#32]

/-- Exact PC trace of `c0_wait_ev` (`0x7da..0x7e2`). -/
def c0WaitEvPcs : List (BitVec 32) := [0x7da#32, 0x7dc#32, 0x7de#32, 0x7e0#32]

/-- Exact PC trace of `c0_sg_step` (`0x7e2..0x7f4` + `sg_update_de_p`). -/
def c0SgStepPcs : List (BitVec 32) :=
  ([0x7e2, 0x7e4, 0x7e8, 0x7ec, 0x7ee, 0x7f0, 0x7f2]).map (BitVec.ofNat 32) ++ c0SgUpdateDePPcs

/-- Exact PC trace of `c0_cmov8` (`0x7f4..0x80c`). -/
def c0Cmov8Pcs : List (BitVec 32) :=
  ([0x7f4] ++
   (List.replicate 8 [0x7f6, 0x7f8, 0x7fa, 0x7fc, 0x7fe, 0x800, 0x802, 0x804, 0x806,
     0x808]).flatten ++
   [0x80a]).map (BitVec.ofNat 32)

private theorem c0s_rf_get_set (rf : RegFile 32) (rd r : Reg) (v : BitVec 32) :
    (rf.set rd v).get r = if r = rd then (if rd = .x0 then 0#32 else v) else rf.get r := by
  by_cases h : r = rd
  · subst h
    by_cases h0 : r = .x0
    · subst h0; simp only [↓reduceIte, RegFile.get_x0]
    · simp only [↓reduceIte, h0, RegFile.get_set_same _ h0]
  · simp only [h, ↓reduceIte, RegFile.get_set_of_ne _ (Ne.symm h)]

private theorem c0s_effects_all_mono {Data : Type} {addrW : Nat} {P Q : MachineState Data → Prop}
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

private theorem c0s_leak_prefix {img : ByteArray} {base : BitVec 32}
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
      exact c0s_effects_all_mono h1 fun ms' hm => ⟨ms', rfl, hm⟩
    · rintro st' ⟨ms', rfl, hm⟩
      simpa only [List.append_assoc] using ih ⟨ms', st.leak ++ Δ⟩ hm

private def c0SubrPureOffs : List Nat :=
  [0x5a, 0x5c, 0x5e, 0x62, 0x66, 0x68, 0x6a, 0x6e, 0x70, 0x72,
   0x518, 0x51c, 0x51e, 0x520, 0x524, 0x526, 0x52a, 0x52e, 0x532, 0x534, 0x538, 0x53c,
   0x540, 0x542, 0x544, 0x548, 0x54a, 0x54e, 0x552,
   0x7b8, 0x7be, 0x7c0, 0x7c2, 0x7c4,
   0x7c6, 0x7cc, 0x7ce, 0x7d0, 0x7d2,
   0x7d4, 0x7d8, 0x7e0,
   0x7e2, 0x7e4, 0x7e8, 0x7ec, 0x7ee, 0x7f0, 0x7f2,
   0x7f4, 0x7f6, 0x7f8, 0x7fa, 0x7fc, 0x7fe, 0x800, 0x802, 0x804, 0x806, 0x808, 0x80a]

private theorem c0_subr_checks :
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x518) =
      some (4, ⟨.JAL .t2 (.int64 (-1214))⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x5a)
      [(2, ⟨.LW .s0 ⟨.a0, .int64 0⟩⟩), (2, ⟨.LW .s1 ⟨.a0, .int64 4⟩⟩),
       (4, ⟨.LW .gp ⟨.a0, .int64 8⟩⟩), (4, ⟨.LW .tp ⟨.a0, .int64 12⟩⟩),
       (2, ⟨.LW .a3 ⟨.a0, .int64 20⟩⟩), (2, ⟨.ADD .x27 .x0 .a3⟩),
       (4, ⟨.LW .x26 ⟨.a0, .int64 16⟩⟩), (2, ⟨.LW .a1 ⟨.a0, .int64 24⟩⟩),
       (2, ⟨.LW .a2 ⟨.a0, .int64 28⟩⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x72) =
      some (2, ⟨.JALR .x0 .t2 (.int64 0)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x51c)
      [(2, ⟨.ADD .a3 .x0 .s0⟩), (2, ⟨.AND .a3 .a3 .s1⟩), (4, ⟨.AND .a3 .a3 .gp⟩),
       (2, ⟨.ADDI .a3 .a3 (.int64 1)⟩), (4, ⟨.SLTIU .a5 .a3 (.int64 1)⟩),
       (4, ⟨.OR .a3 .tp .x26⟩), (4, ⟨.OR .a3 .a3 .x27⟩),
       (2, ⟨.OR .a5 .a5 .a3⟩), (4, ⟨.SLTU .a5 .x0 .a5⟩),
       (4, ⟨.ADD .a3 .a1 .a5⟩), (4, ⟨.SLTU .a4 .a3 .a5⟩),
       (2, ⟨.ADDI .a5 .x0 (.int64 (-2))⟩), (2, ⟨.ADD .a3 .a3 .a5⟩),
       (4, ⟨.SLTU .a5 .a3 .a5⟩), (2, ⟨.OR .a5 .a5 .a4⟩),
       (4, ⟨.ADD .a3 .a2 .a5⟩), (4, ⟨.SLTU .a5 .a3 .a5⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x552) =
      some (2, ⟨.JAL .x0 (.int64 (-1006))⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x7b8)
      [(2, ⟨.ADDI .a2 .x0 (.int64 8)⟩)] = true ∧
    checkBioInsnAt (c01TextWords 0) (0x7ba / 2) 4 (.SW (fifoReg 0) ⟨.a0, .int64 0⟩) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x7be)
      [(2, ⟨.ADDI .a0 .a0 (.int64 4)⟩), (2, ⟨.ADDI .a2 .a2 (.int64 (-1))⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x7c2) =
      some (2, ⟨.BNE .a2 .x0 (.int64 (-8))⟩) ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x7c4) =
      some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x7c6)
      [(2, ⟨.ADDI .a2 .x0 (.int64 8)⟩)] = true ∧
    checkBioInsnAt (c01TextWords 0) (0x7c8 / 2) 4 (.LW (fifoReg 3) ⟨.a0, .int64 0⟩) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x7cc)
      [(2, ⟨.ADDI .a0 .a0 (.int64 4)⟩), (2, ⟨.ADDI .a2 .a2 (.int64 (-1))⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x7d0) =
      some (2, ⟨.BNE .a2 .x0 (.int64 (-8))⟩) ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x7d2) =
      some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x7d4)
      [(2, ⟨.ADDI .a3 .x0 (.int64 2)⟩)] = true ∧
    checkBioInsnAt (c01TextWords 0) (0x7d6 / 2) 2 (.ADD .x28 .x0 .a3) = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x7d8) =
      some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) ∧
    checkBioInsnAt (c01TextWords 0) (0x7da / 2) 2 (.ADD .x27 .x0 .a3) = true ∧
    checkBioInsnAt (c01TextWords 0) (0x7dc / 2) 2 (.ADD .a4 .x0 .x30) = true ∧
    checkBioInsnAt (c01TextWords 0) (0x7de / 2) 2 (.ADD .x29 .x0 .a3) = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x7e0) =
      some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x7e2)
      [(2, ⟨.ADDI .a0 .sp (.int64 32)⟩), (4, ⟨.ADD .a1 .a0 .a5⟩),
       (4, ⟨.ADDI .a2 .a1 (.int64 32)⟩), (2, ⟨.ADD .a0 .a0 .a4⟩),
       (2, ⟨.SLLI .a3 .a3 5⟩), (2, ⟨.ADD .a0 .a0 .a3⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x7f2) =
      some (2, ⟨.JAL .x0 (.int64 (-670))⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x7f4)
      [(2, ⟨.ADDI .a2 .x0 (.int64 8)⟩)] = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x7f6)
      [(2, ⟨.LW .a3 ⟨.a0, .int64 0⟩⟩), (2, ⟨.LW .a4 ⟨.a1, .int64 0⟩⟩),
       (2, ⟨.XOR .a4 .a4 .a3⟩), (2, ⟨.AND .a4 .a4 .s0⟩),
       (2, ⟨.XOR .a3 .a3 .a4⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 0⟩⟩),
       (2, ⟨.ADDI .a0 .a0 (.int64 4)⟩), (2, ⟨.ADDI .a1 .a1 (.int64 4)⟩),
       (2, ⟨.ADDI .a2 .a2 (.int64 (-1))⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x808) =
      some (2, ⟨.BNE .a2 .x0 (.int64 (-18))⟩) ∧
    fetchDecode Config.rv32imc (c01TextBytes 0) 0#32 (pcAt 0#32 0x80a) =
      some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) ∧
    (c0SubrPureOffs.map (BitVec.ofNat 32)).all (checkPurePcAt (c01TextWords 0) 0#32) = true :=
  ⟨c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   by decide +kernel,
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   by decide +kernel,
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   by decide +kernel,
   c01_fd_of_half (by decide) (by decide +kernel),
   by decide +kernel, by decide +kernel, by decide +kernel,
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   by decide +kernel⟩

private theorem c0s_bv32_ofNat_add (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]

private theorem c0s_vec4_set_set_same {α : Type} (v : Vec4 α) (i : Fin 4) (a b : α) :
    (v.set i a).set i b = v.set i b := by
  rcases i with ⟨n, hn⟩; cases v; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem c0s_aligned4_add4 {a : BitVec 32} (h : isAligned .W32 a = true) :
    isAligned .W32 (a + 4#32) = true := by
  unfold isAligned at h ⊢; wnf_omega

private theorem c0_subr_pure_sub (offs : List Nat)
    (hsub : offs.all (fun x => c0SubrPureOffs.contains x) = true) :
    (offs.map (BitVec.ofNat 32)).all (checkPurePcAt (c01TextWords 0) 0#32) = true := by
  have hall := List.all_eq_true.mp
    c0_subr_checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [List.all_eq_true]; intro pc hpc
  rcases List.mem_map.mp hpc with ⟨o, ho, rfl⟩
  have hc := (List.all_eq_true.mp hsub) o ho
  exact hall (BitVec.ofNat 32 o) (List.mem_map.mpr ⟨o, List.elem_iff.mp hc, rfl⟩)

/-! ## 1. `c0_fe_freeze_io` (`0x0518..0x0554` → `0x005a..0x0074` → `lazy_fold_add_reg`) -/

private theorem c0_wordsAt8_focus (a : BitVec 32) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32)
    (R : Mem 32 → Prop) (dm : Mem 32) (h : (WordsAt a [w0, w1, w2, w3, w4, w5, w6, w7] ⋆ R) dm) :
    (Eq ((UInt32.ofBitVec w0).At a) ⋆ (Eq ((UInt32.ofBitVec w1).At (a + 4#32)) ⋆
      Eq ((UInt32.ofBitVec w2).At (a + 8#32)) ⋆ Eq ((UInt32.ofBitVec w3).At (a + 12#32)) ⋆
      Eq ((UInt32.ofBitVec w4).At (a + 16#32)) ⋆ Eq ((UInt32.ofBitVec w5).At (a + 20#32)) ⋆
      Eq ((UInt32.ofBitVec w6).At (a + 24#32)) ⋆ Eq ((UInt32.ofBitVec w7).At (a + 28#32)) ⋆
        R)) dm := by
  have hadd : ∀ k : Nat, a + BitVec.ofNat 32 k + 4#32 = a + BitVec.ofNat 32 (k + 4) := fun k => by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h1w : WordsAt (a + 28#32) [w7] = Eq ((UInt32.ofBitVec w7).At (a + 28#32)) := by
    rw [wordsAt_eq_words32ToBytes _ _ (by simp)]
    simp only [words32ToBytes, List.append_nil, u32ToLEBytes_eq_toBytes]; rfl
  rw [WordsAt, WordsAt, hadd 4, show BitVec.ofNat 32 (4 + 4) = 8#32 from rfl,
    WordsAt, hadd 8, show BitVec.ofNat 32 (8 + 4) = 12#32 from rfl,
    WordsAt, hadd 12, show BitVec.ofNat 32 (12 + 4) = 16#32 from rfl,
    WordsAt, hadd 16, show BitVec.ofNat 32 (16 + 4) = 20#32 from rfl,
    WordsAt, hadd 20, show BitVec.ofNat 32 (20 + 4) = 24#32 from rfl,
    WordsAt, hadd 24, show BitVec.ofNat 32 (24 + 4) = 28#32 from rfl, h1w] at h
  simpa only [Std.ExtHashMap.sep_assoc] using h

/-- **Core 0 `fe_freeze` (`0x0518..0x0554`)**: canonical reduction `ws ↦ feFreezeWords ws`
in place at `a0`, preserving `a0` and `sp` with exact secret-independent PC trace `c0FeFreezePcs`.
-/
theorem c0_fe_freeze_io
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {a0 sp retAddr : BitVec 32} {ws : List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 0x518) (hws : ws.length = 8)
    (ha0 : ks₀.data.regs.get .a0 = a0) (hsp : ks₀.data.regs.get .sp = sp)
    (hra : ks₀.data.regs.get .ra = retAddr) (halRet : retAddr.getLsbD 0 = false)
    (hal : isAligned .W32 a0 = true) (hmem : (WordsAt a0 ws ⋆ R) ks₀.data.dmem) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c0FeFreezePcs.length →
        CoreIoExec 0 c₀ sh₀ clks c' sh' [] c0FeFreezePcs) ∧
      BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
      (WordsAt a0 (feFreezeWords ws) ⋆ R) ks'.data.dmem ∧
      ks'.data.regs.get .a0 = a0 ∧ ks'.data.regs.get .sp = sp ∧
      sh'.fifos = sh₀.fifos ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 0 ks₀.data.dmem sh₀ sh' := by
  obtain ⟨hfdLoad, hcLoad, hfdJrT2, hcGeP, hfdJFold, _⟩ := c0_subr_checks
  match ws, hws with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
    let Lpre : LeakTrace 32 :=
      [.fetch 0x518#32 4, .jump,
       .fetch 0x5a#32 2, .load a0 .W32, .fetch 0x5c#32 2, .load (a0 + 4#32) .W32,
       .fetch 0x5e#32 4, .load (a0 + 8#32) .W32, .fetch 0x62#32 4, .load (a0 + 12#32) .W32,
       .fetch 0x66#32 2, .load (a0 + 20#32) .W32, .fetch 0x68#32 2,
       .fetch 0x6a#32 4, .load (a0 + 16#32) .W32, .fetch 0x6e#32 2, .load (a0 + 24#32) .W32,
       .fetch 0x70#32 2, .load (a0 + 28#32) .W32, .fetch 0x72#32 2, .jalr 0x51c#32,
       .fetch 0x51c#32 2, .fetch 0x51e#32 2, .fetch 0x520#32 4, .fetch 0x524#32 2,
       .fetch 0x526#32 4, .fetch 0x52a#32 4, .fetch 0x52e#32 4, .fetch 0x532#32 2,
       .fetch 0x534#32 4, .fetch 0x538#32 4, .fetch 0x53c#32 4, .fetch 0x540#32 2,
       .fetch 0x542#32 2, .fetch 0x544#32 4, .fetch 0x548#32 2, .fetch 0x54a#32 4,
       .fetch 0x54e#32 4, .fetch 0x552#32 2, .jump]
    let prePcs : List (BitVec 32) :=
      ([0x518, 0x5a, 0x5c, 0x5e, 0x62, 0x66, 0x68, 0x6a, 0x6e, 0x70, 0x72,
        0x51c, 0x51e, 0x520, 0x524, 0x526, 0x52a, 0x52e, 0x532, 0x534, 0x538, 0x53c,
        0x540, 0x542, 0x544, 0x548, 0x54a, 0x54e, 0x552]).map (BitVec.ofNat 32)
    have hpreF : fetchPcsOfLeak Lpre = prePcs := by simp [Lpre, prePcs, fetchPcsOfLeak]
    have halK : ∀ k : Nat, isAligned .W32 (a0 + BitVec.ofNat 32 (4 * k)) = true := fun k => by
      induction k with
      | zero => simpa using hal
      | succ k ih =>
        have : a0 + BitVec.ofNat 32 (4 * (k + 1)) = a0 + BitVec.ofNat 32 (4 * k) + 4#32 := by
          rw [BitVec.add_assoc]; apply congrArg (a0 + ·)
          rw [show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl, c0s_bv32_ofNat_add]
          exact congrArg (BitVec.ofNat 32) (by omega)
        rw [this]; exact c0s_aligned4_add4 ih
    obtain ⟨c1, sh1, ks1, hE1, hrel1,
        ⟨hpc1, hdm1, ha01, hsp1, hra1, hs01, hs11, hgp1, htp1, hx261, hx271, ha11, ha21, ha51⟩,
        hdom1, hoff1, hfif1⟩ :=
      step_pure_ev (L := Lpre) (pcs := prePcs)
        (P := fun ks => ks.pc = pcAt 0x0008#32 348 ∧ ks.data.dmem = ks₀.data.dmem ∧
          ks.data.regs.get .a0 = a0 ∧ ks.data.regs.get .sp = sp ∧ ks.data.regs.get .ra = retAddr ∧
          ks.data.regs.get .s0 = w0 ∧ ks.data.regs.get .s1 = w1 ∧ ks.data.regs.get .gp = w2 ∧
          ks.data.regs.get .tp = w3 ∧ ks.data.regs.get .x26 = w4 ∧ ks.data.regs.get .x27 = w5 ∧
          ks.data.regs.get .a1 = w6 ∧ ks.data.regs.get .a2 = w7 ∧
          ks.data.regs.get .a5 = C01.feFreezeGeP w0 w1 w2 w3 w4 w5 w6 w7)
        hrel₀ hlocal₀ hpreF (by
          change ([0x518, 0x5a, 0x5c, 0x5e, 0x62, 0x66, 0x68, 0x6a, 0x6e, 0x70, 0x72,
           0x51c, 0x51e, 0x520, 0x524, 0x526, 0x52a, 0x52e, 0x532, 0x534, 0x538, 0x53c,
           0x540, 0x542, 0x544, 0x548, 0x54a, 0x54e, 0x552].map (BitVec.ofNat 32)).all
            (checkPurePcAt (c01TextWords 0) 0#32) = true
          exact c0_subr_pure_sub
            [0x518, 0x5a, 0x5c, 0x5e, 0x62, 0x66, 0x68, 0x6a, 0x6e, 0x70, 0x72,
             0x51c, 0x51e, 0x520, 0x524, 0x526, 0x52a, 0x52e, 0x532, 0x534, 0x538, 0x53c,
             0x540, 0x542, 0x544, 0x548, 0x54a, 0x54e, 0x552] (by decide)) (by
          rcases hks0 : ks₀ with ⟨⟨rf0, dm0, csrs0⟩, p0⟩
          rw [hks0] at hpc₀ ha0 hsp hra hmem; dsimp only at hpc₀ ha0 hsp hra hmem; subst hpc₀
          have hm8 := c0_wordsAt8_focus a0 w0 w1 w2 w3 w4 w5 w6 w7 R dm0 hmem
          have hm1 : (Eq ((UInt32.ofBitVec w1).At (a0 + 4#32)) ⋆ (Eq ((UInt32.ofBitVec w0).At a0) ⋆
              Eq ((UInt32.ofBitVec w2).At (a0 + 8#32)) ⋆ Eq ((UInt32.ofBitVec w3).At (a0 + 12#32)) ⋆
              Eq ((UInt32.ofBitVec w4).At (a0 + 16#32)) ⋆
                Eq ((UInt32.ofBitVec w5).At (a0 + 20#32)) ⋆
              Eq ((UInt32.ofBitVec w6).At (a0 + 24#32)) ⋆
                Eq ((UInt32.ofBitVec w7).At (a0 + 28#32)) ⋆ R)) dm0 := by
            simp only [Std.ExtHashMap.sep_assoc] at hm8 ⊢; rwa [Std.ExtHashMap.sep_comm_l] at hm8
          have hm2 : (Eq ((UInt32.ofBitVec w2).At (a0 + 8#32)) ⋆
            (Eq ((UInt32.ofBitVec w1).At (a0 + 4#32)) ⋆
              Eq ((UInt32.ofBitVec w0).At a0) ⋆ Eq ((UInt32.ofBitVec w3).At (a0 + 12#32)) ⋆
              Eq ((UInt32.ofBitVec w4).At (a0 + 16#32)) ⋆
                Eq ((UInt32.ofBitVec w5).At (a0 + 20#32)) ⋆
              Eq ((UInt32.ofBitVec w6).At (a0 + 24#32)) ⋆
                Eq ((UInt32.ofBitVec w7).At (a0 + 28#32)) ⋆ R)) dm0 := by
            simp only [Std.ExtHashMap.sep_assoc] at hm1 ⊢
            rw [Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w0).At a0)) (Eq
              ((UInt32.ofBitVec w2).At (a0 + 8#32))),
                Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w1).At (a0 +
                  4#32))) (Eq ((UInt32.ofBitVec w2).At (a0 + 8#32)))] at hm1
            exact hm1
          have hm3 : (Eq ((UInt32.ofBitVec w3).At (a0 + 12#32)) ⋆
            (Eq ((UInt32.ofBitVec w2).At (a0 + 8#32)) ⋆
              Eq ((UInt32.ofBitVec w1).At (a0 + 4#32)) ⋆ Eq ((UInt32.ofBitVec w0).At a0) ⋆
              Eq ((UInt32.ofBitVec w4).At (a0 + 16#32)) ⋆
                Eq ((UInt32.ofBitVec w5).At (a0 + 20#32)) ⋆
              Eq ((UInt32.ofBitVec w6).At (a0 + 24#32)) ⋆
                Eq ((UInt32.ofBitVec w7).At (a0 + 28#32)) ⋆ R)) dm0 := by
            simp only [Std.ExtHashMap.sep_assoc] at hm2 ⊢
            rw [Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w0).At a0)) (Eq
              ((UInt32.ofBitVec w3).At (a0 + 12#32))),
                Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w1).At (a0 +
                  4#32))) (Eq ((UInt32.ofBitVec w3).At (a0 + 12#32))),
                Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w2).At (a0 +
                  8#32))) (Eq ((UInt32.ofBitVec w3).At (a0 + 12#32)))] at hm2
            exact hm2
          have hm4 : (Eq ((UInt32.ofBitVec w4).At (a0 + 16#32)) ⋆
            (Eq ((UInt32.ofBitVec w3).At (a0 + 12#32)) ⋆
              Eq ((UInt32.ofBitVec w2).At (a0 + 8#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (a0 + 4#32)) ⋆
              Eq ((UInt32.ofBitVec w0).At a0) ⋆ Eq ((UInt32.ofBitVec w5).At (a0 + 20#32)) ⋆
              Eq ((UInt32.ofBitVec w6).At (a0 + 24#32)) ⋆
                Eq ((UInt32.ofBitVec w7).At (a0 + 28#32)) ⋆ R)) dm0 := by
            simp only [Std.ExtHashMap.sep_assoc] at hm3 ⊢
            rw [Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w0).At a0)) (Eq
              ((UInt32.ofBitVec w4).At (a0 + 16#32))),
                Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w1).At (a0 +
                  4#32))) (Eq ((UInt32.ofBitVec w4).At (a0 + 16#32))),
                Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w2).At (a0 +
                  8#32))) (Eq ((UInt32.ofBitVec w4).At (a0 + 16#32))),
                Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w3).At (a0 +
                  12#32))) (Eq ((UInt32.ofBitVec w4).At (a0 + 16#32)))] at hm3
            exact hm3
          have hm5 : (Eq ((UInt32.ofBitVec w5).At (a0 + 20#32)) ⋆
            (Eq ((UInt32.ofBitVec w4).At (a0 + 16#32)) ⋆
              Eq ((UInt32.ofBitVec w3).At (a0 + 12#32)) ⋆ Eq ((UInt32.ofBitVec w2).At (a0 + 8#32)) ⋆
              Eq ((UInt32.ofBitVec w1).At (a0 + 4#32)) ⋆ Eq ((UInt32.ofBitVec w0).At a0) ⋆
              Eq ((UInt32.ofBitVec w6).At (a0 + 24#32)) ⋆
                Eq ((UInt32.ofBitVec w7).At (a0 + 28#32)) ⋆ R)) dm0 := by
            simp only [Std.ExtHashMap.sep_assoc] at hm4 ⊢
            rw [Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w0).At a0)) (Eq
              ((UInt32.ofBitVec w5).At (a0 + 20#32))),
                Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w1).At (a0 +
                  4#32))) (Eq ((UInt32.ofBitVec w5).At (a0 + 20#32))),
                Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w2).At (a0 +
                  8#32))) (Eq ((UInt32.ofBitVec w5).At (a0 + 20#32))),
                Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w3).At (a0 +
                  12#32))) (Eq ((UInt32.ofBitVec w5).At (a0 + 20#32))),
                Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w4).At (a0 +
                  16#32))) (Eq ((UInt32.ofBitVec w5).At (a0 + 20#32)))] at hm4
            exact hm4
          have hm6 : (Eq ((UInt32.ofBitVec w6).At (a0 + 24#32)) ⋆
            (Eq ((UInt32.ofBitVec w5).At (a0 + 20#32)) ⋆
              Eq ((UInt32.ofBitVec w4).At (a0 + 16#32)) ⋆
                Eq ((UInt32.ofBitVec w3).At (a0 + 12#32)) ⋆
              Eq ((UInt32.ofBitVec w2).At (a0 + 8#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (a0 + 4#32)) ⋆
              Eq ((UInt32.ofBitVec w0).At a0) ⋆ Eq ((UInt32.ofBitVec w7).At (a0 + 28#32)) ⋆
                R)) dm0 := by
            simp only [Std.ExtHashMap.sep_assoc] at hm5 ⊢
            rw [Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w0).At a0)) (Eq
              ((UInt32.ofBitVec w6).At (a0 + 24#32))),
                Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w1).At (a0 +
                  4#32))) (Eq ((UInt32.ofBitVec w6).At (a0 + 24#32))),
                Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w2).At (a0 +
                  8#32))) (Eq ((UInt32.ofBitVec w6).At (a0 + 24#32))),
                Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w3).At (a0 +
                  12#32))) (Eq ((UInt32.ofBitVec w6).At (a0 + 24#32))),
                Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w4).At (a0 +
                  16#32))) (Eq ((UInt32.ofBitVec w6).At (a0 + 24#32))),
                Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w5).At (a0 +
                  20#32))) (Eq ((UInt32.ofBitVec w6).At (a0 + 24#32)))] at hm5
            exact hm5
          have hm7 : (Eq ((UInt32.ofBitVec w7).At (a0 + 28#32)) ⋆
            (Eq ((UInt32.ofBitVec w6).At (a0 + 24#32)) ⋆
              Eq ((UInt32.ofBitVec w5).At (a0 + 20#32)) ⋆
                Eq ((UInt32.ofBitVec w4).At (a0 + 16#32)) ⋆
              Eq ((UInt32.ofBitVec w3).At (a0 + 12#32)) ⋆ Eq ((UInt32.ofBitVec w2).At (a0 + 8#32)) ⋆
              Eq ((UInt32.ofBitVec w1).At (a0 + 4#32)) ⋆ Eq ((UInt32.ofBitVec w0).At a0) ⋆
                R)) dm0 := by
            simp only [Std.ExtHashMap.sep_assoc] at hm6 ⊢
            rw [Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w0).At a0)) (Eq
              ((UInt32.ofBitVec w7).At (a0 + 28#32))),
                Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w1).At (a0 +
                  4#32))) (Eq ((UInt32.ofBitVec w7).At (a0 + 28#32))),
                Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w2).At (a0 +
                  8#32))) (Eq ((UInt32.ofBitVec w7).At (a0 + 28#32))),
                Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w3).At (a0 +
                  12#32))) (Eq ((UInt32.ofBitVec w7).At (a0 + 28#32))),
                Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w4).At (a0 +
                  16#32))) (Eq ((UInt32.ofBitVec w7).At (a0 + 28#32))),
                Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w5).At (a0 +
                  20#32))) (Eq ((UInt32.ofBitVec w7).At (a0 + 28#32))),
                Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec w6).At (a0 +
                  24#32))) (Eq ((UInt32.ofBitVec w7).At (a0 + 28#32)))] at hm6
            exact hm6
          refine byteStepCT_jal_step (tgtOff := 0x5a) hfdLoad (by
            decide +kernel) (by
            decide +kernel) ?_
          have hLoad : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 0) 0#32)
              (fun st => st.ms.pc = pcAt 0#32 0x72 ∧ st.ms.data.dmem = dm0 ∧
                st.ms.data.regs.get .a0 = a0 ∧ st.ms.data.regs.get .sp = sp ∧
                st.ms.data.regs.get .ra = retAddr ∧ st.ms.data.regs.get .t2 = 0x51c#32 ∧
                st.ms.data.regs.get .s0 = w0 ∧ st.ms.data.regs.get .s1 = w1 ∧
                st.ms.data.regs.get .gp = w2 ∧ st.ms.data.regs.get .tp = w3 ∧
                st.ms.data.regs.get .x26 = w4 ∧ st.ms.data.regs.get .x27 = w5 ∧
                st.ms.data.regs.get .a1 = w6 ∧ st.ms.data.regs.get .a2 = w7 ∧
                st.leak = [.fetch 0x5a#32 2, .load a0 .W32, .fetch 0x5c#32 2,
                  .load (a0 + 4#32) .W32,
                  .fetch 0x5e#32 4, .load (a0 + 8#32) .W32, .fetch 0x62#32 4,
                    .load (a0 + 12#32) .W32,
                  .fetch 0x66#32 2, .load (a0 + 20#32) .W32, .fetch 0x68#32 2,
                  .fetch 0x6a#32 4, .load (a0 + 16#32) .W32, .fetch 0x6e#32 2,
                    .load (a0 + 24#32) .W32,
                  .fetch 0x70#32 2, .load (a0 + 28#32) .W32])
              ⟨⟨⟨rf0.set .t2 ((pcAt 0#32 0x518 + Int64.ofInt 4).toBitVec.setWidth 32), dm0, csrs0⟩,
                pcAt 0#32 0x5a⟩, []⟩ :=
            straightLineBlock_sound (cfg := Config.rv32imc) hcLoad (by
              have ht2v : ((pcAt 0#32 0x518 + Int64.ofInt 4).toBitVec.setWidth 32) = 0x51c#32 := by
                decide +kernel
              refine sl_lw (a := a0) (by
                simp only [c0s_rf_get_set, reduceCtorEq, ↓reduceIte,
                ha0]; simp)
                hm8 hal fun r1 hr1 => ?_
              refine sl_lw (a := a0 + 4#32) (by
                simp only [hr1, c0s_rf_get_set, reduceCtorEq,
                ↓reduceIte, ha0]; rfl)
                hm1 (halK 1) fun r2 hr2 => ?_
              refine sl_lw (a := a0 + 8#32) (by
                simp only [hr2, hr1, c0s_rf_get_set, reduceCtorEq,
                ↓reduceIte, ha0]; rfl)
                hm2 (halK 2) fun r3 hr3 => ?_
              refine sl_lw (a := a0 + 12#32) (by
                simp only [hr3, hr2, hr1, c0s_rf_get_set,
                reduceCtorEq, ↓reduceIte, ha0]; rfl)
                hm3 (halK 3) fun r4 hr4 => ?_
              refine sl_lw (a := a0 + 20#32) (by
                simp only [hr4, hr3, hr2, hr1, c0s_rf_get_set,
                reduceCtorEq, ↓reduceIte, ha0]; rfl)
                hm5 (halK 5) fun r5 hr5 => ?_
              refine sl_add (v := w5) (by
                rw [RegFile.get_x0, BitVec.zero_add]; simp only [hr5,
                c0s_rf_get_set, reduceCtorEq, ↓reduceIte])
                fun r6 hr6 => ?_
              refine sl_lw (a := a0 + 16#32) (by
                simp only [hr6, hr5, hr4, hr3, hr2, hr1,
                c0s_rf_get_set, reduceCtorEq, ↓reduceIte, ha0]; rfl)
                hm4 (halK 4) fun r7 hr7 => ?_
              refine sl_lw (a := a0 + 24#32) (by
                simp only [hr7, hr6, hr5, hr4, hr3, hr2, hr1,
                c0s_rf_get_set, reduceCtorEq, ↓reduceIte, ha0]; rfl)
                hm6 (halK 6) fun r8 hr8 => ?_
              refine sl_lw (a := a0 + 28#32) (by
                simp only [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1,
                c0s_rf_get_set, reduceCtorEq, ↓reduceIte, ha0]; rfl)
                hm7 (halK 7) fun r9 hr9 => ?_
              refine ⟨by congr 1, rfl,
                by simp only [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set,
                  reduceCtorEq, ↓reduceIte, ha0],
                by simp only [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set,
                  reduceCtorEq, ↓reduceIte, hsp],
                by simp only [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set,
                  reduceCtorEq, ↓reduceIte, hra],
                by simp only [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set,
                  reduceCtorEq, ↓reduceIte, ht2v],
                by simp only [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set,
                  reduceCtorEq, ↓reduceIte],
                by simp only [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, c0s_rf_get_set, reduceCtorEq,
                  ↓reduceIte],
                by simp only [hr9, hr8, hr7, hr6, hr5, hr4, hr3, c0s_rf_get_set, reduceCtorEq,
                  ↓reduceIte],
                by simp only [hr9, hr8, hr7, hr6, hr5, hr4, c0s_rf_get_set, reduceCtorEq,
                  ↓reduceIte],
                by simp only [hr9, hr8, hr7, c0s_rf_get_set, reduceCtorEq, ↓reduceIte],
                by simp only [hr9, hr8, hr7, hr6, c0s_rf_get_set, reduceCtorEq, ↓reduceIte],
                by simp only [hr9, hr8, c0s_rf_get_set, reduceCtorEq, ↓reduceIte],
                by simp only [hr9, c0s_rf_get_set, reduceCtorEq, ↓reduceIte],
                by simp [BitVec.zero_add]⟩)
          refine eventually_trans _ _ _ _ (c0s_leak_prefix _ hLoad)
            fun stL ⟨trL', htrL', ⟨hpL, hdmL, ha0L, hspL, hraL, ht2L, hs0L, hs1L, hgpL, htpL,
              hx26L, hx27L, ha1L, ha2L, hlL⟩⟩ => ?_
          rcases stL with ⟨⟨⟨rfL, dmL, csrsL⟩, pcL⟩, trL⟩
          dsimp only at htrL' hpL hdmL ha0L hspL hraL ht2L hs0L hs1L hgpL htpL hx26L hx27L
          dsimp only at ha1L ha2L hlL
          rw [hpL, hdmL, htrL', hlL]
          refine eventually_trans _ _ _ _
            (byteStepCT_jr_done (linkReg := .t2) (linkVal := 0x51c#32) hfdJrT2 ht2L
              (by
                decide +kernel) (Q := fun st => st =
                ⟨⟨⟨rfL, dm0, csrsL⟩, Int64.ofBitVec ((0x51c#32 : BitVec 32).zeroExtend 64)⟩,
                 ([.fetch (0#32 + BitVec.ofNat 32 0x518) 4, .jump] ++
                   [.fetch 0x5a#32 2, .load a0 .W32, .fetch 0x5c#32 2, .load (a0 + 4#32) .W32,
                    .fetch 0x5e#32 4, .load (a0 + 8#32) .W32, .fetch 0x62#32 4,
                      .load (a0 + 12#32) .W32,
                    .fetch 0x66#32 2, .load (a0 + 20#32) .W32, .fetch 0x68#32 2,
                    .fetch 0x6a#32 4, .load (a0 + 16#32) .W32, .fetch 0x6e#32 2,
                      .load (a0 + 24#32) .W32,
                    .fetch 0x70#32 2, .load (a0 + 28#32) .W32]) ++
                   [.fetch (0#32 + BitVec.ofNat 32 0x72) 2, .jalr 0x51c#32]⟩) rfl)
            fun stJ hstJ => ?_
          subst hstJ
          let a3_0 := ((w0 &&& w1) &&& w2) + 1#32
          let a5_0 : BitVec 32 := if a3_0.ult 1#32 then 1#32 else 0#32
          let a3_1 := (w3 ||| w4) ||| w5
          let a5_1 := a5_0 ||| a3_1
          let a5_2 : BitVec 32 := if (0#32 : BitVec 32).ult a5_1 then 1#32 else 0#32
          let a3_2 := w6 + a5_2
          let a4_0 : BitVec 32 := if a3_2.ult a5_2 then 1#32 else 0#32
          let a3_3 := a3_2 + (-2#32)
          let a5_3 : BitVec 32 := (if a3_3.ult (-2#32) then 1#32 else 0#32) ||| a4_0
          let a3_4 := w7 + a5_3
          let geP : BitVec 32 := if a3_4.ult a5_3 then 1#32 else 0#32
          have hGeP : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 0) 0#32)
              (fun st => st.ms.pc = pcAt 0#32 0x552 ∧ st.ms.data.dmem = dm0 ∧
                st.ms.data.regs.get .a0 = a0 ∧ st.ms.data.regs.get .sp = sp ∧
                st.ms.data.regs.get .ra = retAddr ∧ st.ms.data.regs.get .s0 = w0 ∧
                st.ms.data.regs.get .s1 = w1 ∧ st.ms.data.regs.get .gp = w2 ∧
                st.ms.data.regs.get .tp = w3 ∧ st.ms.data.regs.get .x26 = w4 ∧
                st.ms.data.regs.get .x27 = w5 ∧ st.ms.data.regs.get .a1 = w6 ∧
                st.ms.data.regs.get .a2 = w7 ∧ st.ms.data.regs.get .a5 = geP ∧
                st.leak = [.fetch 0x51c#32 2, .fetch 0x51e#32 2, .fetch 0x520#32 4,
                  .fetch 0x524#32 2,
                  .fetch 0x526#32 4, .fetch 0x52a#32 4, .fetch 0x52e#32 4, .fetch 0x532#32 2,
                  .fetch 0x534#32 4, .fetch 0x538#32 4, .fetch 0x53c#32 4, .fetch 0x540#32 2,
                  .fetch 0x542#32 2, .fetch 0x544#32 4, .fetch 0x548#32 2, .fetch 0x54a#32 4,
                  .fetch 0x54e#32 4])
              ⟨⟨⟨rfL, dm0, csrsL⟩, pcAt 0#32 0x51c⟩, []⟩ :=
            straightLineBlock_sound (cfg := Config.rv32imc) hcGeP (by
              refine sl_add (v := w0) (by rw [RegFile.get_x0, BitVec.zero_add,
                hs0L]) fun r1 hr1 => ?_
              refine sl_and (v := w0 &&& w1) (by simp only [hr1, c0s_rf_get_set, reduceCtorEq,
                ↓reduceIte, hs1L]) fun r2 hr2 => ?_
              refine sl_and (v := (w0 &&& w1) &&& w2) (by simp only [hr2, hr1, c0s_rf_get_set,
                reduceCtorEq, ↓reduceIte, hgpL]) fun r3 hr3 => ?_
              refine sl_addi (v := a3_0) (by
                simp only [hr3, c0s_rf_get_set, reduceCtorEq,
                ↓reduceIte]; rfl) fun r4 hr4 => ?_
              refine sl_sltiu (v := a5_0) (by
                simp only [hr4, c0s_rf_get_set, reduceCtorEq,
                ↓reduceIte]; rfl) fun r5 hr5 => ?_
              refine sl_or (v := w3 ||| w4) (by simp only [hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set,
                reduceCtorEq, ↓reduceIte, htpL, hx26L]) fun r6 hr6 => ?_
              refine sl_or (v := a3_1) (by
                simp only [hr6, hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set,
                reduceCtorEq, ↓reduceIte, hx27L]; rfl) fun r7 hr7 => ?_
              refine sl_or (v := a5_1) (by
                simp only [hr7, hr6, hr5, c0s_rf_get_set, reduceCtorEq,
                ↓reduceIte]; rfl) fun r8 hr8 => ?_
              refine sl_sltu (v := a5_2) (by
                rw [RegFile.get_x0]; simp only [hr8, c0s_rf_get_set,
                reduceCtorEq, ↓reduceIte]; rfl) fun r9 hr9 => ?_
              refine sl_add (v := a3_2) (by
                simp only [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1,
                c0s_rf_get_set, reduceCtorEq, ↓reduceIte, ha1L]; rfl) fun r10 hr10 => ?_
              refine sl_sltu (v := a4_0) (by
                simp only [hr10, hr9, c0s_rf_get_set, reduceCtorEq,
                ↓reduceIte]; rfl) fun r11 hr11 => ?_
              refine sl_addi (v := -2#32) (by rw [RegFile.get_x0]; decide +kernel) fun r12 hr12 =>
                ?_
              refine sl_add (v := a3_3) (by
                simp only [hr12, hr11, hr10, c0s_rf_get_set,
                reduceCtorEq, ↓reduceIte]; rfl) fun r13 hr13 => ?_
              refine sl_sltu (v := if a3_3.ult (-2#32) then 1#32 else 0#32) (by simp only [hr13,
                hr12, c0s_rf_get_set, reduceCtorEq, ↓reduceIte]) fun r14 hr14 => ?_
              refine sl_or (v := a5_3) (by
                simp only [hr14, hr13, hr12, hr11, c0s_rf_get_set,
                reduceCtorEq, ↓reduceIte]; rfl) fun r15 hr15 => ?_
              refine sl_add (v := a3_4) (by
                simp only [hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3,
                  hr2, hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, ha2L]; rfl) fun r16 hr16 => ?_
              refine sl_sltu (v := geP) (by
                simp only [hr16, hr15, c0s_rf_get_set, reduceCtorEq,
                ↓reduceIte]; rfl) fun r17 hr17 => ?_
              refine ⟨by congr 1, rfl,
                by simp only [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6,
                  hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, ha0L],
                by simp only [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6,
                  hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hspL],
                by simp only [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6,
                  hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hraL],
                by simp only [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6,
                  hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hs0L],
                by simp only [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6,
                  hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hs1L],
                by simp only [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6,
                  hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hgpL],
                by simp only [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6,
                  hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, htpL],
                by simp only [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6,
                  hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hx26L],
                by simp only [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6,
                  hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hx27L],
                by simp only [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6,
                  hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, ha1L],
                by simp only [hr17, hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6,
                  hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, ha2L],
                by simp only [hr17, c0s_rf_get_set, reduceCtorEq, ↓reduceIte],
                by simp [BitVec.zero_add]⟩)
          have hpc51c : Int64.ofBitVec ((0x51c#32 : BitVec 32).zeroExtend 64) = pcAt 0#32 0x51c :=
            by
            decide +kernel
          rw [hpc51c]
          refine eventually_trans _ _ _ _ (c0s_leak_prefix _ hGeP)
            fun stG ⟨trG', htrG', ⟨hpG, hdmG, ha0G, hspG, hraG, hs0G, hs1G, hgpG, htpG,
              hx26G, hx27G, ha1G, ha2G, ha5G, hlG⟩⟩ => ?_
          rcases stG with ⟨⟨⟨rfG, dmG, csrsG⟩, pcG⟩, trG⟩
          dsimp only at htrG' hpG hdmG ha0G hspG hraG hs0G hs1G hgpG htpG hx26G hx27G ha1G ha2G
          dsimp only at ha5G hlG
          rw [hpG, hdmG, htrG', hlG]
          refine byteStepCT_jal_step (tgtOff := 0x164) hfdJFold (by
            decide +kernel) (by
            decide +kernel) ?_
          have hpc164 : pcAt 0#32 0x164 = pcAt 0x0008#32 348 := by decide +kernel
          refine .done _ ⟨⟨hpc164, rfl,
            by simp only [c0s_rf_get_set, reduceCtorEq, ↓reduceIte, ha0G],
            by simp only [c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hspG],
            by simp only [c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hraG],
            by simp only [c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hs0G],
            by simp only [c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hs1G],
            by simp only [c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hgpG],
            by simp only [c0s_rf_get_set, reduceCtorEq, ↓reduceIte, htpG],
            by simp only [c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hx26G],
            by simp only [c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hx27G],
            by simp only [c0s_rf_get_set, reduceCtorEq, ↓reduceIte, ha1G],
            by simp only [c0s_rf_get_set, reduceCtorEq, ↓reduceIte, ha2G],
            by simp only [c0s_rf_get_set, reduceCtorEq, ↓reduceIte, ha5G]; rfl⟩,
            by simp [Lpre, BitVec.zero_add]⟩)
    obtain ⟨c2, sh2, ks2, hE2, hrel2, hpc2, hmem2, ha02, hoth2, hdom2, hoff2⟩ :=
      c01_lazy_fold_add_reg_io hrel1 (by rw [hdm1]; exact hlocal₀) hpc1 rfl
        ha01 hra1 ha51 hs01 hs11 hgp1 htp1 hx261 hx271 ha11 ha21 hal halRet (by
          rw [hdm1]; exact hmem)
    have hsp2 : ks2.data.regs.get .sp = sp :=
      (hoth2 .sp (by
        decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
        decide)).trans hsp1
    have hfif2 : sh2.fifos = sh1.fifos :=
      (hE2 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.1
    have hEall := coreIoExec_forall_nil_left hE1 hE2
    exact ⟨c2, sh2, ks2, hEall, hrel2, hpc2,
      by unfold feFreezeWords; simpa only [List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ,
        Option.getD_some] using hmem2,
      ha02, hsp2, hfif2.trans hfif1, fun a => (hdom2 a).trans (hdom1 a),
      bioOffDmemPreserved_trans hdom1 (c01_flt hE1) hoff1 hoff2⟩

/-! ## 2. `c0_pop16` (`0x07b8..0x07c6`) & `c0_push19` (`0x07c6..0x07d4`) Streaming Loops -/

/-- Chunked streaming loop for `c0_pop16_n` (`0x7ba..0x7c4`): pops `vs` (`vs.length ≤ rem`)
from FIFO 0 into `[ptr, ptr + 4*vs.length)`. Exits at `0x7ba` if `vs.length < rem`, else `0x7c4`. -/
theorem c0_pop16_chunk_io {old vs : List (BitVec 32)} {rem : Nat}
    (hlen : old.length = vs.length) (hne : vs ≠ []) (hrem : vs.length ≤ rem) (hr32 : rem ≤ 32)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {ptr : BitVec 32} {rest : List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : c₀.pc = 0x7ba#32) (ha0 : ks₀.data.regs.get .a0 = ptr)
    (ha2 : ks₀.data.regs.get .a2 = BitVec.ofNat 32 rem)
    (hal : isAligned .W32 ptr = true)
    (hloc : ∀ k < vs.length, (ptr + BitVec.ofNat 32 (4 * k)).toNat < 0x1000)
    (hmem : (WordsAt ptr old ⋆ R) ks₀.data.dmem)
    (hfif : (sh₀.fifos.get 0).entries = vs ++ rest) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (c0Pop16LoopPcs vs.length).length →
        CoreIoExec 0 c₀ sh₀ clks c' sh' (vs.map (.fifoPop 0)) (c0Pop16LoopPcs vs.length)) ∧
      BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c' sh' ks' ∧
      c'.pc = (if vs.length = rem then 0x7c4#32 else 0x7ba#32) ∧
      (WordsAt ptr vs ⋆ R) ks'.data.dmem ∧
      ks'.data.regs.get .a0 = ptr + BitVec.ofNat 32 (4 * vs.length) ∧
      ks'.data.regs.get .a2 = BitVec.ofNat 32 (rem - vs.length) ∧
      (∀ r : Reg, r ≠ .a0 → r ≠ .a2 → ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      sh'.fifos = sh₀.fifos.set 0 { entries := rest, lastRead := vs.getLastD 0#32 } ∧
      sh'.eventBits = sh₀.eventBits ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 0 ks₀.data.dmem sh₀ sh' := by
  obtain ⟨_, _, _, _, _, _, hSw, hcStep, hfdBne, _⟩ := c0_subr_checks
  induction vs generalizing old rem c₀ sh₀ ks₀ ptr R with
  | nil => exact absurd rfl hne
  | cons v vs ih =>
    rcases old with _ | ⟨o, old⟩; · cases hlen
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have hmem0 : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec o).At ptr) ⋆ (WordsAt (ptr + 4#32) old ⋆
      R) := by
      simpa only [WordsAt, Std.ExtHashMap.sep_assoc] using hmem
    have hloc0 : ptr.toNat < 0x1000 := by simpa using hloc 0 (by simp)
    have hadd0 : ks₀.data.regs.get .a0 + (0 : Int64).toBitVec.setWidth 32 = ptr := by
      rw [ha0]; simp
    obtain ⟨hE1, hrel1, hmem1, hdom1⟩ :=
      step_sw_popFifo (fid := 0) (base := .a0) (imm := 0) (h0 := 0x7ba / 2) (sz := 4)
        (v := v) (old := o) (rest := vs ++ rest)
        hrel₀ (by rw [hpc₀]) (by decide) hSw (by decide) (by simpa using hfif)
        (hadd0 ▸ hal) (hadd0 ▸ hloc0) (hadd0 ▸ hmem0)
    dsimp only at hE1 hrel1 hmem1 hdom1
    let c1 : BioCoreState := { c₀ with pc := c₀.pc + BitVec.ofNat 32 4 }
    let shPop : BioSharedState := { sh₀ with fifos := sh₀.fifos.set 0 (sh₀.fifos.get 0).pop.2 }
    let sh1 : BioSharedState :=
      bioWriteWord32 0 shPop (ks₀.data.regs.get .a0 + (0 : Int64).toBitVec.setWidth 32) v
    let ks1 : MachineState 32 :=
      { data :=
          { ks₀.data with
            dmem := Mem.storeInt ks₀.data.dmem
              (ks₀.data.regs.get .a0 + (0 : Int64).toBitVec.setWidth 32) 4 v.toInt }
        pc := Int64.ofBitVec ((c₀.pc + BitVec.ofNat 32 4).zeroExtend 64) }
    have hrel1' : BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c1 sh1 ks1 := hrel1
    have hlocal1 : BioLocalSramDom ks1.data.dmem := fun a ha => hlocal₀ a ((hdom1 a).mp ha)
    have hoff1 : bioOffDmemPreserved 0 ks₀.data.dmem sh₀ sh1 := by
      have hlocA : ∀ x : BitVec 32, x.toNat < 0x1000 →
          routeAddr sh₀.filter x = .localRam ((x &&& ~~~3#32).extractLsb' 2 10) := fun x hx => by
        unfold routeAddr; dsimp only
        have h1 : (x &&& ~~~3#32).toNat < 0x1000 := by wnf_omega
        have h2 : ((x &&& ~~~3#32).extractLsb' 28 4 == 0#4) = true := by
          simp only [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat]; omega
        rw [h2]; rfl
      have hal2 : ptr.toNat % 4 = 0 := by
        unfold isAligned at hal; simp only [beq_iff_eq] at hal
        have h0 : (ptr.extractLsb' 0 2).toNat = 0 := by rw [hal]; rfl
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero] at h0; omega
      have hld4 : ∃ i : Int, Mem.loadInt ks₀.data.dmem ptr 4 = some i := by
        let d : MachineData 32 :=
          { regs := BioRegs.toRegFile {}, dmem := ks₀.data.dmem, csrs := {} }
        let ret : BitVec 32 → MachineData 32 → Effects 32 :=
          fun w d' => Effects.done { data := d', pc := Int64.ofBitVec (w.zeroExtend 64) }
        have h1 := load_all_u32_sep (d := d) (v := UInt32.ofBitVec o) (ret := ret)
          (post := fun _ => True) hmem0 hal
        have h2 : (MachineData.load d ptr .W32 ret).All (fun _ => True) := by rw [h1]; trivial
        unfold MachineData.load at h2
        dsimp only [MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits] at h2
        simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Kraken.Effects.All_require_read_access] at h2
        cases hld : Mem.loadInt ks₀.data.dmem ptr 4 with
        | none => rw [hld] at h2; exact False.elim h2
        | some i => exact ⟨i, rfl⟩
      have hwa : ∀ a' : BitVec 32, (a' - ptr).toNat < 4 → a' ∈ ks₀.data.dmem := fun a' hlt => by
        obtain ⟨i, hld⟩ := hld4
        have hb4 : ∀ k < 4, ∃ b, ks₀.data.dmem.get? (ptr + BitVec.ofNat 32 k) = some b := by
          intro k hk
          rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at hld
          simp only [List.range, List.range.loop, List.map, List.mapM, List.mapM.loop, id_eq,
            BitVec.add_zero, Option.bind_eq_bind, Option.map_eq_some_iff] at hld
          rcases hld with ⟨bs, hbs, _⟩
          cases h0 : ks₀.data.dmem.get? ptr with
          | none => rw [h0] at hbs; cases hbs
          | some b0 =>
            rw [h0] at hbs; simp only [Option.bind_some] at hbs
            cases h1 : ks₀.data.dmem.get? (ptr + 1#32) with
            | none => rw [h1] at hbs; cases hbs
            | some b1 =>
              rw [h1] at hbs; simp only [Option.bind_some] at hbs
              cases h2 : ks₀.data.dmem.get? (ptr + 2#32) with
              | none => rw [h2] at hbs; cases hbs
              | some b2 =>
                rw [h2] at hbs; simp only [Option.bind_some] at hbs
                cases h3 : ks₀.data.dmem.get? (ptr + 3#32) with
                | none => rw [h3] at hbs; cases hbs
                | some b3 =>
                  match k, hk with
                  | 0, _ => exact ⟨b0, by simpa using h0⟩
                  | 1, _ => exact ⟨b1, h1⟩
                  | 2, _ => exact ⟨b2, h2⟩
                  | 3, _ => exact ⟨b3, h3⟩
        obtain ⟨b, hb⟩ := hb4 (a' - ptr).toNat hlt
        have heq : ptr + BitVec.ofNat 32 (a' - ptr).toNat = a' := by wnf_omega
        rw [heq] at hb
        exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by
          rw [← Std.ExtHashMap.get?_eq_getElem?,
          hb]; rfl)
      have hsh1Imem : sh1.imems.get 0 =
          (sh₀.imems.get 0).writeMasked ((ptr &&& ~~~3#32).extractLsb' 2 10) v 0b1111#4 := by
        change (bioWriteMasked 0 shPop _ v 0b1111#4).imems.get 0 = _
        rw [hadd0]; unfold bioWriteMasked
        rw [show routeAddr shPop.filter ptr = routeAddr sh₀.filter ptr from rfl, hlocA ptr hloc0]
        simp [shPop, Vec4.get_set_same]
      have hsh1Ext : sh1.extMem = sh₀.extMem := by
        change (bioWriteMasked 0 shPop _ v 0b1111#4).extMem = sh₀.extMem
        rw [hadd0]; unfold bioWriteMasked
        rw [show routeAddr shPop.filter ptr = routeAddr sh₀.filter ptr from rfl, hlocA ptr hloc0]
      refine ⟨fun a hna hfa => ?_, fun w hnw => ?_, fun _ _ => by rw [hsh1Ext]⟩
      · have hge4 : ¬((a - ptr).toNat < 4) := fun hlt => hna (hwa a hlt)
        change bioReadByte 0 (bioWriteMasked 0 shPop _ v 0b1111#4) a = bioReadByte 0 sh₀ a
        rw [hadd0]; unfold bioWriteMasked bioReadByte bioReadWord32
        rw [show routeAddr shPop.filter ptr = routeAddr sh₀.filter ptr from rfl, hlocA ptr hloc0]
        dsimp only
        cases hra : routeAddr sh₀.filter a with
        | localRam widx =>
          have himem : (shPop.imems.set 0 ((shPop.imems.get 0).writeMasked
              ((ptr &&& ~~~3#32).extractLsb' 2 10) v 0b1111#4)).get 0 =
              (sh₀.imems.get 0).writeMasked ((ptr &&& ~~~3#32).extractLsb' 2 10) v 0b1111#4 := by
            simp [shPop, Vec4.get_set_same]
          rw [himem]
          have haLoc : a.toNat < 0x1000 := by
            rcases hfa with hlt | hperi | hmem'
            · exact hlt
            · rw [hra] at hperi; exact nomatch hperi
            · rw [hra] at hmem'; exact nomatch hmem'
          have hneW : widx ≠ (ptr &&& ~~~3#32).extractLsb' 2 10 := by
            intro heq
            have := hlocA a haLoc; rw [this] at hra; cases hra
            exact hge4 (by wnf_omega)
          simp only [WordMem.writeMasked, WordMem.writeWord, WordMem.readWord,
            show (0b1111#4 == 0#4) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            List.lookup, beq_eq_false_iff_ne.mpr hneW]
        | bdmaPeri _ _ | bdmaMem _ _ | bdmaUnmapped => rfl
      · rw [hsh1Imem]
        have hneW : w ≠ (ptr &&& ~~~3#32).extractLsb' 2 10 := by
          intro heq
          have h0 : ((0#20 ++ w ++ 0#2 : BitVec 32) + BitVec.ofNat 32 0 - ptr).toNat < 4 := by
            rw [heq]; wnf_omega
          exact hnw 0 (by decide) (hwa _ h0)
        simp only [WordMem.writeMasked, WordMem.writeWord, WordMem.readWord,
          show (0b1111#4 == 0#4) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          List.lookup, beq_eq_false_iff_ne.mpr hneW]
    have hremSub : BitVec.ofNat 32 rem + (-1#32) = BitVec.ofNat 32 (rem - 1) := by
      rw [show BitVec.ofNat 32 rem = BitVec.ofNat 32 (rem - 1) + 1#32 by
            rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, c0s_bv32_ofNat_add]
            exact congrArg (BitVec.ofNat 32) (by simp only [List.length_cons] at hrem; omega),
          BitVec.add_assoc, show (1#32 : BitVec 32) + (-1#32) = 0#32 from by decide +kernel,
          BitVec.add_zero]
    let taken : Bool := decide (rem ≠ 1)
    let Lstep : LeakTrace 32 := [.fetch 0x7be#32 2, .fetch 0x7c0#32 2, .fetch 0x7c2#32 2,
      .branch taken]
    obtain ⟨c2, sh2, ks2, hE2, hrel2, ⟨hpc2, hdm2, ha02, ha22, hoth2⟩, hdom2, hoff2, hfif2⟩ :=
      step_pure_ev (L := Lstep) (pcs := [0x7be#32, 0x7c0#32, 0x7c2#32])
        (P := fun ks =>
          ks.pc = pcAt 0#32 (if rem = 1 then 0x7c4 else 0x7ba) ∧
          ks.data.dmem = ks1.data.dmem ∧
          ks.data.regs.get .a0 = ptr + 4#32 ∧
          ks.data.regs.get .a2 = BitVec.ofNat 32 (rem - 1) ∧
          ∀ r : Reg, r ≠ .a0 → r ≠ .a2 → ks.data.regs.get r = ks₀.data.regs.get r)
        hrel1' hlocal1 (by simp [Lstep, fetchPcsOfLeak])
        (c0_subr_pure_sub [0x7be, 0x7c0, 0x7c2] (by decide)) (by
          have hp1' : ks1.pc = pcAt 0#32 0x7be := by
            simp only [ks1, hpc₀, pcAt]; decide +kernel
          rcases hks1 : ks1 with ⟨⟨rf1, dm1, csrs1⟩, p1⟩
          rw [hks1] at hp1'; subst hp1'
          have hrf1 : rf1 = ks₀.data.regs := by
            have := congrArg (fun s => s.data.regs) hks1; exact this.symm
          have hStep : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 0) 0#32)
              (fun st => st.ms.pc = pcAt 0#32 0x7c2 ∧ st.ms.data.dmem = dm1 ∧
                st.ms.data.regs.get .a0 = ptr + 4#32 ∧
                st.ms.data.regs.get .a2 = BitVec.ofNat 32 (rem - 1) ∧
                (∀ r : Reg, r ≠ .a0 → r ≠ .a2 → st.ms.data.regs.get r = ks₀.data.regs.get r) ∧
                st.leak = [.fetch 0x7be#32 2, .fetch 0x7c0#32 2])
              ⟨⟨⟨rf1, dm1, csrs1⟩, pcAt 0#32 0x7be⟩, []⟩ :=
            straightLineBlock_sound (cfg := Config.rv32imc) hcStep (by
              refine sl_addi (v := ptr + 4#32) (by rw [hrf1, ha0]; rfl) fun r1 hr1 => ?_
              refine sl_addi (v := BitVec.ofNat 32 (rem - 1)) (by
                simp only [hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hrf1, ha2]; exact hremSub)
                fun r2 hr2 => ?_
              refine ⟨by congr 1, rfl,
                by simp only [hr2, hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte],
                by simp only [hr2, c0s_rf_get_set, reduceCtorEq, ↓reduceIte],
                fun r hna0 hna2 => by
                  rw [hr2, RegFile.get_set_of_ne _ (Ne.symm hna2),
                    hr1, RegFile.get_set_of_ne _ (Ne.symm hna0), hrf1],
                by simp [BitVec.zero_add]⟩)
          refine eventually_trans _ _ _ _ hStep fun st ⟨hp, hdm, ha0', ha2', hoth', hl⟩ => ?_
          rcases st with ⟨⟨⟨rf2, dm2, csrs2⟩, pc2⟩, tr2⟩
          dsimp only at hp hdm ha0' ha2' hoth' hl; rw [hp, hdm, hl]
          refine byteStepCT_bne_step (tgtOff := 0x7ba) hfdBne (by
            decide +kernel) (by
            decide +kernel)
            (fun hNe => ?_) (fun hEq => ?_)
          · have hne1 : rem ≠ 1 := by
              intro h1; subst h1; apply hNe; rw [ha2', RegFile.get_x0]
            refine .done _ ⟨⟨by simp [hne1], rfl, ha0', ha2', hoth'⟩, ?_⟩
            simp [Lstep, taken, hne1, BitVec.zero_add]
          · have h1 : rem = 1 := by
              rw [ha2', RegFile.get_x0] at hEq
              have h := congrArg BitVec.toNat hEq
              simp only [BitVec.toNat_ofNat] at h
              simp only [List.length_cons] at hrem; omega
            refine .done _ ⟨⟨by simp [h1], rfl, ha0', ha2', hoth'⟩, ?_⟩
            simp [Lstep, taken, h1, BitVec.zero_add])
    have hE1' : ∀ clks : List (BitVec 30), clks.length = [0x7ba#32].length →
        CoreIoExec 0 c₀ sh₀ clks c1 sh1 [.fifoPop 0 v] [0x7ba#32] := by
      intro clks hcl
      cases clks with
      | nil => cases hcl
      | cons clk tl =>
        cases tl with
        | nil => simpa only [hpc₀, c1, sh1, shPop] using hE1 clk
        | cons _ _ => cases hcl
    have hE12 := coreIoExec_forall_nil_right hE1' hE2
    have hsh1Fif : sh1.fifos = sh₀.fifos.set 0 { entries := vs ++ rest, lastRead := v } := by
      have hpop : (sh₀.fifos.get 0).pop.2 = { entries := vs ++ rest, lastRead := v } := by
        unfold BioFifo.pop; rw [hfif]; rfl
      have h1 : sh1.fifos = shPop.fifos := by
        change (bioWriteMasked 0 shPop _ v 0b1111#4).fifos = shPop.fifos
        unfold bioWriteMasked; split <;> rfl
      rw [h1]; simp only [shPop, hpop]
    have hsh2Fif : sh2.fifos =
        sh₀.fifos.set 0 { entries := vs ++ rest, lastRead := v } := hfif2.trans hsh1Fif
    have hev2 : sh2.eventBits = sh₀.eventBits :=
      ((hE2 [0#30, 0#30, 0#30] rfl).comm_eq.2.1).trans (hE1 0#30).comm_eq.2.1
    cases vs with
    | nil =>
      cases old with
      | cons _ _ => cases hlen
      | nil =>
        have hrt : ∀ a : BitVec 32, (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a :=
          fun a => by
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
        have hc2Pc : c2.pc = (if 1 = rem then 0x7c4#32 else 0x7ba#32) := by
          have h := hrel2.pcEq; rw [hpc2] at h
          unfold pcAt at h; rw [BitVec.zero_add] at h
          have h' := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
          rw [hrt, hrt] at h'
          by_cases h1 : rem = 1
          · subst h1; simpa using h'.symm
          · have h1' : ¬(1 = rem) := fun he => h1 he.symm
            simpa [h1, h1'] using h'.symm
        have hmem2' : (WordsAt ptr [v] ⋆ R) ks2.data.dmem := by
          rw [hdm2]; dsimp only [ks1]; rw [hadd0] at hmem1 ⊢
          have h1 : WordsAt ptr [v] ⋆ R = (Eq ((UInt32.ofBitVec v).At ptr) ⋆
            (WordsAt (ptr + 4#32) [] ⋆ R)) := by
            simp only [WordsAt, Std.ExtHashMap.sep_assoc]
          rw [h1]; exact hmem1
        refine ⟨c2, sh2, ks2, ?_, hrel2, hc2Pc, hmem2', ha02, ha22, hoth2, hsh2Fif, hev2,
          fun a => (hdom2 a).trans (hdom1 a),
          bioOffDmemPreserved_trans hdom1 (c01_flt hE1') hoff1 hoff2⟩
        simpa only [c0Pop16LoopPcs, List.length_singleton, List.replicate_one, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.map_cons, List.map_nil, List.cons_append,
          List.nil_append] using hE12
    | cons v' vs' =>
      have hremNe1 : rem ≠ 1 := by simp only [List.length_cons] at hrem; omega
      have hrt : ∀ a : BitVec 32, (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a :=
        fun a => by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
      have hc2Pc : c2.pc = 0x7ba#32 := by
        have h := hrel2.pcEq; rw [hpc2, ite_eq_right hremNe1] at h
        unfold pcAt at h; rw [BitVec.zero_add] at h
        have h' := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
        rw [hrt, hrt] at h'; exact h'.symm
      have hmem2Sub : (WordsAt (ptr + 4#32) old ⋆ (Eq ((UInt32.ofBitVec v).At ptr) ⋆
        R)) ks2.data.dmem := by
        rw [hdm2]; dsimp only [ks1]; rw [hadd0] at hmem1 ⊢
        rwa [Std.ExtHashMap.sep_comm_l] at hmem1
      have hloc' : ∀ k < (v' :: vs').length,
        (ptr + 4#32 + BitVec.ofNat 32 (4 * k)).toNat < 0x1000 := by
        intro k hk
        have h1 := hloc (k + 1) (by simp only [List.length_cons] at hk ⊢; omega)
        have heq : ptr + 4#32 + BitVec.ofNat 32 (4 * k) = ptr + BitVec.ofNat 32 (4 * (k + 1)) := by
          rw [BitVec.add_assoc]; apply congrArg (ptr + ·)
          rw [show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl, c0s_bv32_ofNat_add]
          exact congrArg (BitVec.ofNat 32) (by omega)
        rwa [heq]
      obtain ⟨c3, sh3, ks3, hE3, hrel3, hpc3, hmem3, ha03, ha23, hoth3, hfif3, hev3, hdom3,
        hoff3⟩ :=
        ih (rem := rem - 1) hlen (by simp) (by simp only [List.length_cons] at hrem ⊢; omega)
          (by omega) hrel2 (fun a ha => hlocal1 a ((hdom2 a).mp ha)) hc2Pc ha02 ha22
          (c0s_aligned4_add4 hal) hloc' hmem2Sub (by rw [hsh2Fif, Vec4.get_set_same])
      have hEall := coreIoExec_forall_trans hE12 hE3
      have hmem3' : (WordsAt ptr (v :: v' :: vs') ⋆ R) ks3.data.dmem := by
        have h1 : WordsAt ptr (v :: v' :: vs') ⋆ R =
            (Eq ((UInt32.ofBitVec v).At ptr) ⋆ (WordsAt (ptr + 4#32) (v' :: vs') ⋆ R)) := by
          simp only [WordsAt, Std.ExtHashMap.sep_assoc]
        rw [h1]; rwa [Std.ExtHashMap.sep_comm_l] at hmem3
      have ha03' : ks3.data.regs.get .a0 = ptr + BitVec.ofNat 32 (4 * (v :: v' :: vs').length) := by
        rw [ha03, BitVec.add_assoc]; apply congrArg (ptr + ·)
        rw [show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl, c0s_bv32_ofNat_add]
        exact congrArg (BitVec.ofNat 32) (by simp only [List.length_cons]; omega)
      have ha23' : ks3.data.regs.get .a2 = BitVec.ofNat 32 (rem - (v :: v' :: vs').length) := by
        rw [ha23]; exact congrArg (BitVec.ofNat 32) (by simp only [List.length_cons]; omega)
      have hpc3' : c3.pc = (if (v :: v' :: vs').length = rem then 0x7c4#32 else 0x7ba#32) := by
        rw [hpc3]
        by_cases h : (v' :: vs').length = rem - 1
        · have h' : (v :: v' :: vs').length = rem := by simp only [List.length_cons] at h ⊢; omega
          rw [ite_eq_left h, ite_eq_left h']
        · have h' : (v :: v' :: vs').length ≠ rem := by simp only [List.length_cons] at h ⊢; omega
          rw [ite_eq_right h, ite_eq_right h']
      have hdom12 : ∀ a, a ∈ ks2.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => (hdom2 a).trans (hdom1 a)
      refine ⟨c3, sh3, ks3, ?_, hrel3, hpc3', hmem3', ha03', ha23',
        fun r hna0 hna2 => (hoth3 r hna0 hna2).trans (hoth2 r hna0 hna2),
        by rw [hfif3, hsh2Fif, c0s_vec4_set_set_same]; rfl, hev3.trans hev2,
        fun a => (hdom3 a).trans (hdom12 a),
        bioOffDmemPreserved_trans hdom12 (c01_flt hE12)
          (bioOffDmemPreserved_trans hdom1 (c01_flt hE1') hoff1 hoff2) hoff3⟩
      simpa only [c0Pop16LoopPcs, List.length_cons, List.replicate_succ, List.flatten_cons,
        List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.append_assoc] using hEall

/-- **Core 0 `c0_pop16_n` (`0x07ba..0x07c6`)**: pops `vs` (`1 ≤ len ≤ 8`) from FIFO 0 and returns.
-/
theorem c0_pop16_n_io {old vs : List (BitVec 32)}
    (hlen : old.length = vs.length) (hne : vs ≠ []) (h8 : vs.length ≤ 32)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {ptr retAddr : BitVec 32} {rest : List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : c₀.pc = 0x7ba#32) (ha0 : ks₀.data.regs.get .a0 = ptr)
    (ha2 : ks₀.data.regs.get .a2 = BitVec.ofNat 32 vs.length)
    (hra : ks₀.data.regs.get .ra = retAddr) (halRet : retAddr.getLsbD 0 = false)
    (hal : isAligned .W32 ptr = true)
    (hloc : ∀ k < vs.length, (ptr + BitVec.ofNat 32 (4 * k)).toNat < 0x1000)
    (hmem : (WordsAt ptr old ⋆ R) ks₀.data.dmem)
    (hfif : (sh₀.fifos.get 0).entries = vs ++ rest) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (c0Pop16NPcs vs.length).length →
        CoreIoExec 0 c₀ sh₀ clks c' sh' (vs.map (.fifoPop 0)) (c0Pop16NPcs vs.length)) ∧
      BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
      (WordsAt ptr vs ⋆ R) ks'.data.dmem ∧
      (∀ r : Reg, r ≠ .a0 → r ≠ .a2 → ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      sh'.fifos = sh₀.fifos.set 0 { entries := rest, lastRead := vs.getLastD 0#32 } ∧
      sh'.eventBits = sh₀.eventBits ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 0 ks₀.data.dmem sh₀ sh' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hfdRet, _⟩ := c0_subr_checks
  obtain ⟨c1, sh1, ks1, hE1, hrel1, hpc1, hmem1, _, _, hoth1, hfif1, hev1, hdom1, hoff1⟩ :=
    c0_pop16_chunk_io (rem := vs.length) hlen hne (Nat.le_refl _) h8 hrel₀ hlocal₀ hpc₀ ha0 ha2
      hal hloc hmem hfif
  simp only [↓reduceIte] at hpc1
  obtain ⟨c2, sh2, ks2, hE2, hrel2, ⟨hpc2, hdm2, hrf2⟩, hdom2, hoff2, hfif2⟩ :=
    step_pure_ev (L := [.fetch 0x7c4#32 2, .jalr retAddr]) (pcs := [0x7c4#32])
      (P := fun ks => ks.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
        ks.data.dmem = ks1.data.dmem ∧ ks.data.regs = ks1.data.regs)
      hrel1 (fun a ha => hlocal₀ a ((hdom1 a).mp ha)) (by simp [fetchPcsOfLeak])
      (c0_subr_pure_sub [0x7c4] (by decide)) (by
        rcases hks1 : ks1 with ⟨⟨rf1, dm1, csrs1⟩, p1⟩
        have hp1' : p1 = pcAt 0#32 0x7c4 := by
          have := hrel1.pcEq; rw [hks1, hpc1] at this; unfold pcAt; rw [BitVec.zero_add]; exact this
        rw [hp1']
        have hra1 : rf1.get .ra = retAddr := by
          have h := hoth1 .ra (by decide) (by decide); rw [hks1] at h; exact h.trans hra
        refine byteStepCT_jr_done (linkReg := .ra) (linkVal := retAddr) hfdRet hra1 halRet
          ⟨⟨rfl, rfl, rfl⟩, by simp [BitVec.zero_add]⟩)
  exact ⟨c2, sh2, ks2, coreIoExec_forall_nil_right hE1 hE2, hrel2, hpc2, by rwa [hdm2],
    fun r hna0 hna2 => by rw [hrf2]; exact hoth1 r hna0 hna2,
    hfif2.trans hfif1, ((hE2 [0#30] rfl).comm_eq.2.1).trans hev1,
    fun a => (hdom2 a).trans (hdom1 a),
    bioOffDmemPreserved_trans hdom1 (c01_flt hE1) hoff1 hoff2⟩

/-- **Core 0 `c0_pop16_8` (`0x07b8..0x07c6`)**: pops 8 words from FIFO 0 and returns. -/
theorem c0_pop16_8_io {old vs : List (BitVec 32)}
    (ho : old.length = 8) (hv : vs.length = 8)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {ptr retAddr : BitVec 32} {rest : List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 0x7b8) (ha0 : ks₀.data.regs.get .a0 = ptr)
    (hra : ks₀.data.regs.get .ra = retAddr) (halRet : retAddr.getLsbD 0 = false)
    (hal : isAligned .W32 ptr = true)
    (hloc : ∀ k < 8, (ptr + BitVec.ofNat 32 (4 * k)).toNat < 0x1000)
    (hmem : (WordsAt ptr old ⋆ R) ks₀.data.dmem)
    (hfif : (sh₀.fifos.get 0).entries = vs ++ rest) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c0Pop16_8Pcs.length →
        CoreIoExec 0 c₀ sh₀ clks c' sh' (vs.map (.fifoPop 0)) c0Pop16_8Pcs) ∧
      BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
      (WordsAt ptr vs ⋆ R) ks'.data.dmem ∧
      (∀ r : Reg, r ≠ .a0 → r ≠ .a2 → ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      sh'.fifos = sh₀.fifos.set 0 { entries := rest, lastRead := vs.getLastD 0#32 } ∧
      sh'.eventBits = sh₀.eventBits ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 0 ks₀.data.dmem sh₀ sh' := by
  obtain ⟨_, _, _, _, _, hcLi, _⟩ := c0_subr_checks
  obtain ⟨c1, sh1, ks1, hE1, hrel1, ⟨hpc1, hdm1, ha01, ha21, hra1, hoth1⟩, hdom1, hoff1, hfif1⟩ :=
    step_pure_ev (L := [.fetch 0x7b8#32 2]) (pcs := [0x7b8#32])
      (P := fun ks => ks.pc = pcAt 0#32 0x7ba ∧ ks.data.dmem = ks₀.data.dmem ∧
        ks.data.regs.get .a0 = ptr ∧ ks.data.regs.get .a2 = 8#32 ∧ ks.data.regs.get .ra = retAddr ∧
        ∀ r : Reg, r ≠ .a2 → ks.data.regs.get r = ks₀.data.regs.get r)
      hrel₀ hlocal₀ (by
        simp [fetchPcsOfLeak]) (c0_subr_pure_sub [0x7b8] (by decide)) (by
        rcases hks0 : ks₀ with ⟨⟨rf0, dm0, csrs0⟩, p0⟩
        rw [hks0] at hpc₀ ha0 hra; dsimp only at hpc₀ ha0 hra; subst hpc₀
        exact straightLineBlock_sound (cfg := Config.rv32imc) hcLi (by
          refine sl_addi (v := 8#32) (by rw [RegFile.get_x0]; rfl) fun r1 hr1 => ?_
          refine ⟨⟨by congr 1, rfl,
            by simp only [hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, ha0],
            by simp only [hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte],
            by simp only [hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hra],
            fun r hna2 => by rw [hr1, RegFile.get_set_of_ne _ (Ne.symm hna2)]⟩,
            by simp [BitVec.zero_add]⟩))
  have hc1Pc : c1.pc = 0x7ba#32 := by
    have h := hrel1.pcEq; rw [hpc1] at h
    have := congrArg (fun x => x.toBitVec.setWidth 32) h; simpa [pcAt] using this.symm
  obtain ⟨c2, sh2, ks2, hE2, hrel2, hpc2, hmem2, hoth2, hfif2, hev2, hdom2, hoff2⟩ :=
    c0_pop16_n_io (old := old) (vs := vs) (ho.trans hv.symm) (by
      intro hn; rw [hn] at hv; cases hv) (by omega)
      hrel1 (by rw [hdm1]; exact hlocal₀) hc1Pc ha01 (by rw [hv]; exact ha21) hra1 halRet hal
      (by simpa [hv] using hloc) (by rw [hdm1]; exact hmem) (by rw [hfif1]; exact hfif)
  have hEall := coreIoExec_forall_nil_left hE1 hE2
  rw [hv] at hEall
  exact ⟨c2, sh2, ks2, hEall, hrel2, hpc2, hmem2,
    fun r hna0 hna2 => (hoth2 r hna0 hna2).trans (hoth1 r hna2),
    by rw [hfif2, hfif1], hev2.trans (hE1 [0#30] rfl).comm_eq.2.1,
    fun a => (hdom2 a).trans (hdom1 a),
    bioOffDmemPreserved_trans hdom1 (c01_flt hE1) hoff1 hoff2⟩

/-- Chunked streaming loop for `c0_push19_n` (`0x7c8..0x7d2`): pushes `ws` (`ws.length ≤ rem`)
to FIFO 3. Exits at `0x7c8` if `ws.length < rem`, else `0x7d2`. -/
theorem c0_push19_chunk_io {ws : List (BitVec 32)} {rem : Nat}
    (hne : ws ≠ []) (hrem : ws.length ≤ rem) (hr32 : rem ≤ 32)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {ptr : BitVec 32} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : c₀.pc = 0x7c8#32) (ha0 : ks₀.data.regs.get .a0 = ptr)
    (ha2 : ks₀.data.regs.get .a2 = BitVec.ofNat 32 rem)
    (hal : isAligned .W32 ptr = true) (hmem : (WordsAt ptr ws ⋆ R) ks₀.data.dmem)
    (hcap : (sh₀.fifos.get 3).entries.length + ws.length ≤ 8) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (c0Push19LoopPcs ws.length).length →
        CoreIoExec 0 c₀ sh₀ clks c' sh' (ws.map (.fifoPush 3)) (c0Push19LoopPcs ws.length)) ∧
      BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c' sh' ks' ∧
      c'.pc = (if ws.length = rem then 0x7d2#32 else 0x7c8#32) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .a0 = ptr + BitVec.ofNat 32 (4 * ws.length) ∧
      ks'.data.regs.get .a2 = BitVec.ofNat 32 (rem - ws.length) ∧
      (∀ r : Reg, r ≠ .a0 → r ≠ .a2 → ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      sh'.fifos = sh₀.fifos.set 3 (ws.foldl BioFifo.push (sh₀.fifos.get 3)) ∧
      sh'.eventBits = sh₀.eventBits ∧
      bioOffDmemPreserved 0 ks₀.data.dmem sh₀ sh' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hLw, hcStep, hfdBne, _⟩ := c0_subr_checks
  induction ws generalizing rem c₀ sh₀ ks₀ ptr R with
  | nil => exact absurd rfl hne
  | cons w ws ih =>
    have hmem0 : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec w).At ptr) ⋆ (WordsAt (ptr + 4#32) ws ⋆
      R) := by
      simpa only [WordsAt, Std.ExtHashMap.sep_assoc] using hmem
    have hwr : (sh₀.fifos.get 3).writable = true := by
      unfold BioFifo.writable bioFifoDepth; simp only [decide_eq_true_eq]
      simp only [List.length_cons] at hcap; omega
    have hadd0 : ks₀.data.regs.get .a0 + (0 : Int64).toBitVec.setWidth 32 = ptr := by
      rw [ha0]; exact BitVec.add_zero ptr
    obtain ⟨hE1, hrel1⟩ :=
      step_lw_pushFifo (fid := 3) (base := .a0) (imm := 0) (h0 := 0x7c8 / 2) (sz := 4)
        (v := w) hrel₀ (by rw [hpc₀]) (by decide) hLw (by decide) hwr
        (hadd0 ▸ hal) (hadd0 ▸ hmem0)
    let c1 : BioCoreState := { c₀ with pc := c₀.pc + BitVec.ofNat 32 4 }
    let sh1 : BioSharedState := { sh₀ with fifos := sh₀.fifos.set 3 ((sh₀.fifos.get 3).push w) }
    let ks1 : MachineState 32 :=
      { data := ks₀.data, pc := Int64.ofBitVec ((c₀.pc + BitVec.ofNat 32 4).zeroExtend 64) }
    have hrel1' : BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c1 sh1 ks1 := hrel1
    have hremSub : BitVec.ofNat 32 rem + (-1#32) = BitVec.ofNat 32 (rem - 1) := by
      rw [show BitVec.ofNat 32 rem = BitVec.ofNat 32 (rem - 1) + 1#32 by
            rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, c0s_bv32_ofNat_add]
            exact congrArg (BitVec.ofNat 32) (by simp only [List.length_cons] at hrem; omega),
          BitVec.add_assoc, show (1#32 : BitVec 32) + (-1#32) = 0#32 from by decide +kernel,
          BitVec.add_zero]
    let taken : Bool := decide (rem ≠ 1)
    let Lstep : LeakTrace 32 := [.fetch 0x7cc#32 2, .fetch 0x7ce#32 2, .fetch 0x7d0#32 2,
      .branch taken]
    obtain ⟨c2, sh2, ks2, hE2, hrel2, ⟨hpc2, hdm2, ha02, ha22, hoth2⟩, hdom2, hoff2, hfif2⟩ :=
      step_pure_ev (L := Lstep) (pcs := [0x7cc#32, 0x7ce#32, 0x7d0#32])
        (P := fun ks =>
          ks.pc = pcAt 0#32 (if rem = 1 then 0x7d2 else 0x7c8) ∧
          ks.data.dmem = ks₀.data.dmem ∧
          ks.data.regs.get .a0 = ptr + 4#32 ∧
          ks.data.regs.get .a2 = BitVec.ofNat 32 (rem - 1) ∧
          ∀ r : Reg, r ≠ .a0 → r ≠ .a2 → ks.data.regs.get r = ks₀.data.regs.get r)
        hrel1' hlocal₀ (by simp [Lstep, fetchPcsOfLeak])
        (c0_subr_pure_sub [0x7cc, 0x7ce, 0x7d0] (by decide)) (by
          have hp1' : ks1.pc = pcAt 0#32 0x7cc := by
            simp only [ks1, hpc₀, pcAt]; decide +kernel
          rcases hks1 : ks1 with ⟨⟨rf1, dm1, csrs1⟩, p1⟩
          rw [hks1] at hp1'; subst hp1'
          have hrf1 : rf1 = ks₀.data.regs := (congrArg (fun s => s.data.regs) hks1).symm
          have hdm1 : dm1 = ks₀.data.dmem := (congrArg (fun s => s.data.dmem) hks1).symm
          have hStep : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 0) 0#32)
              (fun st => st.ms.pc = pcAt 0#32 0x7d0 ∧ st.ms.data.dmem = ks₀.data.dmem ∧
                st.ms.data.regs.get .a0 = ptr + 4#32 ∧
                st.ms.data.regs.get .a2 = BitVec.ofNat 32 (rem - 1) ∧
                (∀ r : Reg, r ≠ .a0 → r ≠ .a2 → st.ms.data.regs.get r = ks₀.data.regs.get r) ∧
                st.leak = [.fetch 0x7cc#32 2, .fetch 0x7ce#32 2])
              ⟨⟨⟨rf1, dm1, csrs1⟩, pcAt 0#32 0x7cc⟩, []⟩ :=
            straightLineBlock_sound (cfg := Config.rv32imc) hcStep (by
              refine sl_addi (v := ptr + 4#32) (by rw [hrf1, ha0]; rfl) fun r1 hr1 => ?_
              refine sl_addi (v := BitVec.ofNat 32 (rem - 1)) (by
                simp only [hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hrf1, ha2]; exact hremSub)
                fun r2 hr2 => ?_
              refine ⟨by congr 1, hdm1,
                by simp only [hr2, hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte],
                by simp only [hr2, c0s_rf_get_set, reduceCtorEq, ↓reduceIte],
                fun r hna0 hna2 => by
                  rw [hr2, RegFile.get_set_of_ne _ (Ne.symm hna2),
                    hr1, RegFile.get_set_of_ne _ (Ne.symm hna0), hrf1],
                by simp [BitVec.zero_add]⟩)
          refine eventually_trans _ _ _ _ hStep fun st ⟨hp, hdm, ha0', ha2', hoth', hl⟩ => ?_
          rcases st with ⟨⟨⟨rf2, dm2, csrs2⟩, pc2⟩, tr2⟩
          dsimp only at hp hdm ha0' ha2' hoth' hl; rw [hp, hdm, hl]
          refine byteStepCT_bne_step (tgtOff := 0x7c8) hfdBne (by
            decide +kernel) (by
            decide +kernel)
            (fun hNe => ?_) (fun hEq => ?_)
          · have hne1 : rem ≠ 1 := by
              intro h1; subst h1; apply hNe; rw [ha2', RegFile.get_x0]
            refine .done _ ⟨⟨by simp [hne1], rfl, ha0', ha2', hoth'⟩, ?_⟩
            simp [Lstep, taken, hne1, BitVec.zero_add]
          · have h1 : rem = 1 := by
              rw [ha2', RegFile.get_x0] at hEq
              have h := congrArg BitVec.toNat hEq
              simp only [BitVec.toNat_ofNat] at h
              simp only [List.length_cons] at hrem; omega
            refine .done _ ⟨⟨by simp [h1], rfl, ha0', ha2', hoth'⟩, ?_⟩
            simp [Lstep, taken, h1, BitVec.zero_add])
    have hE1' : ∀ clks : List (BitVec 30), clks.length = [0x7c8#32].length →
        CoreIoExec 0 c₀ sh₀ clks c1 sh1 [.fifoPush 3 w] [0x7c8#32] := by
      intro clks hcl
      cases clks with
      | nil => cases hcl
      | cons clk tl =>
        cases tl with
        | nil => simpa only [hpc₀, c1, sh1] using hE1 clk
        | cons _ _ => cases hcl
    have hE12 := coreIoExec_forall_nil_right hE1' hE2
    have hoff12 : bioOffDmemPreserved 0 ks₀.data.dmem sh₀ sh2 :=
      bioOffDmemPreserved_trans (fun _ => Iff.rfl) rfl
        ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ hoff2
    have hev2 : sh2.eventBits = sh₀.eventBits := (hE2 [0#30, 0#30, 0#30] rfl).comm_eq.2.1
    cases ws with
    | nil =>
      have hrt : ∀ a : BitVec 32, (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a :=
        fun a => by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
      have hc2Pc : c2.pc = (if 1 = rem then 0x7d2#32 else 0x7c8#32) := by
        have h := hrel2.pcEq; rw [hpc2] at h
        unfold pcAt at h; rw [BitVec.zero_add] at h
        have h' := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
        rw [hrt, hrt] at h'
        by_cases h1 : rem = 1
        · subst h1; simpa using h'.symm
        · have h1' : ¬(1 = rem) := fun he => h1 he.symm
          simpa [h1, h1'] using h'.symm
      refine ⟨c2, sh2, ks2, ?_, hrel2, hc2Pc, hdm2, ha02, ha22, hoth2, hfif2, hev2, hoff12⟩
      simpa only [c0Push19LoopPcs, List.length_singleton, List.replicate_one, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append] using hE12
    | cons w' ws' =>
      have hremNe1 : rem ≠ 1 := by simp only [List.length_cons] at hrem; omega
      have hrt : ∀ a : BitVec 32, (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a :=
        fun a => by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
      have hc2Pc : c2.pc = 0x7c8#32 := by
        have h := hrel2.pcEq; rw [hpc2, ite_eq_right hremNe1] at h
        unfold pcAt at h; rw [BitVec.zero_add] at h
        have h' := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
        rw [hrt, hrt] at h'; exact h'.symm
      have hmem2Sub : (WordsAt (ptr + 4#32) (w' :: ws') ⋆ (Eq ((UInt32.ofBitVec w).At ptr) ⋆
        R)) ks2.data.dmem := by
        rw [hdm2]; rwa [Std.ExtHashMap.sep_comm_l] at hmem0
      have hcap2 : (sh2.fifos.get 3).entries.length + (w' :: ws').length ≤ 8 := by
        rw [hfif2]; simp only [sh1, Vec4.get_set_same, bioFifo_push_entries _ _ hwr,
          List.length_append, List.length_singleton]
        simp only [List.length_cons] at hcap ⊢; omega
      obtain ⟨c3, sh3, ks3, hE3, hrel3, hpc3, hdm3, ha03, ha23, hoth3, hfif3, hev3, hoff3⟩ :=
        ih (rem := rem - 1) (by simp) (by simp only [List.length_cons] at hrem ⊢; omega)
          (by omega) hrel2 (by rw [hdm2]; exact hlocal₀) hc2Pc ha02 ha22
          (c0s_aligned4_add4 hal) hmem2Sub hcap2
      have hEall := coreIoExec_forall_trans hE12 hE3
      have ha03' : ks3.data.regs.get .a0 = ptr + BitVec.ofNat 32 (4 * (w :: w' :: ws').length) := by
        rw [ha03, BitVec.add_assoc]; apply congrArg (ptr + ·)
        rw [show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl, c0s_bv32_ofNat_add]
        exact congrArg (BitVec.ofNat 32) (by simp only [List.length_cons]; omega)
      have ha23' : ks3.data.regs.get .a2 = BitVec.ofNat 32 (rem - (w :: w' :: ws').length) := by
        rw [ha23]; exact congrArg (BitVec.ofNat 32) (by simp only [List.length_cons]; omega)
      have hpc3' : c3.pc = (if (w :: w' :: ws').length = rem then 0x7d2#32 else 0x7c8#32) := by
        rw [hpc3]
        by_cases h : (w' :: ws').length = rem - 1
        · have h' : (w :: w' :: ws').length = rem := by simp only [List.length_cons] at h ⊢; omega
          rw [ite_eq_left h, ite_eq_left h']
        · have h' : (w :: w' :: ws').length ≠ rem := by simp only [List.length_cons] at h ⊢; omega
          rw [ite_eq_right h, ite_eq_right h']
      refine ⟨c3, sh3, ks3, ?_, hrel3, hpc3', hdm3.trans hdm2, ha03', ha23',
        fun r hna0 hna2 => (hoth3 r hna0 hna2).trans (hoth2 r hna0 hna2),
        by rw [hfif3, hfif2]; simp only [sh1, Vec4.get_set_same, c0s_vec4_set_set_same,
          List.foldl_cons],
        hev3.trans hev2,
        bioOffDmemPreserved_trans hdom2 (c01_flt hE12) hoff12 hoff3⟩
      simpa only [c0Push19LoopPcs, List.length_cons, List.replicate_succ, List.flatten_cons,
        List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.append_assoc] using hEall

/-- **Core 0 `c0_push19_n` (`0x07c8..0x07d4`)**: pushes `ws` to FIFO 3 and returns. -/
theorem c0_push19_n_io {ws : List (BitVec 32)} (hne : ws ≠ []) (h32 : ws.length ≤ 32)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {ptr retAddr : BitVec 32} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : c₀.pc = 0x7c8#32) (ha0 : ks₀.data.regs.get .a0 = ptr)
    (ha2 : ks₀.data.regs.get .a2 = BitVec.ofNat 32 ws.length)
    (hra : ks₀.data.regs.get .ra = retAddr) (halRet : retAddr.getLsbD 0 = false)
    (hal : isAligned .W32 ptr = true) (hmem : (WordsAt ptr ws ⋆ R) ks₀.data.dmem)
    (hcap : (sh₀.fifos.get 3).entries.length + ws.length ≤ 8) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (c0Push19NPcs ws.length).length →
        CoreIoExec 0 c₀ sh₀ clks c' sh' (ws.map (.fifoPush 3)) (c0Push19NPcs ws.length)) ∧
      BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      (∀ r : Reg, r ≠ .a0 → r ≠ .a2 → ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      sh'.fifos = sh₀.fifos.set 3 (ws.foldl BioFifo.push (sh₀.fifos.get 3)) ∧
      sh'.eventBits = sh₀.eventBits ∧
      bioOffDmemPreserved 0 ks₀.data.dmem sh₀ sh' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hfdRet, _⟩ := c0_subr_checks
  obtain ⟨c1, sh1, ks1, hE1, hrel1, hpc1, hdm1, _, _, hoth1, hfif1, hev1, hoff1⟩ :=
    c0_push19_chunk_io (rem := ws.length) hne (Nat.le_refl _) h32 hrel₀ hlocal₀ hpc₀ ha0 ha2
      hal hmem hcap
  simp only [↓reduceIte] at hpc1
  obtain ⟨c2, sh2, ks2, hE2, hrel2, ⟨hpc2, hdm2, hrf2⟩, _, hoff2, hfif2⟩ :=
    step_pure_ev (L := [.fetch 0x7d2#32 2, .jalr retAddr]) (pcs := [0x7d2#32])
      (P := fun ks => ks.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
        ks.data.dmem = ks1.data.dmem ∧ ks.data.regs = ks1.data.regs)
      hrel1 (by rw [hdm1]; exact hlocal₀) (by simp [fetchPcsOfLeak])
      (c0_subr_pure_sub [0x7d2] (by decide)) (by
        rcases hks1 : ks1 with ⟨⟨rf1, dm1, csrs1⟩, p1⟩
        have hp1' : p1 = pcAt 0#32 0x7d2 := by
          have := hrel1.pcEq; rw [hks1, hpc1] at this; unfold pcAt; rw [BitVec.zero_add]; exact this
        rw [hp1']
        have hra1 : rf1.get .ra = retAddr := by
          have h := hoth1 .ra (by decide) (by decide); rw [hks1] at h; exact h.trans hra
        refine byteStepCT_jr_done (linkReg := .ra) (linkVal := retAddr) hfdRet hra1 halRet
          ⟨⟨rfl, rfl, rfl⟩, by simp [BitVec.zero_add]⟩)
  exact ⟨c2, sh2, ks2, coreIoExec_forall_nil_right hE1 hE2, hrel2, hpc2, hdm2.trans hdm1,
    fun r hna0 hna2 => by rw [hrf2]; exact hoth1 r hna0 hna2,
    hfif2.trans hfif1, ((hE2 [0#30] rfl).comm_eq.2.1).trans hev1,
    bioOffDmemPreserved_trans (fun a => by rw [hdm1]) (c01_flt hE1) hoff1 hoff2⟩

/-- **Core 0 `c0_push19_8` (`0x07c6..0x07d4`)**: pushes 8 words to FIFO 3 and returns. -/
theorem c0_push19_8_io {ws : List (BitVec 32)} (hw : ws.length = 8)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {ptr retAddr : BitVec 32} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 0x7c6) (ha0 : ks₀.data.regs.get .a0 = ptr)
    (hra : ks₀.data.regs.get .ra = retAddr) (halRet : retAddr.getLsbD 0 = false)
    (hal : isAligned .W32 ptr = true) (hmem : (WordsAt ptr ws ⋆ R) ks₀.data.dmem)
    (hcap : (sh₀.fifos.get 3).entries.length + 8 ≤ 8) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c0Push19_8Pcs.length →
        CoreIoExec 0 c₀ sh₀ clks c' sh' (ws.map (.fifoPush 3)) c0Push19_8Pcs) ∧
      BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      (∀ r : Reg, r ≠ .a0 → r ≠ .a2 → ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      sh'.fifos = sh₀.fifos.set 3 (ws.foldl BioFifo.push (sh₀.fifos.get 3)) ∧
      sh'.eventBits = sh₀.eventBits ∧
      bioOffDmemPreserved 0 ks₀.data.dmem sh₀ sh' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hcLi, _⟩ := c0_subr_checks
  obtain ⟨c1, sh1, ks1, hE1, hrel1, ⟨hpc1, hdm1, ha01, ha21, hra1, hoth1⟩, hdom1, hoff1, hfif1⟩ :=
    step_pure_ev (L := [.fetch 0x7c6#32 2]) (pcs := [0x7c6#32])
      (P := fun ks => ks.pc = pcAt 0#32 0x7c8 ∧ ks.data.dmem = ks₀.data.dmem ∧
        ks.data.regs.get .a0 = ptr ∧ ks.data.regs.get .a2 = 8#32 ∧ ks.data.regs.get .ra = retAddr ∧
        ∀ r : Reg, r ≠ .a2 → ks.data.regs.get r = ks₀.data.regs.get r)
      hrel₀ hlocal₀ (by
        simp [fetchPcsOfLeak]) (c0_subr_pure_sub [0x7c6] (by decide)) (by
        rcases hks0 : ks₀ with ⟨⟨rf0, dm0, csrs0⟩, p0⟩
        rw [hks0] at hpc₀ ha0 hra; dsimp only at hpc₀ ha0 hra; subst hpc₀
        exact straightLineBlock_sound (cfg := Config.rv32imc) hcLi (by
          refine sl_addi (v := 8#32) (by rw [RegFile.get_x0]; rfl) fun r1 hr1 => ?_
          refine ⟨⟨by congr 1, rfl,
            by simp only [hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, ha0],
            by simp only [hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte],
            by simp only [hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hra],
            fun r hna2 => by rw [hr1, RegFile.get_set_of_ne _ (Ne.symm hna2)]⟩,
            by simp [BitVec.zero_add]⟩))
  have hc1Pc : c1.pc = 0x7c8#32 := by
    have h := hrel1.pcEq; rw [hpc1] at h
    have := congrArg (fun x => x.toBitVec.setWidth 32) h; simpa [pcAt] using this.symm
  obtain ⟨c2, sh2, ks2, hE2, hrel2, hpc2, hdm2, hoth2, hfif2, hev2, hoff2⟩ :=
    c0_push19_n_io (ws := ws) (by intro hn; rw [hn] at hw; cases hw) (by omega)
      hrel1 (by rw [hdm1]; exact hlocal₀) hc1Pc ha01 (by rw [hw]; exact ha21) hra1 halRet hal
      (by rw [hdm1]; exact hmem) (by rw [hfif1, hw]; exact hcap)
  have hEall := coreIoExec_forall_nil_left hE1 hE2
  rw [hw] at hEall
  exact ⟨c2, sh2, ks2, hEall, hrel2, hpc2, hdm2.trans hdm1,
    fun r hna0 hna2 => (hoth2 r hna0 hna2).trans (hoth1 r hna2),
    by rw [hfif2, hfif1], hev2.trans (hE1 [0#30] rfl).comm_eq.2.1,
    bioOffDmemPreserved_trans hdom1 (c01_flt hE1) hoff1 hoff2⟩

/-! ## 3. `c0_ev1`, `c0_wait_ev`, `c0_sg_step`, and `c0_cmov8` -/

/-- **Core 0 `c0_ev1` (`0x07d4..0x07da`)**: sets event bit 1 (`evSet 2#24`) and returns. -/
theorem c0_ev1_io
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32} {retAddr : BitVec 32}
    (hrel₀ : BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 0x7d4)
    (hra : ks₀.data.regs.get .ra = retAddr) (halRet : retAddr.getLsbD 0 = false) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c0Ev1Pcs.length →
        CoreIoExec 0 c₀ sh₀ clks c' sh' [.evSet ((2#32).extractLsb' 0 24)] c0Ev1Pcs) ∧
      BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      (∀ r : Reg, r ≠ .a3 → ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      sh'.fifos = sh₀.fifos ∧ sh'.eventBits = (sh₀.eventBits ||| (2#32).extractLsb' 0 24) ∧
      bioOffDmemPreserved 0 ks₀.data.dmem sh₀ sh' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcLi, hSet, hfdRet, _⟩ := c0_subr_checks
  obtain ⟨c1, sh1, ks1, hE1, hrel1, ⟨hpc1, hdm1, ha31, hra1, hoth1⟩, hdom1, hoff1, hfif1⟩ :=
    step_pure_ev (L := [.fetch 0x7d4#32 2]) (pcs := [0x7d4#32])
      (P := fun ks => ks.pc = pcAt 0#32 0x7d6 ∧ ks.data.dmem = ks₀.data.dmem ∧
        ks.data.regs.get .a3 = 2#32 ∧ ks.data.regs.get .ra = retAddr ∧
        ∀ r : Reg, r ≠ .a3 → ks.data.regs.get r = ks₀.data.regs.get r)
      hrel₀ hlocal₀ (by
        simp [fetchPcsOfLeak]) (c0_subr_pure_sub [0x7d4] (by decide)) (by
        rcases hks0 : ks₀ with ⟨⟨rf0, dm0, csrs0⟩, p0⟩
        rw [hks0] at hpc₀ hra; dsimp only at hpc₀ hra; subst hpc₀
        exact straightLineBlock_sound (cfg := Config.rv32imc) hcLi (by
          refine sl_addi (v := 2#32) (by rw [RegFile.get_x0]; rfl) fun r1 hr1 => ?_
          refine ⟨⟨by congr 1, rfl,
            by simp only [hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte],
            by simp only [hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hra],
            fun r hna3 => by rw [hr1, RegFile.get_set_of_ne _ (Ne.symm hna3)]⟩,
            by simp [BitVec.zero_add]⟩))
  have hc1Pc : c1.pc = 0x7d6#32 := by
    have h := hrel1.pcEq; rw [hpc1] at h
    have h' := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
    have hrt : ∀ a : BitVec 32, (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a :=
      fun a => by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
    unfold pcAt at h'; rw [BitVec.zero_add, hrt, hrt] at h'; exact h'.symm
  obtain ⟨hE2', hrel2⟩ := step_evSet (h0 := 0x7d6 / 2) (sz := 2) hrel1
    (by rw [hc1Pc]) (by decide) hSet (by decide)
  rw [ha31] at hE2' hrel2
  have h7d8 : (0x7d6#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x7d8#32 := by decide +kernel
  let c2 : BioCoreState := { c1 with pc := 0x7d8#32 }
  let sh2 : BioSharedState := { sh1 with eventBits := sh1.eventBits ||| (2#32).extractLsb' 0 24 }
  let ks2 : MachineState 32 :=
    { data := ks1.data, pc := Int64.ofBitVec ((0x7d8#32 : BitVec 32).zeroExtend 64) }
  have hE2 : ∀ clks : List (BitVec 30), clks.length = [0x7d6#32].length →
      CoreIoExec 0 c1 sh1 clks c2 sh2 [.evSet ((2#32).extractLsb' 0 24)] [0x7d6#32] := by
    intro clks hcl
    cases clks with
    | nil => cases hcl
    | cons clk tl =>
      cases tl with
      | nil => simpa only [hc1Pc, h7d8, c2] using hE2' clk
      | cons _ _ => cases hcl
  have hrel2' : BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c2 sh2 ks2 := by
    simpa only [hc1Pc, h7d8, c2, sh2, ks2] using hrel2
  obtain ⟨c3, sh3, ks3, hE3, hrel3, ⟨hpc3, hdm3, hrf3⟩, _, hoff3, hfif3⟩ :=
    step_pure_ev (L := [.fetch 0x7d8#32 2, .jalr retAddr]) (pcs := [0x7d8#32])
      (P := fun ks => ks.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
        ks.data.dmem = ks₀.data.dmem ∧ ks.data.regs = ks1.data.regs)
      hrel2' (by rw [hdm1]; exact hlocal₀) (by simp [fetchPcsOfLeak])
      (c0_subr_pure_sub [0x7d8] (by decide)) (by
        have hp2' : ks2.pc = pcAt 0#32 0x7d8 := by unfold pcAt; simp [ks2]
        rcases hks2 : ks2 with ⟨⟨rf2, dm2, csrs2⟩, p2⟩
        rw [hks2] at hp2'; subst hp2'
        have hrf2 : rf2 = ks1.data.regs := (congrArg (fun s => s.data.regs) hks2).symm
        have hdm2 : dm2 = ks1.data.dmem := (congrArg (fun s => s.data.dmem) hks2).symm
        refine byteStepCT_jr_done (linkReg := .ra) (linkVal := retAddr) hfdRet
          (by rw [hrf2]; exact hra1) halRet ⟨⟨rfl, hdm2.trans hdm1, hrf2⟩,
            by simp [BitVec.zero_add]⟩)
  have hE12 := coreIoExec_forall_nil_left hE1 hE2
  have hEall := coreIoExec_forall_nil_right hE12 hE3
  have hev1 : sh1.eventBits = sh₀.eventBits := (hE1 [0#30] rfl).comm_eq.2.1
  have hev3 : sh3.eventBits = sh2.eventBits := (hE3 [0#30] rfl).comm_eq.2.1
  exact ⟨c3, sh3, ks3, hEall, hrel3, hpc3, hdm3,
    fun r hna3 => by rw [hrf3]; exact hoth1 r hna3,
    hfif3.trans hfif1, by rw [hev3]; simp [sh2, hev1],
    bioOffDmemPreserved_trans hdom1 (c01_flt hE1) hoff1
      (bioOffDmemPreserved_trans (fun _ => Iff.rfl) rfl
        ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ hoff3)⟩

/-- **Core 0 `c0_wait_ev` (`0x07da..0x07e2`)**: sets event mask `a3`, waits on `a3`, clears `a3`,
and returns to `ra`. -/
theorem c0_wait_ev_io
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {mask retAddr : BitVec 32}
    (hrel₀ : BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : c₀.pc = 0x7da#32)
    (ha3 : ks₀.data.regs.get .a3 = mask)
    (hra : ks₀.data.regs.get .ra = retAddr) (halRet : retAddr.getLsbD 0 = false)
    (hready : mask = 0#32 ∨ (mask &&& sh₀.aggregatedEvents) ≠ 0#32) :
    let m24 := mask.extractLsb' 0 24
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c0WaitEvPcs.length →
        CoreIoExec 0 c₀ sh₀ clks c' sh'
          [.evWait mask sh₀.aggregatedEvents, .evClr m24] c0WaitEvPcs) ∧
      BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      (∀ r : Reg, r ≠ .a4 → r ≠ .s11 → ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      sh'.fifos = sh₀.fifos ∧
      sh'.eventBits = (sh₀.eventBits &&& ~~~m24) ∧
      bioOffDmemPreserved 0 ks₀.data.dmem sh₀ sh' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMask, hWait, hClr, hfdRet, _⟩ :=
    c0_subr_checks
  obtain ⟨hE1', hrel1⟩ := step_evMask (h0 := 0x7da / 2) (sz := 2) hrel₀
    (by rw [hpc₀]) (by decide) hMask (by decide)
  have h7dc : (0x7da#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x7dc#32 := by decide +kernel
  have h7de : (0x7dc#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x7de#32 := by decide +kernel
  have h7e0 : (0x7de#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x7e0#32 := by decide +kernel
  let c1 : BioCoreState := { c₀ with pc := 0x7dc#32, eventMask := mask }
  let ks1 : MachineState 32 :=
    { data := { ks₀.data with regs := ks₀.data.regs.set .x27 mask }
      pc := Int64.ofBitVec ((0x7dc#32 : BitVec 32).zeroExtend 64) }
  have hE1 : ∀ clks : List (BitVec 30), clks.length = [0x7da#32].length →
      CoreIoExec 0 c₀ sh₀ clks c1 sh₀ [] [0x7da#32] := by
    intro clks hcl
    cases clks with
    | nil => cases hcl
    | cons clk tl =>
      cases tl with
      | nil => simpa only [hpc₀, ha3, h7dc, c1] using hE1' clk
      | cons _ _ => cases hcl
  have hrel1' : BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c1 sh₀ ks1 := by
    simpa only [hpc₀, ha3, h7dc, c1, ks1] using hrel1
  obtain ⟨hE2', hrel2⟩ :=
    step_evWait (h0 := 0x7dc / 2) (sz := 2) hrel1' rfl (by decide)
      hWait (by decide) (by decide) hready
  let c2 : BioCoreState := { c1 with pc := 0x7de#32, regs := c1.regs.set .a4 sh₀.aggregatedEvents }
  let ks2 : MachineState 32 :=
    { data := { ks1.data with regs := ks1.data.regs.set .a4 sh₀.aggregatedEvents }
      pc := Int64.ofBitVec ((0x7de#32 : BitVec 32).zeroExtend 64) }
  have hE2 : ∀ clks : List (BitVec 30), clks.length = [0x7dc#32].length →
      CoreIoExec 0 c1 sh₀ clks c2 sh₀ [.evWait mask sh₀.aggregatedEvents] [0x7dc#32] := by
    intro clks hcl
    cases clks with
    | nil => cases hcl
    | cons clk tl =>
      cases tl with
      | nil => simpa only [c1, c2, h7de] using hE2' clk
      | cons _ _ => cases hcl
  have hrel2' : BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c2 sh₀ ks2 := by
    simpa only [c1, c2, ks1, ks2, h7de] using hrel2
  obtain ⟨hE3', hrel3⟩ := step_evClr (h0 := 0x7de / 2) (sz := 2) hrel2'
    rfl (by decide) hClr (by decide)
  have ha32 : ks2.data.regs.get .a3 = mask := by
    simp only [ks2, ks1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, ha3]
  let c3 : BioCoreState := { c2 with pc := 0x7e0#32 }
  let sh3 : BioSharedState := { sh₀ with eventBits := sh₀.eventBits &&& ~~~(mask.extractLsb' 0 24) }
  let ks3 : MachineState 32 :=
    { data := ks2.data, pc := Int64.ofBitVec ((0x7e0#32 : BitVec 32).zeroExtend 64) }
  have hE3 : ∀ clks : List (BitVec 30), clks.length = [0x7de#32].length →
      CoreIoExec 0 c2 sh₀ clks c3 sh3 [.evClr (mask.extractLsb' 0 24)] [0x7de#32] := by
    intro clks hcl
    cases clks with
    | nil => cases hcl
    | cons clk tl =>
      cases tl with
      | nil => simpa only [c2, c3, sh3, ha32, h7e0] using hE3' clk
      | cons _ _ => cases hcl
  have hrel3' : BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c3 sh3 ks3 := by
    simpa only [c2, c3, sh3, ks3, ha32, h7e0] using hrel3
  obtain ⟨c4, sh4, ks4, hE4, hrel4, ⟨hpc4, hdm4, hrf4⟩, _, hoff4, hfif4⟩ :=
    step_pure_ev (L := [.fetch 0x7e0#32 2, .jalr retAddr]) (pcs := [0x7e0#32])
      (P := fun ks => ks.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
        ks.data.dmem = ks₀.data.dmem ∧ ks.data.regs = ks3.data.regs)
      hrel3' hlocal₀ (by
        simp [fetchPcsOfLeak]) (c0_subr_pure_sub [0x7e0] (by decide)) (by
        have hp3' : ks3.pc = pcAt 0#32 0x7e0 := by unfold pcAt; simp [ks3]
        have hra3' : ks3.data.regs.get .ra = retAddr := by
          simp only [ks3, ks2, ks1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hra]
        rcases hks3 : ks3 with ⟨⟨rf3, dm3, csrs3⟩, p3⟩
        rw [hks3] at hp3' hra3'; subst hp3'
        have hdm3 : dm3 = ks₀.data.dmem := (congrArg (fun s => s.data.dmem) hks3).symm
        refine byteStepCT_jr_done (linkReg := .ra) (linkVal := retAddr) hfdRet hra3' halRet
          ⟨⟨rfl, hdm3, rfl⟩, by simp [BitVec.zero_add]⟩)
  have hE12 := coreIoExec_forall_nil_left hE1 hE2
  have hE34 := coreIoExec_forall_nil_right hE3 hE4
  have hEall := coreIoExec_forall_trans hE12 hE34
  exact ⟨c4, sh4, ks4, hEall, hrel4, hpc4, hdm4,
    fun r hna4 hns11 => by
      rw [hrf4]; dsimp only [ks3, ks2, ks1]
      rw [RegFile.get_set_of_ne _ (Ne.symm hna4), RegFile.get_set_of_ne _ (Ne.symm hns11)],
    hfif4, (hE4 [0#30] rfl).comm_eq.2.1,
    bioOffDmemPreserved_trans (fun _ => Iff.rfl) rfl
      ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ hoff4⟩

/-- **Core 0 `c0_sg_step` (`0x07e2..0x07f4` + `sg_update_de_p`)**: ping-pong SafeGCD step mod `p`.
-/
theorem c0_sg_step_io
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {sp a3v a4v a5v u v retAddr : BitVec 32}
    {old ds es : List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 0x7e2)
    (hOld : old.length = 8) (hD : ds.length = 8) (hE : es.length = 8)
    (hsp : ks₀.data.regs.get .sp = sp) (ha3 : ks₀.data.regs.get .a3 = a3v)
    (ha4 : ks₀.data.regs.get .a4 = a4v) (ha5 : ks₀.data.regs.get .a5 = a5v)
    (hs0 : ks₀.data.regs.get .s0 = u) (hs1 : ks₀.data.regs.get .s1 = v)
    (hra : ks₀.data.regs.get .ra = retAddr) (halRet : retAddr.getLsbD 0 = false)
    (halDst : isAligned .W32 (sp + 32#32 + a4v + (a3v <<< 5)) = true)
    (halD : isAligned .W32 (sp + 32#32 + a5v) = true)
    (halE : isAligned .W32 (sp + 32#32 + a5v + 32#32) = true)
    (hmem : (WordsAt (sp + 32#32 + a4v + (a3v <<< 5)) old ⋆ WordsAt (sp + 32#32 + a5v) ds ⋆
      WordsAt (sp + 32#32 + a5v + 32#32) es ⋆ R) ks₀.data.dmem) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c0SgStepPcs.length →
        CoreIoExec 0 c₀ sh₀ clks c' sh' [] c0SgStepPcs) ∧
      BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
      (WordsAt (sp + 32#32 + a4v + (a3v <<< 5)) (sgUpdateDePWords u v ds es) ⋆
        WordsAt (sp + 32#32 + a5v) ds ⋆ WordsAt (sp + 32#32 + a5v + 32#32) es ⋆ R) ks'.data.dmem ∧
      ks'.data.regs.get .sp = sp ∧ sh'.fifos = sh₀.fifos ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 0 ks₀.data.dmem sh₀ sh' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcStep, hfdJ, _⟩ :=
    c0_subr_checks
  let L1 : LeakTrace 32 :=
    [.fetch 0x7e2#32 2, .fetch 0x7e4#32 4, .fetch 0x7e8#32 4, .fetch 0x7ec#32 2,
     .fetch 0x7ee#32 2, .fetch 0x7f0#32 2, .fetch 0x7f2#32 2, .jump]
  obtain ⟨c1, sh1, ks1, hE1, hrel1, ⟨hpc1, hdm1, ha01, ha11, ha21, hs01, hs11, hsp1, hra1⟩,
      hdom1, hoff1, hfif1⟩ :=
    step_pure_ev (L := L1) (pcs := ([0x7e2, 0x7e4, 0x7e8, 0x7ec, 0x7ee, 0x7f0,
      0x7f2]).map (BitVec.ofNat 32))
      (P := fun ks => ks.pc = pcAt 0#32 0x554 ∧ ks.data.dmem = ks₀.data.dmem ∧
        ks.data.regs.get .a0 = sp + 32#32 + a4v + (a3v <<< 5) ∧
        ks.data.regs.get .a1 = sp + 32#32 + a5v ∧ ks.data.regs.get .a2 = sp + 32#32 + a5v + 32#32 ∧
        ks.data.regs.get .s0 = u ∧ ks.data.regs.get .s1 = v ∧
        ks.data.regs.get .sp = sp ∧ ks.data.regs.get .ra = retAddr)
      hrel₀ hlocal₀ (by simp [L1, fetchPcsOfLeak])
      (c0_subr_pure_sub [0x7e2, 0x7e4, 0x7e8, 0x7ec, 0x7ee, 0x7f0, 0x7f2] (by decide)) (by
        rcases hks0 : ks₀ with ⟨⟨rf0, dm0, csrs0⟩, p0⟩
        rw [hks0] at hpc₀ hsp ha3 ha4 ha5 hs0 hs1 hra
        dsimp only at hpc₀ hsp ha3 ha4 ha5 hs0 hs1 hra
        subst hpc₀
        have hS : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 0) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 0x7f2 ∧ st.ms.data.dmem = dm0 ∧
              st.ms.data.regs.get .a0 = sp + 32#32 + a4v + (a3v <<< 5) ∧
              st.ms.data.regs.get .a1 = sp + 32#32 + a5v ∧
              st.ms.data.regs.get .a2 = sp + 32#32 + a5v + 32#32 ∧
              st.ms.data.regs.get .s0 = u ∧ st.ms.data.regs.get .s1 = v ∧
              st.ms.data.regs.get .sp = sp ∧ st.ms.data.regs.get .ra = retAddr ∧
              st.leak = [.fetch 0x7e2#32 2, .fetch 0x7e4#32 4, .fetch 0x7e8#32 4,
                .fetch 0x7ec#32 2, .fetch 0x7ee#32 2, .fetch 0x7f0#32 2])
            ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0#32 0x7e2⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcStep (by
            refine sl_addi (v := sp + 32#32) (by rw [hsp]; rfl) fun r1 hr1 => ?_
            refine sl_add (v := sp + 32#32 + a5v) (by
              simp only [hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, ha5]) fun r2 hr2 => ?_
            refine sl_addi (v := sp + 32#32 + a5v + 32#32) (by
              simp only [hr2, c0s_rf_get_set, reduceCtorEq, ↓reduceIte]; rfl) fun r3 hr3 => ?_
            refine sl_add (v := sp + 32#32 + a4v) (by
              simp only [hr3, hr2, hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte,
                ha4]) fun r4 hr4 => ?_
            refine sl_slli (v := a3v <<< 5) (by
              decide) (by
              simp only [hr4, hr3, hr2, hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte,
                ha3]) fun r5 hr5 => ?_
            refine sl_add (v := sp + 32#32 + a4v + (a3v <<< 5)) (by
              simp only [hr5, hr4, c0s_rf_get_set, reduceCtorEq, ↓reduceIte]) fun r6 hr6 => ?_
            refine ⟨by congr 1, rfl,
              by simp only [hr6, c0s_rf_get_set, reduceCtorEq, ↓reduceIte],
              by simp only [hr6, hr5, hr4, hr3, hr2, c0s_rf_get_set, reduceCtorEq, ↓reduceIte],
              by simp only [hr6, hr5, hr4, hr3, c0s_rf_get_set, reduceCtorEq, ↓reduceIte],
              by simp only [hr6, hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte,
                hs0],
              by simp only [hr6, hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte,
                hs1],
              by simp only [hr6, hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte,
                hsp],
              by simp only [hr6, hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte,
                hra],
              by simp [BitVec.zero_add]⟩)
        refine eventually_trans _ _ _ _ hS fun st ⟨hp, hdm, ha0', ha1', ha2', hs0', hs1', hsp',
          hra', hl⟩ => ?_
        rcases st with ⟨⟨⟨rf1, dm1, csrs1⟩, p1⟩, tr1⟩
        dsimp only at hp hdm ha0' ha1' ha2' hs0' hs1' hsp' hra' hl; rw [hp, hdm, hl]
        refine byteStepCT_jal_step (tgtOff := 0x554) hfdJ (by decide +kernel) (by decide +kernel) ?_
        refine .done _ ⟨⟨rfl, rfl,
          by simp only [c0s_rf_get_set, reduceCtorEq, ↓reduceIte, ha0'],
          by simp only [c0s_rf_get_set, reduceCtorEq, ↓reduceIte, ha1'],
          by simp only [c0s_rf_get_set, reduceCtorEq, ↓reduceIte, ha2'],
          by simp only [c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hs0'],
          by simp only [c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hs1'],
          by simp only [c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hsp'],
          by simp only [c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hra']⟩,
          by simp [L1, BitVec.zero_add]⟩)
  obtain ⟨c2, sh2, ks2, hE2, hrel2, hpc2, hmem2, _, hsp2, _, _, hfif2, hdom2, hoff2⟩ :=
    c0_sg_update_de_p_io hrel1 (by rw [hdm1]; exact hlocal₀) hpc1 hOld hD hE ha01 ha11 ha21
      hs01 hs11 hsp1 hra1 halRet halDst halD halE (by rw [hdm1]; exact hmem)
  exact ⟨c2, sh2, ks2, coreIoExec_forall_nil_left hE1 hE2, hrel2, hpc2, hmem2, hsp2,
    hfif2.trans hfif1, fun a => (hdom2 a).trans (hdom1 a),
    bioOffDmemPreserved_trans hdom1 (c01_flt hE1) hoff1 hoff2⟩

private def c0CmovIterLeak (dA sA : BitVec 32) (taken : Bool) : LeakTrace 32 :=
  [.fetch 0x7f6#32 2, .load dA .W32, .fetch 0x7f8#32 2, .load sA .W32,
   .fetch 0x7fa#32 2, .fetch 0x7fc#32 2, .fetch 0x7fe#32 2,
   .fetch 0x800#32 2, .store dA .W32, .fetch 0x802#32 2, .fetch 0x804#32 2,
   .fetch 0x806#32 2, .fetch 0x808#32 2, .branch taken]

private def c0CmovLoopLeak : Nat → BitVec 32 → BitVec 32 → LeakTrace 32
  | 0, _, _ => []
  | k + 1, dA, sA =>
    c0CmovIterLeak dA sA (decide (k ≠ 0)) ++ c0CmovLoopLeak k (dA + 4#32) (sA + 4#32)

private theorem c0_cmov_loop_ev (k : Nat) (hk : 0 < k ∧ k ≤ 8)
    {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {dA sA mask : BitVec 32} {ds ss : List (BitVec 32)} {R : Mem 32 → Prop}
    (hd : ds.length = k) (hs : ss.length = k)
    (ha0 : rf.get .a0 = dA) (ha1 : rf.get .a1 = sA)
    (ha2 : rf.get .a2 = BitVec.ofNat 32 k) (hs0 : rf.get .s0 = mask)
    (halD : isAligned .W32 dA = true) (halS : isAligned .W32 sA = true)
    (hmem : (WordsAt dA ds ⋆ WordsAt sA ss ⋆ R) dm) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 0) 0#32)
      (fun st =>
        (st.ms.pc = pcAt 0#32 0x80a ∧
         (WordsAt dA (cmovWords mask ds ss) ⋆ WordsAt sA ss ⋆ R) st.ms.data.dmem ∧
         st.ms.data.regs.get .sp = rf.get .sp ∧ st.ms.data.regs.get .ra = rf.get .ra ∧
         st.ms.data.regs.get .s0 = mask) ∧
        st.leak = c0CmovLoopLeak k dA sA)
      ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x7f6⟩, []⟩ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcBody,
    hfdBne, _⟩ :=
    c0_subr_checks
  induction k generalizing rf dm csrs dA sA ds ss R with
  | zero => omega
  | succ k ih =>
    rcases ds with _ | ⟨d0, ds⟩; · cases hd
    rcases ss with _ | ⟨s0w, ss⟩; · cases hs
    simp only [List.length_cons, Nat.succ.injEq] at hd hs
    let R' : Mem 32 → Prop := WordsAt (dA + 4#32) ds ⋆ WordsAt (sA + 4#32) ss ⋆ R
    have hmemD : (Eq ((UInt32.ofBitVec d0).At dA) ⋆ (Eq ((UInt32.ofBitVec s0w).At sA) ⋆ R')) dm :=
      by
      simp only [WordsAt, R', Std.ExtHashMap.sep_assoc] at hmem ⊢
      rwa [Std.ExtHashMap.sep_comm_l (WordsAt (dA +
        4#32) ds) (Eq ((UInt32.ofBitVec s0w).At sA))] at hmem
    have hmemS : (Eq ((UInt32.ofBitVec s0w).At sA) ⋆ (Eq ((UInt32.ofBitVec d0).At dA) ⋆ R')) dm :=
      by
      rwa [Std.ExtHashMap.sep_comm_l] at hmemD
    let out0 := d0 ^^^ ((s0w ^^^ d0) &&& mask)
    have hcntSub : BitVec.ofNat 32 (k + 1) + (-1#32) = BitVec.ofNat 32 k := by
      rw [show BitVec.ofNat 32 (k + 1) = BitVec.ofNat 32 k + 1#32 by
            rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, c0s_bv32_ofNat_add],
          BitVec.add_assoc, show (1#32 : BitVec 32) + (-1#32) = 0#32 from by decide +kernel,
          BitVec.add_zero]
    have hStep : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 0) 0#32)
        (fun st => st.ms.pc = pcAt 0#32 0x808 ∧
          (Eq ((UInt32.ofBitVec out0).At dA) ⋆ Eq ((UInt32.ofBitVec s0w).At sA) ⋆
            R') st.ms.data.dmem ∧
          st.ms.data.regs.get .sp = rf.get .sp ∧ st.ms.data.regs.get .ra = rf.get .ra ∧
          st.ms.data.regs.get .s0 = mask ∧ st.ms.data.regs.get .a0 = dA + 4#32 ∧
          st.ms.data.regs.get .a1 = sA + 4#32 ∧ st.ms.data.regs.get .a2 = BitVec.ofNat 32 k ∧
          st.leak = (c0CmovIterLeak dA sA true).take 12)
        ⟨⟨⟨rf, dm, csrs⟩, pcAt 0#32 0x7f6⟩, []⟩ :=
      straightLineBlock_sound (cfg := Config.rv32imc) hcBody (by
        refine sl_lw (a := dA) (by rw [ha0]; simp) hmemD halD fun r1 hr1 => ?_
        refine sl_lw (a := sA) (by
          simp only [hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte,
          ha1]; simp)
          hmemS halS fun r2 hr2 => ?_
        refine sl_xor (v := s0w ^^^ d0) (by simp only [hr2, hr1, c0s_rf_get_set, reduceCtorEq,
          ↓reduceIte]) fun r3 hr3 => ?_
        refine sl_and (v := (s0w ^^^ d0) &&& mask) (by simp only [hr3, hr2, hr1, c0s_rf_get_set,
          reduceCtorEq, ↓reduceIte, hs0]) fun r4 hr4 => ?_
        refine sl_xor (v := out0) (by
          simp only [hr4, hr3, hr2, hr1, c0s_rf_get_set, reduceCtorEq,
          ↓reduceIte]; rfl) fun r5 hr5 => ?_
        refine sl_sw (a := dA) (val := out0)
          (by
            simp only [hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte,
            ha0]; simp)
          (by simp only [hr5, c0s_rf_get_set, reduceCtorEq, ↓reduceIte])
          hmemD halD fun dm1 hdm1 => ?_
        refine sl_addi (v := dA + 4#32) (by
          simp only [hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set,
          reduceCtorEq, ↓reduceIte, ha0]; rfl) fun r6 hr6 => ?_
        refine sl_addi (v := sA + 4#32) (by
          simp only [hr6, hr5, hr4, hr3, hr2, hr1,
          c0s_rf_get_set, reduceCtorEq, ↓reduceIte, ha1]; rfl) fun r7 hr7 => ?_
        refine sl_addi (v := BitVec.ofNat 32 k) (by
          simp only [hr7, hr6, hr5, hr4, hr3, hr2, hr1,
          c0s_rf_get_set, reduceCtorEq, ↓reduceIte, ha2]; exact hcntSub) fun r8 hr8 => ?_
        refine ⟨by congr 1, by simpa only [Std.ExtHashMap.sep_assoc] using hdm1,
          by simp only [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set, reduceCtorEq,
            ↓reduceIte],
          by simp only [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set, reduceCtorEq,
            ↓reduceIte],
          by simp only [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, c0s_rf_get_set, reduceCtorEq,
            ↓reduceIte, hs0],
          by simp only [hr8, hr7, hr6, c0s_rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp only [hr8, hr7, c0s_rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp only [hr8, c0s_rf_get_set, reduceCtorEq, ↓reduceIte],
          by simp [c0CmovIterLeak, BitVec.zero_add, List.take]⟩)
    refine eventually_trans _ _ _ _ hStep fun st1 ⟨hp1, hdm1, hsp1, hra1, hs01, ha01, ha11, ha21,
      hl1⟩ => ?_
    rcases st1 with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
    dsimp only at hp1 hdm1 hsp1 hra1 hs01 ha01 ha11 ha21 hl1; rw [hp1, hl1]
    refine byteStepCT_bne_step (tgtOff := 0x7f6) hfdBne (by decide +kernel) (by decide +kernel)
      (fun hNe => ?_) (fun hEq => ?_)
    · cases k with
      | zero => exact absurd (by rw [ha21, RegFile.get_x0]) hNe
      | succ k' =>
        let R2 : Mem 32 → Prop := Eq ((UInt32.ofBitVec out0).At dA) ⋆
          Eq ((UInt32.ofBitVec s0w).At sA) ⋆ R
        have hmem2 : (WordsAt (dA + 4#32) ds ⋆ WordsAt (sA + 4#32) ss ⋆ R2) dm1 := by
          simp only [R', R2, Std.ExtHashMap.sep_assoc] at hdm1 ⊢
          rw [Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec s0w).At sA)) (WordsAt (dA + 4#32) ds),
              Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec out0).At dA)) (WordsAt (dA +
                4#32) ds),
              Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec s0w).At sA)) (WordsAt (sA + 4#32) ss),
              Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec out0).At dA)) (WordsAt (sA +
                4#32) ss)] at hdm1
          exact hdm1
        refine eventually_trans _ _ _ _ (c0s_leak_prefix _
          (ih (csrs := csrs1) (R := R2) (by omega) hd hs ha01 ha11 ha21 hs01
            (c0s_aligned4_add4 halD) (c0s_aligned4_add4 halS) hmem2))
          fun st2 ⟨tr2', htr2', ⟨hp2, hdm2, hsp2, hra2, hs02⟩, hl2⟩ => ?_
        have hdmF : (WordsAt dA (cmovWords mask (d0 :: ds) (s0w :: ss)) ⋆
            WordsAt sA (s0w :: ss) ⋆ R) st2.ms.data.dmem := by
          simp only [cmovWords, WordsAt, R2, Std.ExtHashMap.sep_assoc] at hdm2 ⊢
          rw [Std.ExtHashMap.sep_comm_l (WordsAt (sA +
            4#32) ss) (Eq ((UInt32.ofBitVec out0).At dA)),
              Std.ExtHashMap.sep_comm_l (WordsAt (dA +
                4#32) (cmovWords mask ds ss)) (Eq ((UInt32.ofBitVec out0).At dA)),
              Std.ExtHashMap.sep_comm_l (WordsAt (sA +
                4#32) ss) (Eq ((UInt32.ofBitVec s0w).At sA))] at hdm2
          exact hdm2
        exact .done _ ⟨⟨hp2, hdmF, hsp2.trans hsp1, hra2.trans hra1, hs02⟩,
          by dsimp only at hl2; rw [htr2', hl2]; simp [c0CmovLoopLeak, c0CmovIterLeak,
            BitVec.zero_add]⟩
    · have hk0 : k = 0 := by
        rw [ha21, RegFile.get_x0] at hEq
        have h := congrArg BitVec.toNat hEq; simp only [BitVec.toNat_ofNat] at h; omega
      subst hk0
      cases ds with
      | cons _ _ => cases hd
      | nil =>
        cases ss with
        | cons _ _ => cases hs
        | nil =>
          have hdmF : (WordsAt dA (cmovWords mask [d0] [s0w]) ⋆ WordsAt sA [s0w] ⋆ R) dm1 := by
            have hgoal : (WordsAt dA (cmovWords mask [d0] [s0w]) ⋆ WordsAt sA [s0w] ⋆ R) =
                ((Eq ((UInt32.ofBitVec out0).At dA) ⋆ WordsAt (dA + 4#32) []) ⋆
                 (Eq ((UInt32.ofBitVec s0w).At sA) ⋆ WordsAt (sA + 4#32) []) ⋆ R) := by
              simp only [cmovWords, WordsAt, out0]
            rw [hgoal]; simp only [R', Std.ExtHashMap.sep_assoc] at hdm1 ⊢
            rwa [Std.ExtHashMap.sep_comm_l (Eq ((UInt32.ofBitVec s0w).At sA)) (WordsAt (dA +
              4#32) [])] at hdm1
          exact .done _ ⟨⟨rfl, hdmF, hsp1, hra1, hs01⟩,
            by simp [c0CmovLoopLeak, c0CmovIterLeak, BitVec.zero_add]⟩

/-- **Core 0 `c0_cmov8` (`0x07f4..0x080c`)**: constant-time 8-word conditional move masked by `s0`.
-/
theorem c0_cmov8_io
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {dA sA mask sp retAddr : BitVec 32} {ds ss : List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 0x7f4) (hd : ds.length = 8) (hs : ss.length = 8)
    (ha0 : ks₀.data.regs.get .a0 = dA) (ha1 : ks₀.data.regs.get .a1 = sA)
    (hs0 : ks₀.data.regs.get .s0 = mask) (hsp : ks₀.data.regs.get .sp = sp)
    (hra : ks₀.data.regs.get .ra = retAddr) (halRet : retAddr.getLsbD 0 = false)
    (halD : isAligned .W32 dA = true) (halS : isAligned .W32 sA = true)
    (hmem : (WordsAt dA ds ⋆ WordsAt sA ss ⋆ R) ks₀.data.dmem) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c0Cmov8Pcs.length →
        CoreIoExec 0 c₀ sh₀ clks c' sh' [] c0Cmov8Pcs) ∧
      BioKrakenRelScratch 0 (c01TextBytes 0) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
      (WordsAt dA (cmovWords mask ds ss) ⋆ WordsAt sA ss ⋆ R) ks'.data.dmem ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .s0 = mask ∧
      sh'.fifos = sh₀.fifos ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 0 ks₀.data.dmem sh₀ sh' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcLi, _, _,
    hfdRet, _⟩ :=
    c0_subr_checks
  let Lall : LeakTrace 32 := [.fetch 0x7f4#32 2] ++ c0CmovLoopLeak 8 dA sA ++ [.fetch 0x80a#32 2,
    .jalr retAddr]
  have hfp : fetchPcsOfLeak Lall = c0Cmov8Pcs := by
    simp [Lall, c0Cmov8Pcs, c0CmovLoopLeak, c0CmovIterLeak, fetchPcsOfLeak]
  have hpure : c0Cmov8Pcs.all (checkPurePcAt (c01TextWords 0) 0#32) = true := by
    have hall := List.all_eq_true.mp (c0_subr_pure_sub
      [0x7f4, 0x7f6, 0x7f8, 0x7fa, 0x7fc, 0x7fe, 0x800, 0x802, 0x804, 0x806, 0x808,
        0x80a] (by decide))
    rw [List.all_eq_true]; intro pc hpc
    rcases List.mem_map.mp hpc with ⟨o, ho, rfl⟩
    simp only [List.mem_append, List.mem_flatten, List.mem_replicate] at ho
    have hmem : o ∈ [0x7f4, 0x7f6, 0x7f8, 0x7fa, 0x7fc, 0x7fe, 0x800, 0x802, 0x804, 0x806, 0x808,
        0x80a] := by
      rcases ho with ((h | ⟨_, ⟨_, rfl⟩, h⟩) | h) <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; grind)
    exact hall (BitVec.ofNat 32 o) (List.mem_map.mpr ⟨o, hmem, rfl⟩)
  obtain ⟨c', sh', ks', hE, hrel', ⟨hpc', hmem', hsp', hs0'⟩, hdom', hoff', hfif'⟩ :=
    step_pure_ev (L := Lall) (pcs := c0Cmov8Pcs)
      (P := fun ks => ks.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
        (WordsAt dA (cmovWords mask ds ss) ⋆ WordsAt sA ss ⋆ R) ks.data.dmem ∧
        ks.data.regs.get .sp = sp ∧ ks.data.regs.get .s0 = mask)
      hrel₀ hlocal₀ hfp hpure (by
        rcases hks0 : ks₀ with ⟨⟨rf0, dm0, csrs0⟩, p0⟩
        rw [hks0] at hpc₀ ha0 ha1 hs0 hsp hra hmem; dsimp only at hpc₀ ha0 ha1 hs0 hsp hra hmem
        subst hpc₀
        have hLi : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 0) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 0x7f6 ∧ st.ms.data.dmem = dm0 ∧
              st.ms.data.regs.get .a0 = dA ∧ st.ms.data.regs.get .a1 = sA ∧
              st.ms.data.regs.get .a2 = 8#32 ∧ st.ms.data.regs.get .s0 = mask ∧
              st.ms.data.regs.get .sp = sp ∧ st.ms.data.regs.get .ra = retAddr ∧
              st.leak = [.fetch 0x7f4#32 2])
            ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0#32 0x7f4⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcLi (by
            refine sl_addi (v := 8#32) (by rw [RegFile.get_x0]; rfl) fun r1 hr1 => ?_
            refine ⟨by congr 1, rfl,
              by simp only [hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, ha0],
              by simp only [hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, ha1],
              by simp only [hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte],
              by simp only [hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hs0],
              by simp only [hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hsp],
              by simp only [hr1, c0s_rf_get_set, reduceCtorEq, ↓reduceIte, hra],
              by simp [BitVec.zero_add]⟩)
        refine eventually_trans _ _ _ _ hLi fun st1 ⟨hp1, hdm1, ha01, ha11, ha21, hs01, hsp1, hra1,
          hl1⟩ => ?_
        rcases st1 with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr1⟩
        dsimp only at hp1 hdm1 ha01 ha11 ha21 hs01 hsp1 hra1 hl1; rw [hp1, hdm1, hl1]
        refine eventually_trans _ _ _ _ (c0s_leak_prefix _
          (c0_cmov_loop_ev (csrs := csrs1) 8 (by omega) hd hs ha01 ha11 ha21 hs01 halD halS hmem))
          fun st2 ⟨tr2', htr2', ⟨hp2, hdm2, hsp2, hra2, hs02⟩, hl2⟩ => ?_
        rcases st2 with ⟨⟨⟨rf2, dm2, csrs2⟩, pc2⟩, tr2⟩
        dsimp only at htr2' hp2 hdm2 hsp2 hra2 hs02 hl2; rw [hp2, htr2', hl2]
        refine byteStepCT_jr_done (linkReg := .ra) (linkVal :=
          retAddr) hfdRet (hra2.trans hra1) halRet
          ⟨⟨rfl, hdm2, hsp2.trans hsp1, hs02⟩, by simp [Lall, BitVec.zero_add, List.append_assoc]⟩)
  exact ⟨c', sh', ks', hE, hrel', hpc', hmem', hsp', hs0', hfif', hdom', hoff'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C0
