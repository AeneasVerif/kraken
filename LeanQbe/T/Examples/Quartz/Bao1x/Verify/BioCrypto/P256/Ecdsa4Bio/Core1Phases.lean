/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core1Subrs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core01InitMem
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 1 (`p256_4core_c1`) Main-Driver Phases (`Ecdsa4Bio.Core1Phases`)

Verifies every phase of `p256_4core_c1` (`_start @ 0x0000` → `main @ 0x08b0..0x0a04` park)
over `CoreIoExec` + `BioKrakenRelScratch`:
- **Wave 1 (`0x0000 → 0x08cc`)**: `_start`, pop 8w `z` (FIFO 1), `evSet 1`, `c1_wait_ev 2`.
- **Wave 2 (`0x08cc → 0x094e`)**: pop `(w0, w1)` (FIFO 1), `evSet 0x20`, `COMB_RUN_4C`,
  `c1_wait_ev 2`, `evSet 0x20`.
- **Wave 3 (`0x094e → 0x0956`)**: 32-word streaming push `(X, Y, ZZ, ZZZ)` to FIFO 0
  (4×8-word Kahn chunks via `c1_push16_chunk_io`).
- **Wave 4 (`0x0956 → 0x09c0`)**: SafeGCD mod `n` init + 20× ping-pong iterations (`c1_sgn_step_io`)
  + `neg_flag` pop + `c1_wait_ev 0x20` + push `(d_final, neg_flag, const_R2_n, z)` to FIFO 2.
- **Wave 5 (`0x09c0 → 0x0a04`)**: Phase 3 SafeGCD mod `p` divsteps master (pop `g0`, push
  `const_e0_sg_p_zz` to FIFO 0, `evSet 0x10`, 20× `c1_divsteps_n_io` pushing `(u,v,q,r)` to
  FIFO 3 & FIFO 0 and popping `(f0', g0')` from FIFO 1, forward `neg_flag`, park at `0x0a04`).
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

/-- Core 1 stack base after `addi sp, sp, -0x130` (`0x1000 - 0x130 = 0x0ed0`). -/
def c1Sp : BitVec 32 := 0x0ed0#32

/-- Core 1 park PC (`0x0a04: c.j +0`). -/
def c1ParkPc : BitVec 32 := 0x0a04#32

/-! ## 1. Exact Secret-Independent PC Traces for Core 1's Waves -/

/-- Exact PC trace of Core 1 Wave 1 (`_start 0x0000 → 0x08cc`, after `c1_wait_ev 2`). -/
def c1Wave1Pcs : List (BitVec 32) :=
  ([0x000, 0x004, 0x8b0, 0x8b2, 0x8b4, 0x8b6, 0x8b8]).map (BitVec.ofNat 32) ++
  (List.replicate 8 ([0x8ba, 0x8be, 0x8c0, 0x8c2].map (BitVec.ofNat 32))).flatten ++
  ([0x8c4, 0x8c6, 0x8c8, 0x8ca]).map (BitVec.ofNat 32) ++ c1WaitEvPcs

/-- Exact PC trace of Core 1 Wave 2 (`0x08cc → 0x094e`, Comb + handoff barrier). -/
noncomputable def c1Wave2Pcs : List (BitVec 32) :=
  ([0x8cc, 0x8d0, 0x8d4, 0x8d8]).map (BitVec.ofNat 32) ++
  comb4cRunPcs 1 ++
  ([0x944, 0x946]).map (BitVec.ofNat 32) ++ c1WaitEvPcs ++
  ([0x948, 0x94c]).map (BitVec.ofNat 32)

/-- Exact PC trace of Core 1 Wave 3 setup (`0x94e..0x956` entering `c1_push16_n`). -/
def c1Wave3SetupPcs : List (BitVec 32) := [0x94e#32, 0x950#32, 0x954#32]

/-- Exact PC trace of Core 1 Wave 4 init (`0x956..0x978`). -/
def c1Wave4InitPcs : List (BitVec 32) :=
  ([0x956, 0x958, 0x95a, 0x95e]).map (BitVec.ofNat 32) ++
  (List.replicate 8 ([0x960, 0x964, 0x966, 0x968, 0x96a, 0x96c,
    0x96e].map (BitVec.ofNat 32))).flatten ++
  ([0x970, 0x972, 0x974, 0x976]).map (BitVec.ofNat 32)

/-- Exact PC trace of one Core 1 SafeGCD mod `n` iteration (`last = true` on iteration 20). -/
def c1Wave4IterPcs (last : Bool) : List (BitVec 32) :=
  ([0x978, 0x97a, 0x97c, 0x97e, 0x980, 0x982, 0x986, 0x988]).map (BitVec.ofNat 32) ++
  c1SgnStepPcs ++
  ([0x98a, 0x98c, 0x98e, 0x990]).map (BitVec.ofNat 32) ++
  if last then []
  else ([0x992, 0x994, 0x996, 0x998, 0x99c, 0x99e, 0x9a2]).map (BitVec.ofNat 32) ++
    c1SgnStepPcs ++ [0x9a4#32]

/-- Exact PC trace of one Core 1 Phase 3 `divsteps_n` master iteration (`last = true` on iter 20).
-/
noncomputable def c1Wave5IterPcs (last : Bool) : List (BitVec 32) :=
  ([0x9d8, 0x9da, 0x9dc, 0x9de]).map (BitVec.ofNat 32) ++
  fetchPcsOfLeak (divstepsNLeak 0x06c8#32 0#32 0#32) ++
  ([0x9e0, 0x9e2, 0x9e4, 0x9e6, 0x9e8, 0x9ea, 0x9ec, 0x9ee, 0x9f0,
    0x9f2, 0x9f4, 0x9f6, 0x9f8]).map (BitVec.ofNat 32) ++
  if last then [] else [0x9fa#32, 0x9fc#32, 0x9fe#32]

/-- Pure functional spec for Core 1's 20-iter SafeGCD mod `n` update: `(d, e)` after `k` steps
with incoming 4-word tuples `[(u_i, v_i, q_i, r_i)]` (final step updates `d` only). -/
def c1SafeGcdNRun : List (BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) →
    List (BitVec 32) → List (BitVec 32) → List (BitVec 32)
  | [], d, _ => d
  | [(u, v, _, _)], d, e => sgUpdateDeNWords u v d e
  | (u, v, q, r) :: rest, d, e =>
    c1SafeGcdNRun rest (sgUpdateDeNWords u v d e) (sgUpdateDeNWords q r d e)

/-! ## 2. Static Decode & Purity Certificates for Core 1 `main` (`0x0000` + `0x8b0..0xa06`) -/

def c1MainPureOffs : List Nat :=
  [0x000, 0x004,
   0x8b0, 0x8b2, 0x8b4, 0x8b6, 0x8b8, 0x8be, 0x8c0, 0x8c2, 0x8c4, 0x8c8, 0x8ca,
   0x8d4, 0x944, 0x946, 0x948, 0x94e, 0x950, 0x954,
   0x956, 0x958, 0x95a, 0x95e, 0x960, 0x964, 0x966, 0x968, 0x96a, 0x96c, 0x96e,
   0x970, 0x972, 0x974, 0x976, 0x980, 0x982, 0x986, 0x988, 0x98a, 0x98c, 0x98e, 0x990,
   0x992, 0x994, 0x996, 0x998, 0x99c, 0x99e, 0x9a2, 0x9a4,
   0x9a8, 0x9ac, 0x9ae, 0x9b0, 0x9b4, 0x9b6, 0x9ba, 0x9bc, 0x9be,
   0x9c2, 0x9c4, 0x9c8, 0x9ca, 0x9ce, 0x9d0, 0x9d2, 0x9d4, 0x9d6,
   0x9d8, 0x9da, 0x9dc, 0x9de, 0x9e0, 0x9f2, 0x9f4, 0x9f6, 0x9f8, 0x9fe, 0xa04]

theorem c1_main_checks_a :
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x000)
      [(4, ⟨.LUI .sp (.int64 1)⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x004) =
      some (4, ⟨.JAL .x0 (.int64 2220)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x8b0)
      [(2, ⟨.ADDI .x0 .x0 (.int64 0)⟩), (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩),
       (2, ⟨.ADDI .sp .sp (.int64 (-304))⟩), (2, ⟨.ADDI .a0 .sp (.int64 272)⟩),
       (2, ⟨.ADDI .a2 .x0 (.int64 8)⟩)] = true ∧
    checkBioInsnAt (c01TextWords 1) (0x8ba / 2) 4 (.SW (fifoReg 1) ⟨.a0, .int64 0⟩) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x8be)
      [(2, ⟨.ADDI .a0 .a0 (.int64 4)⟩), (2, ⟨.ADDI .a2 .a2 (.int64 (-1))⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x8c2) =
      some (2, ⟨.BNE .a2 .x0 (.int64 (-8))⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x8c4)
      [(2, ⟨.ADDI .a0 .x0 (.int64 1)⟩)] = true ∧
    checkBioInsnAt (c01TextWords 1) (0x8c6 / 2) 2 (.ADD .x28 .x0 .a0) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x8c8)
      [(2, ⟨.ADDI .a0 .x0 (.int64 2)⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x8ca) =
      some (2, ⟨.JAL .ra (.int64 (-50))⟩) ∧
    checkBioInsnAt (c01TextWords 1) (0x8cc / 2) 4 (.SW (fifoReg 1) ⟨.sp, .int64 256⟩) = true ∧
    checkBioInsnAt (c01TextWords 1) (0x8d0 / 2) 4 (.SW (fifoReg 1) ⟨.sp, .int64 260⟩) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x8d4)
      [(4, ⟨.ADDI .a0 .x0 (.int64 32)⟩)] = true ∧
    checkBioInsnAt (c01TextWords 1) (0x8d8 / 2) 2 (.ADD .x28 .x0 .a0) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x944)
      [(2, ⟨.ADDI .a0 .x0 (.int64 2)⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x946) =
      some (2, ⟨.JAL .ra (.int64 (-174))⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x948)
      [(4, ⟨.ADDI .a0 .x0 (.int64 32)⟩)] = true ∧
    checkBioInsnAt (c01TextWords 1) (0x94c / 2) 2 (.ADD .x28 .x0 .a0) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x94e)
      [(2, ⟨.ADD .a0 .x0 .sp⟩), (4, ⟨.ADDI .a2 .x0 (.int64 32)⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x954) =
      some (2, ⟨.JAL .ra (.int64 (-214))⟩) ∧
    (c1MainPureOffs.map (BitVec.ofNat 32)).all (checkPurePcAt (c01TextWords 1) 0#32) = true :=
  ⟨c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   by decide +kernel,
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   by decide +kernel,
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   by decide +kernel, by decide +kernel,
   c01_sl_of_half (by decide) (by decide +kernel),
   by decide +kernel,
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   by decide +kernel,
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   by decide +kernel⟩

theorem c1_main_checks_b :
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x956)
      [(2, ⟨.ADD .a0 .x0 .sp⟩), (2, ⟨.LUI .a2 (.int64 1)⟩),
       (4, ⟨.ADDI .a2 .a2 (.int64 (-1428))⟩), (2, ⟨.ADDI .a5 .x0 (.int64 8)⟩)] = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x960)
      [(4, ⟨.SW .x0 ⟨.a0, .int64 0⟩⟩), (2, ⟨.LW .a3 ⟨.a2, .int64 0⟩⟩),
       (2, ⟨.SW .a3 ⟨.a0, .int64 32⟩⟩), (2, ⟨.ADDI .a0 .a0 (.int64 4)⟩),
       (2, ⟨.ADDI .a2 .a2 (.int64 4)⟩), (2, ⟨.ADDI .a5 .a5 (.int64 (-1))⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x96e) =
      some (2, ⟨.BNE .a5 .x0 (.int64 (-14))⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x970)
      [(2, ⟨.SW .x0 ⟨.sp, .int64 140⟩⟩), (2, ⟨.ADDI .a3 .x0 (.int64 20)⟩),
       (2, ⟨.SW .a3 ⟨.sp, .int64 152⟩⟩), (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩)] = true ∧
    checkBioInsnAt (c01TextWords 1) (0x978 / 2) 2 (.ADD .s0 .x0 (fifoReg 1)) = true ∧
    checkBioInsnAt (c01TextWords 1) (0x97a / 2) 2 (.ADD .s1 .x0 (fifoReg 1)) = true ∧
    checkBioInsnAt (c01TextWords 1) (0x97c / 2) 2 (.SW (fifoReg 1) ⟨.sp, .int64 144⟩) = true ∧
    checkBioInsnAt (c01TextWords 1) (0x97e / 2) 2 (.SW (fifoReg 1) ⟨.sp, .int64 148⟩) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x980)
      [(2, ⟨.LW .a5 ⟨.sp, .int64 140⟩⟩), (4, ⟨.XORI .a4 .a5 (.int64 64)⟩),
       (2, ⟨.ADDI .a3 .x0 (.int64 0)⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x988) =
      some (2, ⟨.JAL .ra (.int64 (-232))⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x98a)
      [(2, ⟨.LW .a3 ⟨.sp, .int64 152⟩⟩), (2, ⟨.ADDI .a3 .a3 (.int64 (-1))⟩),
       (2, ⟨.SW .a3 ⟨.sp, .int64 152⟩⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x990) =
      some (2, ⟨.BEQ .a3 .x0 (.int64 22)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x992)
      [(2, ⟨.LW .s0 ⟨.sp, .int64 144⟩⟩), (2, ⟨.LW .s1 ⟨.sp, .int64 148⟩⟩),
       (2, ⟨.LW .a5 ⟨.sp, .int64 140⟩⟩), (4, ⟨.XORI .a4 .a5 (.int64 64)⟩),
       (2, ⟨.SW .a4 ⟨.sp, .int64 140⟩⟩), (4, ⟨.ADDI .a3 .x0 (.int64 32)⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x9a2) =
      some (2, ⟨.JAL .ra (.int64 (-258))⟩) ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x9a4) =
      some (2, ⟨.JAL .x0 (.int64 (-44))⟩) :=
  ⟨c01_sl_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel)⟩

theorem c1_main_checks_c :
    checkBioInsnAt (c01TextWords 1) (0x9a6 / 2) 2 (.SW (fifoReg 1) ⟨.sp, .int64 144⟩) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x9a8)
      [(4, ⟨.ADDI .a0 .x0 (.int64 32)⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x9ac) =
      some (2, ⟨.JAL .ra (.int64 (-276))⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x9ae)
      [(2, ⟨.ADD .a0 .x0 .sp⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x9b0) =
      some (2, ⟨.JAL .ra (.int64 (-294))⟩) ∧
    checkBioInsnAt (c01TextWords 1) (0x9b2 / 2) 2 (.LW (fifoReg 2) ⟨.sp, .int64 144⟩) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x9b4)
      [(2, ⟨.LUI .a0 (.int64 1)⟩), (4, ⟨.ADDI .a0 .a0 (.int64 (-1396))⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x9ba) =
      some (2, ⟨.JAL .ra (.int64 (-304))⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x9bc)
      [(2, ⟨.ADDI .a0 .sp (.int64 272)⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x9be) =
      some (2, ⟨.JAL .ra (.int64 (-308))⟩) ∧
    checkBioInsnAt (c01TextWords 1) (0x9c0 / 2) 2 (.SW (fifoReg 1) ⟨.sp, .int64 136⟩) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x9c2)
      [(2, ⟨.LUI .a0 (.int64 1)⟩), (4, ⟨.ADDI .a0 .a0 (.int64 (-1460))⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x9c8) =
      some (2, ⟨.JAL .ra (.int64 (-332))⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x9ca)
      [(2, ⟨.ADDI .a3 .x0 (.int64 16)⟩)] = true ∧
    checkBioInsnAt (c01TextWords 1) (0x9cc / 2) 2 (.ADD .x28 .x0 .a3) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x9ce)
      [(2, ⟨.ADDI .a3 .x0 (.int64 (-1))⟩), (2, ⟨.SW .a3 ⟨.sp, .int64 128⟩⟩),
       (2, ⟨.SW .a3 ⟨.sp, .int64 132⟩⟩), (2, ⟨.ADDI .a3 .x0 (.int64 20)⟩),
       (2, ⟨.SW .a3 ⟨.sp, .int64 152⟩⟩)] = true :=
  ⟨by decide +kernel,
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   by decide +kernel,
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   by decide +kernel,
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   by decide +kernel,
   c01_sl_of_half (by decide) (by decide +kernel)⟩

theorem c1_main_checks_d :
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x9d8)
      [(2, ⟨.LW .a0 ⟨.sp, .int64 128⟩⟩), (2, ⟨.LW .a1 ⟨.sp, .int64 132⟩⟩),
       (2, ⟨.LW .a2 ⟨.sp, .int64 136⟩⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x9de) =
      some (2, ⟨.JAL .ra (.int64 (-622))⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x9e0)
      [(2, ⟨.SW .a0 ⟨.sp, .int64 128⟩⟩)] = true ∧
    checkBioInsnAt (c01TextWords 1) (0x9e2 / 2) 2 (.ADD (fifoReg 3) .x0 .s0) = true ∧
    checkBioInsnAt (c01TextWords 1) (0x9e4 / 2) 2 (.ADD (fifoReg 3) .x0 .s1) = true ∧
    checkBioInsnAt (c01TextWords 1) (0x9e6 / 2) 2 (.ADD (fifoReg 3) .x0 .t0) = true ∧
    checkBioInsnAt (c01TextWords 1) (0x9e8 / 2) 2 (.ADD (fifoReg 3) .x0 .t1) = true ∧
    checkBioInsnAt (c01TextWords 1) (0x9ea / 2) 2 (.ADD (fifoReg 0) .x0 .s0) = true ∧
    checkBioInsnAt (c01TextWords 1) (0x9ec / 2) 2 (.ADD (fifoReg 0) .x0 .s1) = true ∧
    checkBioInsnAt (c01TextWords 1) (0x9ee / 2) 2 (.ADD (fifoReg 0) .x0 .t0) = true ∧
    checkBioInsnAt (c01TextWords 1) (0x9f0 / 2) 2 (.ADD (fifoReg 0) .x0 .t1) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x9f2)
      [(2, ⟨.LW .a3 ⟨.sp, .int64 152⟩⟩), (2, ⟨.ADDI .a3 .a3 (.int64 (-1))⟩),
       (2, ⟨.SW .a3 ⟨.sp, .int64 152⟩⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x9f8) =
      some (2, ⟨.BEQ .a3 .x0 (.int64 8)⟩) ∧
    checkBioInsnAt (c01TextWords 1) (0x9fa / 2) 2 (.SW (fifoReg 1) ⟨.sp, .int64 132⟩) = true ∧
    checkBioInsnAt (c01TextWords 1) (0x9fc / 2) 2 (.SW (fifoReg 1) ⟨.sp, .int64 136⟩) = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x9fe) =
      some (2, ⟨.JAL .x0 (.int64 (-38))⟩) ∧
    checkBioInsnAt (c01TextWords 1) (0xa00 / 2) 2 (.ADD .a3 .x0 (fifoReg 1)) = true ∧
    checkBioInsnAt (c01TextWords 1) (0xa02 / 2) 2 (.ADD (fifoReg 0) .x0 .a3) = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0xa04) =
      some (2, ⟨.JAL .x0 (.int64 0)⟩) :=
  ⟨c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   by decide +kernel, by decide +kernel,
   c01_fd_of_half (by decide) (by decide +kernel),
   by decide +kernel, by decide +kernel,
   c01_fd_of_half (by decide) (by decide +kernel)⟩

theorem c1_main_pure_sub (xs : List Nat) (hxs : xs.all (fun x => c1MainPureOffs.contains x) =
  true) :
    (xs.map (BitVec.ofNat 32)).all (checkPurePcAt (c01TextWords 1) 0#32) = true := by
  have hall := List.all_eq_true.mp c1_main_checks_a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [List.all_eq_true]; intro pc hpc
  rcases List.mem_map.mp hpc with ⟨o, ho, rfl⟩
  have hc := (List.all_eq_true.mp hxs) o ho
  exact hall (BitVec.ofNat 32 o) (List.mem_map.mpr ⟨o, List.elem_iff.mp hc, rfl⟩)

/-! ## 3. Generic 1-Step BIO I/O & Stack Helpers for Core 1 -/

theorem c1_bv32_ofNat_add (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]

theorem c1_int64_roundtrip (a : BitVec 32) :
    (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]

theorem c1_vec4_set_set_same {α : Type} (v : Vec4 α) (i : Fin 4) (a b : α) :
    (v.set i a).set i b = v.set i b := by
  rcases i with ⟨n, hn⟩; cases v; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- Off-dmem preservation for a single `step_sw_popFifo` into local SRAM on Core 1. -/
theorem c1_sw_popFifo_offDmem {sh : BioSharedState} {ks : MachineState 32}
    {fid : FifoId} {addr v old : BitVec 32} {R : Mem 32 → Prop}
    (hal : isAligned .W32 addr = true) (hloc : addr.toNat < 0x1000)
    (hmem : ks.data.dmem =⋆ Eq ((UInt32.ofBitVec old).At addr) ⋆ R) :
    let shPop := { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    bioOffDmemPreserved 1 ks.data.dmem sh (bioWriteWord32 1 shPop addr v) := by
  have hlocA : ∀ x : BitVec 32, x.toNat < 0x1000 →
      routeAddr sh.filter x = .localRam ((x &&& ~~~3#32).extractLsb' 2 10) := fun x hx => by
    unfold routeAddr; dsimp only
    have h1 : (x &&& ~~~3#32).toNat < 0x1000 := by wnf_omega
    have h2 : ((x &&& ~~~3#32).extractLsb' 28 4 == 0#4) = true := by
      simp only [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat]; omega
    rw [h2]; rfl
  have hal2 : addr.toNat % 4 = 0 := by
    unfold isAligned at hal; simp only [beq_iff_eq] at hal
    have h0 : (addr.extractLsb' 0 2).toNat = 0 := by rw [hal]; rfl
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero] at h0; omega
  have hld4 : ∃ i : Int, Mem.loadInt ks.data.dmem addr 4 = some i := by
    let d : MachineData 32 := { regs := BioRegs.toRegFile {}, dmem := ks.data.dmem, csrs := {} }
    let ret : BitVec 32 → MachineData 32 → Effects 32 :=
      fun w d' => Effects.done { data := d', pc := Int64.ofBitVec (w.zeroExtend 64) }
    have h1 := load_all_u32_sep (d := d) (v := UInt32.ofBitVec old) (ret := ret)
      (post := fun _ => True) hmem hal
    have h2 : (MachineData.load d addr .W32 ret).All (fun _ => True) := by rw [h1]; trivial
    unfold MachineData.load at h2
    dsimp only [MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits] at h2
    simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Kraken.Effects.All_require_read_access] at h2
    cases hld : Mem.loadInt ks.data.dmem addr 4 with
    | none => rw [hld] at h2; exact False.elim h2
    | some i => exact ⟨i, rfl⟩
  have hwa : ∀ a' : BitVec 32, (a' - addr).toNat < 4 → a' ∈ ks.data.dmem := fun a' hlt => by
    obtain ⟨_, hld⟩ := hld4
    have hb4 : ∀ k < 4, ∃ b, ks.data.dmem.get? (addr + BitVec.ofNat 32 k) = some b := by
      intro k hk
      rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at hld
      simp only [List.range, List.range.loop, List.map, List.mapM, List.mapM.loop, id_eq,
        BitVec.add_zero, Option.bind_eq_bind, Option.map_eq_some_iff] at hld
      rcases hld with ⟨bs, hbs, _⟩
      cases h0 : ks.data.dmem.get? addr with
      | none => rw [h0] at hbs; cases hbs
      | some b0 =>
        rw [h0] at hbs; simp only [Option.bind_some] at hbs
        cases h1 : ks.data.dmem.get? (addr + 1#32) with
        | none => rw [h1] at hbs; cases hbs
        | some b1 =>
          rw [h1] at hbs; simp only [Option.bind_some] at hbs
          cases h2 : ks.data.dmem.get? (addr + 2#32) with
          | none => rw [h2] at hbs; cases hbs
          | some b2 =>
            rw [h2] at hbs; simp only [Option.bind_some] at hbs
            cases h3 : ks.data.dmem.get? (addr + 3#32) with
            | none => rw [h3] at hbs; cases hbs
            | some b3 =>
              match k, hk with
              | 0, _ => exact ⟨b0, by simpa using h0⟩
              | 1, _ => exact ⟨b1, h1⟩
              | 2, _ => exact ⟨b2, h2⟩
              | 3, _ => exact ⟨b3, h3⟩
    obtain ⟨b, hb⟩ := hb4 (a' - addr).toNat hlt
    have heq : addr + BitVec.ofNat 32 (a' - addr).toNat = a' := by wnf_omega
    rw [heq] at hb
    exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by
      rw [← Std.ExtHashMap.get?_eq_getElem?,
      hb]; rfl)
  dsimp only
  let shPop := { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
  have hsh1Imem : (bioWriteWord32 1 shPop addr v).imems.get 1 =
      (sh.imems.get 1).writeMasked ((addr &&& ~~~3#32).extractLsb' 2 10) v 0b1111#4 := by
    change (bioWriteMasked 1 shPop addr v 0b1111#4).imems.get 1 = _
    unfold bioWriteMasked
    rw [show routeAddr shPop.filter addr = routeAddr sh.filter addr from rfl, hlocA addr hloc]
    simp [shPop, Vec4.get_set_same]
  have hsh1Ext : (bioWriteWord32 1 shPop addr v).extMem = sh.extMem := by
    change (bioWriteMasked 1 shPop addr v 0b1111#4).extMem = sh.extMem
    unfold bioWriteMasked
    rw [show routeAddr shPop.filter addr = routeAddr sh.filter addr from rfl, hlocA addr hloc]
  refine ⟨fun a hna hfa => ?_, fun w hnw => ?_, fun _ _ => by rw [hsh1Ext]⟩
  · have hge4 : ¬((a - addr).toNat < 4) := fun hlt => hna (hwa a hlt)
    change bioReadByte 1 (bioWriteMasked 1 shPop addr v 0b1111#4) a = bioReadByte 1 sh a
    unfold bioWriteMasked bioReadByte bioReadWord32
    rw [show routeAddr shPop.filter addr = routeAddr sh.filter addr from rfl, hlocA addr hloc]
    dsimp only
    cases hra : routeAddr sh.filter a with
    | localRam widx =>
      have himem : (shPop.imems.set 1 ((shPop.imems.get 1).writeMasked
          ((addr &&& ~~~3#32).extractLsb' 2 10) v 0b1111#4)).get 1 =
          (sh.imems.get 1).writeMasked ((addr &&& ~~~3#32).extractLsb' 2 10) v 0b1111#4 := by
        simp [shPop, Vec4.get_set_same]
      rw [himem]
      have haLoc : a.toNat < 0x1000 := by
        rcases hfa with hlt | hperi | hmem'
        · exact hlt
        · rw [hra] at hperi; exact nomatch hperi
        · rw [hra] at hmem'; exact nomatch hmem'
      have hneW : widx ≠ (addr &&& ~~~3#32).extractLsb' 2 10 := by
        intro heq; have := hlocA a haLoc; rw [this] at hra; cases hra; exact hge4 (by wnf_omega)
      simp only [WordMem.writeMasked, WordMem.writeWord, WordMem.readWord,
        show (0b1111#4 == 0#4) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        List.lookup, beq_eq_false_iff_ne.mpr hneW]
    | bdmaPeri _ _ | bdmaMem _ _ | bdmaUnmapped => rfl
  · rw [hsh1Imem]
    have hneW : w ≠ (addr &&& ~~~3#32).extractLsb' 2 10 := by
      intro heq
      have h0 : ((0#20 ++ w ++ 0#2 : BitVec 32) + BitVec.ofNat 32 0 - addr).toNat < 4 := by
        rw [heq]; wnf_omega
      exact hnw 0 (by decide) (hwa _ h0)
    simp only [WordMem.writeMasked, WordMem.writeWord, WordMem.readWord,
      show (0b1111#4 == 0#4) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      List.lookup, beq_eq_false_iff_ne.mpr hneW]

/-- Core 1 Wave 1 (`_start 0x0000 → 0x08cc`): boots `sp = 0x0ed0`, pops 8w `z` from FIFO 1 into
`sp + 0x110`, sets `ev0` (`1#24`), waits & clears `ev1` (`2#24`). -/
theorem c1_wave1_boot_io
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {oldZ z restF1 : List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 0x000)
    (hoZ : oldZ.length = 8) (hz : z.length = 8)
    (hmem : (WordsAt (c1Sp + 0x110#32) oldZ ⋆ R) ks₀.data.dmem)
    (hfif1 : (sh₀.fifos.get 1).entries = z ++ restF1)
    (hreadyEv1 :
      let shPre := { sh₀ with
        fifos := sh₀.fifos.set 1 { entries := restF1, lastRead := z.getLastD 0#32 }
        eventBits := sh₀.eventBits ||| (1#32).extractLsb' 0 24 }
      (2#32 &&& shPre.aggregatedEvents) ≠ 0#32) :
    let shPre := { sh₀ with
      fifos := sh₀.fifos.set 1 { entries := restF1, lastRead := z.getLastD 0#32 }
      eventBits := sh₀.eventBits ||| (1#32).extractLsb' 0 24 }
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c1Wave1Pcs.length →
        CoreIoExec 1 c₀ sh₀ clks c' sh'
          (z.map (.fifoPop 1) ++ [.evSet ((1#32).extractLsb' 0 24),
            .evWait 2#32 shPre.aggregatedEvents,
            .evClr ((2#32).extractLsb' 0 24)]) c1Wave1Pcs) ∧
      BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c' sh' ks' ∧
      c'.pc = 0x8cc#32 ∧ ks'.pc = pcAt 0#32 0x8cc ∧
      (WordsAt (c1Sp + 0x110#32) z ⋆ R) ks'.data.dmem ∧
      ks'.data.regs.get .sp = c1Sp ∧
      sh'.fifos = sh₀.fifos.set 1 { entries := restF1, lastRead := z.getLastD 0#32 } ∧
      sh'.eventBits = ((sh₀.eventBits ||| (1#32).extractLsb' 0 24) &&&
        ~~~((2#32).extractLsb' 0 24)) ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 1 ks₀.data.dmem sh₀ sh' := by
  obtain ⟨hcLui, hfdJ0, hcPro, hSw, hcStep, hfdBne, hcLi1, hEv1, hcLi2, hfdW1,
    _⟩ := c1_main_checks_a
  -- Step A: `_start` (`0x000, 0x004`) + prologue (`0x8b0..0x8ba`)
  let L0 : LeakTrace 32 :=
    [.fetch 0x0#32 4, .fetch 0x4#32 4, .jump,
     .fetch 0x8b0#32 2, .fetch 0x8b2#32 2, .fetch 0x8b4#32 2, .fetch 0x8b6#32 2, .fetch 0x8b8#32 2]
  obtain ⟨c1, sh1, ks1, hE1, hrel1, ⟨hpc1, hdm1, hsp1, ha01, ha21⟩, hdom1, hoff1, hfif1'⟩ :=
    step_pure_ev (L := L0) (pcs := ([0x000, 0x004, 0x8b0, 0x8b2, 0x8b4, 0x8b6,
      0x8b8]).map (BitVec.ofNat 32))
      (P := fun ks => ks.pc = pcAt 0#32 0x8ba ∧ ks.data.dmem = ks₀.data.dmem ∧
        ks.data.regs.get .sp = c1Sp ∧ ks.data.regs.get .a0 = c1Sp + 0x110#32 ∧
        ks.data.regs.get .a2 = 8#32)
      hrel₀ hlocal₀ (by simp [L0, fetchPcsOfLeak])
      (c1_main_pure_sub [0x000, 0x004, 0x8b0, 0x8b2, 0x8b4, 0x8b6, 0x8b8] (by decide)) (by
        rcases hks0 : ks₀ with ⟨⟨rf0, dm0, csrs0⟩, p0⟩
        rw [hks0] at hpc₀; dsimp only at hpc₀; subst hpc₀
        have hS0 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 0x004 ∧ st.ms.data.dmem = dm0 ∧
              st.ms.data.regs.get .sp = 0x1000#32 ∧ st.leak = [.fetch 0x0#32 4])
            ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0#32 0x000⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcLui (by
            refine sl_lui (v := 0x1000#32) (by decide +kernel) fun r1 hr1 => ?_
            refine ⟨by congr 1, rfl, by simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
              by simp⟩)
        refine eventually_trans _ _ _ _ hS0 fun st0 ⟨hp0, hdm0, hsp0, hl0⟩ => ?_
        rcases st0 with ⟨⟨⟨rf1, dm1, csrs1⟩, pc1⟩, tr0⟩
        dsimp only at hp0 hdm0 hsp0 hl0; rw [hp0, hdm0, hl0]
        refine byteStepCT_jal_step (tgtOff := 0x8b0) hfdJ0 (by
          decide +kernel) (by
          decide +kernel) ?_
        have hPro : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 0x8ba ∧ st.ms.data.dmem = dm0 ∧
              st.ms.data.regs.get .sp = c1Sp ∧ st.ms.data.regs.get .a0 = c1Sp + 0x110#32 ∧
              st.ms.data.regs.get .a2 = 8#32 ∧
              st.leak = [.fetch 0x8b0#32 2, .fetch 0x8b2#32 2, .fetch 0x8b4#32 2,
                .fetch 0x8b6#32 2, .fetch 0x8b8#32 2])
            ⟨⟨⟨rf1.set .x0 (0#32 + BitVec.ofNat 32 (4 + 4)), dm0, csrs1⟩, pcAt 0#32 0x8b0⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcPro (by
            refine sl_addi (v := 0#32) (by rw [RegFile.get_x0]; rfl) fun r1 hr1 => ?_
            refine sl_addi (v := 0#32) (by rw [RegFile.get_x0]; rfl) fun r2 hr2 => ?_
            refine sl_addi (v := c1Sp) (by
              simp only [hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte,
                hsp0]; decide +kernel) fun r3 hr3 => ?_
            refine sl_addi (v := c1Sp + 0x110#32) (by
              simp only [hr3, rf_get_set, reduceCtorEq, ↓reduceIte]; rfl) fun r4 hr4 => ?_
            refine sl_addi (v := 8#32) (by rw [RegFile.get_x0]; rfl) fun r5 hr5 => ?_
            refine ⟨by congr 1, rfl,
              by simp only [hr5, hr4, hr3, rf_get_set, reduceCtorEq, ↓reduceIte],
              by simp only [hr5, hr4, rf_get_set, reduceCtorEq, ↓reduceIte],
              by simp only [hr5, rf_get_set, reduceCtorEq, ↓reduceIte],
              by simp [BitVec.zero_add]⟩)
        refine eventually_trans _ _ _ _ (byteStepCT_leak_prefix _ hPro)
          fun stP ⟨trP', htrP', ⟨hpP, hdmP, hspP, ha0P, ha2P, hlP⟩⟩ =>
            .done _ ⟨⟨hpP, hdmP, hspP, ha0P, ha2P⟩, by
              dsimp only at hlP; rw [htrP', hlP]; simp [L0, BitVec.zero_add]⟩)
  -- Step B: 8-word pop loop `0x8ba..0x8c4` (FIFO 1 → `c1Sp + 0x110`)
  have hPopLoop : ∀ (old vs : List (BitVec 32)) (hlen : old.length = vs.length) (hne : vs ≠ [])
      (h8 : vs.length ≤ 8) (c : BioCoreState) (sh : BioSharedState) (ks : MachineState 32)
      (ptr : BitVec 32) (R' : Mem 32 → Prop),
      BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c sh ks → BioLocalSramDom ks.data.dmem →
      c.pc = 0x8ba#32 → ks.data.regs.get .sp = c1Sp → ks.data.regs.get .a0 = ptr →
      ks.data.regs.get .a2 = BitVec.ofNat 32 vs.length → isAligned .W32 ptr = true →
      (∀ k < vs.length, (ptr + BitVec.ofNat 32 (4 * k)).toNat < 0x1000) →
      (WordsAt ptr old ⋆ R') ks.data.dmem → (sh.fifos.get 1).entries = vs ++ restF1 →
      ∃ c' sh' ks',
        (∀ clks : List (BitVec 30),
          clks.length = (List.replicate vs.length ([0x8ba, 0x8be, 0x8c0,
            0x8c2].map (BitVec.ofNat 32))).flatten.length →
          CoreIoExec 1 c sh clks c' sh' (vs.map (.fifoPop 1))
            (List.replicate vs.length ([0x8ba, 0x8be, 0x8c0,
              0x8c2].map (BitVec.ofNat 32))).flatten) ∧
        BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c' sh' ks' ∧
        ks'.pc = pcAt 0#32 0x8c4 ∧ (WordsAt ptr vs ⋆ R') ks'.data.dmem ∧
        ks'.data.regs.get .sp = c1Sp ∧
        sh'.fifos = sh.fifos.set 1 { entries := restF1, lastRead := vs.getLastD 0#32 } ∧
        sh'.eventBits = sh.eventBits ∧
        (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks.data.dmem) ∧
        bioOffDmemPreserved 1 ks.data.dmem sh sh' := by
    intro old vs
    induction vs generalizing old with
    | nil => intro _ hne; exact absurd rfl hne
    | cons v vs ih =>
      intro hlen _ h8 c sh ks ptr R' hrel hloc hpc hsp ha0 ha2 hal hlocP hmem' hfif
      rcases old with _ | ⟨o, old⟩; · cases hlen
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hmem0 : ks.data.dmem =⋆ Eq ((UInt32.ofBitVec o).At ptr) ⋆ (WordsAt (ptr + 4#32) old ⋆
        R') := by
        simpa only [WordsAt, Std.ExtHashMap.sep_assoc] using hmem'
      have hadd0 : ks.data.regs.get .a0 + (0 : Int64).toBitVec.setWidth 32 = ptr := by
        rw [ha0]; exact BitVec.add_zero ptr
      have hloc0 : ptr.toNat < 0x1000 := by simpa using hlocP 0 (by simp)
      obtain ⟨hEs, hrels, hmems, hdoms⟩ :=
        step_sw_popFifo (fid := 1) (base := .a0) (imm := 0) (h0 := 0x8ba / 2) (sz := 4)
          (v := v) (old := o) (rest := vs ++ restF1) hrel (by rw [hpc]) (by decide) hSw (by decide)
          (by simpa using hfif) (hadd0 ▸ hal) (hadd0 ▸ hloc0) (hadd0 ▸ hmem0)
      let cA : BioCoreState := { c with pc := c.pc + BitVec.ofNat 32 4 }
      let shPop : BioSharedState := { sh with fifos := sh.fifos.set 1 (sh.fifos.get 1).pop.2 }
      let shA : BioSharedState :=
        bioWriteWord32 1 shPop (ks.data.regs.get .a0 + (0 : Int64).toBitVec.setWidth 32) v
      let ksA : MachineState 32 :=
        { data :=
            { ks.data with
              dmem := Mem.storeInt ks.data.dmem
                (ks.data.regs.get .a0 + (0 : Int64).toBitVec.setWidth 32) 4 v.toInt }
          pc := Int64.ofBitVec ((c.pc + BitVec.ofNat 32 4).zeroExtend 64) }
      have hrelA : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 cA shA ksA := hrels
      have hoffA : bioOffDmemPreserved 1 ks.data.dmem sh shA := by
        dsimp only [shA]; rw [hadd0]; exact c1_sw_popFifo_offDmem hal hloc0 hmem0
      have hEA : ∀ clks : List (BitVec 30), clks.length = [0x8ba#32].length →
          CoreIoExec 1 c sh clks cA shA [.fifoPop 1 v] [0x8ba#32] := fun clks hcl => by
        match clks, hcl with | [clk], _ => simpa only [hpc, cA, shA, shPop] using hEs clk
      have hsub : BitVec.ofNat 32 (vs.length + 1) + (-1#32) = BitVec.ofNat 32 vs.length := by
        rw [show BitVec.ofNat 32 (vs.length + 1) = BitVec.ofNat 32 vs.length + 1#32 by
              rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, c1_bv32_ofNat_add],
            BitVec.add_assoc, show (1#32 : BitVec 32) + (-1#32) = 0#32 from by decide +kernel,
            BitVec.add_zero]
      let Lst : LeakTrace 32 := [.fetch 0x8be#32 2, .fetch 0x8c0#32 2, .fetch 0x8c2#32 2,
        .branch (decide (vs ≠ []))]
      obtain ⟨cB, shB, ksB, hEB, hrelB, ⟨hpcB, hdmB, hspB, ha0B, ha2B⟩, hdomB, hoffB, hfifB⟩ :=
        step_pure_ev (L := Lst) (pcs := [0x8be#32, 0x8c0#32, 0x8c2#32])
          (P := fun ks' => ks'.pc = pcAt 0#32 (if vs = [] then 0x8c4 else 0x8ba) ∧
            ks'.data.dmem = ksA.data.dmem ∧ ks'.data.regs.get .sp = c1Sp ∧
            ks'.data.regs.get .a0 = ptr + 4#32 ∧ ks'.data.regs.get .a2 = BitVec.ofNat 32 vs.length)
          hrelA (fun a ha => hloc a ((hdoms a).mp ha)) (by simp [Lst, fetchPcsOfLeak])
          (c1_main_pure_sub [0x8be, 0x8c0, 0x8c2] (by decide)) (by
            have hpA : ksA.pc = pcAt 0#32 0x8be := by simp only [ksA, hpc, pcAt]; decide +kernel
            rcases hksA : ksA with ⟨⟨rfA, dmA, csrsA⟩, pA⟩
            rw [hksA] at hpA; subst hpA
            have hrfA : rfA = ks.data.regs := (congrArg (fun s => s.data.regs) hksA).symm
            have hSt : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
                (fun st => st.ms.pc = pcAt 0#32 0x8c2 ∧ st.ms.data.dmem = dmA ∧
                  st.ms.data.regs.get .sp = c1Sp ∧ st.ms.data.regs.get .a0 = ptr + 4#32 ∧
                  st.ms.data.regs.get .a2 = BitVec.ofNat 32 vs.length ∧
                  st.leak = [.fetch 0x8be#32 2, .fetch 0x8c0#32 2])
                ⟨⟨⟨rfA, dmA, csrsA⟩, pcAt 0#32 0x8be⟩, []⟩ :=
              straightLineBlock_sound (cfg := Config.rv32imc) hcStep (by
                refine sl_addi (v := ptr + 4#32) (by rw [hrfA, ha0]; rfl) fun r1 hr1 => ?_
                refine sl_addi (v := BitVec.ofNat 32 vs.length) (by
                  simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hrfA,
                    ha2]; exact hsub) fun r2 hr2 => ?_
                refine ⟨by congr 1, rfl,
                  by simp only [hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hrfA, hsp],
                  by simp only [hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
                  by simp only [hr2, rf_get_set, reduceCtorEq, ↓reduceIte],
                  by simp [BitVec.zero_add]⟩)
            refine eventually_trans _ _ _ _ hSt fun st ⟨hp, hdm, hsp', ha0', ha2', hl⟩ => ?_
            rcases st with ⟨⟨⟨rfB, dmB, csrsB⟩, pcB⟩, trB⟩
            dsimp only at hp hdm hsp' ha0' ha2' hl; rw [hp, hdm, hl]
            refine byteStepCT_bne_step (tgtOff := 0x8ba) hfdBne (by
              decide +kernel) (by
              decide +kernel)
              (fun hNe => ?_) (fun hEq => ?_)
            · have hne' : vs ≠ [] := fun hn => by subst hn; exact hNe (by
              rw [ha2',
                RegFile.get_x0]; rfl)
              refine .done _ ⟨⟨by simp [hne'], rfl, hsp', ha0', ha2'⟩, by simp [Lst, hne',
                BitVec.zero_add]⟩
            · have hnil : vs = [] := by
                rw [ha2', RegFile.get_x0] at hEq
                have h := congrArg BitVec.toNat hEq
                have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
                rw [BitVec.toNat_ofNat, h0] at h
                have hlt : vs.length < 2 ^ 32 := by simp only [List.length_cons] at h8; omega
                rw [Nat.mod_eq_of_lt hlt] at h
                exact List.eq_nil_of_length_eq_zero h
              refine .done _ ⟨⟨by simp [hnil], rfl, hsp', ha0', ha2'⟩, by simp [Lst, hnil,
                BitVec.zero_add]⟩)
      have hEAB := coreIoExec_forall_nil_right hEA hEB
      have hshAFif : shA.fifos = sh.fifos.set 1 { entries := vs ++ restF1, lastRead := v } := by
        have hpop : (sh.fifos.get 1).pop.2 = { entries := vs ++ restF1, lastRead := v } := by
          unfold BioFifo.pop; rw [hfif]; rfl
        have h1 : shA.fifos = shPop.fifos := by
          change (bioWriteMasked 1 shPop _ v 0b1111#4).fifos = shPop.fifos
          unfold bioWriteMasked; split <;> rfl
        rw [h1]; simp only [shPop, hpop]
      have hshBFif : shB.fifos =
          sh.fifos.set 1 { entries := vs ++ restF1, lastRead := v } := hfifB.trans hshAFif
      have hevB : shB.eventBits = sh.eventBits :=
        ((hEB [0#30, 0#30, 0#30] rfl).comm_eq.2.1).trans (hEs 0#30).comm_eq.2.1
      have hdomAB : ∀ a, a ∈ ksB.data.dmem ↔ a ∈ ks.data.dmem := fun a => (hdomB a).trans (hdoms a)
      have hoffAB : bioOffDmemPreserved 1 ks.data.dmem sh shB :=
        bioOffDmemPreserved_trans hdoms (c01_flt hEA) hoffA hoffB
      cases vs with
      | nil =>
        cases old with
        | cons _ _ => cases hlen
        | nil =>
          have hmemB' : (WordsAt ptr [v] ⋆ R') ksB.data.dmem := by
            rw [hdmB]; dsimp only [ksA]; rw [hadd0] at hmems ⊢
            have h1 : WordsAt ptr [v] ⋆ R' = (Eq ((UInt32.ofBitVec v).At ptr) ⋆
              (WordsAt (ptr + 4#32) [] ⋆ R')) := by
              simp only [WordsAt, Std.ExtHashMap.sep_assoc]
            rw [h1]; exact hmems
          refine ⟨cB, shB, ksB, ?_, hrelB, by simpa using hpcB, hmemB', hspB, hshBFif, hevB,
            hdomAB, hoffAB⟩
          simpa only [List.length_singleton, List.replicate_one, List.flatten_cons,
            List.flatten_nil,
            List.append_nil, List.map_cons, List.map_nil, List.cons_append,
              List.nil_append] using hEAB
      | cons v' vs' =>
        have hcBPc : cB.pc = 0x8ba#32 := by
          have h := hrelB.pcEq; simp only [List.cons_ne_nil, ↓reduceIte] at hpcB; rw [hpcB] at h
          unfold pcAt at h; rw [BitVec.zero_add] at h
          have h' := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
          rw [c1_int64_roundtrip, c1_int64_roundtrip] at h'; exact h'.symm
        have hmemBSub : (WordsAt (ptr + 4#32) old ⋆ (Eq ((UInt32.ofBitVec v).At ptr) ⋆
          R')) ksB.data.dmem := by
          rw [hdmB]; dsimp only [ksA]; rw [hadd0] at hmems ⊢; rwa
            [Std.ExtHashMap.sep_comm_l] at hmems
        have hlocP' : ∀ k < (v' :: vs').length,
          (ptr + 4#32 + BitVec.ofNat 32 (4 * k)).toNat < 0x1000 := by
          intro k hk
          have h1 := hlocP (k + 1) (by simp only [List.length_cons] at hk ⊢; omega)
          have heq : ptr + 4#32 + BitVec.ofNat 32 (4 * k) = ptr + BitVec.ofNat 32 (4 * (k + 1)) :=
            by
            rw [BitVec.add_assoc]; apply congrArg (ptr + ·)
            rw [show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl, c1_bv32_ofNat_add]
            exact congrArg (BitVec.ofNat 32) (by omega)
          rwa [heq]
        obtain ⟨cC, shC, ksC, hEC, hrelC, hpcC, hmemC, hspC, hfifC, hevC, hdomC, hoffC⟩ :=
          ih old hlen (by simp) (by simp only [List.length_cons] at h8 ⊢; omega) cB shB ksB
            (ptr + 4#32) (Eq ((UInt32.ofBitVec v).At ptr) ⋆ R') hrelB
            (fun a ha => hloc a ((hdomAB a).mp ha)) hcBPc hspB ha0B ha2B
            (isAligned_w32_add hal 4 (by decide)) hlocP' hmemBSub (by rw [hshBFif,
              Vec4.get_set_same])
        have hEall := coreIoExec_forall_trans hEAB hEC
        have hmemC' : (WordsAt ptr (v :: v' :: vs') ⋆ R') ksC.data.dmem := by
          have h1 : WordsAt ptr (v :: v' :: vs') ⋆ R' =
              (Eq ((UInt32.ofBitVec v).At ptr) ⋆ (WordsAt (ptr + 4#32) (v' :: vs') ⋆ R')) := by
            simp only [WordsAt, Std.ExtHashMap.sep_assoc]
          rw [h1]; rwa [Std.ExtHashMap.sep_comm_l] at hmemC
        refine ⟨cC, shC, ksC, ?_, hrelC, hpcC, hmemC', hspC,
          by rw [hfifC, hshBFif, c1_vec4_set_set_same]; rfl, hevC.trans hevB,
          fun a => (hdomC a).trans (hdomAB a),
          bioOffDmemPreserved_trans hdomAB (c01_flt hEAB) hoffAB hoffC⟩
        simpa only [List.length_cons, List.replicate_succ, List.flatten_cons, List.map_cons,
          List.map_nil, List.cons_append, List.nil_append, List.append_assoc] using hEall
  have hc1Pc : c1.pc = 0x8ba#32 := by
    have h := hrel1.pcEq; rw [hpc1] at h; unfold pcAt at h; rw [BitVec.zero_add] at h
    have h' := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
    rw [c1_int64_roundtrip, c1_int64_roundtrip] at h'; exact h'.symm
  have hlocZ : ∀ k < z.length, (c1Sp + 0x110#32 + BitVec.ofNat 32 (4 * k)).toNat < 0x1000 := by
    intro k hk; rw [hz] at hk
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨c2, sh2, ks2, hE2, hrel2, hpc2, hmem2, hsp2, hfif2, hev2, hdom2, hoff2⟩ :=
    hPopLoop oldZ z (hoZ.trans hz.symm) (by intro hn; rw [hn] at hz; cases hz) (by omega)
      c1 sh1 ks1 (c1Sp + 0x110#32) R hrel1 (by rw [hdm1]; exact hlocal₀) hc1Pc hsp1 ha01
      (by rw [hz]; exact ha21) (by decide +kernel) hlocZ (by rw [hdm1]; exact hmem)
      (by rw [hfif1']; exact hfif1)
  -- Step C: `li a0, 1; mv t3, a0; li a0, 2; jal c1_wait_ev`
  obtain ⟨c3, sh3, ks3, hE3, hrel3, ⟨hpc3, hdm3, hsp3, ha03⟩, hdom3, hoff3, hfif3⟩ :=
    step_pure_ev (L := [.fetch 0x8c4#32 2]) (pcs := [0x8c4#32])
      (P := fun ks => ks.pc = pcAt 0#32 0x8c6 ∧ ks.data.dmem = ks2.data.dmem ∧
        ks.data.regs.get .sp = c1Sp ∧ ks.data.regs.get .a0 = 1#32)
      hrel2 (fun a ha => hlocal₀ a ((hdom1 a).mp ((hdom2 a).mp ha))) (by simp [fetchPcsOfLeak])
      (c1_main_pure_sub [0x8c4] (by decide)) (by
        rcases hks2 : ks2 with ⟨⟨rf2, dm2, csrs2⟩, p2⟩
        rw [hks2] at hpc2 hsp2; dsimp only at hpc2 hsp2; subst hpc2
        exact straightLineBlock_sound (cfg := Config.rv32imc) hcLi1 (by
          refine sl_addi (v := 1#32) (by rw [RegFile.get_x0]; rfl) fun r1 hr1 => ?_
          refine ⟨⟨by congr 1, rfl, by simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hsp2],
            by simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte]⟩, by simp [BitVec.zero_add]⟩))
  have hc3Pc : c3.pc = 0x8c6#32 := by
    have h := hrel3.pcEq; rw [hpc3] at h; unfold pcAt at h; rw [BitVec.zero_add] at h
    have h' := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
    rw [c1_int64_roundtrip, c1_int64_roundtrip] at h'; exact h'.symm
  obtain ⟨hE4', hrel4⟩ := step_evSet (h0 := 0x8c6 / 2) (sz := 2) hrel3 (by
    rw [hc3Pc]) (by
    decide) hEv1 (by decide)
  rw [ha03] at hE4' hrel4
  have h8c8 : (0x8c6#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x8c8#32 := by decide +kernel
  let c4 : BioCoreState := { c3 with pc := 0x8c8#32 }
  let sh4 : BioSharedState := { sh3 with eventBits := sh3.eventBits ||| (1#32).extractLsb' 0 24 }
  let ks4 : MachineState 32 :=
    { data := ks3.data, pc := Int64.ofBitVec ((0x8c8#32 : BitVec 32).zeroExtend 64) }
  have hE4 : ∀ clks : List (BitVec 30), clks.length = [0x8c6#32].length →
      CoreIoExec 1 c3 sh3 clks c4 sh4 [.evSet ((1#32).extractLsb' 0 24)] [0x8c6#32] :=
        fun clks hl => by
    match clks, hl with | [clk], _ => simpa only [hc3Pc, h8c8, c4] using hE4' clk
  have hrel4' : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c4 sh4 ks4 := by
    simpa only [hc3Pc, h8c8, c4, sh4, ks4] using hrel4
  obtain ⟨c5, sh5, ks5, hE5, hrel5, ⟨hpc5, hdm5, hsp5, ha05, hra5⟩, hdom5, hoff5, hfif5⟩ :=
    step_pure_ev (L := [.fetch 0x8c8#32 2, .fetch 0x8ca#32 2, .jump]) (pcs := [0x8c8#32, 0x8ca#32])
      (P := fun ks => ks.pc = pcAt 0#32 0x898 ∧ ks.data.dmem = ks3.data.dmem ∧
        ks.data.regs.get .sp = c1Sp ∧ ks.data.regs.get .a0 = 2#32 ∧ ks.data.regs.get .ra = 0x8cc#32)
      hrel4' (fun a ha => hlocal₀ a ((hdom1 a).mp ((hdom2 a).mp ((hdom3 a).mp ha))))
      (by
        simp [fetchPcsOfLeak]) (c1_main_pure_sub [0x8c8, 0x8ca] (by decide)) (by
        have hp4' : ks4.pc = pcAt 0#32 0x8c8 := by unfold pcAt; simp [ks4]
        rcases hks4 : ks4 with ⟨⟨rf4, dm4, csrs4⟩, p4⟩
        rw [hks4] at hp4'; subst hp4'
        have hrf4 : rf4 = ks3.data.regs := (congrArg (fun s => s.data.regs) hks4).symm
        have hdm4 : dm4 = ks3.data.dmem := (congrArg (fun s => s.data.dmem) hks4).symm
        have hLi : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 0x8ca ∧ st.ms.data.dmem = dm4 ∧
              st.ms.data.regs.get .sp = c1Sp ∧ st.ms.data.regs.get .a0 = 2#32 ∧
              st.leak = [.fetch 0x8c8#32 2])
            ⟨⟨⟨rf4, dm4, csrs4⟩, pcAt 0#32 0x8c8⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcLi2 (by
            refine sl_addi (v := 2#32) (by rw [RegFile.get_x0]; rfl) fun r1 hr1 => ?_
            refine ⟨by congr 1, rfl, by simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hrf4,
              hsp3],
              by simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte], by simp [BitVec.zero_add]⟩)
        refine eventually_trans _ _ _ _ hLi fun st ⟨hp, hdm, hsp', ha0', hl⟩ => ?_
        rcases st with ⟨⟨⟨rf5, dm5, csrs5⟩, pc5⟩, tr5⟩
        dsimp only at hp hdm hsp' ha0' hl; rw [hp, hdm, hl]
        refine byteStepCT_jal_step (tgtOff := 0x898) hfdW1 (by
          decide +kernel) (by
          decide +kernel) ?_
        refine .done _ ⟨⟨rfl, hdm4,
          by simp only [rf_get_set, reduceCtorEq, ↓reduceIte, hsp'],
          by simp only [rf_get_set, reduceCtorEq, ↓reduceIte, ha0'],
          by simp only [rf_get_set, reduceCtorEq, ↓reduceIte]; decide +kernel⟩,
          by simp [BitVec.zero_add]⟩)
  have hc5Pc : c5.pc = 0x898#32 := by
    have h := hrel5.pcEq; rw [hpc5] at h; unfold pcAt at h; rw [BitVec.zero_add] at h
    have h' := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
    rw [c1_int64_roundtrip, c1_int64_roundtrip] at h'; exact h'.symm
  have hev1 : sh1.eventBits = sh₀.eventBits :=
    (hE1 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.1
  have hev3 : sh3.eventBits = sh2.eventBits := (hE3 [0#30] rfl).comm_eq.2.1
  have hev5 : sh5.eventBits = sh4.eventBits := (hE5 [0#30, 0#30] rfl).comm_eq.2.1
  have hfev5 : sh5.fifoEvents = sh₀.fifoEvents := by
    have hf1 := (hE1 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.1
    have hf2 := (hE2 (List.replicate _ 0#30) (List.length_replicate ..)).comm_eq.2.2.1
    have hf3 := (hE3 [0#30] rfl).comm_eq.2.2.1
    have hf4 := (hE4 [0#30] rfl).comm_eq.2.2.1
    have hf5 := (hE5 [0#30, 0#30] rfl).comm_eq.2.2.1
    have hPopFev : ∀ (s : BioSharedState) (vs : List (BitVec 32)),
        (applyBioIoOps s (vs.map (.fifoPop 1))).fifoEvents = s.fifoEvents := by
      intro s vs; induction vs generalizing s with
      | nil => rfl
      | cons _ tl ih => exact ih _
    rw [hf5]; change sh4.fifoEvents = sh₀.fifoEvents
    rw [hf4]; change sh3.fifoEvents = sh₀.fifoEvents
    rw [hf3]; change sh2.fifoEvents = sh₀.fifoEvents
    rw [hf2, hPopFev, hf1]; rfl
  have hagg5 : sh5.aggregatedEvents =
      ({ sh₀ with
         fifos := sh₀.fifos.set 1 { entries := restF1, lastRead := z.getLastD 0#32 }
         eventBits := sh₀.eventBits |||
           (1#32).extractLsb' 0 24 } : BioSharedState).aggregatedEvents := by
    unfold BioSharedState.aggregatedEvents
    rw [hev5, hfev5, hfif5]; simp only [sh4, hfif3, hfif2, hfif1', hev3, hev2, hev1]
  obtain ⟨c6, sh6, ks6, hE6, hrel6, hpc6, hdm6, hoth6, hfif6, hev6, hoff6⟩ :=
    c1_wait_ev_io hrel5 (fun a ha =>
      hlocal₀ a ((hdom1 a).mp ((hdom2 a).mp ((hdom3 a).mp ((hdom5 a).mp ha)))))
      hc5Pc ha05 hra5 (by decide +kernel) (Or.inr (by rw [hagg5]; exact hreadyEv1))
  rw [hagg5] at hE6
  have hE12 := coreIoExec_forall_nil_left hE1 hE2
  rw [hz] at hE12
  have hE13 := coreIoExec_forall_nil_right hE12 hE3
  have hE14 := coreIoExec_forall_trans hE13 hE4
  have hE15 := coreIoExec_forall_nil_right hE14 hE5
  have hE16 := coreIoExec_forall_trans hE15 hE6
  have hc6Pc : c6.pc = 0x8cc#32 := by
    have h := hrel6.pcEq; rw [hpc6] at h
    have h' := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
    rw [c1_int64_roundtrip, c1_int64_roundtrip] at h'; exact h'.symm
  have hdom15 : ∀ a, a ∈ ks5.data.dmem ↔ a ∈ ks₀.data.dmem := fun a =>
    (hdom5 a).trans ((hdom3 a).trans ((hdom2 a).trans (hdom1 a)))
  have hoff15 : bioOffDmemPreserved 1 ks₀.data.dmem sh₀ sh5 :=
    bioOffDmemPreserved_trans (fun a => (hdom3 a).trans ((hdom2 a).trans (hdom1 a)))
      (c01_flt hE14)
      (bioOffDmemPreserved_trans (fun a => (hdom3 a).trans ((hdom2 a).trans (hdom1 a)))
        (c01_flt hE13)
        (bioOffDmemPreserved_trans (fun a => (hdom2 a).trans (hdom1 a))
          (c01_flt hE12)
          (bioOffDmemPreserved_trans hdom1 (c01_flt hE1) hoff1 hoff2) hoff3)
        ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) hoff5
  refine ⟨c6, sh6, ks6, ?_, hrel6, hc6Pc, by rw [hpc6]; decide +kernel,
    by rwa [hdm6, hdm5, hdm3], (hoth6 .sp (by decide) (by decide)).trans hsp5,
    by rw [hfif6, hfif5, hfif3, hfif2, hfif1'],
    by rw [hev6, hev5]; simp only [sh4, hev3, hev2, hev1],
    fun a => by rw [hdm6]; exact hdom15 a,
    bioOffDmemPreserved_trans hdom15 (c01_flt hE15) hoff15 hoff6⟩
  simpa only [c1Wave1Pcs, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
    List.nil_append] using hE16

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C1
