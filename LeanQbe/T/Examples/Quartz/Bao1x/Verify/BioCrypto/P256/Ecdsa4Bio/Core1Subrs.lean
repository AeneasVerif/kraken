/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core1SgUpdate
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 1 (`p256_4core_c1`) I/O & Step Subroutines (`Ecdsa4Bio.Core1Subrs`)

Verifies Core 1's I/O and ping-pong helper subroutines over `CoreIoExec` + `BioKrakenRelScratch`:
- `c1_push16_n_io` / `c1_push16_8_io` (`0x087c..0x088a`, push `n`/8 words to FIFO 0)
- `c1_push18_n_io` / `c1_push18_8_io` (`0x088a..0x0898`, push `n`/8 words to FIFO 2)
- `c1_wait_ev_io` (`0x0898..0x08a0`, wait on event mask + clear)
- `c1_sgn_step_io` (`0x08a0..0x08b0`, ping-pong buffer pointer setup + tail-call `sg_update_de_n`)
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

/-- Exact secret-independent PC trace of `c1_sgn_step` (`0x8a0..0x8b0` + `sg_update_de_n`). -/
def c1SgnStepPcs : List (BitVec 32) :=
  ([0x8a0, 0x8a4, 0x8a8, 0x8ac, 0x8ae]).map (BitVec.ofNat 32) ++ c1SgUpdateDeNPcs

/-- Exact PC trace of `k` iterations of `c1_push16_n` loop (`0x87e..0x888`). -/
def c1Push16LoopPcs (k : Nat) : List (BitVec 32) :=
  (List.replicate k ([0x87e, 0x882, 0x884, 0x886].map (BitVec.ofNat 32))).flatten

/-- Exact PC trace of `c1_push16_n` for `n` words (`n ≥ 1`). -/
def c1Push16NPcs (n : Nat) : List (BitVec 32) := c1Push16LoopPcs n ++ [0x888#32]

/-- Exact PC trace of `c1_push16_8`. -/
def c1Push16_8Pcs : List (BitVec 32) := 0x87c#32 :: c1Push16NPcs 8

/-- Exact PC trace of `k` iterations of `c1_push18_n` loop (`0x88c..0x896`). -/
def c1Push18LoopPcs (k : Nat) : List (BitVec 32) :=
  (List.replicate k ([0x88c, 0x890, 0x892, 0x894].map (BitVec.ofNat 32))).flatten

/-- Exact PC trace of `c1_push18_n` for `n` words (`n ≥ 1`). -/
def c1Push18NPcs (n : Nat) : List (BitVec 32) := c1Push18LoopPcs n ++ [0x896#32]

/-- Exact PC trace of `c1_push18_8`. -/
def c1Push18_8Pcs : List (BitVec 32) := 0x88a#32 :: c1Push18NPcs 8

/-- Exact PC trace of `c1_wait_ev` (`0x898..0x8a0`). -/
def c1WaitEvPcs : List (BitVec 32) := [0x898#32, 0x89a#32, 0x89c#32, 0x89e#32]

private def c1IoPureOffs : List Nat :=
  [0x87c, 0x882, 0x884, 0x886, 0x888, 0x88a, 0x890, 0x892, 0x894, 0x896, 0x89e,
   0x8a0, 0x8a4, 0x8a8, 0x8ac, 0x8ae]

private theorem c1_io_subr_checks :
    checkBioInsnAt (c01TextWords 1) (0x87e / 2) 4 (.LW (fifoReg 0) ⟨.a0, .int64 0⟩) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x87c)
      [(2, ⟨.ADDI .a2 .x0 (.int64 8)⟩)] = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x882)
      [(2, ⟨.ADDI .a0 .a0 (.int64 4)⟩), (2, ⟨.ADDI .a2 .a2 (.int64 (-1))⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x886) =
      some (2, ⟨.BNE .a2 .x0 (.int64 (-8))⟩) ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x888) =
      some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) ∧
    checkBioInsnAt (c01TextWords 1) (0x88c / 2) 4 (.LW (fifoReg 2) ⟨.a0, .int64 0⟩) = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x88a)
      [(2, ⟨.ADDI .a2 .x0 (.int64 8)⟩)] = true ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x890)
      [(2, ⟨.ADDI .a0 .a0 (.int64 4)⟩), (2, ⟨.ADDI .a2 .a2 (.int64 (-1))⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x894) =
      some (2, ⟨.BNE .a2 .x0 (.int64 (-8))⟩) ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x896) =
      some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) ∧
    checkBioInsnAt (c01TextWords 1) (0x898 / 2) 2 (.ADD .x27 .x0 .a0) = true ∧
    checkBioInsnAt (c01TextWords 1) (0x89a / 2) 2 (.ADD .a1 .x0 .x30) = true ∧
    checkBioInsnAt (c01TextWords 1) (0x89c / 2) 2 (.ADD .x29 .x0 .a0) = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x89e) =
      some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) ∧
    checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x8a0)
      [(4, ⟨.ADD .a1 .sp .a5⟩), (4, ⟨.ADDI .a2 .a1 (.int64 32)⟩),
       (4, ⟨.ADD .a0 .sp .a4⟩), (2, ⟨.ADD .a0 .a0 .a3⟩)] = true ∧
    fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 0x8ae) =
      some (2, ⟨.JAL .x0 (.int64 (-918))⟩) ∧
    (c1IoPureOffs.map (BitVec.ofNat 32)).all (checkPurePcAt (c01TextWords 1) 0#32) = true :=
  ⟨by decide +kernel,
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   by decide +kernel,
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   by decide +kernel, by decide +kernel, by decide +kernel,
   c01_fd_of_half (by decide) (by decide +kernel),
   c01_sl_of_half (by decide) (by decide +kernel),
   c01_fd_of_half (by decide) (by decide +kernel),
   by decide +kernel⟩

private theorem c1_io_pure_sub (xs : List Nat) (hxs : ∀ d ∈ xs, d ∈ c1IoPureOffs) :
    (xs.map (BitVec.ofNat 32)).all (checkPurePcAt (c01TextWords 1) 0#32) = true := by
  have hAll := c1_io_subr_checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [List.all_eq_true]; intro pc hpc; rw [List.mem_map] at hpc
  rcases hpc with ⟨d, hd, rfl⟩
  exact (List.all_eq_true.mp hAll) _ (List.mem_map.mpr ⟨d, hxs d hd, rfl⟩)

private theorem bv32_ofNat_add (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]

private theorem vec4_set_set_same {α : Type} (v : Vec4 α) (i : Fin 4) (a b : α) :
    (v.set i a).set i b = v.set i b := by
  rcases i with ⟨n, hn⟩; cases v; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem c1_pushFifo_chunk_io {fid : FifoId} {entryOff : Nat}
    (hLw : checkBioInsnAt (c01TextWords 1) (entryOff / 2) 4 (.LW (fifoReg fid) ⟨.a0,
      .int64 0⟩) = true)
    (hEven : entryOff % 2 = 0)
    (hcStep : checkStraightLineBlock Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 (entryOff + 4))
      [(2, ⟨.ADDI .a0 .a0 (.int64 4)⟩), (2, ⟨.ADDI .a2 .a2 (.int64 (-1))⟩)] = true)
    (hfdBne : fetchDecode Config.rv32imc (c01TextBytes 1) 0#32 (pcAt 0#32 (entryOff + 8)) =
      some (2, ⟨.BNE .a2 .x0 (.int64 (-8))⟩))
    (hPure : ([entryOff + 4, entryOff + 6, entryOff + 8].map (BitVec.ofNat 32)).all
      (checkPurePcAt (c01TextWords 1) 0#32) = true)
    (htgt : 0#32 + BitVec.ofNat 32 (entryOff + 8) + (-8 : Int64).toBitVec.setWidth 32 =
      0#32 + BitVec.ofNat 32 entryOff)
    (hevenTgt : (0#32 + BitVec.ofNat 32 entryOff).toNat % 2 = 0)
    {ws : List (BitVec 32)} {rem : Nat} (hne : ws ≠ []) (hrem : ws.length ≤ rem) (hr32 : rem ≤ 32)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {ptr : BitVec 32} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : c₀.pc = BitVec.ofNat 32 entryOff)
    (ha0 : ks₀.data.regs.get .a0 = ptr)
    (ha2 : ks₀.data.regs.get .a2 = BitVec.ofNat 32 rem)
    (hal : isAligned .W32 ptr = true)
    (hmem : (WordsAt ptr ws ⋆ R) ks₀.data.dmem)
    (hcap : (sh₀.fifos.get fid).entries.length + ws.length ≤ 8) :
    let iterPcs := [entryOff, entryOff + 4, entryOff + 6, entryOff + 8].map (BitVec.ofNat 32)
    let pcs := (List.replicate ws.length iterPcs).flatten
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec 1 c₀ sh₀ clks c' sh' (ws.map (.fifoPush fid)) pcs) ∧
      BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c' sh' ks' ∧
      c'.pc = BitVec.ofNat 32 (if ws.length = rem then entryOff + 10 else entryOff) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .a0 = ptr + BitVec.ofNat 32 (4 * ws.length) ∧
      ks'.data.regs.get .a2 = BitVec.ofNat 32 (rem - ws.length) ∧
      (∀ r : Reg, r ≠ .a0 → r ≠ .a2 → ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      sh'.fifos = sh₀.fifos.set fid (ws.foldl BioFifo.push (sh₀.fifos.get fid)) ∧
      sh'.eventBits = sh₀.eventBits ∧
      bioOffDmemPreserved 1 ks₀.data.dmem sh₀ sh' := by
  induction ws generalizing rem c₀ sh₀ ks₀ ptr R with
  | nil => exact absurd rfl hne
  | cons w rest ih =>
    have hwf0 : (sh₀.fifos.get fid).writable = true := by
      unfold BioFifo.writable bioFifoDepth; simp only [decide_eq_true_eq]
      simp only [List.length_cons] at hcap; omega
    have hmem0 : (Eq ((UInt32.ofBitVec w).At ptr) ⋆ (WordsAt (ptr + 4#32) rest ⋆
      R)) ks₀.data.dmem := by
      unfold WordsAt at hmem; simpa only [Std.ExtHashMap.sep_assoc] using hmem
    have hadd0 : ks₀.data.regs.get .a0 + (0 : Int64).toBitVec.setWidth 32 = ptr := by
      rw [ha0]; exact BitVec.add_zero ptr
    have hstep1 := step_lw_pushFifo (h0 := entryOff / 2) (sz := 4) hrel₀
      (by rw [hpc₀, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hEven)]) (by decide) hLw
      (by decide) hwf0 (hadd0 ▸ hal) (hadd0 ▸ hmem0)
    let pc1 := BitVec.ofNat 32 entryOff + 4#32
    let c1 : BioCoreState := { c₀ with pc := pc1 }
    let sh1 : BioSharedState := { sh₀ with fifos := sh₀.fifos.set fid ((sh₀.fifos.get fid).push w) }
    let ks1 : MachineState 32 := { ks₀ with pc := Int64.ofBitVec (pc1.zeroExtend 64) }
    have hE1 : ∀ clks : List (BitVec 30), clks.length = [BitVec.ofNat 32 entryOff].length →
        CoreIoExec 1 c₀ sh₀ clks c1 sh1 [.fifoPush fid w] [BitVec.ofNat 32 entryOff] :=
          fun clks hl => by
      match clks, hl with
      | [clk], _ => simpa only [hpc₀, c1, sh1, pc1] using hstep1.1 clk
    have hrel1 : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c1 sh1 ks1 := by
      simpa only [hpc₀, c1, sh1, ks1, pc1] using hstep1.2
    have hpc1 : ks1.pc = pcAt 0#32 (entryOff + 4) := by
      unfold pcAt ks1 pc1; rw [BitVec.zero_add]
      exact congrArg (fun x : BitVec 32 =>
        Int64.ofBitVec (x.zeroExtend 64)) (bv32_ofNat_add entryOff 4)
    have hsub : BitVec.ofNat 32 rem + (-1#32) = BitVec.ofNat 32 (rem - 1) := by
      rw [show BitVec.ofNat 32 rem = BitVec.ofNat 32 (rem - 1) + 1#32 by
            rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, bv32_ofNat_add]
            exact congrArg (BitVec.ofNat 32) (by simp only [List.length_cons] at hrem; omega),
          BitVec.add_assoc, show (1#32 : BitVec 32) + (-1#32) = 0#32 from by decide +kernel,
          BitVec.add_zero]
    let L2 : LeakTrace 32 :=
      [.fetch (BitVec.ofNat 32 (entryOff + 4)) 2, .fetch (BitVec.ofNat 32 (entryOff + 6)) 2,
       .fetch (BitVec.ofNat 32 (entryOff + 8)) 2, .branch (decide (rem ≠ 1))]
    obtain ⟨c2, sh2, ks2, hE2, hrel2, ⟨hpc2, hdm2, ha02, ha22, hoth2⟩, hdom2, hoff2, hfif2⟩ :=
      step_pure_ev (L := L2) (pcs := [entryOff + 4, entryOff + 6,
        entryOff + 8].map (BitVec.ofNat 32))
        (P := fun ks => ks.pc = pcAt 0#32 (if rem = 1 then entryOff + 10 else entryOff) ∧
          ks.data.dmem = ks₀.data.dmem ∧ ks.data.regs.get .a0 = ptr + 4#32 ∧
          ks.data.regs.get .a2 = BitVec.ofNat 32 (rem - 1) ∧
          (∀ r : Reg, r ≠ .a0 → r ≠ .a2 → ks.data.regs.get r = ks₀.data.regs.get r))
        hrel1 (by
          simpa [ks1] using hlocal₀) (by simp [L2, fetchPcsOfLeak]) hPure (by
          rcases hks1 : ks1 with ⟨⟨rf1, dm1, csrs1⟩, p1⟩
          have hrf1 : rf1 = ks₀.data.regs := (congrArg (fun s => s.data.regs) hks1).symm
          have hdm1 : dm1 = ks₀.data.dmem := (congrArg (fun s => s.data.dmem) hks1).symm
          rw [hks1] at hpc1; dsimp only at hpc1; subst hpc1
          have hS : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
              (fun st => st.ms.pc = pcAt 0#32 (entryOff + 8) ∧ st.ms.data.dmem = ks₀.data.dmem ∧
                st.ms.data.regs.get .a0 = ptr + 4#32 ∧
                st.ms.data.regs.get .a2 = BitVec.ofNat 32 (rem - 1) ∧
                (∀ r : Reg, r ≠ .a0 → r ≠ .a2 → st.ms.data.regs.get r = ks₀.data.regs.get r) ∧
                st.leak = [.fetch (BitVec.ofNat 32 (entryOff + 4)) 2,
                  .fetch (BitVec.ofNat 32 (entryOff + 6)) 2])
              ⟨⟨⟨rf1, dm1, csrs1⟩, pcAt 0#32 (entryOff + 4)⟩, []⟩ :=
            straightLineBlock_sound (cfg := Config.rv32imc) hcStep (by
              refine sl_addi (v := ptr + 4#32) (by rw [hrf1, ha0]; rfl) fun r1 hr1 => ?_
              refine sl_addi (v := BitVec.ofNat 32 (rem - 1)) (by
                simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hrf1, ha2]; exact hsub)
                fun r2 hr2 => ?_
              refine ⟨by congr 1, hdm1,
                by simp only [hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
                by simp only [hr2, rf_get_set, reduceCtorEq, ↓reduceIte],
                fun r hna0 hna2 => by
                  rw [hr2, RegFile.get_set_of_ne _ (Ne.symm hna2),
                    hr1, RegFile.get_set_of_ne _ (Ne.symm hna0), hrf1],
                by simp [BitVec.zero_add, Nat.add_assoc]⟩)
          refine eventually_trans _ _ _ _ hS fun st ⟨hp, hdm, ha0', ha2', hoth, hl⟩ => ?_
          rcases st with ⟨⟨⟨rf2, dm2, csrs2⟩, p2⟩, tr2⟩
          dsimp only at hp hdm ha0' ha2' hoth hl; rw [hp, hl]
          refine byteStepCT_bne_step (tgtOff := entryOff) hfdBne htgt hevenTgt
            (fun hNe => ?_) (fun hEq => ?_)
          · have hne1 : rem ≠ 1 := by
              intro h1; subst h1; apply hNe; rw [ha2', RegFile.get_x0]
            refine .done _ ⟨⟨by simp [hne1], hdm, ha0', ha2', hoth⟩,
              by simp [L2, hne1, BitVec.zero_add]⟩
          · have h1 : rem = 1 := by
              rw [ha2', RegFile.get_x0] at hEq
              have h := congrArg BitVec.toNat hEq
              simp only [BitVec.toNat_ofNat] at h
              simp only [List.length_cons] at hrem; omega
            refine .done _ ⟨⟨by simp [h1], hdm, ha0', ha2', hoth⟩,
              by simp [L2, h1, BitVec.zero_add]⟩)
    have hev2 : sh2.eventBits = sh₀.eventBits :=
      (hE2 (List.replicate 3 0#30) rfl).comm_eq.2.1
    have hoff12 : bioOffDmemPreserved 1 ks₀.data.dmem sh₀ sh2 := by
      have h1 : bioOffDmemPreserved 1 ks₀.data.dmem sh₀ sh1 :=
        ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      exact bioOffDmemPreserved_trans (fun _ => Iff.rfl) rfl h1 hoff2
    have hE12 := coreIoExec_forall_nil_right hE1 hE2
    cases rest with
    | nil =>
      have hpc2c : c2.pc = BitVec.ofNat 32 (if 1 = rem then entryOff + 10 else entryOff) := by
        have h := hrel2.pcEq; rw [hpc2] at h
        unfold pcAt at h; rw [BitVec.zero_add] at h
        have h' := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
        have hrt : ∀ a : BitVec 32, (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a :=
          fun a => by
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
        rw [hrt, hrt] at h'
        by_cases h1 : rem = 1
        · subst h1; simpa using h'.symm
        · have h1' : ¬(1 = rem) := fun he => h1 he.symm
          simpa [h1, h1'] using h'.symm
      refine ⟨c2, sh2, ks2, ?_, hrel2, hpc2c, hdm2, ha02, ha22, hoth2, hfif2, hev2, hoff12⟩
      simpa only [List.length_singleton, List.replicate_one, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append] using hE12
    | cons w2 rest2 =>
      have hremNe1 : rem ≠ 1 := by simp only [List.length_cons] at hrem; omega
      have hpc2c : c2.pc = BitVec.ofNat 32 entryOff := by
        have h := hrel2.pcEq; rw [hpc2, ite_eq_right hremNe1] at h
        unfold pcAt at h; rw [BitVec.zero_add] at h
        have h' := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
        have hrt : ∀ a : BitVec 32, (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a :=
          fun a => by
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
        rw [hrt, hrt] at h'; exact h'.symm
      have hmem2 : (WordsAt (ptr + 4#32) (w2 :: rest2) ⋆ (Eq ((UInt32.ofBitVec w).At ptr) ⋆ R))
          ks2.data.dmem := by
        rw [hdm2]; rwa [Std.ExtHashMap.sep_comm_l] at hmem0
      have hcap2 : (sh2.fifos.get fid).entries.length + (w2 :: rest2).length ≤ 8 := by
        rw [hfif2]; simp only [sh1, Vec4.get_set_same, bioFifo_push_entries _ _ hwf0,
          List.length_append, List.length_singleton]
        simp only [List.length_cons] at hcap ⊢; omega
      obtain ⟨c3, sh3, ks3, hE3, hrel3, hpc3, hdm3, ha03, ha23, hoth3, hfif3, hev3, hoff3⟩ :=
        ih (rem := rem - 1) (by simp) (by simp only [List.length_cons] at hrem ⊢; omega)
          (by omega) hrel2 (by rw [hdm2]; exact hlocal₀) hpc2c ha02 ha22
          (isAligned_w32_add hal 4 (by decide)) hmem2 hcap2
      have hEall := coreIoExec_forall_trans hE12 hE3
      have ha03' : ks3.data.regs.get .a0 = ptr + BitVec.ofNat 32 (4 * (w :: w2 :: rest2).length) :=
        by
        rw [ha03, BitVec.add_assoc]
        exact congrArg (ptr + ·) (by
          rw [show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl, bv32_ofNat_add]
          exact congrArg (BitVec.ofNat 32) (by simp only [List.length_cons]; omega))
      have ha23' : ks3.data.regs.get .a2 = BitVec.ofNat 32 (rem - (w :: w2 :: rest2).length) := by
        rw [ha23]; exact congrArg (BitVec.ofNat 32) (by simp only [List.length_cons]; omega)
      have hpc3' : c3.pc = BitVec.ofNat 32
          (if (w :: w2 :: rest2).length = rem then entryOff + 10 else entryOff) := by
        rw [hpc3]; apply congrArg (BitVec.ofNat 32)
        by_cases h : (w2 :: rest2).length = rem - 1
        · have h' : (w :: w2 :: rest2).length = rem := by simp only [List.length_cons] at h ⊢; omega
          rw [ite_eq_left h, ite_eq_left h']
        · have h' : (w :: w2 :: rest2).length ≠ rem := by simp only [List.length_cons] at h ⊢; omega
          rw [ite_eq_right h, ite_eq_right h']
      refine ⟨c3, sh3, ks3, ?_, hrel3, hpc3', hdm3.trans hdm2, ha03', ha23',
        fun r hna0 hna2 => (hoth3 r hna0 hna2).trans (hoth2 r hna0 hna2), ?_, hev3.trans hev2,
        bioOffDmemPreserved_trans hdom2 (c01_flt hE12) hoff12 hoff3⟩
      · simpa only [List.length_cons, List.replicate_succ, List.flatten_cons, List.map_cons,
          List.cons_append, List.nil_append, List.append_assoc] using hEall
      · rw [hfif3, hfif2]; simp only [sh1, Vec4.get_set_same, vec4_set_set_same, List.foldl_cons]

/-- Chunked streaming loop for `c1_push16_n` (`0x87e..0x888`): pushes `ws` (`ws.length ≤ rem`)
to FIFO 0. Exits at `0x87e` if `ws.length < rem`, else `0x888`. -/
theorem c1_push16_chunk_io {ws : List (BitVec 32)} {rem : Nat}
    (hne : ws ≠ []) (hrem : ws.length ≤ rem) (hr32 : rem ≤ 32)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {ptr : BitVec 32} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : c₀.pc = 0x87e#32) (ha0 : ks₀.data.regs.get .a0 = ptr)
    (ha2 : ks₀.data.regs.get .a2 = BitVec.ofNat 32 rem)
    (hal : isAligned .W32 ptr = true) (hmem : (WordsAt ptr ws ⋆ R) ks₀.data.dmem)
    (hcap : (sh₀.fifos.get 0).entries.length + ws.length ≤ 8) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (c1Push16LoopPcs ws.length).length →
        CoreIoExec 1 c₀ sh₀ clks c' sh' (ws.map (.fifoPush 0)) (c1Push16LoopPcs ws.length)) ∧
      BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c' sh' ks' ∧
      c'.pc = (if ws.length = rem then 0x888#32 else 0x87e#32) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .a0 = ptr + BitVec.ofNat 32 (4 * ws.length) ∧
      ks'.data.regs.get .a2 = BitVec.ofNat 32 (rem - ws.length) ∧
      (∀ r : Reg, r ≠ .a0 → r ≠ .a2 → ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      sh'.fifos = sh₀.fifos.set 0 (ws.foldl BioFifo.push (sh₀.fifos.get 0)) ∧
      sh'.eventBits = sh₀.eventBits ∧
      bioOffDmemPreserved 1 ks₀.data.dmem sh₀ sh' := by
  obtain ⟨hLw, _, hcStep, hfdBne, _⟩ := c1_io_subr_checks
  obtain ⟨c', sh', ks', hE, hrel', hpc', hdm', ha0', ha2', hoth', hfif', hev', hoff'⟩ :=
    c1_pushFifo_chunk_io (fid := 0) (entryOff := 0x87e) hLw (by decide) hcStep hfdBne
      (c1_io_pure_sub _ (by decide)) (by decide +kernel) (by decide)
      hne hrem hr32 hrel₀ hlocal₀ hpc₀ ha0 ha2 hal hmem hcap
  refine ⟨c', sh', ks', hE, hrel', ?_, hdm', ha0', ha2', hoth', hfif', hev', hoff'⟩
  by_cases h : ws.length = rem <;> simpa [h] using hpc'

/-- **Core 1 `c1_push16_n` (`0x087e..0x088a`)**: pushes `ws` to FIFO 0 and returns to `ra`. -/
theorem c1_push16_n_io {ws : List (BitVec 32)} (hne : ws ≠ []) (hlen : ws.length ≤ 32)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {ptr retAddr : BitVec 32} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : c₀.pc = 0x87e#32) (ha0 : ks₀.data.regs.get .a0 = ptr)
    (ha2 : ks₀.data.regs.get .a2 = BitVec.ofNat 32 ws.length)
    (hra : ks₀.data.regs.get .ra = retAddr) (halRet : retAddr.getLsbD 0 = false)
    (hal : isAligned .W32 ptr = true) (hmem : (WordsAt ptr ws ⋆ R) ks₀.data.dmem)
    (hcap : (sh₀.fifos.get 0).entries.length + ws.length ≤ 8) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (c1Push16NPcs ws.length).length →
        CoreIoExec 1 c₀ sh₀ clks c' sh' (ws.map (.fifoPush 0)) (c1Push16NPcs ws.length)) ∧
      BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      (∀ r : Reg, r ≠ .a0 → r ≠ .a2 → ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      sh'.fifos = sh₀.fifos.set 0 (ws.foldl BioFifo.push (sh₀.fifos.get 0)) ∧
      sh'.eventBits = sh₀.eventBits ∧
      bioOffDmemPreserved 1 ks₀.data.dmem sh₀ sh' := by
  obtain ⟨hLw, _, hcStep, hfdBne, hfdRet, _⟩ := c1_io_subr_checks
  obtain ⟨c1, sh1, ks1, hE1, hrel1, hpc1, hdm1, _, _, hoth1, hfif1, hev1, hoff1⟩ :=
    c1_push16_chunk_io hne (Nat.le_refl _) hlen hrel₀ hlocal₀ hpc₀ ha0 ha2 hal hmem hcap
  simp only [↓reduceIte] at hpc1
  obtain ⟨c2, sh2, ks2, hE2, hrel2, ⟨hpc2, hdm2, hrf2⟩, _, hoff2, hfif2⟩ :=
    step_pure_ev (L := [.fetch 0x888#32 2, .jalr retAddr]) (pcs := [0x888#32])
      (P := fun ks => ks.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
        ks.data.dmem = ks1.data.dmem ∧ ks.data.regs = ks1.data.regs)
      hrel1 (by rw [hdm1]; exact hlocal₀) (by simp [fetchPcsOfLeak])
      (c1_io_pure_sub [0x888] (by decide)) (by
        rcases hks1 : ks1 with ⟨⟨rf1, dm1, csrs1⟩, p1⟩
        have hp1' : p1 = pcAt 0#32 0x888 := by
          have := hrel1.pcEq; rw [hks1, hpc1] at this; unfold pcAt; rw [BitVec.zero_add]; exact this
        rw [hp1']
        have hra1 : rf1.get .ra = retAddr := by
          have h := hoth1 .ra (by decide) (by decide); rw [hks1] at h; exact h.trans hra
        refine byteStepCT_jr_done (linkReg := .ra) (linkVal := retAddr) hfdRet hra1 halRet
          ⟨⟨rfl, rfl, rfl⟩, by simp [BitVec.zero_add]⟩)
  have hEall := coreIoExec_forall_nil_right hE1 hE2
  exact ⟨c2, sh2, ks2, hEall, hrel2, hpc2, hdm2.trans hdm1,
    fun r hna0 hna2 => by rw [hrf2]; exact hoth1 r hna0 hna2,
    hfif2.trans hfif1, ((hE2 [0#30] rfl).comm_eq.2.1).trans hev1,
    bioOffDmemPreserved_trans (fun a => by rw [hdm1]) (c01_flt hE1) hoff1 hoff2⟩

/-- **Core 1 `c1_push16_8` (`0x087c..0x088a`)**: pushes 8 words to FIFO 0 and returns to `ra`. -/
theorem c1_push16_8_io {ws : List (BitVec 32)} (hw : ws.length = 8)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {ptr retAddr : BitVec 32} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 0x87c) (ha0 : ks₀.data.regs.get .a0 = ptr)
    (hra : ks₀.data.regs.get .ra = retAddr) (halRet : retAddr.getLsbD 0 = false)
    (hal : isAligned .W32 ptr = true) (hmem : (WordsAt ptr ws ⋆ R) ks₀.data.dmem)
    (hcap : (sh₀.fifos.get 0).entries.length + 8 ≤ 8) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c1Push16_8Pcs.length →
        CoreIoExec 1 c₀ sh₀ clks c' sh' (ws.map (.fifoPush 0)) c1Push16_8Pcs) ∧
      BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      (∀ r : Reg, r ≠ .a0 → r ≠ .a2 → ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      sh'.fifos = sh₀.fifos.set 0 (ws.foldl BioFifo.push (sh₀.fifos.get 0)) ∧
      sh'.eventBits = sh₀.eventBits ∧
      bioOffDmemPreserved 1 ks₀.data.dmem sh₀ sh' := by
  obtain ⟨_, hcLi, _⟩ := c1_io_subr_checks
  obtain ⟨c1, sh1, ks1, hE1, hrel1, ⟨hpc1, hdm1, ha01, ha21, hra1, hoth1⟩, hdom1, hoff1, hfif1⟩ :=
    step_pure_ev (L := [.fetch 0x87c#32 2]) (pcs := [0x87c#32])
      (P := fun ks => ks.pc = pcAt 0#32 0x87e ∧ ks.data.dmem = ks₀.data.dmem ∧
        ks.data.regs.get .a0 = ptr ∧ ks.data.regs.get .a2 = 8#32 ∧ ks.data.regs.get .ra = retAddr ∧
        ∀ r : Reg, r ≠ .a2 → ks.data.regs.get r = ks₀.data.regs.get r)
      hrel₀ hlocal₀ (by
        simp [fetchPcsOfLeak]) (c1_io_pure_sub [0x87c] (by decide)) (by
        rcases hks0 : ks₀ with ⟨⟨rf0, dm0, csrs0⟩, p0⟩
        rw [hks0] at hpc₀ ha0 hra; dsimp only at hpc₀ ha0 hra; subst hpc₀
        exact straightLineBlock_sound (cfg := Config.rv32imc) hcLi (by
          refine sl_addi (v := 8#32) (by rw [RegFile.get_x0]; rfl) fun r1 hr1 => ?_
          refine ⟨⟨by congr 1, rfl,
            by simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ha0],
            by simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
            by simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hra],
            fun r hna2 => by rw [hr1, RegFile.get_set_of_ne _ (Ne.symm hna2)]⟩,
            by simp [BitVec.zero_add]⟩))
  have hc1Pc : c1.pc = 0x87e#32 := by
    have h := hrel1.pcEq; rw [hpc1] at h
    have h' := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
    have hrt : ∀ a : BitVec 32, (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a :=
      fun a => by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
    unfold pcAt at h'; rw [BitVec.zero_add, hrt, hrt] at h'; exact h'.symm
  obtain ⟨c2, sh2, ks2, hE2, hrel2, hpc2, hdm2, hoth2, hfif2, hev2, hoff2⟩ :=
    c1_push16_n_io (ws := ws) (by intro hn; rw [hn] at hw; cases hw) (by omega)
      hrel1 (by rw [hdm1]; exact hlocal₀) hc1Pc ha01 (by rw [hw]; exact ha21) hra1 halRet hal
      (by rw [hdm1]; exact hmem) (by rw [hfif1, hw]; exact hcap)
  have hEall := coreIoExec_forall_nil_left hE1 hE2
  rw [hw] at hEall
  exact ⟨c2, sh2, ks2, hEall, hrel2, hpc2, hdm2.trans hdm1,
    fun r hna0 hna2 => (hoth2 r hna0 hna2).trans (hoth1 r hna2),
    by rw [hfif2, hfif1], hev2.trans (hE1 [0#30] rfl).comm_eq.2.1,
    bioOffDmemPreserved_trans hdom1 (c01_flt hE1) hoff1 hoff2⟩

/-- **Core 1 `c1_push18_n` (`0x088c..0x0898`)**: pushes `ws` to FIFO 2 and returns to `ra`. -/
theorem c1_push18_n_io {ws : List (BitVec 32)} (hne : ws ≠ []) (hlen : ws.length ≤ 32)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {ptr retAddr : BitVec 32} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : c₀.pc = 0x88c#32) (ha0 : ks₀.data.regs.get .a0 = ptr)
    (ha2 : ks₀.data.regs.get .a2 = BitVec.ofNat 32 ws.length)
    (hra : ks₀.data.regs.get .ra = retAddr) (halRet : retAddr.getLsbD 0 = false)
    (hal : isAligned .W32 ptr = true) (hmem : (WordsAt ptr ws ⋆ R) ks₀.data.dmem)
    (hcap : (sh₀.fifos.get 2).entries.length + ws.length ≤ 8) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (c1Push18NPcs ws.length).length →
        CoreIoExec 1 c₀ sh₀ clks c' sh' (ws.map (.fifoPush 2)) (c1Push18NPcs ws.length)) ∧
      BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      (∀ r : Reg, r ≠ .a0 → r ≠ .a2 → ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      sh'.fifos = sh₀.fifos.set 2 (ws.foldl BioFifo.push (sh₀.fifos.get 2)) ∧
      sh'.eventBits = sh₀.eventBits ∧
      bioOffDmemPreserved 1 ks₀.data.dmem sh₀ sh' := by
  obtain ⟨_, _, _, _, _, hLw, _, hcStep, hfdBne, hfdRet, _⟩ := c1_io_subr_checks
  obtain ⟨c1, sh1, ks1, hE1, hrel1, hpc1, hdm1, _, _, hoth1, hfif1, hev1, hoff1⟩ :=
    c1_pushFifo_chunk_io (fid := 2) (entryOff := 0x88c) hLw (by decide) hcStep hfdBne
      (c1_io_pure_sub _ (by decide)) (by decide +kernel) (by decide)
      hne (Nat.le_refl _) hlen hrel₀ hlocal₀ hpc₀ ha0 ha2 hal hmem hcap
  simp only [↓reduceIte] at hpc1
  obtain ⟨c2, sh2, ks2, hE2, hrel2, ⟨hpc2, hdm2, hrf2⟩, _, hoff2, hfif2⟩ :=
    step_pure_ev (L := [.fetch 0x896#32 2, .jalr retAddr]) (pcs := [0x896#32])
      (P := fun ks => ks.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
        ks.data.dmem = ks1.data.dmem ∧ ks.data.regs = ks1.data.regs)
      hrel1 (by rw [hdm1]; exact hlocal₀) (by simp [fetchPcsOfLeak])
      (c1_io_pure_sub [0x896] (by decide)) (by
        rcases hks1 : ks1 with ⟨⟨rf1, dm1, csrs1⟩, p1⟩
        have hp1' : p1 = pcAt 0#32 0x896 := by
          have := hrel1.pcEq; rw [hks1, hpc1] at this; unfold pcAt; rw [BitVec.zero_add]; exact this
        rw [hp1']
        have hra1 : rf1.get .ra = retAddr := by
          have h := hoth1 .ra (by decide) (by decide); rw [hks1] at h; exact h.trans hra
        refine byteStepCT_jr_done (linkReg := .ra) (linkVal := retAddr) hfdRet hra1 halRet
          ⟨⟨rfl, rfl, rfl⟩, by simp [BitVec.zero_add]⟩)
  have hEall := coreIoExec_forall_nil_right hE1 hE2
  exact ⟨c2, sh2, ks2, hEall, hrel2, hpc2, hdm2.trans hdm1,
    fun r hna0 hna2 => by rw [hrf2]; exact hoth1 r hna0 hna2,
    hfif2.trans hfif1, ((hE2 [0#30] rfl).comm_eq.2.1).trans hev1,
    bioOffDmemPreserved_trans (fun a => by rw [hdm1]) (c01_flt hE1) hoff1 hoff2⟩

/-- **Core 1 `c1_push18_8` (`0x088a..0x0898`)**: pushes 8 words to FIFO 2 and returns to `ra`. -/
theorem c1_push18_8_io {ws : List (BitVec 32)} (hw : ws.length = 8)
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {ptr retAddr : BitVec 32} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 0x88a) (ha0 : ks₀.data.regs.get .a0 = ptr)
    (hra : ks₀.data.regs.get .ra = retAddr) (halRet : retAddr.getLsbD 0 = false)
    (hal : isAligned .W32 ptr = true) (hmem : (WordsAt ptr ws ⋆ R) ks₀.data.dmem)
    (hcap : (sh₀.fifos.get 2).entries.length + 8 ≤ 8) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c1Push18_8Pcs.length →
        CoreIoExec 1 c₀ sh₀ clks c' sh' (ws.map (.fifoPush 2)) c1Push18_8Pcs) ∧
      BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      (∀ r : Reg, r ≠ .a0 → r ≠ .a2 → ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      sh'.fifos = sh₀.fifos.set 2 (ws.foldl BioFifo.push (sh₀.fifos.get 2)) ∧
      sh'.eventBits = sh₀.eventBits ∧
      bioOffDmemPreserved 1 ks₀.data.dmem sh₀ sh' := by
  obtain ⟨_, _, _, _, _, _, hcLi, _⟩ := c1_io_subr_checks
  obtain ⟨c1, sh1, ks1, hE1, hrel1, ⟨hpc1, hdm1, ha01, ha21, hra1, hoth1⟩, hdom1, hoff1, hfif1⟩ :=
    step_pure_ev (L := [.fetch 0x88a#32 2]) (pcs := [0x88a#32])
      (P := fun ks => ks.pc = pcAt 0#32 0x88c ∧ ks.data.dmem = ks₀.data.dmem ∧
        ks.data.regs.get .a0 = ptr ∧ ks.data.regs.get .a2 = 8#32 ∧ ks.data.regs.get .ra = retAddr ∧
        ∀ r : Reg, r ≠ .a2 → ks.data.regs.get r = ks₀.data.regs.get r)
      hrel₀ hlocal₀ (by
        simp [fetchPcsOfLeak]) (c1_io_pure_sub [0x88a] (by decide)) (by
        rcases hks0 : ks₀ with ⟨⟨rf0, dm0, csrs0⟩, p0⟩
        rw [hks0] at hpc₀ ha0 hra; dsimp only at hpc₀ ha0 hra; subst hpc₀
        exact straightLineBlock_sound (cfg := Config.rv32imc) hcLi (by
          refine sl_addi (v := 8#32) (by rw [RegFile.get_x0]; rfl) fun r1 hr1 => ?_
          refine ⟨⟨by congr 1, rfl,
            by simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ha0],
            by simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
            by simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hra],
            fun r hna2 => by rw [hr1, RegFile.get_set_of_ne _ (Ne.symm hna2)]⟩,
            by simp [BitVec.zero_add]⟩))
  have hc1Pc : c1.pc = 0x88c#32 := by
    have h := hrel1.pcEq; rw [hpc1] at h
    have h' := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
    have hrt : ∀ a : BitVec 32, (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a :=
      fun a => by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
    unfold pcAt at h'; rw [BitVec.zero_add, hrt, hrt] at h'; exact h'.symm
  obtain ⟨c2, sh2, ks2, hE2, hrel2, hpc2, hdm2, hoth2, hfif2, hev2, hoff2⟩ :=
    c1_push18_n_io (ws := ws) (by intro hn; rw [hn] at hw; cases hw) (by omega)
      hrel1 (by rw [hdm1]; exact hlocal₀) hc1Pc ha01 (by rw [hw]; exact ha21) hra1 halRet hal
      (by rw [hdm1]; exact hmem) (by rw [hfif1, hw]; exact hcap)
  have hEall := coreIoExec_forall_nil_left hE1 hE2
  rw [hw] at hEall
  exact ⟨c2, sh2, ks2, hEall, hrel2, hpc2, hdm2.trans hdm1,
    fun r hna0 hna2 => (hoth2 r hna0 hna2).trans (hoth1 r hna2),
    by rw [hfif2, hfif1], hev2.trans (hE1 [0#30] rfl).comm_eq.2.1,
    bioOffDmemPreserved_trans hdom1 (c01_flt hE1) hoff1 hoff2⟩

/-- **Core 1 `c1_wait_ev` (`0x0898..0x08a0`)**: waits for event mask `a0` and clears it. -/
theorem c1_wait_ev_io
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {mask retAddr : BitVec 32}
    (hrel₀ : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : c₀.pc = 0x898#32) (ha0 : ks₀.data.regs.get .a0 = mask)
    (hra : ks₀.data.regs.get .ra = retAddr) (halRet : retAddr.getLsbD 0 = false)
    (hready : mask = 0#32 ∨ (mask &&& sh₀.aggregatedEvents) ≠ 0#32) :
    let m24 := mask.extractLsb' 0 24
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c1WaitEvPcs.length →
        CoreIoExec 1 c₀ sh₀ clks c' sh'
          [.evWait mask sh₀.aggregatedEvents, .evClr m24] c1WaitEvPcs) ∧
      BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      (∀ r : Reg, r ≠ .a1 → r ≠ .s11 → ks'.data.regs.get r = ks₀.data.regs.get r) ∧
      sh'.fifos = sh₀.fifos ∧ sh'.eventBits = sh₀.eventBits &&& ~~~m24 ∧
      bioOffDmemPreserved 1 ks₀.data.dmem sh₀ sh' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hM, hW, hC, hfdRet, _⟩ := c1_io_subr_checks
  have h1 := step_evMask (h0 := 0x898 / 2) (sz := 2) hrel₀ (by rw [hpc₀]) (by decide) hM (by decide)
  have h89a : (0x898#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x89a#32 := by decide +kernel
  have h89c : (0x89a#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x89c#32 := by decide +kernel
  have h89e : (0x89c#32 : BitVec 32) + BitVec.ofNat 32 2 = 0x89e#32 := by decide +kernel
  let c1 := { c₀ with pc := 0x89a#32, eventMask := mask }
  let ks1 : MachineState 32 :=
    { data := { ks₀.data with regs := ks₀.data.regs.set .x27 mask }
      pc := Int64.ofBitVec ((0x89a#32 : BitVec 32).zeroExtend 64) }
  have hE1 : ∀ clks : List (BitVec 30), clks.length = [0x898#32].length →
      CoreIoExec 1 c₀ sh₀ clks c1 sh₀ [] [0x898#32] := fun clks hl => by
    match clks, hl with
    | [clk], _ => simpa only [hpc₀, ha0, h89a, c1] using h1.1 clk
  have hrel1 : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c1 sh₀ ks1 := by
    simpa only [hpc₀, ha0, h89a, c1, ks1] using h1.2
  have h2 := step_evWait (h0 := 0x89a / 2) (sz := 2) hrel1 rfl (by decide) hW
    (by decide) (by decide) hready
  let c2 := { c1 with pc := 0x89c#32, regs := c1.regs.set .a1 sh₀.aggregatedEvents }
  let ks2 : MachineState 32 :=
    { data := { ks1.data with regs := ks1.data.regs.set .a1 sh₀.aggregatedEvents }
      pc := Int64.ofBitVec ((0x89c#32 : BitVec 32).zeroExtend 64) }
  have hE2 : ∀ clks : List (BitVec 30), clks.length = [0x89a#32].length →
      CoreIoExec 1 c1 sh₀ clks c2 sh₀ [.evWait mask sh₀.aggregatedEvents] [0x89a#32] :=
        fun clks hl => by
    match clks, hl with
    | [clk], _ => simpa only [c1, c2, h89c] using h2.1 clk
  have hrel2 : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c2 sh₀ ks2 := by
    simpa only [c1, c2, ks1, ks2, h89c] using h2.2
  have ha02 : ks2.data.regs.get .a0 = mask := by
    dsimp only [ks2, ks1]; simp only [rf_get_set, reduceCtorEq, ↓reduceIte, ha0]
  have h3 := step_evClr (h0 := 0x89c / 2) (sz := 2) hrel2 rfl (by decide) hC (by decide)
  let c3 := { c2 with pc := 0x89e#32 }
  let sh3 := { sh₀ with eventBits := sh₀.eventBits &&& ~~~(mask.extractLsb' 0 24) }
  let ks3 : MachineState 32 :=
    { ks2 with pc := Int64.ofBitVec ((0x89e#32 : BitVec 32).zeroExtend 64) }
  have hE3 : ∀ clks : List (BitVec 30), clks.length = [0x89c#32].length →
      CoreIoExec 1 c2 sh₀ clks c3 sh3 [.evClr (mask.extractLsb' 0 24)] [0x89c#32] := fun clks hl =>
        by
    match clks, hl with
    | [clk], _ => simpa only [c2, c3, sh3, ha02, h89e] using h3.1 clk
  have hrel3 : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c3 sh3 ks3 := by
    simpa only [c2, c3, sh3, ks3, ha02, h89e] using h3.2
  obtain ⟨c4, sh4, ks4, hE4, hrel4, ⟨hpc4, hdm4, hrf4⟩, _, hoff4, hfif4⟩ :=
    step_pure_ev (L := [.fetch 0x89e#32 2, .jalr retAddr]) (pcs := [0x89e#32])
      (P := fun ks => ks.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
        ks.data.dmem = ks3.data.dmem ∧ ks.data.regs = ks3.data.regs)
      hrel3 hlocal₀ (by
        simp [fetchPcsOfLeak]) (c1_io_pure_sub [0x89e] (by decide)) (by
        have hra3 : ks3.data.regs.get .ra = retAddr := by
          dsimp only [ks3, ks2, ks1]; simp only [rf_get_set, reduceCtorEq, ↓reduceIte, hra]
        rcases hks3 : ks3 with ⟨⟨rf3, dm3, csrs3⟩, p3⟩
        have hp3' : p3 = pcAt 0#32 0x89e := by
          have := hrel3.pcEq; rw [hks3] at this; unfold pcAt; rw [BitVec.zero_add]; exact this
        rw [hp3']; rw [hks3] at hra3
        refine byteStepCT_jr_done (linkReg := .ra) (linkVal := retAddr) hfdRet hra3 halRet
          ⟨⟨rfl, rfl, rfl⟩, by simp [BitVec.zero_add]⟩)
  have hE12 := coreIoExec_forall_nil_left hE1 hE2
  have hE34 := coreIoExec_forall_nil_right hE3 hE4
  have hEall := coreIoExec_forall_trans hE12 hE34
  exact ⟨c4, sh4, ks4, hEall, hrel4, hpc4, hdm4,
    fun r hna1 hns11 => by
      rw [hrf4]; dsimp only [ks3, ks2, ks1]
      rw [RegFile.get_set_of_ne _ (Ne.symm hna1), RegFile.get_set_of_ne _ (Ne.symm hns11)],
    hfif4, (hE4 [0#30] rfl).comm_eq.2.1,
    bioOffDmemPreserved_trans (fun _ => Iff.rfl) rfl
      ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ hoff4⟩

/-- **Core 1 `c1_sgn_step` (`0x08a0..0x08b0` + `sg_update_de_n`)**: ping-pong buffer SafeGCD step.
-/
theorem c1_sgn_step_io
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {sp a3v a4v a5v u v retAddr : BitVec 32}
    {old ds es : List (BitVec 32)} {R : Mem 32 → Prop}
    (hrel₀ : BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c₀ sh₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 0x8a0)
    (hOld : old.length = 8) (hD : ds.length = 8) (hE : es.length = 8)
    (hsp : ks₀.data.regs.get .sp = sp) (ha3 : ks₀.data.regs.get .a3 = a3v)
    (ha4 : ks₀.data.regs.get .a4 = a4v) (ha5 : ks₀.data.regs.get .a5 = a5v)
    (hs0 : ks₀.data.regs.get .s0 = u) (hs1 : ks₀.data.regs.get .s1 = v)
    (hra : ks₀.data.regs.get .ra = retAddr) (halRet : retAddr.getLsbD 0 = false)
    (halDst : isAligned .W32 (sp + a4v + a3v) = true)
    (halD : isAligned .W32 (sp + a5v) = true)
    (halE : isAligned .W32 (sp + a5v + 32#32) = true)
    (hmem : (WordsAt (sp + a4v + a3v) old ⋆ WordsAt (sp + a5v) ds ⋆
      WordsAt (sp + a5v + 32#32) es ⋆ WordsAt c1ConstKN4Addr constKN4Words ⋆ R) ks₀.data.dmem) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c1SgnStepPcs.length →
        CoreIoExec 1 c₀ sh₀ clks c' sh' [] c1SgnStepPcs) ∧
      BioKrakenRelScratch 1 (c01TextBytes 1) 0#32 c' sh' ks' ∧
      ks'.pc = Int64.ofBitVec (retAddr.zeroExtend 64) ∧
      (WordsAt (sp + a4v + a3v) (sgUpdateDeNWords u v ds es) ⋆ WordsAt (sp + a5v) ds ⋆
        WordsAt (sp + a5v + 32#32) es ⋆ WordsAt c1ConstKN4Addr constKN4Words ⋆ R) ks'.data.dmem ∧
      ks'.data.regs.get .sp = sp ∧ sh'.fifos = sh₀.fifos ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 1 ks₀.data.dmem sh₀ sh' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hcStep, hfdJ, _⟩ := c1_io_subr_checks
  let L1 : LeakTrace 32 :=
    [.fetch 0x8a0#32 4, .fetch 0x8a4#32 4, .fetch 0x8a8#32 4, .fetch 0x8ac#32 2,
     .fetch 0x8ae#32 2, .jump]
  obtain ⟨c1, sh1, ks1, hE1, hrel1, ⟨hpc1, hdm1, ha01, ha11, ha21, hs01, hs11, hsp1, hra1⟩,
      hdom1, hoff1, hfif1⟩ :=
    step_pure_ev (L := L1) (pcs := ([0x8a0, 0x8a4, 0x8a8, 0x8ac, 0x8ae]).map (BitVec.ofNat 32))
      (P := fun ks => ks.pc = pcAt 0#32 0x518 ∧ ks.data.dmem = ks₀.data.dmem ∧
        ks.data.regs.get .a0 = sp + a4v + a3v ∧ ks.data.regs.get .a1 = sp + a5v ∧
        ks.data.regs.get .a2 = sp + a5v + 32#32 ∧ ks.data.regs.get .s0 = u ∧
        ks.data.regs.get .s1 = v ∧ ks.data.regs.get .sp = sp ∧ ks.data.regs.get .ra = retAddr)
      hrel₀ hlocal₀ (by simp [L1, fetchPcsOfLeak])
      (c1_io_pure_sub [0x8a0, 0x8a4, 0x8a8, 0x8ac, 0x8ae] (by decide)) (by
        rcases hks0 : ks₀ with ⟨⟨rf0, dm0, csrs0⟩, p0⟩
        rw [hks0] at hpc₀ hsp ha3 ha4 ha5 hs0 hs1 hra
        dsimp only at hpc₀ hsp ha3 ha4 ha5 hs0 hs1 hra
        subst hpc₀
        have hS : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c01TextBytes 1) 0#32)
            (fun st => st.ms.pc = pcAt 0#32 0x8ae ∧ st.ms.data.dmem = dm0 ∧
              st.ms.data.regs.get .a0 = sp + a4v + a3v ∧ st.ms.data.regs.get .a1 = sp + a5v ∧
              st.ms.data.regs.get .a2 = sp + a5v + 32#32 ∧ st.ms.data.regs.get .s0 = u ∧
              st.ms.data.regs.get .s1 = v ∧ st.ms.data.regs.get .sp = sp ∧
              st.ms.data.regs.get .ra = retAddr ∧
              st.leak = [.fetch 0x8a0#32 4, .fetch 0x8a4#32 4, .fetch 0x8a8#32 4,
                .fetch 0x8ac#32 2])
            ⟨⟨⟨rf0, dm0, csrs0⟩, pcAt 0#32 0x8a0⟩, []⟩ :=
          straightLineBlock_sound (cfg := Config.rv32imc) hcStep (by
            refine sl_add (v := sp + a5v) (by rw [hsp, ha5]) fun r1 hr1 => ?_
            refine sl_addi (v := sp + a5v + 32#32) (by
              simp only [hr1, rf_get_set, reduceCtorEq, ↓reduceIte]; rfl) fun r2 hr2 => ?_
            refine sl_add (v := sp + a4v) (by
              simp only [hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hsp, ha4]) fun r3 hr3 => ?_
            refine sl_add (v := sp + a4v + a3v) (by
              simp only [hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, ha3]) fun r4 hr4 => ?_
            refine ⟨by congr 1, rfl,
              by simp only [hr4, rf_get_set, reduceCtorEq, ↓reduceIte],
              by simp only [hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte],
              by simp only [hr4, hr3, hr2, rf_get_set, reduceCtorEq, ↓reduceIte],
              by simp only [hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hs0],
              by simp only [hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hs1],
              by simp only [hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hsp],
              by simp only [hr4, hr3, hr2, hr1, rf_get_set, reduceCtorEq, ↓reduceIte, hra],
              by simp [BitVec.zero_add]⟩)
        refine eventually_trans _ _ _ _ hS fun st ⟨hp, hdm, ha0', ha1', ha2', hs0', hs1', hsp',
          hra', hl⟩ => ?_
        rcases st with ⟨⟨⟨rf1, dm1, csrs1⟩, p1⟩, tr1⟩
        dsimp only at hp hdm ha0' ha1' ha2' hs0' hs1' hsp' hra' hl; rw [hp, hdm, hl]
        refine byteStepCT_jal_step (tgtOff := 0x518) hfdJ (by decide +kernel) (by decide +kernel) ?_
        refine .done _ ⟨⟨rfl, rfl,
          by simp only [rf_get_set, reduceCtorEq, ↓reduceIte, ha0'],
          by simp only [rf_get_set, reduceCtorEq, ↓reduceIte, ha1'],
          by simp only [rf_get_set, reduceCtorEq, ↓reduceIte, ha2'],
          by simp only [rf_get_set, reduceCtorEq, ↓reduceIte, hs0'],
          by simp only [rf_get_set, reduceCtorEq, ↓reduceIte, hs1'],
          by simp only [rf_get_set, reduceCtorEq, ↓reduceIte, hsp'],
          by simp only [rf_get_set, reduceCtorEq, ↓reduceIte, hra']⟩,
          by simp [L1, BitVec.zero_add]⟩)
  obtain ⟨c2, sh2, ks2, hE2, hrel2, hpc2, hmem2, _, hsp2, _, _, hfif2, hdom2, hoff2⟩ :=
    c1_sg_update_de_n_io hrel1 (by rw [hdm1]; exact hlocal₀) hpc1 hOld hD hE ha01 ha11 ha21
      hs01 hs11 hsp1 hra1 halRet halDst halD halE (by rw [hdm1]; exact hmem)
  exact ⟨c2, sh2, ks2, coreIoExec_forall_nil_left hE1 hE2, hrel2, hpc2, hmem2, hsp2,
    hfif2.trans hfif1, fun a => (hdom2 a).trans (hdom1 a),
    bioOffDmemPreserved_trans hdom1 (c01_flt hE1) hoff1 hoff2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C1
