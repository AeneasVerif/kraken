/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.FourCoreKahnBase
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Safely
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core0Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core1Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.BioIoAux
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519Multi.Common
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# 4-Core NIST P-256 ECDSA Multi-Wave Kahn Composition, Safety, & `CoreFair` Liveness
(`P256.Ecdsa4Bio.FourCoreKahn`)

**ZERO-Kraken-TCB** multi-core Kahn composition building on `FourCoreKahnBase`:
1. `ecdsa4bio_c23_phase1_comb`: Core 2 + Core 3 Phase 1 parallel signed `2×4` comb on `BioSystem`.
2. `ecdsa4bio_c23_q3_handoff_xyzzAdd`: causal `ev5 → ev2` + 4×8-word depth-8-safe SPSC FIFO2 `Q3`
   streaming (level strictly `≤ 8 < 9`) + `bc_xyzz_add` producing exact `Q23 = xyzzAddMont Q2 Q3`.
3. `ecdsa4bio_c2_final_rs_and_4core_term`: Core 2 Phase 3 `(r, s)` binary output (`FIFO0 = rWs`,
   `FIFO2 = sWs`, `(s * k) % n256 = (z + r * d) % n256`) composed with Core 1/2/3 park & Core 0
   `0x0a42: c.unimp` halt trap.
4. `ecdsa4bio_term_safely_and_coreFair`: real arbitrary-interleaving `Safely cryptoEnvStepTrans`
   and `ActiveCoresFair evs 15#4` (`CoreFair`) fair termination on `BioSystem`.
5. `Ecdsa4BioKahnPlan` & `ecdsa4bio_kahn_plan_compose`: general 4-core Kahn system composer.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio

open Kraken (LeadsTo)
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C0
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C1
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519Multi
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. C2 + C3 Phase 1 Comb, Depth-8 SPSC `Q3` Streaming, & `Q23 = Q2 + Q3` -/

/-- Exact `.coreStep`-only C2+C3 Phase 1 Comb schedule (`C2 Wave 2` + `C3 Waves 1..4`). -/
noncomputable def ecdsa4BioC23Phase1Evs (clk : BitVec 30) : List BioEvent :=
  let seg (cid : CoreId) (n : Nat) : List BioEvent :=
    (List.replicate n clk).map fun c => .coreStep cid c
  seg 2 c2Wave2Trace.length ++
  seg 3 c3Wave1Trace.length ++
  seg 3 c3Wave2Trace.length ++
  seg 3 (c3Wave3Trace 8).length ++
  seg 3 c3Wave4Trace.length

/-- Exact `.coreStep`-only C2+C3 `ev5 → ev2` + 4×8-word depth-8-safe SPSC FIFO2 `Q3` streaming +
`Q23 = xyzzAddMont Q2 Q3` schedule. -/
noncomputable def ecdsa4BioC23HandoffEvs (clk : BitVec 30) : List BioEvent :=
  let seg (cid : CoreId) (n : Nat) : List BioEvent :=
    (List.replicate n clk).map fun c => .coreStep cid c
  seg 2 c2Wave3Trace.length ++
  seg 3 c3Wave5Trace.length ++
  seg 3 (c3Wave6Trace 8).length ++ seg 2 (c2Pop18ChunkTrace 32 8).length ++
  seg 3 (c3Wave6Trace 8).length ++ seg 2 (c2Pop18ChunkTrace 24 8).length ++
  seg 3 (c3Wave6Trace 8).length ++ seg 2 (c2Pop18ChunkTrace 16 8).length ++
  seg 3 (c3Wave6Trace 8).length ++ seg 2 (c2Pop18ChunkTrace 8 8).length ++
  seg 2 c2Wave5Trace.length

/-- Exact `.coreStep`-only 4-core final ECDSA `(r, s)` + park/halt termination schedule. -/
noncomputable def ecdsa4BioFinalTermEvs (clk : BitVec 30) : List BioEvent :=
  let seg (cid : CoreId) (n : Nat) : List BioEvent :=
    (List.replicate n clk).map fun c => .coreStep cid c
  seg 2 c2Wave12Trace.length ++
  seg 2 c2Wave13aTrace.length ++
  seg 2 c2Wave13bTrace.length ++
  seg 2 (c2Wave14Trace 1).length ++
  seg 3 (c3Wave13Trace 1).length ++
  [.coreStep 1 clk, .coreStep 0 clk]

end

private theorem lift_step_k {cid : CoreId} {sys : BioSystem} {clks : List (BitVec 30)}
    {c₁ : BioCoreState} {sh₁ : BioSharedState} {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (hen : sys.coreEnabled.get cid = true)
    (h : CoreIoExec cid (sys.cores.get cid) sys.shared clks c₁ sh₁ ops pcs) :
    BioSystemSteps (clks.map fun c => .coreStep cid c) sys
      { sys with cores := sys.cores.set cid c₁, shared := sh₁ } :=
  (coreIoExec_to_waveStep hen h).steps

private theorem c23_q3_chunk_step (sys : BioSystem) (clk : BitVec 30)
    {z rawK q3 popped : List (BitVec 32)} {Q2 : XyzzPt}
    (hq3L : q3.length = 32)
    (hen2 : sys.coreEnabled.get 2 = true) (hen3 : sys.coreEnabled.get 3 = true)
    (hC2 : C2AtPopQ3 (sys.cores.get 2) sys.shared z Q2 popped)
    (hC3 : C3AtPushQ3 (sys.cores.get 3) sys.shared rawK q3 popped.length)
    (hle : popped.length + 8 ≤ 32)
    (hF2 : (sys.shared.fifos.get 2).entries = []) :
    let chunk := (q3.drop popped.length).take 8
    ∃ sys' : BioSystem,
      BioSystemSteps
        ((List.replicate (c3Wave6Trace 8).length clk).map (fun c => .coreStep 3 c) ++
         (List.replicate (c2Pop18ChunkTrace (32 - popped.length) 8).length clk).map
           (fun c => .coreStep 2 c)) sys sys' ∧
      C2AtPopQ3 (sys'.cores.get 2) sys'.shared z Q2 (popped ++ chunk) ∧
      C3AtPushQ3 (sys'.cores.get 3) sys'.shared rawK q3 (popped.length + 8) ∧
      (sys'.shared.fifos.get 2).entries = [] ∧
      sys'.shared.eventBits = sys.shared.eventBits ∧
      sys'.coreEnabled = sys.coreEnabled ∧
      ImemMatchesImage (sys'.shared.imems.get 2) p256_4core_c2 ∧
      ImemMatchesImage (sys'.shared.imems.get 3) p256_4core_c3 := by
  intro chunk
  have hchL : chunk.length = 8 := by simp [chunk, hq3L]; omega
  obtain ⟨c3', sh1, hE3, hC3', hF2_1, _, hEv1, hIm3_1⟩ :=
    c3_wave6_pushQ3Chunk hC3 (by decide) hle hF2 (by decide)
  have hEx3 := hE3 (List.replicate (c3Wave6Trace 8).length clk) (List.length_replicate ..)
  let s1 : BioSystem := { sys with cores := sys.cores.set 3 c3', shared := sh1 }
  have hS1 := lift_step_k hen3 hEx3
  have hC2_1 : C2AtPopQ3 (s1.cores.get 2) sh1 z Q2 popped := by
    simpa [s1, Vec4.get_set_of_ne] using c2AtPopQ3_frame hC2 (hEx3.other_imem_eq 2 (by decide))
  obtain ⟨c2', sh2, hE2, hC2', hF2_2, _, hEv2, hIm2_2⟩ :=
    c2_wave4_popQ3Chunk (vs := chunk) (rest2 := []) hC2_1
      (by intro h; rw [h] at hchL; cases hchL) (by omega)
      (by rw [hF2_1, List.nil_append, List.append_nil])
  have hEx2 := hE2 (List.replicate (c2Pop18ChunkTrace (32 - popped.length) chunk.length).length clk)
    (List.length_replicate ..)
  let s2 : BioSystem := { s1 with cores := s1.cores.set 2 c2', shared := sh2 }
  have hS2 := lift_step_k (sys := s1) hen2 hEx2
  have hIm3Eq : sh2.imems.get 3 = sh1.imems.get 3 := hEx2.other_imem_eq 3 (by decide)
  refine ⟨s2, bioSystemSteps_append hS1 (by simpa [hchL] using hS2),
    by simpa [s2, Vec4.get_set_same] using hC2',
    by simpa [s2, s1, Vec4.get_set_of_ne, Vec4.get_set_same] using c3AtPushQ3_frame hC3' hIm3Eq,
    hF2_2, hEv2.trans hEv1, rfl, hIm2_2, hIm3Eq ▸ hIm3_1⟩

@[expose] public section

/-- **Real C2+C3 Phase 1 Parallel Comb (`ecdsa4bio_c23_phase1_comb`, ZERO Kraken TCB):**
Runs Core 2 (`c2_wave2_popW01Comb`) and Core 3 (`c3_wave1..4`) on `BioSystem` to produce exact
Montgomery XYZZ points `Q2 = c2CombOutPt w0_2 w1_2` and `Q3 = c3CombOutPt w0_3 w1_3` with both
private FIFOs empty and both IMEMs intact. -/
theorem ecdsa4bio_c23_phase1_comb (sys : BioSystem) (clk : BitVec 30)
    (z rawK : List (BitVec 32)) (w0_2 w1_2 w0_3 w1_3 : BitVec 32)
    (hen2 : sys.coreEnabled.get 2 = true) (hen3 : sys.coreEnabled.get 3 = true)
    (hC2 : C2AtP12 (sys.cores.get 2) sys.shared 1111 z none)
    (hC3 : C3AtEv5 (sys.cores.get 3) sys.shared)
    (hrawK : rawK.length = 8)
    (hF2 : (sys.shared.fifos.get 2).entries = [w0_2, w1_2])
    (hF3 : (sys.shared.fifos.get 3).entries = w0_3 :: w1_3 :: rawK)
    (hEv : sys.shared.eventBits = 32#24) :
    ∃ (sys' : BioSystem) (q3 : List (BitVec 32)),
      BioSystemSteps (ecdsa4BioC23Phase1Evs clk) sys sys' ∧
      C2AtP12 (sys'.cores.get 2) sys'.shared 1168 z (some (c2CombOutPt w0_2 w1_2)) ∧
      C3AtEv2 (sys'.cores.get 3) sys'.shared w0_3 w1_3 rawK q3 ∧
      (sys'.shared.fifos.get 2).entries = [] ∧
      (sys'.shared.fifos.get 3).entries = [] ∧
      ImemMatchesImage (sys'.shared.imems.get 2) p256_4core_c2 ∧
      ImemMatchesImage (sys'.shared.imems.get 3) p256_4core_c3 := by
  obtain ⟨c2_1, sh1, _, hE2_1, hC2_1, hF2_1, hF2o_1, hEv1, hIm2_1⟩ := c2_wave2_popW01Comb hC2 hF2
  have hEx1 := hE2_1 (List.replicate _ clk) (List.length_replicate ..)
  let s1 : BioSystem := { sys with cores := sys.cores.set 2 c2_1, shared := sh1 }
  have hS1 := lift_step_k hen2 hEx1
  have hC3_1 : C3AtEv5 (s1.cores.get 3) sh1 := by
    simpa [s1, Vec4.get_set_of_ne] using c3AtEv5_frame hC3 (hEx1.other_imem_eq 3 (by decide))
  obtain ⟨c3_1, sh2, hE3_1, hC3_2, hF_2, _, _⟩ :=
    c3_wave1_waitEv5 hC3_1 (ecdsa4Bio_evBit_ready (hEv1.trans hEv) (by decide))
  have hEx2 := hE3_1 (List.replicate _ clk) (List.length_replicate ..)
  let s2 : BioSystem := { s1 with cores := s1.cores.set 3 c3_1, shared := sh2 }
  have hS2 := lift_step_k (sys := s1) hen3 hEx2
  have hF3_2 : (sh2.fifos.get 3).entries = w0_3 :: w1_3 :: rawK := by
    rw [hF_2, hF2o_1 3 (by decide), hF3]
  obtain ⟨c3_2, sh3, hE3_2, hC3_3, hF3_3, hF3o_3, _, _⟩ := c3_wave2_popW01 hC3_2 hF3_2
  have hEx3 := hE3_2 (List.replicate _ clk) (List.length_replicate ..)
  let s3 : BioSystem := { s2 with cores := s2.cores.set 3 c3_2, shared := sh3 }
  have hS3 := lift_step_k (sys := s2) hen3 (by simpa [s2, Vec4.get_set_same] using hEx3)
  obtain ⟨c3_3, sh4, hE3_3, _, hC3_4f, hF3_4, hF3o_4, _, _⟩ :=
    c3_wave3_popRawKChunk (vs := rawK) (rest3 := []) hC3_3
      (by intro h; rw [h] at hrawK; cases hrawK) (by simp [hrawK])
      (by rw [hF3_3, List.append_nil])
  have hC3_4 := hC3_4f (by simp [hrawK])
  rw [List.nil_append] at hC3_4
  have hEx4 :=
    hE3_3 (List.replicate (c3Wave3Trace rawK.length).length clk) (List.length_replicate ..)
  let s4 : BioSystem := { s3 with cores := s3.cores.set 3 c3_3, shared := sh4 }
  have hS4 := lift_step_k (sys := s3) hen3 (by simpa [s3, Vec4.get_set_same] using hEx4)
  obtain ⟨c3_4, sh5, q3, _, hE3_4, hC3_5, hF3_5, hF3o_5, _, hIm3_5⟩ := c3_wave4_comb hC3_4 hF3_4
  have hEx5 := hE3_4 (List.replicate _ clk) (List.length_replicate ..)
  let s5 : BioSystem := { s4 with cores := s4.cores.set 3 c3_4, shared := sh5 }
  have hS5 := lift_step_k (sys := s4) hen3 (by simpa [s4, Vec4.get_set_same] using hEx5)
  have hIm2Eq : sh5.imems.get 2 = sh1.imems.get 2 := by
    rw [hEx5.other_imem_eq 2 (by decide), hEx4.other_imem_eq 2 (by decide),
      hEx3.other_imem_eq 2 (by decide), hEx2.other_imem_eq 2 (by decide)]
  refine ⟨s5, q3, ?_, ?_, ?_, ?_, hF3_5, hIm2Eq ▸ hIm2_1, hIm3_5⟩
  · unfold ecdsa4BioC23Phase1Evs
    simp only [List.append_assoc]
    exact bioSystemSteps_append hS1 (bioSystemSteps_append hS2
      (bioSystemSteps_append hS3 (bioSystemSteps_append (by simpa [hrawK] using hS4) hS5)))
  · simpa [s5, s4, s3, s2, s1, Vec4.get_set_of_ne, Vec4.get_set_same] using
      c2AtP12_frame hC2_1 hIm2Eq
  · simpa [s5, Vec4.get_set_same] using hC3_5
  · dsimp only [s5]
    rw [hF3o_5 2 (by decide), hF3o_4 2 (by decide), hF3o_3 2 (by decide), hF_2, hF2_1]

/-- **Real C2+C3 Causal `ev5 → ev2` + 4×8-Word Depth-8 SPSC `Q3` Streaming + `Q23 = Q2 + Q3`
(`ecdsa4bio_c23_q3_handoff_xyzzAdd`, ZERO Kraken TCB):**
Executes causal `ev5 → ev2`, 4 interleaved depth-8-safe SPSC FIFO2 chunks (FIFO2 level oscillates
`0 → 8 → 0` strictly `< 9`!), and `bc_xyzz_add`, proving exact `Q23 = xyzzAddMont Q2 Q3` on
Core 2 (`C2AtPopZ1`) and `C3AtPushQ3 ... 32` on Core 3! -/
theorem ecdsa4bio_c23_q3_handoff_xyzzAdd (sys : BioSystem) (clk : BitVec 30)
    (z rawK q3 : List (BitVec 32)) (w0_3 w1_3 : BitVec 32) (Q2 : XyzzPt)
    (hq3L : q3.length = 32)
    (hen2 : sys.coreEnabled.get 2 = true) (hen3 : sys.coreEnabled.get 3 = true)
    (hC2 : C2AtP12 (sys.cores.get 2) sys.shared 1168 z (some Q2))
    (hC3 : C3AtEv2 (sys.cores.get 3) sys.shared w0_3 w1_3 rawK q3)
    (hF2 : (sys.shared.fifos.get 2).entries = [])
    (hEv : sys.shared.eventBits = 34#24) :
    let Q3 : XyzzPt := ⟨c2WordsVal (q3.take 8) % p256, c2WordsVal ((q3.drop 8).take 8) % p256,
      c2WordsVal ((q3.drop 16).take 8) % p256, c2WordsVal (q3.drop 24) % p256⟩
    let Q23 := xyzzAddMont Q2 Q3
    ∃ sys' : BioSystem,
      BioSystemSteps (ecdsa4BioC23HandoffEvs clk) sys sys' ∧
      C2AtPopZ1 (sys'.cores.get 2) sys'.shared z Q23 [] ∧
      C3AtPushQ3 (sys'.cores.get 3) sys'.shared rawK q3 32 ∧
      (sys'.shared.fifos.get 2).entries = [] ∧
      ImemMatchesImage (sys'.shared.imems.get 2) p256_4core_c2 ∧
      ImemMatchesImage (sys'.shared.imems.get 3) p256_4core_c3 := by
  -- Wave A: C2 waits/clears ev5, sets ev2
  obtain ⟨c2_1, sh1, hE2_1, hC2_1, hF_1, hEv1, _⟩ :=
    c2_wave3_waitEv5SetEv2 hC2 (ecdsa4Bio_evBit_ready hEv (by decide))
  have hEx1 := hE2_1 (List.replicate _ clk) (List.length_replicate ..)
  let s1 : BioSystem := { sys with cores := sys.cores.set 2 c2_1, shared := sh1 }
  have hS1 := lift_step_k hen2 hEx1
  have hEv1Val : sh1.eventBits = 6#24 := by rw [hEv1, hEv]; decide
  have hC3_1 : C3AtEv2 (s1.cores.get 3) sh1 w0_3 w1_3 rawK q3 := by
    simpa [s1, Vec4.get_set_of_ne] using c3AtEv2_frame hC3 (hEx1.other_imem_eq 3 (by decide))
  -- Wave B: C3 waits/clears ev2
  obtain ⟨c3_1, sh2, hE3_1, hC3_2, hF_2, hEv2, _⟩ :=
    c3_wave5_waitEv2 hC3_1 (ecdsa4Bio_evBit_ready hEv1Val (by decide))
  have hEx2 := hE3_1 (List.replicate _ clk) (List.length_replicate ..)
  let s2 : BioSystem := { s1 with cores := s1.cores.set 3 c3_1, shared := sh2 }
  have hS2 := lift_step_k (sys := s1) hen3 hEx2
  have hEv2Val : sh2.eventBits = 2#24 := by rw [hEv2, hEv1Val]; decide
  have hC2_2 : C2AtPopQ3 (s2.cores.get 2) sh2 z Q2 [] := by
    simpa [s2, s1, Vec4.get_set_of_ne, Vec4.get_set_same] using
      c2AtPopQ3_frame hC2_1 (hEx2.other_imem_eq 2 (by decide))
  have hF2_2 : (s2.shared.fifos.get 2).entries = [] := by dsimp only [s2]; rw [hF_2, hF_1, hF2]
  -- 4×8w depth-8-safe SPSC FIFO2 streaming chunks
  let p0 : List (BitVec 32) := []
  let c0 := (q3.drop 0).take 8
  let p1 := p0 ++ c0
  have hL1 : p1.length = 8 := by simp [p1, p0, c0, hq3L]
  let c1 := (q3.drop 8).take 8
  let p2 := p1 ++ c1
  have hL2 : p2.length = 16 := by simp [p2, c1, hL1, hq3L]
  let c2 := (q3.drop 16).take 8
  let p3 := p2 ++ c2
  have hL3 : p3.length = 24 := by simp [p3, c2, hL2, hq3L]
  let c3 := (q3.drop 24).take 8
  let p4 := p3 ++ c3
  have hP4Eq : p4 = q3 := by
    dsimp only [p4, p3, p2, p1, p0, c0, c1, c2, c3]
    simp only [List.nil_append, List.drop_zero]
    have h1 := (List.take_append_drop 8 q3).symm
    have h2 := (List.take_append_drop 8 (q3.drop 8)).symm
    have h3 := (List.take_append_drop 8 (q3.drop 16)).symm
    rw [List.drop_drop] at h2 h3
    have h4 : (q3.drop 24).take 8 = q3.drop 24 := List.take_of_length_le (by simp [hq3L])
    rw [h4, List.append_assoc, List.append_assoc, ← h3, ← h2, ← h1]
  obtain ⟨s3, hS3, hC2_3, hC3_3, hF2_3, hEv3, hEn3, _, _⟩ :=
    c23_q3_chunk_step s2 clk hq3L hen2 hen3 hC2_2 (by simpa [s2, Vec4.get_set_same] using hC3_2)
      (by decide) hF2_2
  obtain ⟨s4, hS4, hC2_4, hC3_4, hF2_4, hEv4, hEn4, _, _⟩ :=
    c23_q3_chunk_step s3 clk hq3L (hEn3.symm ▸ hen2) (hEn3.symm ▸ hen3) (popped := p1) hC2_3
      (by simpa [hL1] using hC3_3) (by rw [hL1]; decide) hF2_3
  obtain ⟨s5, hS5, hC2_5, hC3_5, hF2_5, hEv5, hEn5, _, _⟩ :=
    c23_q3_chunk_step s4 clk hq3L (hEn4.symm ▸ hEn3.symm ▸ hen2) (hEn4.symm ▸ hEn3.symm ▸ hen3)
      (popped := p2) (by simpa [p2, c1, hL1] using hC2_4)
      (by simpa [hL2, hL1] using hC3_4) (by rw [hL2]; decide) hF2_4
  obtain ⟨s6, hS6, hC2_6, hC3_6, hF2_6, hEv6, hEn6, _, hIm3_6⟩ :=
    c23_q3_chunk_step s5 clk hq3L (hEn5.symm ▸ hEn4.symm ▸ hEn3.symm ▸ hen2)
      (hEn5.symm ▸ hEn4.symm ▸ hEn3.symm ▸ hen3)
      (popped := p3) (by simpa [p3, c2, hL2] using hC2_5)
      (by simpa [hL3, hL2] using hC3_5) (by rw [hL3]; decide) hF2_5
  have hC2_6' : C2AtPopQ3 (s6.cores.get 2) s6.shared z Q2 q3 := by
    simpa [p4, c3, hL3, hP4Eq] using hC2_6
  -- Wave C: C2 computes Q23 = xyzzAddMont Q2 Q3 and waits/clears ev1
  have hEv6Val : s6.shared.eventBits = 2#24 := by rw [hEv6, hEv5, hEv4, hEv3, hEv2Val]
  obtain ⟨c2_7, sh7, _, hE2_7, hC2_7, hF2_7, _, _, hIm2_7⟩ :=
    c2_wave5_xyzzAddWaitEv1 hC2_6' hq3L hF2_6 (ecdsa4Bio_evBit_ready hEv6Val (by decide))
  have hEx7 := hE2_7 (List.replicate _ clk) (List.length_replicate ..)
  let s7 : BioSystem := { s6 with cores := s6.cores.set 2 c2_7, shared := sh7 }
  have hS7 := lift_step_k (sys := s6) (hEn6.symm ▸ hEn5.symm ▸ hEn4.symm ▸ hEn3.symm ▸ hen2) hEx7
  have hIm3Eq : sh7.imems.get 3 = s6.shared.imems.get 3 := hEx7.other_imem_eq 3 (by decide)
  refine ⟨s7, ?_, by simpa [s7, Vec4.get_set_same] using hC2_7,
    by simpa [s7, Vec4.get_set_of_ne, hL3] using c3AtPushQ3_frame hC3_6 hIm3Eq,
    hF2_7, hIm2_7, hIm3Eq ▸ hIm3_6⟩
  have hAll := bioSystemSteps_append hS1 (bioSystemSteps_append hS2
    (bioSystemSteps_append hS3 (bioSystemSteps_append hS4
      (bioSystemSteps_append hS5 (bioSystemSteps_append hS6 hS7)))))
  rw [hL1] at hAll
  rw [hL2] at hAll
  rw [hL3] at hAll
  simpa only [ecdsa4BioC23HandoffEvs, List.append_assoc, List.length_nil] using hAll

/-! ## 2. Final ECDSA `(r, s)` Binary Composition & 4-Core Termination Wave -/

/-- **4-Core Final ECDSA `(r, s)` Binary Output + FIPS 186-5 Spec + Termination Wave
(`ecdsa4bio_c2_final_rs_and_4core_term`, ZERO Kraken TCB):**
Executes Core 2's Phase 3 mod-`N` precomputation & `(r, s)` output waves together with Core 1/2/3
parking and Core 0's `0x0a42: c.unimp` halt trap on `BioSystem`:
1. Halts Core 0 (`trapped = true` at `0x0a42`), parks Core 1 (`0x0a04`, untrapped), and leaves
   Core 2 (`C2AtPark`) & Core 3 (`C3AtPark`) cleanly parked with ALL 4 IMEMs intact;
2. Outputs exact 8-word `(rWs, sWs)` on `(FIFO0, FIFO2)` with
   `r = c2CsubN (ecdsa4BioWordsVal xWs) < n256` and
   `(ecdsa4BioWordsVal sWs * k) % n256 = (ecdsa4BioWordsVal z + r * ecdsa4BioWordsVal d) % n256`. -/
theorem ecdsa4bio_c2_final_rs_and_4core_term (sys : BioSystem) (clk : BitVec 30)
    {kInv dk0 r2n d z xWs : List (BitVec 32)} {signNeg : Bool} {k : Nat}
    (hen : ∀ cid : CoreId, sys.coreEnabled.get cid = true)
    (hIm0 : ImemMatchesImage (sys.shared.imems.get 0) p256_4core_c0)
    (hIm1 : ImemMatchesImage (sys.shared.imems.get 1) p256_4core_c1)
    (hC0 : (sys.cores.get 0).pc = 0x0a42#32 ∧ (sys.cores.get 0).trapped = false ∧
      (sys.cores.get 0).pendingWb = none)
    (hC1 : (sys.cores.get 1).pc = 0x0a04#32 ∧ (sys.cores.get 1).trapped = false ∧
      (sys.cores.get 1).pendingWb = none)
    (hC2 : C2AtPhase3 (sys.cores.get 2) sys.shared 1232 kInv dk0 r2n d z
      (if signNeg then BitVec.allOnes 32 else 0#32))
    (hC3 : C3AtPark (sys.cores.get 3) sys.shared)
    (hkPos : signNeg = true → 0 < c2CsubN (ecdsa4BioWordsVal kInv))
    (hdLt : ecdsa4BioWordsVal d < n256)
    (hr2Eq : ecdsa4BioWordsVal r2n = (2 ^ 256 * 2 ^ 256) % n256)
    (hkInv :
      let kVal := if signNeg then n256 - c2CsubN (ecdsa4BioWordsVal kInv)
        else c2CsubN (ecdsa4BioWordsVal kInv)
      (kVal * k) % n256 = (2 ^ 256) % n256)
    (hxL : xWs.length = 8)
    (hF0 : (sys.shared.fifos.get 0).entries = [])
    (hF2 : (sys.shared.fifos.get 2).entries = [])
    (hF3 : (sys.shared.fifos.get 3).entries = xWs)
    (hEv : sys.shared.eventBits = 4#24) :
    ∃ (sysDone : BioSystem) (rWs sWs : List (BitVec 32)),
      BioSystemSteps (ecdsa4BioFinalTermEvs clk) sys sysDone ∧
      (sysDone.cores.get 0).trapped = true ∧ (sysDone.cores.get 0).pc = 0x0a42#32 ∧
      (sysDone.cores.get 1).trapped = false ∧ (sysDone.cores.get 1).pc = 0x0a04#32 ∧
      C2AtPark (sysDone.cores.get 2) sysDone.shared ∧
      C3AtPark (sysDone.cores.get 3) sysDone.shared ∧
      Ecdsa4BioImemsLoaded sysDone.shared.imems ∧
      rWs.length = 8 ∧ sWs.length = 8 ∧
      (sysDone.shared.fifos.get 0).entries = rWs ∧
      (sysDone.shared.fifos.get 2).entries = sWs ∧
      ecdsa4BioWordsVal rWs = c2CsubN (ecdsa4BioWordsVal xWs) ∧
      ecdsa4BioWordsVal rWs < n256 ∧
      (ecdsa4BioWordsVal sWs * k) % n256 =
        (ecdsa4BioWordsVal z + ecdsa4BioWordsVal rWs * ecdsa4BioWordsVal d) % n256 ∧
      ecdsa4BioWordsVal sWs < n256 := by
  have hr2Lt : c2WordsVal r2n < n256 := by
    rw [← ecdsa4BioWordsVal_eq_c2, hr2Eq]
    exact Nat.mod_lt _ n256_pos
  obtain ⟨c2_1, sh1, _, dkM, zk, _, _, hE12, hdkV, hdkLt, hzkV, hzkLt,
      hC2_1, hF1, hEv1, _⟩ :=
    c2_wave12_p3Precomp hC2 (by simpa [ecdsa4BioWordsVal_eq_c2] using hkPos)
      (by rwa [← ecdsa4BioWordsVal_eq_c2]) hr2Lt
  have hEx12 := hE12 (List.replicate _ clk) (List.length_replicate ..)
  let s1 : BioSystem := { sys with cores := sys.cores.set 2 c2_1, shared := sh1 }
  have hS1 := lift_step_k (hen 2) hEx12
  obtain ⟨c2_2, sh2, hE13a, hC2_2, hF2', _, _⟩ :=
    c2_wave13a_p3WaitEv2 hC2_1 (ecdsa4Bio_evBit_ready (hEv1.trans hEv) (by decide))
  have hEx13a := hE13a (List.replicate _ clk) (List.length_replicate ..)
  let s2 : BioSystem := { s1 with cores := s1.cores.set 2 c2_2, shared := sh2 }
  have hS2 := lift_step_k (sys := s1) (hen 2) (by simpa [s1, Vec4.get_set_same] using hEx13a)
  obtain ⟨c2_3, sh3, rWs, sWs, hE13b, hrL, hsL, hrV, hrLt, hsV, hsLt,
      hC2_3, hF0_3, _, hF2_3, _, _, _⟩ :=
    c2_wave13b_p3FinalRs hC2_2 hxL hdkLt hzkLt (by rw [hF2', hF1, hF0]) rfl
      (by rw [hF2', hF1, hF2]) rfl (by rw [hF2', hF1, hF3, List.append_nil])
  have hEx13b := hE13b (List.replicate _ clk) (List.length_replicate ..)
  let s3 : BioSystem := { s2 with cores := s2.cores.set 2 c2_3, shared := sh3 }
  have hS3 := lift_step_k (sys := s2) (hen 2) (by simpa [s2, Vec4.get_set_same] using hEx13b)
  obtain ⟨c2_4, sh4, hE14, hC2_4, hF4, _, hIm2_4⟩ := c2_wave14_park hC2_3 1
  have hEx14 := hE14 (List.replicate _ clk) (List.length_replicate ..)
  let s4 : BioSystem := { s3 with cores := s3.cores.set 2 c2_4, shared := sh4 }
  have hS4 := lift_step_k (sys := s3) (hen 2) (by simpa [s3, Vec4.get_set_same] using hEx14)
  have hIm3_4 : sh4.imems.get 3 = sys.shared.imems.get 3 := by
    rw [hEx14.other_imem_eq 3 (by decide), hEx13b.other_imem_eq 3 (by decide),
      hEx13a.other_imem_eq 3 (by decide), hEx12.other_imem_eq 3 (by decide)]
  obtain ⟨c3_5, sh5, hE3_5, hC3_5, hF5, _, hIm3_5⟩ :=
    c3_wave13_park (c3AtPark_frame hC3 hIm3_4) 1
  have hEx3_5 := hE3_5 (List.replicate _ clk) (List.length_replicate ..)
  let s5 : BioSystem := { s4 with cores := s4.cores.set 3 c3_5, shared := sh5 }
  have hS5 := lift_step_k (sys := s4) (hen 3)
    (by simpa [s4, s3, s2, s1, Vec4.get_set_of_ne] using hEx3_5)
  have hIm1_5 : ImemMatchesImage (sh5.imems.get 1) (ecdsa4Img 1) := by
    rw [hEx3_5.other_imem_eq 1 (by decide), hEx14.other_imem_eq 1 (by decide),
      hEx13b.other_imem_eq 1 (by decide), hEx13a.other_imem_eq 1 (by decide),
      hEx12.other_imem_eq 1 (by decide)]
    exact hIm1
  have hIm0_5 : ImemMatchesImage (sh5.imems.get 0) (ecdsa4Img 0) := by
    rw [hEx3_5.other_imem_eq 0 (by decide), hEx14.other_imem_eq 0 (by decide),
      hEx13b.other_imem_eq 0 (by decide), hEx13a.other_imem_eq 0 (by decide),
      hEx12.other_imem_eq 0 (by decide)]
    exact hIm0
  have hC1st := core1_park_exact (sys.cores.get 1) sh5 { quantum := false, clkCount := clk }
    hIm1_5 hC1.2.1 hC1.2.2 hC1.1
  let s6 : BioSystem := (stepSystem s5 (.coreStep 1 clk)).1
  have hS6Eq : s6 = s5 := by
    have h1 := stepSystem_coreStep_of_stepCore s5 1 clk _ _ _ (hen 1)
      (by simpa [s5, s4, s3, s2, s1, Vec4.get_set_of_ne] using hC1st)
    have hset : s5.cores.set 1 (s5.cores.get 1) = s5.cores := vec4_set_get_same s5.cores 1
    have h2 : s6 = { s5 with cores := s5.cores.set 1 (sys.cores.get 1), shared := sh5 } := by
      simpa [s6] using congrArg Prod.fst h1
    have hget1 : s5.cores.get 1 = sys.cores.get 1 := by
      simp [s5, s4, s3, s2, s1, Vec4.get_set_of_ne]
    rw [← hget1, hset] at h2
    exact h2
  have hC0st := core0_halt_trap_exact (sys.cores.get 0) sh5 { quantum := false, clkCount := clk }
    hIm0_5 hC0.2.1 hC0.2.2 hC0.1
  let c0Done : BioCoreState := { sys.cores.get 0 with trapped := true }
  let s7 : BioSystem := { s5 with cores := s5.cores.set 0 c0Done }
  have hS7Step : (stepSystem s6 (.coreStep 0 clk)).1 = s7 := by
    rw [hS6Eq]
    have h1 := stepSystem_coreStep_of_stepCore s5 0 clk _ _ _ (hen 0)
      (by simpa [s5, s4, s3, s2, s1, Vec4.get_set_of_ne] using hC0st)
    simpa [s7, c0Done] using congrArg Prod.fst h1
  have hS67 : BioSystemSteps [.coreStep 1 clk, .coreStep 0 clk] s5 s7 :=
    .cons rfl (.cons hS7Step (.nil s7))
  have hSpec := c2_ecdsa_s_spec (z := c2WordsVal z) (d := c2WordsVal d) (r := c2WordsVal rWs)
    (r2n := c2WordsVal r2n)
    (kInvM := if signNeg then n256 - c2CsubN (c2WordsVal kInv) else c2CsubN (c2WordsVal kInv))
    (k := k)
    (by rwa [← ecdsa4BioWordsVal_eq_c2])
    (by simpa [ecdsa4BioWordsVal_eq_c2] using hkInv)
  have hsEq : ecdsa4BioWordsVal sWs =
      (ordMontMul (c2CsubN (c2WordsVal z))
          (if signNeg then n256 - c2CsubN (c2WordsVal kInv) else c2CsubN (c2WordsVal kInv)) +
        ordMontMul (c2WordsVal rWs)
          (ordMontMul (ordMontMul (c2WordsVal d) (c2WordsVal r2n))
            (if signNeg then n256 - c2CsubN (c2WordsVal kInv)
             else c2CsubN (c2WordsVal kInv)))) % n256 := by
    rw [ecdsa4BioWordsVal_eq_c2, hsV, ← hrV, hzkV, hdkV]
  refine ⟨s7, rWs, sWs, ?_,
    by simp [s7, c0Done, Vec4.get_set_same],
    by simp [s7, c0Done, Vec4.get_set_same, hC0.1],
    by simp [s7, s5, s4, s3, s2, s1, Vec4.get_set_of_ne, hC1.2.1],
    by simp [s7, s5, s4, s3, s2, s1, Vec4.get_set_of_ne, hC1.1],
    by simpa [s7, s5, s4, Vec4.get_set_of_ne, Vec4.get_set_same] using
      c2AtPark_frame hC2_4 (hEx3_5.other_imem_eq 2 (by decide)),
    by simpa [s7, s5, Vec4.get_set_of_ne, Vec4.get_set_same] using hC3_5,
    ?_, hrL, hsL,
    by dsimp only [s7, s5]; rw [hF5, hF4, hF0_3],
    by dsimp only [s7, s5]; rw [hF5, hF4, hF2_3],
    by rw [ecdsa4BioWordsVal_eq_c2, ecdsa4BioWordsVal_eq_c2]; exact hrV,
    by rw [ecdsa4BioWordsVal_eq_c2]; exact hrLt,
    by rw [hsEq, ecdsa4BioWordsVal_eq_c2, ecdsa4BioWordsVal_eq_c2, ecdsa4BioWordsVal_eq_c2]
       exact hSpec.1,
    by rw [ecdsa4BioWordsVal_eq_c2]; exact hsLt⟩
  · unfold ecdsa4BioFinalTermEvs
    simp only [List.append_assoc]
    exact bioSystemSteps_append hS1 (bioSystemSteps_append hS2
      (bioSystemSteps_append hS3 (bioSystemSteps_append hS4
        (bioSystemSteps_append hS5 hS67))))
  · intro cid
    rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl
    · exact hIm0_5
    · exact hIm1_5
    · dsimp only [s7, s5]
      rw [hEx3_5.other_imem_eq 2 (by decide)]
      exact hIm2_4
    · exact hIm3_5

/-! ## 3. Arbitrary-Interleaving `Safely` & `ActiveCoresFair` (`CoreFair`) Termination -/

/-- Invariant for the 4-core termination window: C0 at `0x0a42` (untrapped or trapped),
C1/C2/C3 parked at `0x0a04`/`0x09fc`/`0x0a48` (untrapped), all 4 IMEMs intact, and final
`(rWs, sWs)` + 5 cycle timing words in `(FIFO0, FIFO2, FIFO3)`. -/
def Ecdsa4BioTermInv (rWs sWs : List (BitVec 32)) (bio : BioSystem) : Prop :=
  (∀ cid : CoreId, bio.coreEnabled.get cid = true) ∧
  Ecdsa4BioImemsLoaded bio.shared.imems ∧
  (bio.cores.get 0).pc = 0x0a42#32 ∧ (bio.cores.get 0).pendingWb = none ∧
  (bio.cores.get 1).pc = 0x0a04#32 ∧ (bio.cores.get 1).trapped = false ∧
    (bio.cores.get 1).pendingWb = none ∧
  (bio.cores.get 2).pc = 0x09fc#32 ∧ (bio.cores.get 2).trapped = false ∧
    (bio.cores.get 2).pendingWb = none ∧
  (bio.cores.get 3).pc = 0x0a48#32 ∧ (bio.cores.get 3).trapped = false ∧
    (bio.cores.get 3).pendingWb = none ∧
  (bio.shared.fifos.get 0).entries = rWs ∧
  (bio.shared.fifos.get 2).entries = sWs ∧
  (bio.shared.fifos.get 3).entries.length = 5

/-- Countdown rank for the 4-core termination window (`1` before C0 halts, `0` once halted). -/
def ecdsa4BioTermRank (bio : BioSystem) : Nat :=
  if (bio.cores.get 0).trapped then 0 else 1

end

private theorem aux_park_step_exact {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    (env : BioCoreEnv) (him : ImemMatchesImage (sh.imems.get cid) (ecdsa4Img cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    {pc : BitVec 32} {idx : Nat} (hpc : c.pc = pc)
    (hidx : idx < (ecdsa4ImemWords cid).length)
    (heven : pc &&& ~~~1#32 = pc) (hlo : pc.getLsbD 1 = false)
    (haddr : pc = BitVec.ofNat 32 (4 * idx))
    (hw16 : ((ecdsa4ImemWords cid)[idx]'hidx).extractLsb' 0 16 = 0xa001#16) :
    stepCore cid c sh env = (c, sh, .stepped) := by
  have hfetch : bioFetchHalf cid sh c.pc = 0xa001#16 := by
    rw [hpc]
    have hw := ecdsa4_readWord_eq him hidx
    unfold bioFetchHalf bioReadHalf
    rw [hlo]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [haddr, hw]
    exact hw16
  exact stepCore_park_cJ_zero cid c sh env hnt hnp (hpc ▸ heven) hfetch

private theorem c2_park_step_exact {c : BioCoreState} {sh : BioSharedState} (env : BioCoreEnv)
    (him : ImemMatchesImage (sh.imems.get 2) (ecdsa4Img 2))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x09fc#32) :
    stepCore 2 c sh env = (c, sh, .stepped) :=
  aux_park_step_exact (idx := 639) env him hnt hnp hpc (by rw [ecdsa4ImemWords_length]; decide)
    (by decide) (by decide) rfl (by decide +kernel)

private theorem c3_park_step_exact {c : BioCoreState} {sh : BioSharedState} (env : BioCoreEnv)
    (him : ImemMatchesImage (sh.imems.get 3) (ecdsa4Img 3))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x0a48#32) :
    stepCore 3 c sh env = (c, sh, .stepped) :=
  aux_park_step_exact (idx := 658) env him hnt hnp hpc (by rw [ecdsa4ImemWords_length]; decide)
    (by decide) (by decide) rfl (by decide +kernel)

private theorem termInv_noQuantum {rWs sWs : List (BitVec 32)} {bio : BioSystem}
    (hInv : Ecdsa4BioTermInv rWs sWs bio) (cid : CoreId) :
    NoQuantumAccess cid (bio.cores.get cid) bio.shared := by
  unfold NoQuantumAccess isWaitingQuantum
  rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl
  · cases htr : (bio.cores.get 0).trapped
    · rw [core0_halt_trap_exact _ _ {} (hInv.2.1 0) htr hInv.2.2.2.1 hInv.2.2.1]
    · rw [stepCore_trapped_idempotent 0 _ _ {} htr]
  · rw [core1_park_exact _ _ {} (hInv.2.1 1) hInv.2.2.2.2.2.1 hInv.2.2.2.2.2.2.1 hInv.2.2.2.2.1]
  · rw [c2_park_step_exact {} (hInv.2.1 2) hInv.2.2.2.2.2.2.2.2.1
      hInv.2.2.2.2.2.2.2.2.2.1 hInv.2.2.2.2.2.2.2.1]
  · rw [c3_park_step_exact {} (hInv.2.1 3) hInv.2.2.2.2.2.2.2.2.2.2.2.1
      hInv.2.2.2.2.2.2.2.2.2.2.2.2.1 hInv.2.2.2.2.2.2.2.2.2.2.1]

private theorem termInv_step_pres {rWs sWs : List (BitVec 32)} {bio : BioSystem} {ev : BioEvent}
    (hInv : Ecdsa4BioTermInv rWs sWs bio) (hEv : IsCryptoEnvBioEvent ev) :
    Ecdsa4BioTermInv rWs sWs (stepSystem bio ev).1 ∧
    ecdsa4BioTermRank (stepSystem bio ev).1 ≤ ecdsa4BioTermRank bio := by
  rcases hInv with ⟨hEn, hIm, h0p, h0w, h1p, h1t, h1w, h2p, h2t, h2w, h3p, h3t, h3w,
    hF0, hF2, hF3⟩
  have hInv : Ecdsa4BioTermInv rWs sWs bio :=
    ⟨hEn, hIm, h0p, h0w, h1p, h1t, h1w, h2p, h2t, h2w, h3p, h3t, h3w, hF0, hF2, hF3⟩
  have hView : ∀ s₂, BioCryptoViewEq bio s₂ →
      Ecdsa4BioTermInv rWs sWs s₂ ∧ ecdsa4BioTermRank s₂ ≤ ecdsa4BioTermRank bio := by
    intro s₂ ⟨hC, hE, hI, hF, _, _, _, _, _⟩
    exact ⟨⟨fun c => hE ▸ hEn c, hI ▸ hIm, hC ▸ h0p, hC ▸ h0w, hC ▸ h1p, hC ▸ h1t, hC ▸ h1w,
      hC ▸ h2p, hC ▸ h2t, hC ▸ h2w, hC ▸ h3p, hC ▸ h3t, hC ▸ h3w, hF ▸ hF0, hF ▸ hF2, hF ▸ hF3⟩,
      by simp [ecdsa4BioTermRank, hC]⟩
  refine cryptoEnv_step_dispatch hEv (fun cid _ => termInv_noQuantum hInv cid)
    hView (fun cid clk _ => ?_)
  rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl
  · cases htr : (bio.cores.get 0).trapped
    · have hst := core0_halt_trap_exact _ _ { quantum := false, clkCount := clk }
        (hIm 0) htr h0w h0p
      rw [stepSystem_coreStep_of_stepCore bio 0 clk _ _ _ (hEn 0) hst]
      exact ⟨⟨hEn, hIm, by simp [Vec4.get_set_same, h0p], by simp [Vec4.get_set_same, h0w],
        by simp [Vec4.get_set_of_ne, h1p], by simp [Vec4.get_set_of_ne, h1t],
        by simp [Vec4.get_set_of_ne, h1w], by simp [Vec4.get_set_of_ne, h2p],
        by simp [Vec4.get_set_of_ne, h2t], by simp [Vec4.get_set_of_ne, h2w],
        by simp [Vec4.get_set_of_ne, h3p], by simp [Vec4.get_set_of_ne, h3t],
        by simp [Vec4.get_set_of_ne, h3w], hF0, hF2, hF3⟩,
        by simp [ecdsa4BioTermRank, Vec4.get_set_same, htr]⟩
    · rw [stepSystem_coreStep_of_stepCore bio 0 clk _ _ _ (hEn 0)
        (stepCore_trapped_idempotent 0 _ _ _ htr), vec4_set_get_same]
      exact ⟨hInv, Nat.le_refl _⟩
  · rw [stepSystem_coreStep_of_stepCore bio 1 clk _ _ _ (hEn 1)
      (core1_park_exact _ _ _ (hIm 1) h1t h1w h1p), vec4_set_get_same]
    exact ⟨hInv, Nat.le_refl _⟩
  · rw [stepSystem_coreStep_of_stepCore bio 2 clk _ _ _ (hEn 2)
      (c2_park_step_exact _ (hIm 2) h2t h2w h2p), vec4_set_get_same]
    exact ⟨hInv, Nat.le_refl _⟩
  · rw [stepSystem_coreStep_of_stepCore bio 3 clk _ _ _ (hEn 3)
      (c3_park_step_exact _ (hIm 3) h3t h3w h3p), vec4_set_get_same]
    exact ⟨hInv, Nat.le_refl _⟩

@[expose] public section

/-- **Real Arbitrary-Interleaving 4-Core `Safely` & `ActiveCoresFair` (`CoreFair`) Termination
(`ecdsa4bio_term_safely_and_coreFair`, ZERO Kraken TCB):**
Under arbitrary interleaving of ALL 4 BIO cores, quantum ticks, and GPIO pin changes:
1. `Safely cryptoEnvStepTrans` guarantees every terminated state satisfies `Ecdsa4BioTerminated`,
   `Ecdsa4BioImemsLoaded`, exact `(FIFO0, FIFO2) = (rWs, sWs)`, and `FIFO3.length = 5`;
2. Under standard per-core scheduler fairness (`ActiveCoresFair evs 15#4` — every core scheduled
   infinitely often, ZERO rank-decrease fairness assumption!), every infinite trace reaches
   `Ecdsa4BioTerminated` (`LeadsTo`). -/
theorem ecdsa4bio_term_safely_and_coreFair {rWs sWs : List (BitVec 32)} {bio : BioSystem}
    (hInv0 : Ecdsa4BioTermInv rWs sWs bio) :
    let Post := fun b : BioSystem =>
      Ecdsa4BioTerminated b ∧ Ecdsa4BioImemsLoaded b.shared.imems ∧
      (b.shared.fifos.get 0).entries = rWs ∧
      (b.shared.fifos.get 2).entries = sWs ∧
      (b.shared.fifos.get 3).entries.length = 5
    Safely cryptoEnvStepTrans Post bio ∧
    (∀ (tr : Nat → BioSystem) (evs : Nat → BioEvent),
      tr 0 = bio → (∀ i, IsCryptoEnvBioEvent (evs i)) →
      (∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1) →
      ActiveCoresFair evs 15#4 →
      LeadsTo (fun _ => True) (fun i => Post (tr i))) := by
  intro Post
  have hPostOfZero : ∀ b, Ecdsa4BioTermInv rWs sWs b → ecdsa4BioTermRank b = 0 → Post b := by
    intro b hb hz
    have htr : (b.cores.get 0).trapped = true := by
      unfold ecdsa4BioTermRank at hz
      cases h : (b.cores.get 0).trapped
      · simp [h] at hz
      · rfl
    exact ⟨⟨htr, hb.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1⟩,
      hb.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  refine ⟨⟨Ecdsa4BioTermInv rWs sWs, hInv0, fun y hy => ?_⟩, fun tr evs h0 hEv hStep hFair => ?_⟩
  · by_cases hd : ecdsa4BioTermRank y = 0
    · exact .inl (hPostOfZero y hy hd)
    · exact .inr ⟨Ecdsa4BioTermInv rWs sWs, fun ev hEv => (termInv_step_pres hy hEv).1,
        fun _ => id⟩
  · refine fair_terminates_of_coreFair_done (Inv := Ecdsa4BioTermInv rWs sWs) (Done := Post)
      (rank := ecdsa4BioTermRank) (EvOk := IsCryptoEnvBioEvent) (activeMask := 15#4)
      (h0 ▸ hInv0) hEv hStep (fun _ _ h hE => (termInv_step_pres h hE).1)
      (fun _ _ h hE => (termInv_step_pres h hE).2) ?_ ?_ hFair hPostOfZero
    · intro s hs hpos
      have hnt : (s.cores.get 0).trapped = false := by
        unfold ecdsa4BioTermRank at hpos
        cases h : (s.cores.get 0).trapped
        · rfl
        · simp [h] at hpos
      refine ⟨0, by decide, fun clk => ?_⟩
      have hst := core0_halt_trap_exact (s.cores.get 0) s.shared
        { quantum := false, clkCount := clk } (hs.2.1 0) hnt hs.2.2.2.1 hs.2.2.1
      rw [stepSystem_coreStep_of_stepCore s 0 clk _ _ _ (hs.1 0) hst]
      simp [ecdsa4BioTermRank, Vec4.get_set_same, hnt]
    · intro s ev cid hs hEv hFire hEq clk
      have hpos : 0 < ecdsa4BioTermRank (stepSystem s ev).1 := by
        have := hFire clk
        omega
      have hInv' := (termInv_step_pres hs hEv).1
      rcases ecdsa4Bio_coreId_cases cid with rfl | rfl | rfl | rfl
      · have hnt : ((stepSystem s ev).1.cores.get 0).trapped = false := by
          unfold ecdsa4BioTermRank at hpos
          cases h : ((stepSystem s ev).1.cores.get 0).trapped
          · rfl
          · simp [h] at hpos
        have hst := core0_halt_trap_exact _ _ { quantum := false, clkCount := clk }
          (hInv'.2.1 0) hnt hInv'.2.2.2.1 hInv'.2.2.1
        rw [stepSystem_coreStep_of_stepCore _ 0 clk _ _ _ (hInv'.1 0) hst]
        simp [ecdsa4BioTermRank, Vec4.get_set_same, hnt]
      · have hst := core1_park_exact _ _ { quantum := false, clkCount := clk }
          (hs.2.1 1) hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1
        have hlt := hFire clk
        rw [stepSystem_coreStep_of_stepCore s 1 clk _ _ _ (hs.1 1) hst, vec4_set_get_same] at hlt
        exact absurd hlt (Nat.lt_irrefl _)
      · have hst := c2_park_step_exact { quantum := false, clkCount := clk }
          (hs.2.1 2) hs.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1
        have hlt := hFire clk
        rw [stepSystem_coreStep_of_stepCore s 2 clk _ _ _ (hs.1 2) hst, vec4_set_get_same] at hlt
        exact absurd hlt (Nat.lt_irrefl _)
      · have hst := c3_park_step_exact { quantum := false, clkCount := clk }
          (hs.2.1 3) hs.2.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.2.1
          hs.2.2.2.2.2.2.2.2.2.2.1
        have hlt := hFire clk
        rw [stepSystem_coreStep_of_stepCore s 3 clk _ _ _ (hs.1 3) hst, vec4_set_get_same] at hlt
        exact absurd hlt (Nat.lt_irrefl _)

/-- **Full 4-Core Kahn Composition Plan (`Ecdsa4BioKahnPlan`, ZERO Kraken TCB):**
Composable 4-core Kahn system interface combining `KahnGeneralSpec` (for `FLEVEL = [8, 0, 8, 5]`
output `r → FIFO0`, `s → FIFO2`, 5 timings `→ FIFO3`) with `CoreFairLiveness.ActiveCoresFair`. -/
structure Ecdsa4BioKahnPlan (Post : Ecdsa4BioInput → BioSystem → Prop) where
  spec : KahnGeneralSpec Ecdsa4BioInput 15#4 Ecdsa4BioImemsLoaded Ecdsa4BioValidInput
    feedEcdsa4BioInputs Post
  rank : Ecdsa4BioInput → BioSystem → Nat
  rank_step : ∀ inp bio ev, spec.KInv inp bio → IsCryptoEnvBioEvent ev →
    rank inp (stepSystem bio ev).1 ≤ rank inp bio
  rank_zero_done : ∀ inp bio, spec.KInv inp bio → rank inp bio = 0 → spec.KDone bio
  deadlock_free : ∀ inp bio, spec.KInv inp bio → 0 < rank inp bio →
    ∃ cid : CoreId, (15#4 : BitVec 4).getLsbD cid.val = true ∧
      ∀ clk, rank inp (stepSystem bio (.coreStep cid clk)).1 < rank inp bio
  enabled_persist : ∀ inp bio ev cid, spec.KInv inp bio → IsCryptoEnvBioEvent ev →
    (∀ clk, rank inp (stepSystem bio (.coreStep cid clk)).1 < rank inp bio) →
    rank inp (stepSystem bio ev).1 = rank inp bio →
    ∀ clk, rank inp (stepSystem (stepSystem bio ev).1 (.coreStep cid clk)).1 <
      rank inp (stepSystem bio ev).1

/-- Lower any `Ecdsa4BioKahnPlan` into `Safely`, `ActiveCoresFair` (`CoreFair`) liveness,
constructive `.coreStep`-only `BioSystemSteps`, 4-core `corePcTrace` CT, and
`ImemRam.qImemRam_obs_irrelevant` — with ZERO Kraken types! -/
theorem ecdsa4bio_kahn_plan_compose {Post : Ecdsa4BioInput → BioSystem → Prop}
    (plan : Ecdsa4BioKahnPlan Post) {inp₁ inp₂ : Ecdsa4BioInput} {bio0 : BioSystem}
    (hI1 : Ecdsa4BioValidInput inp₁) (hI2 : Ecdsa4BioValidInput inp₂)
    (hR : CryptoBioReadyState 15#4 Ecdsa4BioImemsLoaded bio0) :
    Safely cryptoEnvStepTrans (fun b => plan.spec.KDone b ∧ Post inp₁ b)
      (feedEcdsa4BioInputs inp₁ bio0) ∧
    (∀ (tr : Nat → BioSystem) (evs : Nat → BioEvent),
      tr 0 = feedEcdsa4BioInputs inp₁ bio0 →
      (∀ i, IsCryptoEnvBioEvent (evs i)) →
      (∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1) →
      ActiveCoresFair evs 15#4 →
      LeadsTo (fun _ => True) (fun i => plan.spec.KDone (tr i) ∧ Post inp₁ (tr i))) ∧
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) ∧
    ∃ (evs : List BioEvent) (bioDone₁ bioDone₂ : BioSystem),
      (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evs (feedEcdsa4BioInputs inp₁ bio0) bioDone₁ ∧
      BioSystemSteps evs (feedEcdsa4BioInputs inp₂ bio0) bioDone₂ ∧
      plan.spec.KDone bioDone₁ ∧ Post inp₁ bioDone₁ ∧
      plan.spec.KDone bioDone₂ ∧ Post inp₂ bioDone₂ ∧
      (∀ cid : CoreId,
        corePcTrace cid (feedEcdsa4BioInputs inp₁ bio0) evs =
          corePcTrace cid (feedEcdsa4BioInputs inp₂ bio0) evs) := by
  have hMain := plan.spec.safely_and_ct hI1 hI2 hR
  refine ⟨hMain.1, fun tr evs h0 hEv hStep hFair => ?_, hMain.2.1, hMain.2.2⟩
  exact fair_terminates_of_coreFair_done (Inv := plan.spec.KInv inp₁)
    (Done := fun b => plan.spec.KDone b ∧ Post inp₁ b)
    (rank := plan.rank inp₁) (EvOk := IsCryptoEnvBioEvent) (activeMask := 15#4)
    (h0 ▸ plan.spec.init_ok inp₁ bio0 hI1 hR) hEv hStep
    (fun bio ev hInv hE =>
      cryptoEnv_step_dispatch hE (plan.spec.no_quantum inp₁ bio hInv)
        (fun _ hv => plan.spec.inv_viewEq inp₁ bio _ hv hInv)
        (fun cid clk hen => plan.spec.coreStep_preserves inp₁ bio cid clk hInv hen))
    (plan.rank_step inp₁) (plan.deadlock_free inp₁) (plan.enabled_persist inp₁) hFair
    (fun s hs hz =>
      let hd := plan.rank_zero_done inp₁ s hs hz
      ⟨hd, plan.spec.done_post inp₁ s hs hd⟩)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio
