/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.KahnHelpers

/-!
# 4-Core Kahn Composition for `w6_overlay_c{0..3}` & `w7_u{44,65}_sign_c{0..3}` (12 Binaries)
(`BioCrypto.Pqc.MlDsa4Bio.OverlaySignCompose`)

Discharges `Kahn4RunValid` and proves full end-to-end 4-core Kahn theorems (`Safely`, universal
SRAM/IMEM/pinned-twiddle framing, `NoQuantumAccess`, `CoreFair` liveness, universal-schedule
`(pc, memAccess, status)` CT, constructive wave execution, and `qImemRam_obs_irrelevant`) for:
1. `w6_overlay_c{0..3}` (`w6_shrink_4bio_det`, 4 binaries)
2. `w7_u44_sign_c{0..3}` and `w7_u65_sign_c{0..3}` (`w7_xp_mldsa`, 8 binaries).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio

open Kraken
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. `w6_overlay_c{0..3}` (`w6_shrink_4bio_det`, 4 Binaries) -/

private def overlayExpectedIo (c : CoreId) (k : Nat) : DsaStepIo :=
  match c.val with
  | 0 => if k == 1 then .fifoPop 0 0#32 else if k == 2 then .clkRead
    else if k == 3 then .fifoPush 1 0#32 else if k == 6 then .halt else .pure
  | 1 => if k == 1 then .fifoPop 1 0#32 else if k == 2 then .fifoPush 2 0#32
    else if k == 5 then .halt else .pure
  | 2 => if k == 1 then .fifoPop 2 0#32 else if k == 2 then .fifoPush 3 0#32
    else if k == 5 then .halt else .pure
  | _ => if k == 1 then .fifoPop 3 0#32 else if k == 4 then .halt else .pure

/-- `Kahn4Run` instance for `w6_overlay_c{0..3}` (4 binaries, zero SRAM writes). -/
def overlayRun : Kahn4Run where
  imgs := w6OverlayImg
  minWrW := fun _ => 0
  maxWrW := fun _ => 0
  initState := fun _ => {}
  pops := fun _ => [0#32]
  lens := fun c => match c.val with | 0 => 7 | 1 => 6 | 2 => 6 | _ => 5
  prod := daisyChainProducer
  initFifos := fun fid => if fid == 0 then [0#32] else []
  evBitsOf := fun _ => 0#24
  vecOk := fun p =>
    p.get 0 ≤ 7 ∧ p.get 1 ≤ 6 ∧ p.get 2 ≤ 6 ∧ p.get 3 ≤ 5 ∧
    (1 < p.get 1 → 3 < p.get 0) ∧ (1 < p.get 2 → 2 < p.get 1) ∧ (1 < p.get 3 → 2 < p.get 2)

private def checkOverlayCore (c : CoreId) : Bool :=
  match evalDsaTrace (w6OverlayImg c) 0 0 (overlayRun.lens c) {} [0#32] with
  | none => false
  | some (sf, recs) =>
    sf.trapped &&
    (List.range (overlayRun.lens c)).all (fun k => traceIoAt recs k == overlayExpectedIo c k) &&
    overlayRun.checkKeyUnique c

private theorem overlay_core_cert (c : CoreId) : checkOverlayCore c = true := by
  rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem overlay_cert_spec (c : CoreId) :
    ∃ sf recs,
      evalDsaTrace (w6OverlayImg c) 0 0 (overlayRun.lens c) {} [0#32] = some (sf, recs) ∧
      sf.trapped = true ∧
      (∀ k, k < overlayRun.lens c → overlayRun.ioAt c k = overlayExpectedIo c k) ∧
      overlayRun.checkKeyUnique c = true := by
  have hc := overlay_core_cert c
  unfold checkOverlayCore at hc
  cases htr : evalDsaTrace (w6OverlayImg c) 0 0 (overlayRun.lens c) {} [0#32] with
  | none =>
    rw [htr] at hc
    cases hc
  | some res =>
    rcases res with ⟨sf, recs⟩
    rw [htr] at hc
    simp only [Bool.and_eq_true] at hc
    refine ⟨sf, recs, rfl, hc.1.1, fun k hk => ?_, hc.2⟩
    rw [kahn4_ioAt_eq htr]
    exact beq_iff_eq.mp (List.all_eq_true.mp hc.1.2 k (List.mem_range.mpr hk))

private theorem overlay_ioAt_eq (c : CoreId) (k : Nat) (hk : k < overlayRun.lens c) :
    overlayRun.ioAt c k = overlayExpectedIo c k :=
  (overlay_cert_spec c).choose_spec.choose_spec.2.2.1 k hk

private theorem overlay_fifo_closed (p : Vec4 Nat)
    (hbd : p.get 0 ≤ 7 ∧ p.get 1 ≤ 6 ∧ p.get 2 ≤ 6 ∧ p.get 3 ≤ 5) :
    overlayRun.pushedOn 0 p = [] ∧
    overlayRun.pushedOn 1 p = (if 3 < p.get 0 then [0#32] else []) ∧
    overlayRun.pushedOn 2 p = (if 2 < p.get 1 then [0#32] else []) ∧
    overlayRun.pushedOn 3 p = (if 2 < p.get 2 then [0#32] else []) ∧
    overlayRun.poppedOn 0 p = (if 1 < p.get 0 then 1 else 0) ∧
    overlayRun.poppedOn 1 p = (if 1 < p.get 1 then 1 else 0) ∧
    overlayRun.poppedOn 2 p = (if 1 < p.get 2 then 1 else 0) ∧
    overlayRun.poppedOn 3 p = (if 1 < p.get 3 then 1 else 0) := by
  have hL0 : overlayRun.lens 0 = 7 := rfl
  have hL1 : overlayRun.lens 1 = 6 := rfl
  have hL2 : overlayRun.lens 2 = 6 := rfl
  have hL3 : overlayRun.lens 3 = 5 := rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply filterMap_single
    intro k hk
    rw [overlay_ioAt_eq 0 k (by omega)]
    match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | m + 7 => omega
  · apply filterMap_single
    intro k hk
    rw [overlay_ioAt_eq 1 k (by omega)]
    match k with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | m + 6 => omega
  · apply filterMap_single
    intro k hk
    rw [overlay_ioAt_eq 2 k (by omega)]
    match k with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | m + 6 => omega
  · apply countP_single
    intro k hk
    rw [overlay_ioAt_eq 0 k (by omega)]
    match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | m + 7 => omega
  · apply countP_single
    intro k hk
    rw [overlay_ioAt_eq 1 k (by omega)]
    match k with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | m + 6 => omega
  · apply countP_single
    intro k hk
    rw [overlay_ioAt_eq 2 k (by omega)]
    match k with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | m + 6 => omega
  · apply countP_single
    intro k hk
    rw [overlay_ioAt_eq 3 k (by omega)]
    match k with | 0 | 1 | 2 | 3 | 4 => rfl | m + 5 => omega

/-- **Complete `Kahn4RunValid` Certificate for `w6_overlay_c{0..3}` (4 Binaries).** -/
theorem overlayRunValid : Kahn4RunValid overlayRun := by
  have hL0 : overlayRun.lens 0 = 7 := rfl
  have hL1 : overlayRun.lens 1 = 6 := rfl
  have hL2 : overlayRun.lens 2 = 6 := rfl
  have hL3 : overlayRun.lens 3 = 5 := rfl
  refine
    { bounds := fun c =>
        ⟨by have h := (mldsa4Bio_layout_cert (.overlay c)).1
            dsimp [overlayRun, MlDsa4BioBinary.image] at h ⊢
            omega,
         Nat.zero_le _⟩
      traceSome := fun c =>
        let ⟨sf, recs, htr, _⟩ := overlay_cert_spec c
        ⟨sf, recs, htr⟩
      endTrapped := fun c => by
        obtain ⟨sf, recs, htr, htrp, _⟩ := overlay_cert_spec c
        rw [kahn4_stateAt_end htr]
        exact htrp
      fifoOwner := fun c k hk => by
        rw [overlay_ioAt_eq c k hk]
        rcases coreId_cases4 c with rfl | rfl | rfl | rfl
        · match k with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [overlayExpectedIo, overlayRun, daisyChainProducer]
          | m + 7 => omega
        · match k with
          | 0 | 1 | 2 | 3 | 4 | 5 => simp [overlayExpectedIo, overlayRun, daisyChainProducer]
          | m + 6 => omega
        · match k with
          | 0 | 1 | 2 | 3 | 4 | 5 => simp [overlayExpectedIo, overlayRun, daisyChainProducer]
          | m + 6 => omega
        · match k with
          | 0 | 1 | 2 | 3 | 4 => simp [overlayExpectedIo, overlayRun, daisyChainProducer]
          | m + 5 => omega
      popHead := fun p c fid v hok hlt hio => by
        have hfc := overlay_fifo_closed p ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1⟩
        rw [overlay_ioAt_eq c (p.get c) hlt] at hio
        unfold Kahn4Run.expectedFifo
        rcases coreId_cases4 c with rfl | rfl | rfl | rfl
        · have hk : p.get 0 = 1 := by
            match h : p.get 0 with
            | 1 => rfl
            | 0 | 2 | 3 | 4 | 5 | 6 =>
              rw [h] at hio
              cases hio
            | m + 7 => omega
          rw [hk] at hio
          cases hio
          rw [hfc.1, hfc.2.2.2.2.1]
          dsimp only [overlayRun]
          by_cases h1 : 1 < p.get 0 <;> simp [h1]
        · have hk : p.get 1 = 1 := by
            match h : p.get 1 with
            | 1 => rfl
            | 0 | 2 | 3 | 4 | 5 =>
              rw [h] at hio
              cases hio
            | m + 6 => omega
          rw [hk] at hio
          cases hio
          rw [hfc.2.1, hfc.2.2.2.2.2.1]
          dsimp only [overlayRun]
          by_cases h0 : 3 < p.get 0 <;> by_cases h1 : 1 < p.get 1 <;> simp [h0, h1]
        · have hk : p.get 2 = 1 := by
            match h : p.get 2 with
            | 1 => rfl
            | 0 | 2 | 3 | 4 | 5 =>
              rw [h] at hio
              cases hio
            | m + 6 => omega
          rw [hk] at hio
          cases hio
          rw [hfc.2.2.1, hfc.2.2.2.2.2.2.1]
          dsimp only [overlayRun]
          by_cases h0 : 2 < p.get 1 <;> by_cases h1 : 1 < p.get 2 <;> simp [h0, h1]
        · have hk : p.get 3 = 1 := by
            match h : p.get 3 with
            | 1 => rfl
            | 0 | 2 | 3 | 4 =>
              rw [h] at hio
              cases hio
            | m + 5 => omega
          rw [hk] at hio
          cases hio
          rw [hfc.2.2.2.1, hfc.2.2.2.2.2.2.2]
          dsimp only [overlayRun]
          by_cases h0 : 2 < p.get 2 <;> by_cases h1 : 1 < p.get 3 <;> simp [h0, h1]
      prodNeCons := mldsa4DaisyChain_wf.2.1
      vecOk0 := by simp [overlayRun, Vec4.get]
      vecOkStep := fun p c hok hcan => by
        have hadv := hcan.2
        rw [overlay_ioAt_eq c (p.get c) hcan.1] at hadv
        have hlt := hcan.1
        rcases p with ⟨p0, p1, p2, p3⟩
        have hfc := overlay_fifo_closed ⟨p0, p1, p2, p3⟩ ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1⟩
        rcases coreId_cases4 c with rfl | rfl | rfl | rfl
        · simp [overlayRun, Vec4.get, Vec4.set] at hok hlt ⊢
          omega
        · have h1 : p1 = 1 → 3 < p0 := fun hp => by
            subst hp
            rw [show ({ e0 := p0, e1 := 1, e2 := p2, e3 := p3 } : Vec4 Nat).get 1 = 1 from rfl,
              show overlayExpectedIo 1 1 = .fifoPop 1 0#32 from rfl] at hadv
            dsimp only [Kahn4Run.expectedFifo] at hadv
            rw [hfc.2.1, hfc.2.2.2.2.2.1] at hadv
            simp only [overlayRun, Vec4.get] at hadv
            refine Classical.byContradiction fun hle => ?_
            simp [hle] at hadv
          simp [overlayRun, Vec4.get, Vec4.set] at hok hlt ⊢
          omega
        · have h2 : p2 = 1 → 2 < p1 := fun hp => by
            subst hp
            rw [show ({ e0 := p0, e1 := p1, e2 := 1, e3 := p3 } : Vec4 Nat).get 2 = 1 from rfl,
              show overlayExpectedIo 2 1 = .fifoPop 2 0#32 from rfl] at hadv
            dsimp only [Kahn4Run.expectedFifo] at hadv
            rw [hfc.2.2.1, hfc.2.2.2.2.2.2.1] at hadv
            simp only [overlayRun, Vec4.get] at hadv
            refine Classical.byContradiction fun hle => ?_
            simp [hle] at hadv
          simp [overlayRun, Vec4.get, Vec4.set] at hok hlt ⊢
          omega
        · have h3 : p3 = 1 → 2 < p2 := fun hp => by
            subst hp
            rw [show ({ e0 := p0, e1 := p1, e2 := p2, e3 := 1 } : Vec4 Nat).get 3 = 1 from rfl,
              show overlayExpectedIo 3 1 = .fifoPop 3 0#32 from rfl] at hadv
            dsimp only [Kahn4Run.expectedFifo] at hadv
            rw [hfc.2.2.2.1, hfc.2.2.2.2.2.2.2] at hadv
            simp only [overlayRun, Vec4.get] at hadv
            refine Classical.byContradiction fun hle => ?_
            simp [hle] at hadv
          simp [overlayRun, Vec4.get, Vec4.set] at hok hlt ⊢
          omega
      evStep := fun p c _ hcan => by
        rw [overlay_ioAt_eq c (p.get c) hcan.1]
        have hlt := hcan.1
        rcases coreId_cases4 c with rfl | rfl | rfl | rfl
        · match h : p.get 0 with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | m + 7 => omega
        · match h : p.get 1 with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | m + 6 => omega
        · match h : p.get 2 with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | m + 6 => omega
        · match h : p.get 3 with | 0 | 1 | 2 | 3 | 4 => rfl | m + 5 => omega
      popLePush := fun p fid hok => by
        have hfc := overlay_fifo_closed p ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1⟩
        rcases coreId_cases4 fid with rfl | rfl | rfl | rfl
        · rw [hfc.1, hfc.2.2.2.2.1]
          dsimp [overlayRun]
          by_cases h : 1 < p.get 0 <;> simp [h]
        · rw [hfc.2.1, hfc.2.2.2.2.2.1]
          dsimp [overlayRun] at hok ⊢
          by_cases h0 : 3 < p.get 0 <;> by_cases h1 : 1 < p.get 1 <;> simp [h0, h1] <;> omega
        · rw [hfc.2.2.1, hfc.2.2.2.2.2.2.1]
          dsimp [overlayRun] at hok ⊢
          by_cases h0 : 2 < p.get 1 <;> by_cases h1 : 1 < p.get 2 <;> simp [h0, h1] <;> omega
        · rw [hfc.2.2.2.1, hfc.2.2.2.2.2.2.2]
          dsimp [overlayRun] at hok ⊢
          by_cases h0 : 2 < p.get 2 <;> by_cases h1 : 1 < p.get 3 <;> simp [h0, h1] <;> omega
      progress := fun p hok hpos => by
        unfold Kahn4Run.vecRem at hpos
        rcases p with ⟨p0, p1, p2, p3⟩
        simp [overlayRun, Vec4.get] at hok hpos
        by_cases h0 : p0 < 7
        · refine ⟨0, h0, ?_⟩
          have hg0 : ({ e0 := p0, e1 := p1, e2 := p2, e3 := p3 } : Vec4 Nat).get 0 = p0 := rfl
          rw [hg0, overlay_ioAt_eq 0 p0 h0]
          match h0eq : p0 with
          | 0 | 2 | 4 | 5 | 6 => trivial
          | 1 =>
            have hfc := overlay_fifo_closed ⟨1, p1, p2, p3⟩
              ⟨by simp [Vec4.get], by simpa [Vec4.get] using hok.2.1,
               by simpa [Vec4.get] using hok.2.2.1, by simpa [Vec4.get] using hok.2.2.2.1⟩
            rw [show overlayExpectedIo 0 1 = .fifoPop 0 0#32 from rfl]
            dsimp only [Kahn4Run.expectedFifo]
            rw [hfc.1, hfc.2.2.2.2.1]
            exact ⟨[], rfl⟩
          | 3 =>
            have hfc := overlay_fifo_closed ⟨3, p1, p2, p3⟩
              ⟨by simp [Vec4.get], by simpa [Vec4.get] using hok.2.1,
               by simpa [Vec4.get] using hok.2.2.1, by simpa [Vec4.get] using hok.2.2.2.1⟩
            rw [show overlayExpectedIo 0 3 = .fifoPush 1 0#32 from rfl]
            dsimp only [Kahn4Run.expectedFifo]
            rw [hfc.2.1, hfc.2.2.2.2.2.1]
            by_cases ha : 1 < p1 <;> simp [ha, overlayRun, Vec4.get, bioFifoDepth]
          | m + 7 => omega
        · by_cases h1 : p1 < 6
          · refine ⟨1, h1, ?_⟩
            have hg1 : ({ e0 := p0, e1 := p1, e2 := p2, e3 := p3 } : Vec4 Nat).get 1 = p1 := rfl
            rw [hg1, overlay_ioAt_eq 1 p1 h1]
            match h1eq : p1 with
            | 0 | 3 | 4 | 5 => trivial
            | 1 =>
              have hfc := overlay_fifo_closed ⟨p0, 1, p2, p3⟩
                ⟨by simpa [Vec4.get] using hok.1, by simp [Vec4.get],
                 by simpa [Vec4.get] using hok.2.2.1, by simpa [Vec4.get] using hok.2.2.2.1⟩
              rw [show overlayExpectedIo 1 1 = .fifoPop 1 0#32 from rfl]
              dsimp only [Kahn4Run.expectedFifo]
              rw [hfc.2.1, hfc.2.2.2.2.2.1]
              simp [overlayRun, Vec4.get, show 3 < p0 by omega]
            | 2 =>
              have hfc := overlay_fifo_closed ⟨p0, 2, p2, p3⟩
                ⟨by simpa [Vec4.get] using hok.1, by simp [Vec4.get],
                 by simpa [Vec4.get] using hok.2.2.1, by simpa [Vec4.get] using hok.2.2.2.1⟩
              rw [show overlayExpectedIo 1 2 = .fifoPush 2 0#32 from rfl]
              dsimp only [Kahn4Run.expectedFifo]
              rw [hfc.2.2.1, hfc.2.2.2.2.2.2.1]
              by_cases ha : 1 < p2 <;> simp [ha, overlayRun, Vec4.get, bioFifoDepth]
            | m + 6 => omega
          · by_cases h2 : p2 < 6
            · refine ⟨2, h2, ?_⟩
              have hg2 : ({ e0 := p0, e1 := p1, e2 := p2, e3 := p3 } : Vec4 Nat).get 2 = p2 := rfl
              rw [hg2, overlay_ioAt_eq 2 p2 h2]
              match h2eq : p2 with
              | 0 | 3 | 4 | 5 => trivial
              | 1 =>
                have hfc := overlay_fifo_closed ⟨p0, p1, 1, p3⟩
                  ⟨by simpa [Vec4.get] using hok.1, by simpa [Vec4.get] using hok.2.1,
                   by simp [Vec4.get], by simpa [Vec4.get] using hok.2.2.2.1⟩
                rw [show overlayExpectedIo 2 1 = .fifoPop 2 0#32 from rfl]
                dsimp only [Kahn4Run.expectedFifo]
                rw [hfc.2.2.1, hfc.2.2.2.2.2.2.1]
                simp [overlayRun, Vec4.get, show 2 < p1 by omega]
              | 2 =>
                have hfc := overlay_fifo_closed ⟨p0, p1, 2, p3⟩
                  ⟨by simpa [Vec4.get] using hok.1, by simpa [Vec4.get] using hok.2.1,
                   by simp [Vec4.get], by simpa [Vec4.get] using hok.2.2.2.1⟩
                rw [show overlayExpectedIo 2 2 = .fifoPush 3 0#32 from rfl]
                dsimp only [Kahn4Run.expectedFifo]
                rw [hfc.2.2.2.1, hfc.2.2.2.2.2.2.2]
                by_cases ha : 1 < p3 <;> simp [ha, overlayRun, Vec4.get, bioFifoDepth]
              | m + 6 => omega
            · have h3 : p3 < 5 := by omega
              refine ⟨3, h3, ?_⟩
              have hg3 : ({ e0 := p0, e1 := p1, e2 := p2, e3 := p3 } : Vec4 Nat).get 3 = p3 := rfl
              rw [hg3, overlay_ioAt_eq 3 p3 h3]
              match h3eq : p3 with
              | 0 | 2 | 3 | 4 => trivial
              | 1 =>
                have hfc := overlay_fifo_closed ⟨p0, p1, p2, 1⟩
                  ⟨by simpa [Vec4.get] using hok.1, by simpa [Vec4.get] using hok.2.1,
                   by simpa [Vec4.get] using hok.2.2.1, by simp [Vec4.get]⟩
                rw [show overlayExpectedIo 3 1 = .fifoPop 3 0#32 from rfl]
                dsimp only [Kahn4Run.expectedFifo]
                rw [hfc.2.2.2.1, hfc.2.2.2.2.2.2.2]
                simp [overlayRun, Vec4.get, show 2 < p2 by omega]
              | m + 5 => omega
      keyUnique := fun c => (overlay_cert_spec c).choose_spec.choose_spec.2.2.2 }

private theorem overlayAllDone_of_kahn4 {bio : BioSystem} (h : Kahn4AllDone overlayRun bio) :
    OverlayAllDone bio := by
  have hfc := overlay_fifo_closed ⟨7, 6, 6, 5⟩
    ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  have hL : (⟨overlayRun.lens 0, overlayRun.lens 1, overlayRun.lens 2, overlayRun.lens 3⟩ :
      Vec4 Nat) = ⟨7, 6, 6, 5⟩ := rfl
  rw [Kahn4AllDone, hL] at h
  refine ⟨fun c => imemMatchesDsaImg_of_symMatches (.inr rfl) (h.2.2.2.1 c), h.2.2.2.2.2.1,
    fun fid => ?_, fun c => ?_⟩
  · rw [h.2.2.2.2.1 fid]
    unfold Kahn4Run.expectedFifo
    rcases coreId_cases4 fid with rfl | rfl | rfl | rfl
    · rw [hfc.1, hfc.2.2.2.2.1]
      decide
    · rw [hfc.2.1, hfc.2.2.2.2.2.1]
      decide
    · rw [hfc.2.2.1, hfc.2.2.2.2.2.2.1]
      decide
    · rw [hfc.2.2.2.1, hfc.2.2.2.2.2.2.2]
      decide
  · have hm := h.2.2.2.1 c
    have htr := overlayRunValid.endTrapped c
    have hget : (⟨7, 6, 6, 5⟩ : Vec4 Nat).get c = overlayRun.lens c := by
      rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> rfl
    rw [hget] at hm
    exact hm.2.2.2.2.1.trans htr

/-- **Master `w6_overlay_c{0..3}` 4-Core Kahn Composition (`w6_shrink_4bio_det`, 4 Binaries).** -/
theorem overlay_kahn_compose {bio0₁ bio0₂ : BioSystem} (clk₁ clk₂ : BitVec 30)
    (hR₁ : CryptoBioReadyState 15#4 (ImemsMatch4 w6OverlayImg) bio0₁)
    (hR₂ : CryptoBioReadyState 15#4 (ImemsMatch4 w6OverlayImg) bio0₂) :
    let s₁ := feedFifo0 0#32 bio0₁
    let s₂ := feedFifo0 0#32 bio0₂
    let evs₁ := overlayCanonicalEvs clk₁
    let evs₂ := overlayCanonicalEvs clk₂
    Safely cryptoEnvStepTrans OverlayAllDone s₁ ∧
    (∀ (evs : List BioEvent) (bio1 : BioSystem),
      BioSystemSteps evs s₁ bio1 → (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) →
      ImemsMatch4 w6OverlayImg bio1.shared.imems ∧
      (∀ c : CoreId, NoQuantumAccess c (bio1.cores.get c) bio1.shared) ∧
      (∀ c w, w < 1024 →
        (bio1.shared.imems.get c).readWord (BitVec.ofNat 10 w) =
          (bio0₁.shared.imems.get c).readWord (BitVec.ofNat 10 w))) ∧
    (∀ (tr : Nat → BioSystem) (evs : Nat → BioEvent),
      tr 0 = s₁ → (∀ i, IsCryptoEnvBioEvent (evs i)) →
      (∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1) → ActiveCoresFair evs 15#4 →
      LeadsTo (fun _ => True) (fun i => OverlayAllDone (tr i))) ∧
    (∀ (evsA evsB : List BioEvent), ScheduleEventsEquiv evsA evsB →
      (∀ ev ∈ evsA, IsCryptoEnvBioEvent ev) →
      ∀ cid : CoreId, bioSysObsTrace cid s₁ evsA = bioSysObsTrace cid s₂ evsB) ∧
    (∀ ev ∈ evs₁, IsCryptoEnvBioEvent ev) ∧
    BioSystemSteps evs₁ s₁ (runTrace s₁ evs₁) ∧
    BioSystemSteps evs₂ s₂ (runTrace s₂ evs₂) ∧
    OverlayAllDone (runTrace s₁ evs₁) ∧
    OverlayAllDone (runTrace s₂ evs₂) ∧
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) := by
  have hv := overlayRunValid
  have mkInit : ∀ {b0}, CryptoBioReadyState 15#4 (ImemsMatch4 w6OverlayImg) b0 →
      Kahn4SysAt overlayRun ⟨0, 0, 0, 0⟩ (feedFifo0 0#32 b0) := fun hR =>
    kahn4SysAt_of_ready hv hR (fun _ => rfl) rfl rfl rfl rfl rfl rfl fun fid => by
      rcases coreId_cases4 fid with rfl | rfl | rfl | rfl
      · exact push_empty_entries _ _ (hR.2.2.2.1 0)
      · exact hR.2.2.2.1 1
      · exact hR.2.2.2.1 2
      · exact hR.2.2.2.1 3
  have runCanon : ∀ (clk : BitVec 30) {s}, Kahn4SysAt overlayRun ⟨0, 0, 0, 0⟩ s →
      BioSystemSteps (overlayCanonicalEvs clk) s (runTrace s (overlayCanonicalEvs clk)) ∧
      Kahn4AllDone overlayRun (runTrace s (overlayCanonicalEvs clk)) := fun clk s hs0 => by
    have w0 := kahn4_run_wave hv 0 clk 7 hs0 (fun j hj => by
      have hp : ({ e0 := 0, e1 := 0, e2 := 0, e3 := 0 } : Vec4 Nat).set 0
          (({ e0 := 0, e1 := 0, e2 := 0, e3 := 0 } : Vec4 Nat).get 0 + j) = ⟨j, 0, 0, 0⟩ := by
        simp [Vec4.get, Vec4.set]
      rw [hp]
      refine ⟨hj, ?_⟩
      have hg : ({ e0 := j, e1 := 0, e2 := 0, e3 := 0 } : Vec4 Nat).get 0 = j := rfl
      rw [hg, overlay_ioAt_eq 0 j hj]
      match j with
      | 0 | 2 | 4 | 5 | 6 => trivial
      | 1 =>
        have hfc := overlay_fifo_closed ⟨1, 0, 0, 0⟩ ⟨by decide, by decide, by decide, by decide⟩
        rw [show overlayExpectedIo 0 1 = .fifoPop 0 0#32 from rfl]
        dsimp only [Kahn4Run.expectedFifo]
        rw [hfc.1, hfc.2.2.2.2.1]
        exact ⟨[], rfl⟩
      | 3 =>
        have hfc := overlay_fifo_closed ⟨3, 0, 0, 0⟩ ⟨by decide, by decide, by decide, by decide⟩
        rw [show overlayExpectedIo 0 3 = .fifoPush 1 0#32 from rfl]
        dsimp only [Kahn4Run.expectedFifo]
        rw [hfc.2.1, hfc.2.2.2.2.2.1]
        decide
      | m + 7 => omega)
    have h0' : ({ e0 := 0, e1 := 0, e2 := 0, e3 := 0 } : Vec4 Nat).set 0
        (({ e0 := 0, e1 := 0, e2 := 0, e3 := 0 } : Vec4 Nat).get 0 + 7) = ⟨7, 0, 0, 0⟩ := rfl
    have ws0 : Kahn4SysAt overlayRun ⟨7, 0, 0, 0⟩ _ := h0' ▸ w0.2
    have w1 := kahn4_run_wave hv 1 clk 6 ws0 (fun j hj => by
      have hp : ({ e0 := 7, e1 := 0, e2 := 0, e3 := 0 } : Vec4 Nat).set 1
          (({ e0 := 7, e1 := 0, e2 := 0, e3 := 0 } : Vec4 Nat).get 1 + j) = ⟨7, j, 0, 0⟩ := by
        simp [Vec4.get, Vec4.set]
      rw [hp]
      refine ⟨hj, ?_⟩
      have hg : ({ e0 := 7, e1 := j, e2 := 0, e3 := 0 } : Vec4 Nat).get 1 = j := rfl
      rw [hg, overlay_ioAt_eq 1 j hj]
      match j with
      | 0 | 3 | 4 | 5 => trivial
      | 1 =>
        have hfc := overlay_fifo_closed ⟨7, 1, 0, 0⟩ ⟨by decide, by decide, by decide, by decide⟩
        rw [show overlayExpectedIo 1 1 = .fifoPop 1 0#32 from rfl]
        dsimp only [Kahn4Run.expectedFifo]
        rw [hfc.2.1, hfc.2.2.2.2.2.1]
        exact ⟨[], rfl⟩
      | 2 =>
        have hfc := overlay_fifo_closed ⟨7, 2, 0, 0⟩ ⟨by decide, by decide, by decide, by decide⟩
        rw [show overlayExpectedIo 1 2 = .fifoPush 2 0#32 from rfl]
        dsimp only [Kahn4Run.expectedFifo]
        rw [hfc.2.2.1, hfc.2.2.2.2.2.2.1]
        decide
      | m + 6 => omega)
    have h1' : ({ e0 := 7, e1 := 0, e2 := 0, e3 := 0 } : Vec4 Nat).set 1
        (({ e0 := 7, e1 := 0, e2 := 0, e3 := 0 } : Vec4 Nat).get 1 + 6) = ⟨7, 6, 0, 0⟩ := rfl
    have ws1 : Kahn4SysAt overlayRun ⟨7, 6, 0, 0⟩ _ := h1' ▸ w1.2
    have w2 := kahn4_run_wave hv 2 clk 6 ws1 (fun j hj => by
      have hp : ({ e0 := 7, e1 := 6, e2 := 0, e3 := 0 } : Vec4 Nat).set 2
          (({ e0 := 7, e1 := 6, e2 := 0, e3 := 0 } : Vec4 Nat).get 2 + j) = ⟨7, 6, j, 0⟩ := by
        simp [Vec4.get, Vec4.set]
      rw [hp]
      refine ⟨hj, ?_⟩
      have hg : ({ e0 := 7, e1 := 6, e2 := j, e3 := 0 } : Vec4 Nat).get 2 = j := rfl
      rw [hg, overlay_ioAt_eq 2 j hj]
      match j with
      | 0 | 3 | 4 | 5 => trivial
      | 1 =>
        have hfc := overlay_fifo_closed ⟨7, 6, 1, 0⟩ ⟨by decide, by decide, by decide, by decide⟩
        rw [show overlayExpectedIo 2 1 = .fifoPop 2 0#32 from rfl]
        dsimp only [Kahn4Run.expectedFifo]
        rw [hfc.2.2.1, hfc.2.2.2.2.2.2.1]
        exact ⟨[], rfl⟩
      | 2 =>
        have hfc := overlay_fifo_closed ⟨7, 6, 2, 0⟩ ⟨by decide, by decide, by decide, by decide⟩
        rw [show overlayExpectedIo 2 2 = .fifoPush 3 0#32 from rfl]
        dsimp only [Kahn4Run.expectedFifo]
        rw [hfc.2.2.2.1, hfc.2.2.2.2.2.2.2]
        decide
      | m + 6 => omega)
    have h2' : ({ e0 := 7, e1 := 6, e2 := 0, e3 := 0 } : Vec4 Nat).set 2
        (({ e0 := 7, e1 := 6, e2 := 0, e3 := 0 } : Vec4 Nat).get 2 + 6) = ⟨7, 6, 6, 0⟩ := rfl
    have ws2 : Kahn4SysAt overlayRun ⟨7, 6, 6, 0⟩ _ := h2' ▸ w2.2
    have w3 := kahn4_run_wave hv 3 clk 5 ws2 (fun j hj => by
      have hp : ({ e0 := 7, e1 := 6, e2 := 6, e3 := 0 } : Vec4 Nat).set 3
          (({ e0 := 7, e1 := 6, e2 := 6, e3 := 0 } : Vec4 Nat).get 3 + j) = ⟨7, 6, 6, j⟩ := by
        simp [Vec4.get, Vec4.set]
      rw [hp]
      refine ⟨hj, ?_⟩
      have hg : ({ e0 := 7, e1 := 6, e2 := 6, e3 := j } : Vec4 Nat).get 3 = j := rfl
      rw [hg, overlay_ioAt_eq 3 j hj]
      match j with
      | 0 | 2 | 3 | 4 => trivial
      | 1 =>
        have hfc := overlay_fifo_closed ⟨7, 6, 6, 1⟩ ⟨by decide, by decide, by decide, by decide⟩
        rw [show overlayExpectedIo 3 1 = .fifoPop 3 0#32 from rfl]
        dsimp only [Kahn4Run.expectedFifo]
        rw [hfc.2.2.2.1, hfc.2.2.2.2.2.2.2]
        exact ⟨[], rfl⟩
      | m + 5 => omega)
    unfold overlayCanonicalEvs
    rw [runTrace_append, runTrace_append, runTrace_append]
    exact ⟨bioSystemSteps_append
        (bioSystemSteps_append (bioSystemSteps_append w0.1 w1.1) w2.1) w3.1,
      w3.2⟩
  have h0₁ := mkInit hR₁
  have h0₂ := mkInit hR₂
  have hw₁ := runCanon clk₁ h0₁
  have hw₂ := runCanon clk₂ h0₂
  refine ⟨safely_weaken (kahn4_safely hv h0₁) (fun _ => overlayAllDone_of_kahn4),
    fun evs bio1 hst hevs => ?_,
    fun tr evs ht0 hEv hStep hFair =>
      leadsTo_weaken (kahn4_fair_terminates hv h0₁ tr evs ht0 hEv hStep hFair)
        (fun _ => overlayAllDone_of_kahn4),
    fun evsA evsB heq hEvA => kahn4_universal_schedule_ct hv h0₁ h0₂ heq hEvA,
    fun ev hev => by
      unfold overlayCanonicalEvs at hev
      simp only [List.mem_append, List.mem_replicate] at hev
      rcases hev with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> trivial,
    hw₁.1, hw₂.1, overlayAllDone_of_kahn4 hw₁.2, overlayAllDone_of_kahn4 hw₂.2,
    fun st₁ st₂ inp => qImemRam_obs_irrelevant st₁ st₂ inp⟩
  obtain ⟨⟨p, hp⟩, hnq, hsram⟩ := kahn4_steps_preserve hv h0₁ hst hevs
  exact ⟨fun c => imemMatchesDsaImg_of_symMatches (.inr rfl) (hp.2.2.2.1 c), hnq,
    fun c w hw => hsram c w (.inr (Nat.zero_le w)) hw⟩

/-! ## 2. `w7_u{44,65}_sign_c{0..3}` (`w7_xp_mldsa`, 8 Binaries) -/

private def signExpectedIo (c : CoreId) (k : Nat) : DsaStepIo :=
  if c == 0 then
    if k == 4 then .fifoPop 0 canonicalHaltCmd else if k == 5 then .clkRead
    else if k == 14 then .halt else .pure
  else
    if k == 4 then .fifoPop c canonicalHaltCmd else if k == 12 then .halt else .pure

/-- `Kahn4Run` instance for `w7_u44_sign` and `w7_u65_sign` (8 binaries). -/
def signRun (fam : MlDsa4BioSignFam) : Kahn4Run where
  imgs := signImg fam
  minWrW := signMinWrW fam
  maxWrW := signMaxWrW fam
  initState := fun _ => {}
  pops := fun _ => [canonicalHaltCmd]
  lens := fun c => if c == 0 then 15 else 13
  prod := fun _ => none
  initFifos := fun _ => [canonicalHaltCmd]
  evBitsOf := fun _ => 0#24
  vecOk := fun p => p.get 0 ≤ 15 ∧ p.get 1 ≤ 13 ∧ p.get 2 ≤ 13 ∧ p.get 3 ≤ 13

private def checkSignCore (fam : MlDsa4BioSignFam) (c : CoreId) : Bool :=
  match evalDsaTrace (signImg fam c) (signMinWrW fam c) (signMaxWrW fam c)
      ((signRun fam).lens c) {} [canonicalHaltCmd] with
  | none => false
  | some (sf, recs) =>
    sf.trapped &&
    sf.x2 == some (signExpectedSp fam) &&
    sf.x26 == some mldsa4Q32 &&
    ((signImg fam c).imageBytes / 4 ≤ signMinWrW fam c || signMaxWrW fam c == 0) &&
    signMaxWrW fam c ≤ 1024 &&
    (List.range ((signRun fam).lens c)).all (fun k => traceIoAt recs k == signExpectedIo c k) &&
    (signRun fam).checkKeyUnique c

private theorem sign_core_cert (fam : MlDsa4BioSignFam) (c : CoreId) :
    checkSignCore fam c = true := by
  cases fam <;> rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem sign_cert_spec (fam : MlDsa4BioSignFam) (c : CoreId) :
    ∃ sf recs,
      evalDsaTrace (signImg fam c) (signMinWrW fam c) (signMaxWrW fam c)
        ((signRun fam).lens c) {} [canonicalHaltCmd] = some (sf, recs) ∧
      sf.trapped = true ∧ sf.x2 = some (signExpectedSp fam) ∧ sf.x26 = some mldsa4Q32 ∧
      ((signImg fam c).imageBytes / 4 ≤ signMinWrW fam c ∨ signMaxWrW fam c = 0) ∧
      signMaxWrW fam c ≤ 1024 ∧
      (∀ k, k < (signRun fam).lens c → (signRun fam).ioAt c k = signExpectedIo c k) ∧
      (signRun fam).checkKeyUnique c = true := by
  have hc := sign_core_cert fam c
  unfold checkSignCore at hc
  cases htr : evalDsaTrace (signImg fam c) (signMinWrW fam c) (signMaxWrW fam c)
      ((signRun fam).lens c) {} [canonicalHaltCmd] with
  | none =>
    rw [htr] at hc
    cases hc
  | some res =>
    rcases res with ⟨sf, recs⟩
    rw [htr] at hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    refine ⟨sf, recs, rfl, hc.1.1.1.1.1.1, hc.1.1.1.1.1.2, hc.1.1.1.1.2,
      hc.1.1.1.2, hc.1.1.2, fun k hk => ?_, hc.2⟩
    rw [kahn4_ioAt_eq htr]
    exact beq_iff_eq.mp (List.all_eq_true.mp hc.1.2 k (List.mem_range.mpr hk))

private theorem sign_ioAt_eq (fam : MlDsa4BioSignFam) (c : CoreId) (k : Nat)
    (hk : k < (signRun fam).lens c) : (signRun fam).ioAt c k = signExpectedIo c k :=
  (sign_cert_spec fam c).choose_spec.choose_spec.2.2.2.2.2.2.1 k hk

private theorem sign_poppedOn (fam : MlDsa4BioSignFam) (p : Vec4 Nat) (fid : FifoId)
    (hbd : p.get fid ≤ (signRun fam).lens fid) :
    (signRun fam).poppedOn fid p = if 4 < p.get fid then 1 else 0 := by
  have hL0 : (signRun fam).lens 0 = 15 := rfl
  have hL1 : (signRun fam).lens 1 = 13 := rfl
  have hL2 : (signRun fam).lens 2 = 13 := rfl
  have hL3 : (signRun fam).lens 3 = 13 := rfl
  apply countP_single
  intro k hk
  rw [sign_ioAt_eq fam fid k (by omega)]
  rcases coreId_cases4 fid with rfl | rfl | rfl | rfl
  · match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => rfl
    | m + 15 => omega
  · match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl | m + 13 => omega
  · match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl | m + 13 => omega
  · match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl | m + 13 => omega

private theorem sign_canAdv (fam : MlDsa4BioSignFam) (c : CoreId) (p : Vec4 Nat)
    (hlt : p.get c < (signRun fam).lens c) : (signRun fam).coreCanAdvance c p := by
  have hL0 : (signRun fam).lens 0 = 15 := rfl
  have hL1 : (signRun fam).lens 1 = 13 := rfl
  have hL2 : (signRun fam).lens 2 = 13 := rfl
  have hL3 : (signRun fam).lens 3 = 13 := rfl
  refine ⟨hlt, ?_⟩
  rw [sign_ioAt_eq fam c (p.get c) hlt]
  have hpop := sign_poppedOn fam p c (by omega)
  rcases coreId_cases4 c with rfl | rfl | rfl | rfl
  · match h : p.get 0 with
    | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => trivial
    | 4 =>
      rw [show signExpectedIo 0 4 = .fifoPop 0 canonicalHaltCmd from rfl]
      dsimp only [Kahn4Run.expectedFifo]
      rw [hpop, h]
      exact ⟨[], rfl⟩
    | m + 15 => omega
  · match h : p.get 1 with
    | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => trivial
    | 4 =>
      rw [show signExpectedIo 1 4 = .fifoPop 1 canonicalHaltCmd from rfl]
      dsimp only [Kahn4Run.expectedFifo]
      rw [hpop, h]
      exact ⟨[], rfl⟩
    | m + 13 => omega
  · match h : p.get 2 with
    | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => trivial
    | 4 =>
      rw [show signExpectedIo 2 4 = .fifoPop 2 canonicalHaltCmd from rfl]
      dsimp only [Kahn4Run.expectedFifo]
      rw [hpop, h]
      exact ⟨[], rfl⟩
    | m + 13 => omega
  · match h : p.get 3 with
    | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => trivial
    | 4 =>
      rw [show signExpectedIo 3 4 = .fifoPop 3 canonicalHaltCmd from rfl]
      dsimp only [Kahn4Run.expectedFifo]
      rw [hpop, h]
      exact ⟨[], rfl⟩
    | m + 13 => omega

/-- **Complete `Kahn4RunValid` Certificate for `w7_u{44,65}_sign_c{0..3}` (8 Binaries).** -/
theorem signRunValid (fam : MlDsa4BioSignFam) : Kahn4RunValid (signRun fam) := by
  have hL0 : (signRun fam).lens 0 = 15 := rfl
  have hL1 : (signRun fam).lens 1 = 13 := rfl
  have hL2 : (signRun fam).lens 2 = 13 := rfl
  have hL3 : (signRun fam).lens 3 = 13 := rfl
  refine
    { bounds := fun c =>
        ⟨by have h := (mldsa4Bio_layout_cert (.sign fam c)).1
            dsimp [signRun, MlDsa4BioBinary.image] at h ⊢
            omega,
         (sign_cert_spec fam c).choose_spec.choose_spec.2.2.2.2.2.1⟩
      traceSome := fun c =>
        let ⟨sf, recs, htr, _⟩ := sign_cert_spec fam c
        ⟨sf, recs, htr⟩
      endTrapped := fun c => by
        obtain ⟨sf, recs, htr, htrp, _⟩ := sign_cert_spec fam c
        rw [kahn4_stateAt_end htr]
        exact htrp
      fifoOwner := fun c k hk => by
        rw [sign_ioAt_eq fam c k hk]
        rcases coreId_cases4 c with rfl | rfl | rfl | rfl
        · match k with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 =>
            simp [signExpectedIo]
          | m + 15 => omega
        · match k with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => simp [signExpectedIo]
          | m + 13 => omega
        · match k with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => simp [signExpectedIo]
          | m + 13 => omega
        · match k with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => simp [signExpectedIo]
          | m + 13 => omega
      popHead := fun p c fid v hok hlt hio => by
        rw [sign_ioAt_eq fam c (p.get c) hlt] at hio
        unfold Kahn4Run.expectedFifo
        have hfeq : fid = c ∧ v = canonicalHaltCmd := by
          rcases coreId_cases4 c with rfl | rfl | rfl | rfl
          · match h : p.get 0 with
            | 4 =>
              rw [h] at hio
              cases hio
              exact ⟨rfl, rfl⟩
            | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 =>
              rw [h] at hio
              cases hio
            | m + 15 => omega
          · match h : p.get 1 with
            | 4 =>
              rw [h] at hio
              cases hio
              exact ⟨rfl, rfl⟩
            | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
              rw [h] at hio
              cases hio
            | m + 13 => omega
          · match h : p.get 2 with
            | 4 =>
              rw [h] at hio
              cases hio
              exact ⟨rfl, rfl⟩
            | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
              rw [h] at hio
              cases hio
            | m + 13 => omega
          · match h : p.get 3 with
            | 4 =>
              rw [h] at hio
              cases hio
              exact ⟨rfl, rfl⟩
            | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
              rw [h] at hio
              cases hio
            | m + 13 => omega
        rcases hfeq with ⟨rfl, rfl⟩
        rw [sign_poppedOn fam p fid (by omega)]
        dsimp only [signRun, Kahn4Run.pushedOn]
        by_cases h4 : 4 < p.get fid <;> simp [h4]
      prodNeCons := fun _ h => nomatch h
      vecOk0 := by simp [signRun, Vec4.get]
      vecOkStep := fun p c hok hcan => by
        have hlt := hcan.1
        rcases p with ⟨p0, p1, p2, p3⟩
        rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;>
          simp [signRun, Vec4.get, Vec4.set] at hok hlt ⊢ <;> omega
      evStep := fun p c _ hcan => by
        rw [sign_ioAt_eq fam c (p.get c) hcan.1]
        have hlt := hcan.1
        rcases coreId_cases4 c with rfl | rfl | rfl | rfl
        · match h : p.get 0 with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => rfl
          | m + 15 => omega
        · match h : p.get 1 with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
          | m + 13 => omega
        · match h : p.get 2 with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
          | m + 13 => omega
        · match h : p.get 3 with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
          | m + 13 => omega
      popLePush := fun p fid hok => by
        have hle : p.get fid ≤ (signRun fam).lens fid := by
          rcases coreId_cases4 fid with rfl | rfl | rfl | rfl
          · exact hok.1
          · exact hok.2.1
          · exact hok.2.2.1
          · exact hok.2.2.2
        rw [sign_poppedOn fam p fid hle]
        dsimp [signRun]
        by_cases h4 : 4 < p.get fid <;> simp [h4]
      progress := fun p hok hpos => by
        unfold Kahn4Run.vecRem at hpos
        rcases p with ⟨p0, p1, p2, p3⟩
        simp [signRun, Vec4.get] at hok hpos
        by_cases h0 : p0 < 15
        · exact ⟨0, sign_canAdv fam 0 _ h0⟩
        · by_cases h1 : p1 < 13
          · exact ⟨1, sign_canAdv fam 1 _ h1⟩
          · by_cases h2 : p2 < 13
            · exact ⟨2, sign_canAdv fam 2 _ h2⟩
            · exact ⟨3, sign_canAdv fam 3 _ (by
                simp [Vec4.get]
                omega)⟩
      keyUnique := fun c => (sign_cert_spec fam c).choose_spec.choose_spec.2.2.2.2.2.2.2 }

private theorem signAllDone_of_kahn4 (fam : MlDsa4BioSignFam) {bio : BioSystem}
    (h : Kahn4AllDone (signRun fam) bio) : SignAllDone fam bio := by
  have hL : (⟨(signRun fam).lens 0, (signRun fam).lens 1, (signRun fam).lens 2,
      (signRun fam).lens 3⟩ : Vec4 Nat) = ⟨15, 13, 13, 13⟩ := rfl
  rw [Kahn4AllDone, hL] at h
  refine ⟨fun c => imemMatchesDsaImg_of_symMatches
      (sign_cert_spec fam c).choose_spec.choose_spec.2.2.2.2.1 (h.2.2.2.1 c),
    h.2.2.2.2.2.1, fun fid => ?_, fun c => ?_⟩
  · rw [h.2.2.2.2.1 fid]
    unfold Kahn4Run.expectedFifo
    have hpop := sign_poppedOn fam ⟨15, 13, 13, 13⟩ fid (by
      rcases coreId_cases4 fid with rfl | rfl | rfl | rfl <;> simp [signRun, Vec4.get])
    rw [hpop]
    rcases coreId_cases4 fid with rfl | rfl | rfl | rfl <;>
      simp [signRun, Kahn4Run.pushedOn, Vec4.get]
  · have hm := h.2.2.2.1 c
    obtain ⟨sf, recs, htr, htrp, hx2, hx26, _⟩ := sign_cert_spec fam c
    have hst : (signRun fam).stateAt c ((signRun fam).lens c) = sf := kahn4_stateAt_end htr
    have hget : (⟨15, 13, 13, 13⟩ : Vec4 Nat).get c = (signRun fam).lens c := by
      rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> rfl
    rw [hget, hst] at hm
    exact ⟨hm.2.2.2.2.1.trans htrp,
      hm.2.2.2.2.2.2.1 .x2 (by decide) (signExpectedSp fam) hx2,
      hm.2.2.2.2.2.2.2.1 mldsa4Q32 hx26⟩

/-- **Master `w7_u{44,65}_sign_c{0..3}` 4-Core Kahn Composition (8 Binaries).** -/
theorem sign_kahn_compose (fam : MlDsa4BioSignFam)
    {bio0₁ bio0₂ : BioSystem} (clk₁ clk₂ : BitVec 30)
    (hR₁ : CryptoBioReadyState 15#4 (ImemsMatch4 (signImg fam)) bio0₁)
    (hR₂ : CryptoBioReadyState 15#4 (ImemsMatch4 (signImg fam)) bio0₂) :
    let s₁ := feedAllFifos canonicalHaltCmd bio0₁
    let s₂ := feedAllFifos canonicalHaltCmd bio0₂
    let evs₁ := signCanonicalEvs clk₁
    let evs₂ := signCanonicalEvs clk₂
    Safely cryptoEnvStepTrans (SignAllDone fam) s₁ ∧
    (∀ (evs : List BioEvent) (bio1 : BioSystem),
      BioSystemSteps evs s₁ bio1 → (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) →
      ImemsMatch4 (signImg fam) bio1.shared.imems ∧
      (∀ c : CoreId, NoQuantumAccess c (bio1.cores.get c) bio1.shared) ∧
      (∀ c w, (w < signMinWrW fam c ∨ signMaxWrW fam c ≤ w) → w < 1024 →
        (bio1.shared.imems.get c).readWord (BitVec.ofNat 10 w) =
          (bio0₁.shared.imems.get c).readWord (BitVec.ofNat 10 w))) ∧
    (∀ (tr : Nat → BioSystem) (evs : Nat → BioEvent),
      tr 0 = s₁ → (∀ i, IsCryptoEnvBioEvent (evs i)) →
      (∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1) → ActiveCoresFair evs 15#4 →
      LeadsTo (fun _ => True) (fun i => SignAllDone fam (tr i))) ∧
    (∀ (evsA evsB : List BioEvent), ScheduleEventsEquiv evsA evsB →
      (∀ ev ∈ evsA, IsCryptoEnvBioEvent ev) →
      ∀ cid : CoreId, bioSysObsTrace cid s₁ evsA = bioSysObsTrace cid s₂ evsB) ∧
    (∀ ev ∈ evs₁, IsCryptoEnvBioEvent ev) ∧
    BioSystemSteps evs₁ s₁ (runTrace s₁ evs₁) ∧
    BioSystemSteps evs₂ s₂ (runTrace s₂ evs₂) ∧
    SignAllDone fam (runTrace s₁ evs₁) ∧
    SignAllDone fam (runTrace s₂ evs₂) ∧
    (∀ st₁ st₂ : ImemRamState, ∀ inp : ImemRamIn,
      (qImemRam.stepFn st₁.toQ inp.toQ).2 = (qImemRam.stepFn st₂.toQ inp.toQ).2) := by
  have hv := signRunValid fam
  have mkInit : ∀ {b0}, CryptoBioReadyState 15#4 (ImemsMatch4 (signImg fam)) b0 →
      Kahn4SysAt (signRun fam) ⟨0, 0, 0, 0⟩ (feedAllFifos canonicalHaltCmd b0) := fun hR =>
    kahn4SysAt_of_ready hv hR (fun _ => rfl) rfl rfl rfl rfl rfl rfl fun fid => by
      rcases coreId_cases4 fid with rfl | rfl | rfl | rfl
      · exact push_empty_entries _ _ (hR.2.2.2.1 0)
      · exact push_empty_entries _ _ (hR.2.2.2.1 1)
      · exact push_empty_entries _ _ (hR.2.2.2.1 2)
      · exact push_empty_entries _ _ (hR.2.2.2.1 3)
  have runCanon : ∀ (clk : BitVec 30) {s}, Kahn4SysAt (signRun fam) ⟨0, 0, 0, 0⟩ s →
      BioSystemSteps (signCanonicalEvs clk) s (runTrace s (signCanonicalEvs clk)) ∧
      Kahn4AllDone (signRun fam) (runTrace s (signCanonicalEvs clk)) := fun clk s hs0 => by
    have w0 := kahn4_run_wave hv 0 clk 15 hs0 (fun j hj =>
      sign_canAdv fam 0 _ (by simpa [signRun, Vec4.get, Vec4.set] using hj))
    have h0' : ({ e0 := 0, e1 := 0, e2 := 0, e3 := 0 } : Vec4 Nat).set 0
        (({ e0 := 0, e1 := 0, e2 := 0, e3 := 0 } : Vec4 Nat).get 0 + 15) = ⟨15, 0, 0, 0⟩ := rfl
    have ws0 : Kahn4SysAt (signRun fam) ⟨15, 0, 0, 0⟩ _ := h0' ▸ w0.2
    have w1 := kahn4_run_wave hv 1 clk 13 ws0 (fun j hj =>
      sign_canAdv fam 1 _ (by simpa [signRun, Vec4.get, Vec4.set] using hj))
    have h1' : ({ e0 := 15, e1 := 0, e2 := 0, e3 := 0 } : Vec4 Nat).set 1
        (({ e0 := 15, e1 := 0, e2 := 0, e3 := 0 } : Vec4 Nat).get 1 + 13) = ⟨15, 13, 0, 0⟩ := rfl
    have ws1 : Kahn4SysAt (signRun fam) ⟨15, 13, 0, 0⟩ _ := h1' ▸ w1.2
    have w2 := kahn4_run_wave hv 2 clk 13 ws1 (fun j hj =>
      sign_canAdv fam 2 _ (by simpa [signRun, Vec4.get, Vec4.set] using hj))
    have h2' : ({ e0 := 15, e1 := 13, e2 := 0, e3 := 0 } : Vec4 Nat).set 2
        (({ e0 := 15, e1 := 13, e2 := 0, e3 := 0 } : Vec4 Nat).get 2 + 13) = ⟨15, 13, 13, 0⟩ := rfl
    have ws2 : Kahn4SysAt (signRun fam) ⟨15, 13, 13, 0⟩ _ := h2' ▸ w2.2
    have w3 := kahn4_run_wave hv 3 clk 13 ws2 (fun j hj =>
      sign_canAdv fam 3 _ (by simpa [signRun, Vec4.get, Vec4.set] using hj))
    unfold signCanonicalEvs
    rw [runTrace_append, runTrace_append, runTrace_append]
    exact ⟨bioSystemSteps_append
        (bioSystemSteps_append (bioSystemSteps_append w0.1 w1.1) w2.1) w3.1,
      w3.2⟩
  have h0₁ := mkInit hR₁
  have h0₂ := mkInit hR₂
  have hw₁ := runCanon clk₁ h0₁
  have hw₂ := runCanon clk₂ h0₂
  refine ⟨safely_weaken (kahn4_safely hv h0₁) (fun _ => signAllDone_of_kahn4 fam),
    fun evs bio1 hst hevs => ?_,
    fun tr evs ht0 hEv hStep hFair =>
      leadsTo_weaken (kahn4_fair_terminates hv h0₁ tr evs ht0 hEv hStep hFair)
        (fun _ => signAllDone_of_kahn4 fam),
    fun evsA evsB heq hEvA => kahn4_universal_schedule_ct hv h0₁ h0₂ heq hEvA,
    fun ev hev => by
      unfold signCanonicalEvs at hev
      simp only [List.mem_append, List.mem_replicate] at hev
      rcases hev with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> trivial,
    hw₁.1, hw₂.1, signAllDone_of_kahn4 fam hw₁.2, signAllDone_of_kahn4 fam hw₂.2,
    fun st₁ st₂ inp => qImemRam_obs_irrelevant st₁ st₂ inp⟩
  obtain ⟨⟨p, hp⟩, hnq, hsram⟩ := kahn4_steps_preserve hv h0₁ hst hevs
  exact ⟨fun c => imemMatchesDsaImg_of_symMatches
      (sign_cert_spec fam c).choose_spec.choose_spec.2.2.2.2.1 (hp.2.2.2.1 c), hnq, hsram⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio
