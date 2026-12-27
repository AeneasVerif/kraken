/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ByteCtStep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.KahnMultiCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.ImageDataMlKem
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsPqc
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# End-to-End Parameterized Proof of All 24 `micro_stub*_c{0..3}` Hybrid APB Switch Stubs
(`BioCrypto.Pqc.Subr.MlKem.MicroStub`)

Complete parameterized verification of ALL **24** Baochip-1x BIO `X25519 <-> ML-KEM` APB switch
micro-stubs in `ImageDataMlKem` (`allMlKemHybridSwitchProtoImages`, 6 × 4-core topologies:
`hetFifo`, `hetExtDma`, `hetExtDmaX31`, `spmdFifo`, `spmdExtDma`, `spmdExtDmaX31`):

1. **Concrete 24-Binary Coverage & Exact Decode Certificates (`by decide`):**
   Maps every `(fam : MicroStubFamily, cid : CoreId)` to its SHA-256-pinned `BioCryptoImage`
   (`microStubImg`), certifies 100% coverage of `allMlKemHybridSwitchProtoImages` (`24/24`),
   exact stub entry address (`0x0f30`/`0x0f40`/`0x0f50`/`0x0f60`), trampoline word at `0x0000`,
   and exact instruction stream at `[stubBase, stubEnd)`.
2. **`ByteCtStep` Constant-Time Store Kernel (`CtProfile.bao1x`):**
   Verifies the pure RV32C self-DMA store-and-advance block (`c.sw x12, 0(x10); c.addi x10, 4;
   c.addi x11, -4`) in `CTByteSem` and transfers it via `SubImageAt`.
3. **Parameterized `CoreIoExec` Loop & Event-Barrier Proofs (Depth-8 FIFO Safe):**
   Proves exact single-word and 4×-unrolled FIFO-forwarding, local-IMEM self-DMA loading,
   external BDMA streaming (`USE_EXT_DMA`), `x31` cycle measurement (`MEASURE_X31`),
   disjoint upper-SRAM preservation (`≥ stubBase`), and hardware event barriers (`ev[13..16]`
   for Heterogeneous, `ev[15]` for SPMD), ending synchronously at `pc = 0x0000` with
   payload-independent `corePcTrace`.
4. **End-to-End `KahnMultiCore.phase_overlay_compose` Headlines (Zero Kraken TCB):**
   Instantiates `PhaseOverlaySpec` + `phase_overlay_compose` for ALL 6 families (**24/24**
   concrete binaries), proving Phase 1 → quiescent boundary → `micro_stub` self-DMA overlay
   preserving live SRAM & stub → Phase 2 (`BioSystemSteps`, `Safely`, `FairTerminates`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. All 6 4-Core `micro_stub` Families (24 Concrete Binaries in `ImageDataMlKem`) -/

/-- All 6 4-core `X25519 <-> ML-KEM` APB switch micro-stub families (`6 × 4 = 24` binaries). -/
inductive MicroStubFamily where
  | hetFifo
  | hetExtDma
  | hetExtDmaX31
  | spmdFifo
  | spmdExtDma
  | spmdExtDmaX31
  deriving DecidableEq, Repr

/-- Exact SHA-256-pinned `BioCryptoImage` for `(fam, cid)` across all 24 `micro_stub*` binaries. -/
def microStubImg : MicroStubFamily → CoreId → BioCryptoImage
  | .hetFifo,        0 => micro_stub_c0
  | .hetFifo,        1 => micro_stub_c1
  | .hetFifo,        2 => micro_stub_c2
  | .hetFifo,        3 => micro_stub_c3
  | .hetExtDma,      0 => micro_stub_extdma_c0
  | .hetExtDma,      1 => micro_stub_extdma_c1
  | .hetExtDma,      2 => micro_stub_extdma_c2
  | .hetExtDma,      3 => micro_stub_extdma_c3
  | .hetExtDmaX31,   0 => micro_stub_extdma_x31_c0
  | .hetExtDmaX31,   1 => micro_stub_extdma_x31_c1
  | .hetExtDmaX31,   2 => micro_stub_extdma_x31_c2
  | .hetExtDmaX31,   3 => micro_stub_extdma_x31_c3
  | .spmdFifo,       0 => micro_stub_spmd_c0
  | .spmdFifo,       1 => micro_stub_spmd_c1
  | .spmdFifo,       2 => micro_stub_spmd_c2
  | .spmdFifo,       3 => micro_stub_spmd_c3
  | .spmdExtDma,     0 => micro_stub_spmd_extdma_c0
  | .spmdExtDma,     1 => micro_stub_spmd_extdma_c1
  | .spmdExtDma,     2 => micro_stub_spmd_extdma_c2
  | .spmdExtDma,     3 => micro_stub_spmd_extdma_c3
  | .spmdExtDmaX31,  0 => micro_stub_spmd_extdma_x31_c0
  | .spmdExtDmaX31,  1 => micro_stub_spmd_extdma_x31_c1
  | .spmdExtDmaX31,  2 => micro_stub_spmd_extdma_x31_c2
  | .spmdExtDmaX31,  3 => micro_stub_spmd_extdma_x31_c3

/-- Exact stub body base byte offset (`_micro_stub`) for `(fam, cid)`. -/
def microStubBase : MicroStubFamily → CoreId → Nat
  | .hetFifo,        0 => 0x0f30 | .hetFifo,        1 => 0x0f50
  | .hetFifo,        2 => 0x0f50 | .hetFifo,        3 => 0x0f60
  | .hetExtDma,      0 => 0x0f30 | .hetExtDma,      1 => 0x0f50
  | .hetExtDma,      2 => 0x0f50 | .hetExtDma,      3 => 0x0f60
  | .hetExtDmaX31,   0 => 0x0f30 | .hetExtDmaX31,   1 => 0x0f50
  | .hetExtDmaX31,   2 => 0x0f50 | .hetExtDmaX31,   3 => 0x0f60
  | .spmdFifo,       0 => 0x0f30 | .spmdFifo,       1 => 0x0f40
  | .spmdFifo,       2 => 0x0f40 | .spmdFifo,       3 => 0x0f50
  | .spmdExtDma,     0 => 0x0f30 | .spmdExtDma,     1 => 0x0f40
  | .spmdExtDma,     2 => 0x0f40 | .spmdExtDma,     3 => 0x0f50
  | .spmdExtDmaX31,  0 => 0x0f30 | .spmdExtDmaX31,  1 => 0x0f40
  | .spmdExtDmaX31,  2 => 0x0f40 | .spmdExtDmaX31,  3 => 0x0f50

/-- Exact 32-bit trampoline instruction `j _micro_stub` at `0x0000`. -/
def microStubTrampWord (fam : MicroStubFamily) (cid : CoreId) : BitVec 32 :=
  match microStubBase fam cid with
  | 0x0f30 => 0x7310006f#32
  | 0x0f40 => 0x7410006f#32
  | 0x0f50 => 0x7510006f#32
  | _      => 0x7610006f#32

/-- Exact 16-bit halfword stream of the stub body at `[microStubBase fam cid, ...)` for every
`(fam, cid)` across all 24 binaries. -/
def microStubBodyHws : MicroStubFamily → CoreId → List (BitVec 16)
  | .hetFifo, 0 =>
    [ 0x85c2#16, 0x8642#16, 0x88b2#16, 0x15f1#16, 0xfded#16, 0x85c2#16, 0x4501#16, 0x8642#16,
      0xc110#16, 0x0511#16, 0x15f1#16, 0xfde5#16, 0x6621#16, 0x8db2#16, 0x867a#16, 0x6641#16,
      0x8e32#16, 0x0001#16, 0x0067#16, 0x0000#16 ]
  | .hetExtDma, 0 =>
    [ 0x86c2#16, 0x428c#16, 0x0691#16, 0x4290#16, 0x88b2#16, 0x0691#16, 0x15f1#16, 0xfde5#16,
      0x428c#16, 0x0691#16, 0x4501#16, 0x4290#16, 0xc110#16, 0x0691#16, 0x0511#16, 0x15f1#16,
      0xf9fd#16, 0x6621#16, 0x8db2#16, 0x867a#16, 0x6641#16, 0x8e32#16, 0x0067#16, 0x0000#16 ]
  | .hetExtDmaX31, 0 =>
    [ 0x86c2#16, 0x428c#16, 0x0691#16, 0x847e#16, 0x4290#16, 0x88b2#16, 0x0691#16, 0x15f1#16,
      0xfde5#16, 0x428c#16, 0x0691#16, 0x4501#16, 0x4290#16, 0xc110#16, 0x0691#16, 0x0511#16,
      0x15f1#16, 0xf9fd#16, 0x6621#16, 0x8db2#16, 0x867a#16, 0x6641#16, 0x8e32#16, 0x857e#16,
      0x8d01#16, 0x0001#16, 0x0067#16, 0x0000#16 ]
  | .hetFifo, 1 | .hetExtDma, 1 | .hetExtDmaX31, 1 =>
    [ 0x85c6#16, 0x8646#16, 0x8932#16, 0x15f1#16, 0xfded#16, 0x85c6#16, 0x4501#16, 0x8646#16,
      0xc110#16, 0x0511#16, 0x15f1#16, 0xfde5#16, 0x6611#16, 0x8db2#16, 0x867a#16, 0x6621#16,
      0x8e32#16, 0x6641#16, 0x8db2#16, 0x867a#16, 0x0067#16, 0x0000#16 ]
  | .hetFifo, 2 | .hetExtDma, 2 | .hetExtDmaX31, 2 =>
    [ 0x85ca#16, 0x864a#16, 0x89b2#16, 0x15f1#16, 0xfded#16, 0x85ca#16, 0x4501#16, 0x864a#16,
      0xc110#16, 0x0511#16, 0x15f1#16, 0xfde5#16, 0x6609#16, 0x8db2#16, 0x867a#16, 0x6611#16,
      0x8e32#16, 0x6641#16, 0x8db2#16, 0x867a#16, 0x0067#16, 0x0000#16 ]
  | .hetFifo, 3 | .hetExtDma, 3 | .hetExtDmaX31, 3 =>
    [ 0x85ce#16, 0x4501#16, 0x864e#16, 0xc110#16, 0x0511#16, 0x15f1#16, 0xfde5#16, 0x6609#16,
      0x8e32#16, 0x6641#16, 0x8db2#16, 0x867a#16, 0x0067#16, 0x0000#16 ]
  | .spmdFifo, 0 =>
    [ 0x85c2#16, 0x88ae#16, 0x4501#16, 0x8642#16, 0x88b2#16, 0xc110#16, 0x0511#16, 0x15f1#16,
      0xf9fd#16, 0x6621#16, 0x8db2#16, 0x867a#16, 0x0067#16, 0x0000#16 ]
  | .spmdFifo, 1 =>
    [ 0x85c6#16, 0x892e#16, 0x4501#16, 0x8646#16, 0x8932#16, 0xc110#16, 0x0511#16, 0x15f1#16,
      0xf9fd#16, 0x6621#16, 0x8db2#16, 0x867a#16, 0x0067#16, 0x0000#16 ]
  | .spmdFifo, 2 =>
    [ 0x85ca#16, 0x89ae#16, 0x4501#16, 0x864a#16, 0x89b2#16, 0xc110#16, 0x0511#16, 0x15f1#16,
      0xf9fd#16, 0x6621#16, 0x8db2#16, 0x867a#16, 0x0067#16, 0x0000#16 ]
  | .spmdFifo, 3 =>
    [ 0x85ce#16, 0x4501#16, 0x864e#16, 0xc110#16, 0x0511#16, 0x15f1#16, 0xfde5#16, 0x6621#16,
      0x8e32#16, 0x0001#16, 0x0067#16, 0x0000#16 ]
  | .spmdExtDma, 0 =>
    [ 0x86c2#16, 0x428c#16, 0x0691#16, 0x88ae#16, 0x4501#16, 0x4290#16, 0x88b2#16, 0xc110#16,
      0x42d0#16, 0x88b2#16, 0xc150#16, 0x4690#16, 0x88b2#16, 0xc510#16, 0x46d0#16, 0x88b2#16,
      0xc550#16, 0x06c1#16, 0x0541#16, 0x15c1#16, 0xf1ed#16, 0x6621#16, 0x8db2#16, 0x867a#16,
      0x0067#16, 0x0000#16 ]
  | .spmdExtDmaX31, 0 =>
    [ 0x86c2#16, 0x428c#16, 0x0691#16, 0x847e#16, 0x88ae#16, 0x4501#16, 0x4290#16, 0x88b2#16,
      0xc110#16, 0x42d0#16, 0x88b2#16, 0xc150#16, 0x4690#16, 0x88b2#16, 0xc510#16, 0x46d0#16,
      0x88b2#16, 0xc550#16, 0x06c1#16, 0x0541#16, 0x15c1#16, 0xf1ed#16, 0x6621#16, 0x8db2#16,
      0x867a#16, 0x857e#16, 0x8d01#16, 0x0001#16, 0x0067#16, 0x0000#16 ]
  | .spmdExtDma, 1 | .spmdExtDmaX31, 1 =>
    [ 0x85c6#16, 0x892e#16, 0x4501#16, 0x8646#16, 0x8932#16, 0xc110#16, 0x8646#16, 0x8932#16,
      0xc150#16, 0x8646#16, 0x8932#16, 0xc510#16, 0x8646#16, 0x8932#16, 0xc550#16, 0x0541#16,
      0x15c1#16, 0xf1f5#16, 0x6621#16, 0x8db2#16, 0x867a#16, 0x0001#16, 0x0067#16, 0x0000#16 ]
  | .spmdExtDma, 2 | .spmdExtDmaX31, 2 =>
    [ 0x85ca#16, 0x89ae#16, 0x4501#16, 0x864a#16, 0x89b2#16, 0xc110#16, 0x864a#16, 0x89b2#16,
      0xc150#16, 0x864a#16, 0x89b2#16, 0xc510#16, 0x864a#16, 0x89b2#16, 0xc550#16, 0x0541#16,
      0x15c1#16, 0xf1f5#16, 0x6621#16, 0x8db2#16, 0x867a#16, 0x0001#16, 0x0067#16, 0x0000#16 ]
  | .spmdExtDma, 3 | .spmdExtDmaX31, 3 =>
    [ 0x85ce#16, 0x4501#16, 0x864e#16, 0xc110#16, 0x864e#16, 0xc150#16, 0x864e#16, 0xc510#16,
      0x864e#16, 0xc550#16, 0x0541#16, 0x15c1#16, 0xf5f5#16, 0x6621#16, 0x8e32#16, 0x0001#16,
      0x0067#16, 0x0000#16 ]

/-- All 6 families enumerate every binary in `allMlKemHybridSwitchProtoImages` (`24/24`). -/
def allMicroStubFamilies : List MicroStubFamily :=
  [.hetFifo, .hetExtDma, .hetExtDmaX31, .spmdFifo, .spmdExtDma, .spmdExtDmaX31]

private theorem fin4_cases (c : CoreId) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr (.inl rfl))
  | 3, _ => exact .inr (.inr (.inr rfl))

/-- Exact region-level structural certificate: every single one of the 24 concrete `micro_stub*`
images in `ImageDataMlKem` consists strictly of `[trampoline at 0x0000, zero-gap up to stubBase,
exact microStubBodyHws at stubBase]` with empty `.rodata`! -/
theorem microStub_exact_layout (fam : MicroStubFamily) (cid : CoreId) :
    let img := microStubImg fam cid
    let base := microStubBase fam cid
    let w := microStubTrampWord fam cid
    img.rodataChunks = [] ∧
    img.textRegions =
      [ .exec [[w.extractLsb' 0 16, w.extractLsb' 16 16]],
        .haltTrap ((base - 4) / 2),
        .exec [microStubBodyHws fam cid] ] := by
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> cases fam <;> decide

/-- All 24 concrete binaries in `allMlKemHybridSwitchProtoImages` are covered by `microStubImg`. -/
theorem all_24_microStub_binaries_covered :
    allMlKemHybridSwitchProtoImages.length = 24 ∧
    (allMicroStubFamilies.flatMap fun f =>
      ([0, 1, 2, 3] : List CoreId).map (microStubImg f)) =
      allMlKemHybridSwitchProtoImages := by
  decide

/-! ## 2. Local IMEM Stub Framing & Generic 1-Step `CoreIoExec` Rules (RV32C + Self-DMA + BDMA) -/

/-- The stub body of `(fam, cid)` resides intact in core `cid`'s upper local IMEM
`[microStubBase fam cid / 4 .. microStubEnd / 4)`. -/
def StubBodyLoaded (fam : MicroStubFamily) (cid : CoreId) (im : Imem) : Prop :=
  let baseW := microStubBase fam cid / 4
  let ws := packHalfwordsToWords32 (microStubBodyHws fam cid)
  ∀ k (hk : k < ws.length), im.readWord (BitVec.ofNat 10 (baseW + k)) = ws[k]'hk

/-- Both the `0x0000` trampoline word `j _micro_stub` and the upper stub body are loaded in `im`. -/
def StubEntryLoaded (fam : MicroStubFamily) (cid : CoreId) (im : Imem) : Prop :=
  im.readWord 0#10 = microStubTrampWord fam cid ∧ StubBodyLoaded fam cid im

/-- Writing any Phase-2 word below `microStubBase fam cid / 4` preserves `StubBodyLoaded`. -/
theorem stubBodyLoaded_writeWord_below {fam : MicroStubFamily} {cid : CoreId} {im : Imem}
    (h : StubBodyLoaded fam cid im) {widx : Nat} (hlt : widx < microStubBase fam cid / 4)
    (v : BitVec 32) :
    StubBodyLoaded fam cid (im.writeWord (BitVec.ofNat 10 widx) v) := by
  intro k hk
  have hlt1024 : microStubBase fam cid / 4 + k < 1024 := by
    have hb : microStubBase fam cid / 4 +
        (packHalfwordsToWords32 (microStubBodyHws fam cid)).length ≤ 1024 := by
      rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> cases fam <;> decide
    omega
  have hne : BitVec.ofNat 10 widx ≠ BitVec.ofNat 10 (microStubBase fam cid / 4 + k) := by
    intro heq
    have hn := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at hn
    omega
  rw [WordMem.readWord_writeWord_ne _ hne v]
  exact h k hk

/-- Helper: reading an aligned local IMEM word at byte address `4 * idx` (`idx < 1024`). -/
private theorem bioReadWord32_local (cid : CoreId) (sh : BioSharedState) (idx : Nat)
    (hidx : idx < 1024) :
    bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx)) =
      (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) := by
  have htop : ((BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  have h1 : ((BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 2 10) = BitVec.ofNat 10 idx := by
    wnf_omega
  unfold bioReadWord32 routeAddr
  dsimp only
  rw [htop]
  simp only [beq_self_eq_true, ↓reduceIte, h1]

/-- Fetch a 16-bit RV32C instruction halfword at even local address `2 * hidx` (`hidx < 2048`)
directly from core `cid`'s local IMEM word `hidx / 2`. -/
private theorem bioFetchHalf_local (cid : CoreId) (sh : BioSharedState) (hidx : Nat)
    (hh : hidx < 2048) :
    bioFetchHalf cid sh (BitVec.ofNat 32 (2 * hidx)) =
      let w := (sh.imems.get cid).readWord (BitVec.ofNat 10 (hidx / 2))
      if hidx % 2 == 1 then w.extractLsb' 16 16 else w.extractLsb' 0 16 := by
  have hwEq : bioReadWord32 cid sh (BitVec.ofNat 32 (2 * hidx)) =
      (sh.imems.get cid).readWord (BitVec.ofNat 10 (hidx / 2)) := by
    rw [← bioReadWord32_local cid sh (hidx / 2) (by omega)]
    unfold bioReadWord32 routeAddr
    rw [show BitVec.ofNat 32 (2 * hidx) &&& ~~~3#32 =
      BitVec.ofNat 32 (4 * (hidx / 2)) &&& ~~~3#32 by wnf_omega]
  have hb1 : (BitVec.ofNat 32 (2 * hidx)).getLsbD 1 = (hidx % 2 == 1) := by
    have hlt32 : 2 * hidx < 2 ^ 32 := by omega
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32,
      Nat.testBit_eq_decide_div_mod_eq]
    by_cases hodd : hidx % 2 = 1 <;> simp [hodd] <;> omega
  unfold bioFetchHalf bioReadHalf
  rw [hwEq, hb1]

/-- Fetch an aligned 32-bit instruction word at `4 * idx` (`idx < 1024`). -/
private theorem bioFetch32_local (cid : CoreId) (sh : BioSharedState) (idx : Nat)
    (hidx : idx < 1024) :
    let w := (sh.imems.get cid).readWord (BitVec.ofNat 10 idx)
    bioFetchHalf cid sh (BitVec.ofNat 32 (4 * idx)) = w.extractLsb' 0 16 ∧
    bioFetchWord32 cid sh (BitVec.ofNat 32 (4 * idx)) = w := by
  have hw0 := bioReadWord32_local cid sh idx hidx
  have hw2 : bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx) + 2#32) =
      (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) := by
    rw [← hw0]
    unfold bioReadWord32 routeAddr
    rw [show (BitVec.ofNat 32 (4 * idx) + 2#32) &&& ~~~3#32 =
      BitVec.ofNat 32 (4 * idx) &&& ~~~3#32 by wnf_omega]
  have hb0 : (BitVec.ofNat 32 (4 * idx)).getLsbD 1 = false := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_false_iff_not]
    omega
  have hb2 : (BitVec.ofNat 32 (4 * idx) + 2#32).getLsbD 1 = true := by
    simp only [BitVec.getLsbD, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Nat.reducePow]
    omega
  dsimp only
  refine ⟨?_, ?_⟩
  · unfold bioFetchHalf bioReadHalf
    rw [hw0, hb0]
    rfl
  · unfold bioFetchWord32 bioReadHalf
    rw [hw0, hw2, hb0, hb2]
    dsimp only
    generalize (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) = w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append]
    split <;> simp_all <;> omega

/-- Compressed 16-bit decode ignores `full32` whenever `lo16[1:0] ≠ 3#2`. -/
private theorem bioDecode_rvc_eq (lo16 : BitVec 16) (full32 : BitVec 32)
    (hc : lo16.extractLsb' 0 2 ≠ 3#2) :
    bioDecode lo16 full32 = bioDecode lo16 0#32 := by
  have hne : (lo16.extractLsb' 0 2 == 3#2) = false := beq_false_of_ne hc
  unfold bioDecode
  simp [hne]

/-- Clean `NoGpioAccess` predicate directly on a decoded BIO instruction `d`. -/
private def decodedNoGpio (d : DecodedBioInstr) : Bool :=
  decide (d.raddr1 ≠ .x21) && decide (d.raddr2 ≠ .x21) &&
  match d.rd with
  | none => true
  | some rd =>
    decide (rd ≠ .x21) && decide (rd ≠ .x22) && decide (rd ≠ .x23) &&
    decide (rd ≠ .x24) && decide (rd ≠ .x25)

private theorem noGpioAccess_of_decoded {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hng : decodedNoGpio d = true) : NoGpioAccess cid c sh := by
  unfold NoGpioAccess
  simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec]
  unfold decodedNoGpio at hng
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hng
  refine ⟨Or.inl ⟨hng.1.1, hng.1.2⟩, ?_⟩
  cases hrd : d.rd with
  | none => trivial
  | some rd =>
    have h2 := hng.2
    rw [hrd] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact ⟨h2.1.1.1.1, h2.1.1.1.2, h2.1.1.2, h2.1.2, h2.2⟩

private theorem reg_beq_false_of_ne {r₁ r₂ : Reg} (h : r₁ ≠ r₂) : (r₁ == r₂) = false := by
  cases r₁ <;> cases r₂ <;> first | rfl | exact absurd rfl h

private theorem reg_lt16_fifoBit (r : Reg) (hr : r.toNat < 16) :
    fifoMaskOfReg r = 0#4 := by
  cases r with
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
  | _ => exact absurd hr (by decide)

private theorem reg_lt16_ne_x30 (r : Reg) (hr : r.toNat < 16) :
    (some r == some Reg.x30) = false := by
  cases r with
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
  | _ => exact absurd hr (by decide)

private theorem reg_lt16_checkWrite (sh : BioSharedState) (e : BioCoreEnv) (r : Reg)
    (hr : r.toNat < 16) : checkWriteBlock sh e r = none := by
  cases r with
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
  | _ => exact absurd hr (by decide)

private theorem reg_lt16_applyDeviceWrite (c : BioCoreState) (sh : BioSharedState) (r : Reg)
    (hr0 : r ≠ .x0) (hr16 : r.toNat < 16) (w : BitVec 32) :
    applyDeviceWrite c sh r w = ({ c with regs := c.regs.set r w }, sh) := by
  cases r with
  | x0 => exact absurd rfl hr0
  | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
    simp [applyDeviceWrite, BioRegs.set]
  | _ => exact absurd hr16 (by decide)

private theorem pc_jal_roundtrip (pc : BitVec 32) (imm : Int64) :
    BitVec.setWidth 32
      (Int64.ofBitVec (BitVec.setWidth 64
        (BitVec.setWidth 32 ((BitVec.setWidth 64 pc &&& 4294967294#64) + imm.toBitVec))) &&&
        4294967294).toBitVec &&& ~~~1#32 =
    ((pc &&& ~~~1#32) + imm.toBitVec.setWidth 32) &&& ~~~1#32 := by
  rw [Int64.toBitVec_and, Int64.toBitVec_ofBitVec]
  wnf_bv

private theorem pc_next_roundtrip (pc : BitVec 32) (sz : Nat) :
    BitVec.setWidth 32
      (Int64.ofBitVec (BitVec.setWidth 64 ((pc &&& 4294967294#32) + BitVec.ofNat 32 sz)) &&&
        4294967294).toBitVec &&& ~~~1#32 =
    ((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
  rw [Int64.toBitVec_and, Int64.toBitVec_ofBitVec]
  wnf_bv

private theorem pc_next_back (pc : BitVec 32) (sz : Nat) :
    (Int64.ofBitVec
      ((((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32
      &&& ~~~1#32 =
    ((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
  wnf_omega

private theorem pc_jal_back (pc : BitVec 32) (imm : Int64) :
    BitVec.setWidth 32
      (Int64.ofBitVec (BitVec.zeroExtend 64
        (BitVec.setWidth 32
          (Int64.ofBitVec (BitVec.zeroExtend 64 (pc &&& ~~~1#32)) + imm).toBitVec
          &&& ~~~1#32))).toBitVec &&& ~~~1#32 =
    ((pc &&& ~~~1#32) + imm.toBitVec.setWidth 32) &&& ~~~1#32 := by
  rw [Int64.toBitVec_ofBitVec, Int64.toBitVec_add, Int64.toBitVec_ofBitVec]
  wnf_bv

private theorem checkArchReadBlock_none_of {c : BioCoreState} {sh : BioSharedState} {op : Operation}
    (hfm : archFifoRdMask op = 0#4) (hev : archEventRd op = false) :
    checkArchReadBlock c sh op = none := by
  unfold checkArchReadBlock
  rw [hfm, hev]
  rfl

private theorem popMaskedFifos_of_zero {sh : BioSharedState} {op : Operation}
    (hfm : archFifoRdMask op = 0#4) : popMaskedFifos sh (archFifoRdMask op) = sh := by
  rw [hfm]
  cases sh
  rfl

/-- Pure local-register / control-flow 1-step `CoreIoExec` helper for any RV32E instruction with
zero memory/FIFO/event/GPIO side effects (covers `j`, `jalr`, `c.li`, `c.addi`, `c.lui`, `c.sub`,
`c.nop`, `c.bnez` in one shared proof!). -/
private theorem coreIoExec_pureRv32e_noMem {cid : CoreId} {c c' : BioCoreState}
    {sh : BioSharedState} {d : DecodedBioInstr} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio d = true)
    (hstep : ∀ e : BioCoreEnv, stepCoreCleanOp cid c sh e d.instr.op d.size = (c', sh, .stepped)) :
    CoreIoExec cid c sh [clk] c' sh [] [c.pc] := by
  have hsc : ∀ e : BioCoreEnv, stepCore cid c sh e = (c', sh, .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hstep e]
  exact CoreIoExec.single (by
      rw [hsc]
      exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by
        rw [hsc]
        intro h
        cases h)
      (by
        rw [hsc]
        intro h
        cases h))
    (bioCoreGpioIrrel_of_noGpioAccess (noGpioAccess_of_decoded hnt hnp hdec hng))
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

private theorem mem_loadInt_empty_none (addr : BitVec 32) :
    Mem.loadInt (∅ : Mem 32) addr 4 = none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def, List.range_succ_eq_map]
  simp [Std.ExtHashMap.get?_eq_getElem?]

private theorem evalBioEffects_require_read (cid : CoreId) (shared : BioSharedState)
    (addr bytes : BitVec 32) (ok : Unit → Kraken.RISCV.Effects 32) :
    evalBioEffects cid shared (Kraken.require_access .require_read_access addr bytes ok) =
      evalBioEffects cid shared (ok ()) := by
  dsimp only [Kraken.require_access]; split <;> rfl

private theorem evalBioEffects_require_write (cid : CoreId) (shared : BioSharedState)
    (addr bytes : BitVec 32) (ok : Unit → Kraken.RISCV.Effects 32) :
    evalBioEffects cid shared (Kraken.require_access .require_write_access addr bytes ok) =
      evalBioEffects cid shared (ok ()) := by
  dsimp only [Kraken.require_access]; split <;> rfl

/-- Generic 1-step `CoreIoExec` for local `SW rs2, imm(rs1)` storing 32-bit word into core
`cid`'s local IMEM at `widx < 1024`, framing every other core's IMEM, FIFOs, events, and GPIO. -/
private theorem coreIoExec_sw_local {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs1 rs2 : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio d = true)
    (hop : d.instr.op = .SW rs2 ⟨rs1, imm⟩)
    (hrs1 : rs1.toNat < 16) (hrs2 : rs2.toNat < 16)
    (haddr : let a := c.regs.get rs1 + imm.toBitVec.setWidth 32
      a.toNat % 4 = 0 ∧ a.toNat < 0x1000) :
    let a := c.regs.get rs1 + imm.toBitVec.setWidth 32
    let widx := BitVec.ofNat 10 (a.toNat / 4)
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let sh' := { sh with
      imems := sh.imems.set cid ((sh.imems.get cid).writeWord widx (c.regs.get rs2)) }
    CoreIoExec cid c sh [clk] { c with pc := nextPc } sh' [] [c.pc] := by
  intro a widx nextPc sh'
  have haAl : isAligned .W32 a = true := by
    rw [isAligned_iff_mod]
    exact haddr.1
  have hroute : routeAddr sh.filter a = .localRam widx := by
    have htop : ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by
      have := haddr.2
      wnf_omega
    have hidx : ((a &&& ~~~3#32).extractLsb' 2 10) = widx := by
      have := haddr.1
      have := haddr.2
      dsimp only [widx]
      wnf_omega
    unfold routeAddr
    dsimp only
    rw [htop]
    simp only [beq_self_eq_true, ↓reduceIte, hidx]
  have hwm : bioWriteMasked cid sh a (c.regs.get rs2) 0b1111#4 = sh' := by
    have hmerge : ∀ old v : BitVec 32, mergeWordMask old v 0b1111#4 = v := fun old v => by
      unfold mergeWordMask
      simp only [show (0b1111#4 : BitVec 4).getLsbD 0 = true by decide,
        show (0b1111#4 : BitVec 4).getLsbD 1 = true by decide,
        show (0b1111#4 : BitVec 4).getLsbD 2 = true by decide,
        show (0b1111#4 : BitVec 4).getLsbD 3 = true by decide, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      by_cases h8 : i < 8
      · simp [h8, show i < 16 by omega, show i < 24 by omega]
      · by_cases h16 : i < 16
        · simp [h8, h16, show i < 24 by omega, show i - 8 < 8 by omega,
            show 8 + (i - 8) = i by omega]
        · by_cases h24 : i < 24
          · simp [h16, h24, show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega]
          · simp [h24, show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]
    unfold bioWriteMasked
    rw [hroute]
    simp [WordMem.writeMasked, hmerge, sh']
  have hstep : ∀ e : BioCoreEnv,
      stepCore cid c sh e = ({ c with pc := nextPc }, sh', .stepped) := fun e => by
    rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, hop]
    have hfm : archFifoRdMask (.SW rs2 ⟨rs1, imm⟩) = 0#4 := by
      unfold archFifoRdMask opSrcRegs
      dsimp only
      rw [reg_lt16_fifoBit rs1 hrs1, reg_lt16_fifoBit rs2 hrs2]
      rfl
    have hev : archEventRd (.SW rs2 ⟨rs1, imm⟩) = false := by
      unfold archEventRd opSrcRegs
      dsimp only
      rw [reg_lt16_ne_x30 rs1 hrs1, reg_lt16_ne_x30 rs2 hrs2]
      rfl
    have hr1 : (archEvalRegs cid c sh e (.SW rs2 ⟨rs1, imm⟩)).get rs1 = c.regs.get rs1 := by
      have h1 : ¬ rs1.toNat ≥ 16 := by omega
      have h2 : ¬ rs2.toNat ≥ 16 := by omega
      simp [archEvalRegs, opSrcRegs, h1, h2, BioRegs.toRegFile_get_lt16 _ hrs1]
    have hr2 : (archEvalRegs cid c sh e (.SW rs2 ⟨rs1, imm⟩)).get rs2 = c.regs.get rs2 := by
      have h1 : ¬ rs1.toNat ≥ 16 := by omega
      have h2 : ¬ rs2.toNat ≥ 16 := by omega
      simp [archEvalRegs, opSrcRegs, h1, h2, BioRegs.toRegFile_get_lt16 _ hrs2]
    letI : Kraken.Labels := ⟨fun _ => none⟩
    have hme : MemExpr.eval ⟨rs1, imm⟩ (archEvalRegs cid c sh e (.SW rs2 ⟨rs1, imm⟩))
        ⟨Int64.ofBitVec ((c.pc &&& ~~~1#32).zeroExtend 64),
         Int64.ofBitVec (nextPc.zeroExtend 64)⟩ = a := by
      unfold MemExpr.eval
      rw [hr1]
      rfl
    unfold stepCoreCleanOp
    rw [checkArchReadBlock_none_of hfm hev, popMaskedFifos_of_zero hfm]
    dsimp only [execBioDatapathOp, Operation.interp, MachineData.store, Config.bits, Xlen.bits,
      MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg, isFenceOp]
    rw [hme, hr2, haAl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalBioEffects_require_write,
      mem_loadInt_empty_none, evalBioEffects,
      show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
      bioWriteWord32, hwm, pc_next_back, BitVec.setWidth_eq]
    rfl
  exact CoreIoExec.single (by
      rw [hstep]
      exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by
        rw [hstep]
        intro h
        cases h)
      (by
        rw [hstep]
        intro h
        cases h))
    (bioCoreGpioIrrel_of_noGpioAccess (noGpioAccess_of_decoded hnt hnp hdec hng))
    (sharedCommStateEq_refl _) rfl (fun o ho => Vec4.get_set_of_ne _ ho.symm _)

/-- Generic 1-step `CoreIoExec` for external BDMA `LW rd, imm(rs1)` (`USE_EXT_DMA`) reading
`sh.extMem.readWord ((c.regs.get rs1 + imm).extractLsb' 2 30)` when routed to `.bdmaMem`. -/
private theorem coreIoExec_lw_ext {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd rs1 : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio d = true)
    (hop : d.instr.op = .LW rd ⟨rs1, imm⟩)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs1 : rs1.toNat < 16)
    (haddr : let a := c.regs.get rs1 + imm.toBitVec.setWidth 32
      a.toNat % 4 = 0 ∧ routeAddr sh.filter a = .bdmaMem a false) :
    let a := c.regs.get rs1 + imm.toBitVec.setWidth 32
    let v := sh.extMem.readWord (a.extractLsb' 2 30)
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v } sh [] [c.pc] := by
  intro a v nextPc
  refine coreIoExec_pureRv32e_noMem clk hnt hnp hdec hwf hng fun e => ?_
  have haAl : isAligned .W32 a = true := by
    rw [isAligned_iff_mod]
    exact haddr.1
  have hfm : archFifoRdMask (.LW rd ⟨rs1, imm⟩) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    dsimp only
    rw [reg_lt16_fifoBit rs1 hrs1]
    rfl
  have hev : archEventRd (.LW rd ⟨rs1, imm⟩) = false := by
    unfold archEventRd opSrcRegs
    dsimp only
    rw [reg_lt16_ne_x30 rs1 hrs1]
    rfl
  have hr1 : (archEvalRegs cid c sh e (.LW rd ⟨rs1, imm⟩)).get rs1 = c.regs.get rs1 := by
    have h1 : ¬ rs1.toNat ≥ 16 := by omega
    simp [archEvalRegs, opSrcRegs, h1, BioRegs.toRegFile_get_lt16 _ hrs1]
  letI : Kraken.Labels := ⟨fun _ => none⟩
  have hme : MemExpr.eval ⟨rs1, imm⟩ (archEvalRegs cid c sh e (.LW rd ⟨rs1, imm⟩))
      ⟨Int64.ofBitVec ((c.pc &&& ~~~1#32).zeroExtend 64),
       Int64.ofBitVec (nextPc.zeroExtend 64)⟩ = a := by
    unfold MemExpr.eval
    rw [hr1]
    rfl
  have hrdNe0 : (rd == .x0) = false := reg_beq_false_of_ne hrd0
  have hcw := reg_lt16_checkWrite sh e rd hrd16
  have hdw := reg_lt16_applyDeviceWrite c sh rd hrd0 hrd16
  have hse : v.signExtend 32 = v := BitVec.signExtend_eq _
  rw [hop]
  unfold stepCoreCleanOp
  rw [checkArchReadBlock_none_of hfm hev, popMaskedFifos_of_zero hfm]
  dsimp only [execBioDatapathOp, Operation.interp, MachineData.load, Config.bits, Xlen.bits,
    MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg, isFenceOp]
  rw [hme, haAl, hrdNe0]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalBioEffects_require_read,
    mem_loadInt_empty_none, evalBioEffects,
    show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
    bioReadWord32, MachineData.setReg, RegFile.get_set_same _ hrd0, Option.map, hcw, hdw,
    pc_next_back, BitVec.setWidth_eq]
  rw [haddr.2, hse]

/-- Pure 1-step `CoreIoExec` for `JAL .x0 (.int64 imm)` (trampoline `j _micro_stub`). -/
private theorem coreIoExec_jal_x0 {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio d = true)
    (hop : d.instr.op = .JAL .x0 (.int64 imm)) :
    let target := ((c.pc &&& ~~~1#32) + imm.toBitVec.setWidth 32) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := target } sh [] [c.pc] := by
  refine coreIoExec_pureRv32e_noMem clk hnt hnp hdec hwf hng fun e => ?_
  rw [hop]
  unfold stepCoreCleanOp
  rw [checkArchReadBlock_none_of (by rfl) (by rfl), popMaskedFifos_of_zero (by rfl)]
  dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.evalBranchTarget, evalBioEffects,
    Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
  simp only [show (Reg.x0 == Reg.x0) = true from rfl, ↓reduceIte, pc_jal_back]

/-- Pure 1-step `CoreIoExec` for `JALR .x0 .x0 (.int64 0)` (jumps cleanly to `pc := 0#32`). -/
private theorem coreIoExec_jalr_zero {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio d = true)
    (hop : d.instr.op = .JALR .x0 .x0 (.int64 0)) :
    CoreIoExec cid c sh [clk] { c with pc := 0#32 } sh [] [c.pc] := by
  refine coreIoExec_pureRv32e_noMem clk hnt hnp hdec hwf hng fun e => ?_
  rw [hop]
  unfold stepCoreCleanOp
  rw [checkArchReadBlock_none_of (by rfl) (by rfl), popMaskedFifos_of_zero (by rfl)]
  dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.interp!, evalBioEffects,
    Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
  simp only [show (archEvalRegs cid c sh e (.JALR .x0 .x0 (.int64 0))).get .x0 = 0#32 from rfl,
    show (Reg.x0 == Reg.x0) = true from rfl, ↓reduceIte]
  rfl

/-- Pure 1-step `CoreIoExec` for `ADDI rd rs (.int64 imm)` (`rd, rs < 16`, handles `c.li`,
`c.addi`, `c.nop`). -/
private theorem coreIoExec_addi_lt16 {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd rs : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio d = true)
    (hop : d.instr.op = .ADDI rd rs (.int64 imm))
    (hrd16 : rd.toNat < 16) (hrs16 : rs.toNat < 16) :
    let v := c.regs.get rs + imm.toBitVec.setWidth 32
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v } sh [] [c.pc] := by
  refine coreIoExec_pureRv32e_noMem clk hnt hnp hdec hwf hng fun e => ?_
  have hr : (archEvalRegs cid c sh e (.ADDI rd rs (.int64 imm))).get rs = c.regs.get rs := by
    have h1 : ¬ rs.toNat ≥ 16 := by omega
    simp [archEvalRegs, opSrcRegs, h1, BioRegs.toRegFile_get_lt16 _ hrs16]
  have hfm : archFifoRdMask (.ADDI rd rs (.int64 imm)) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    dsimp only
    rw [reg_lt16_fifoBit rs hrs16]
    rfl
  have hev : archEventRd (.ADDI rd rs (.int64 imm)) = false := by
    unfold archEventRd opSrcRegs
    dsimp only
    rw [reg_lt16_ne_x30 rs hrs16]
    rfl
  rw [hop]
  unfold stepCoreCleanOp
  rw [checkArchReadBlock_none_of hfm hev, popMaskedFifos_of_zero hfm]
  dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.interp!, evalBioEffects,
    Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
  rw [hr]
  by_cases h0 : rd = .x0
  · subst h0
    simp only [pc_next_back]
    rfl
  · have hne : (rd == .x0) = false := reg_beq_false_of_ne h0
    have hcw := reg_lt16_checkWrite sh e rd hrd16
    have hdw := reg_lt16_applyDeviceWrite c sh rd h0 hrd16
    simp only [hne, Bool.false_eq_true, ↓reduceIte, RegFile.get_set_same _ h0, Option.map,
      hcw, hdw, pc_next_back]

/-- Pure 1-step `CoreIoExec` for `LUI rd (.int64 imm)` (`rd ∈ x1..x15`, handles `c.lui`). -/
private theorem coreIoExec_lui_lt16 {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio d = true)
    (hop : d.instr.op = .LUI rd (.int64 imm))
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let v := imm.toBitVec.setWidth 32 <<< 12
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v } sh [] [c.pc] := by
  refine coreIoExec_pureRv32e_noMem clk hnt hnp hdec hwf hng fun e => ?_
  have hne : (rd == .x0) = false := reg_beq_false_of_ne hrd0
  have hcw := reg_lt16_checkWrite sh e rd hrd16
  have hdw := reg_lt16_applyDeviceWrite c sh rd hrd0 hrd16
  rw [hop]
  unfold stepCoreCleanOp
  rw [checkArchReadBlock_none_of (by rfl) (by rfl), popMaskedFifos_of_zero (by rfl)]
  dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.interp!, evalBioEffects,
    Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
  simp only [hne, Bool.false_eq_true, ↓reduceIte, RegFile.get_set_same _ hrd0, Option.map,
    hcw, hdw, pc_next_back, BitVec.signExtend_eq]

/-- Pure 1-step `CoreIoExec` for `SUB rd rs1 rs2` (`rd ∈ x1..x15`, `rs1, rs2 < 16`, `c.sub`). -/
private theorem coreIoExec_sub_lt16 {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd rs1 rs2 : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio d = true)
    (hop : d.instr.op = .SUB rd rs1 rs2)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs1 : rs1.toNat < 16) (hrs2 : rs2.toNat < 16) :
    let v := c.regs.get rs1 - c.regs.get rs2
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, regs := c.regs.set rd v } sh [] [c.pc] := by
  refine coreIoExec_pureRv32e_noMem clk hnt hnp hdec hwf hng fun e => ?_
  have hr1 : (archEvalRegs cid c sh e (.SUB rd rs1 rs2)).get rs1 = c.regs.get rs1 := by
    have h1 : ¬ rs1.toNat ≥ 16 := by omega
    have h2 : ¬ rs2.toNat ≥ 16 := by omega
    simp [archEvalRegs, opSrcRegs, h1, h2, BioRegs.toRegFile_get_lt16 _ hrs1]
  have hr2 : (archEvalRegs cid c sh e (.SUB rd rs1 rs2)).get rs2 = c.regs.get rs2 := by
    have h1 : ¬ rs1.toNat ≥ 16 := by omega
    have h2 : ¬ rs2.toNat ≥ 16 := by omega
    simp [archEvalRegs, opSrcRegs, h1, h2, BioRegs.toRegFile_get_lt16 _ hrs2]
  have hne : (rd == .x0) = false := reg_beq_false_of_ne hrd0
  have hcw := reg_lt16_checkWrite sh e rd hrd16
  have hdw := reg_lt16_applyDeviceWrite c sh rd hrd0 hrd16
  have hfm : archFifoRdMask (.SUB rd rs1 rs2) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    dsimp only
    rw [reg_lt16_fifoBit rs1 hrs1, reg_lt16_fifoBit rs2 hrs2]
    rfl
  have hev : archEventRd (.SUB rd rs1 rs2) = false := by
    unfold archEventRd opSrcRegs
    dsimp only
    rw [reg_lt16_ne_x30 rs1 hrs1, reg_lt16_ne_x30 rs2 hrs2]
    rfl
  rw [hop]
  unfold stepCoreCleanOp
  rw [checkArchReadBlock_none_of hfm hev, popMaskedFifos_of_zero hfm]
  dsimp only [execBioDatapathOp, Operation.interp, evalBioEffects,
    Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
  rw [hr1, hr2]
  simp only [hne, Bool.false_eq_true, ↓reduceIte, RegFile.get_set_same _ hrd0, Option.map,
    hcw, hdw, pc_next_back]

/-- Pure 1-step `CoreIoExec` for `BNE rs1 .x0 (.int64 imm)` (`c.bnez`, taken & fallthrough). -/
private theorem coreIoExec_bnez_lt16 {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs1 : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio d = true)
    (hop : d.instr.op = .BNE rs1 .x0 (.int64 imm))
    (hrs1 : rs1.toNat < 16) :
    let nextPc :=
      if c.regs.get rs1 ≠ 0#32 then
        ((c.pc &&& ~~~1#32) + imm.toBitVec.setWidth 32) &&& ~~~1#32
      else
        ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc } sh [] [c.pc] := by
  refine coreIoExec_pureRv32e_noMem clk hnt hnp hdec hwf hng fun e => ?_
  have hr1 : (archEvalRegs cid c sh e (.BNE rs1 .x0 (.int64 imm))).get rs1 = c.regs.get rs1 := by
    have h1 : ¬ rs1.toNat ≥ 16 := by omega
    simp [archEvalRegs, opSrcRegs, h1, BioRegs.toRegFile_get_lt16 _ hrs1]
  have hfm : archFifoRdMask (.BNE rs1 .x0 (.int64 imm)) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    dsimp only
    rw [reg_lt16_fifoBit rs1 hrs1]
    rfl
  have hev : archEventRd (.BNE rs1 .x0 (.int64 imm)) = false := by
    unfold archEventRd opSrcRegs
    dsimp only
    rw [reg_lt16_ne_x30 rs1 hrs1]
    rfl
  rw [hop]
  unfold stepCoreCleanOp
  rw [checkArchReadBlock_none_of hfm hev, popMaskedFifos_of_zero hfm]
  dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.evalBranchTarget, evalBioEffects,
    Config.bits, Xlen.bits, opArchRd, bioDestReg, isFenceOp]
  rw [hr1, show (archEvalRegs cid c sh e (.BNE rs1 .x0 (.int64 imm))).get .x0 = 0#32 from rfl]
  by_cases hnz : c.regs.get rs1 ≠ 0#32
  · have hb : (c.regs.get rs1 != 0#32) = true := bne_iff_ne.mpr hnz
    simp only [hb, ↓reduceIte, evalBioEffects, pc_jal_back, ite_eq_left hnz]
  · have hb : (c.regs.get rs1 != 0#32) = false := by
      simp [bne, Classical.not_not.mp hnz]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, evalBioEffects, pc_next_back, ite_eq_right hnz]

/-! ## 3. Self-DMA Store-and-Advance Kernel CT, Trampoline `CoreIoExec` & Overlay Framing -/

/-- Pure 6-byte RV32C self-DMA store-and-advance kernel (`c.sw a2, 0(a0); c.addi a0, 4;
c.addi a1, -4`) appearing verbatim across all FIFO-mode `micro_stub` binaries. -/
def subrMicroStubStoreStep : ByteArray :=
  ByteArray.mk #[0x10, 0xc1, 0x11, 0x05, 0xf1, 0x15]

/-- Public leakage trace of `subrMicroStubStoreStep` (3 compressed fetches + 1 aligned `SW`). -/
def microStubStoreStepLeak (ptr : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0#32 2, .store ptr .W32, .fetch 2#32 2, .fetch 4#32 2 ]

/-- Secret input tuple for `subrMicroStubStoreStep`. -/
abbrev MicroStubStoreSec := BitVec 32 × BitVec 32 × UInt32 × (Mem 32 → Prop) × MachineData 32

/-- **`ByteIsConstantTimeAt` (`CtProfile.bao1x`) for the RV32C Self-DMA Store-and-Advance Kernel:**
stores `w` at aligned `ptr`, advances `a0 := ptr + 4`, decrements `a1 := rem - 4`, and leaks
strictly `microStubStoreStepLeak ptr` (zero secret-dependent timing or branches)! -/
theorem subrMicroStubStoreStep_ct :
    ByteIsConstantTimeAt Config.rv32imc CtProfile.bao1x subrMicroStubStoreStep 0#32
      (fun _ : BitVec 32 => Int64.ofNat 6)
      (fun (ptr : BitVec 32) (sec : MicroStubStoreSec) =>
        let (rem, w, _, _, s) := sec
        ⟨{ s with regs := ((s.regs.set .a0 ptr).set .a1 rem).set .a2 w }, Int64.ofNat 0⟩)
      (fun ptr sec =>
        let (_, _, oldW, R, s) := sec
        isAligned .W32 ptr = true ∧ (s.dmem =⋆ Eq (oldW.At ptr) ⋆ R))
      (fun ptr sec ms' =>
        let (rem, w, _, R, _) := sec
        ms'.data.regs.get .a0 = ptr + 4#32 ∧
        ms'.data.regs.get .a1 = rem + BitVec.ofInt 32 (-4) ∧
        ms'.data.regs.get .a2 = w ∧
        (ms'.data.dmem =⋆ Eq ((UInt32.ofBitVec w).At ptr) ⋆ R)) := by
  refine ⟨microStubStoreStepLeak, ByteHasPubLeakAt.of_nil (fun _ => by decide)
    fun ptr ⟨rem, w, oldW, R, s⟩ ⟨hpal, hmem⟩ => ?_⟩
  dsimp only at hmem ⊢
  rcases s with ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩, dm, csrs⟩
  dsimp only at hmem
  kstep_bct ⟨.SW .a2 ⟨.a0, 0⟩⟩
  have hadd0 : ptr + (0 : Int64).toBitVec.setWidth 32 = ptr := BitVec.add_zero ptr
  rw [hadd0]
  refine store_all_u32_sep_cont (old := oldW) hmem hpal fun dm1 hdm1 => ?_
  kstep_bct_norm
  kstep_bct ⟨.ADDI .a0 .a0 4⟩
  kstep_bct ⟨.ADDI .a1 .a1 (.int64 (-4))⟩
  refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, ?_⟩, rfl⟩
  simpa [BitVec.setWidth_eq] using hdm1

/-- Exact trampoline `CoreIoExec` step across ALL **24** concrete `(fam, cid)` binaries:
from `pc = 0#32` with `StubEntryLoaded fam cid`, executing 1 cycle jumps cleanly (zero IO,
zero GPIO, identical `corePcTrace = [0#32]`) to `BitVec.ofNat 32 (microStubBase fam cid)`! -/
theorem microStub_trampoline_step (fam : MicroStubFamily) (cid : CoreId) (clk : BitVec 30)
    (c : BioCoreState) (sh : BioSharedState)
    (hpc : c.pc = 0#32) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hloaded : StubEntryLoaded fam cid (sh.imems.get cid)) :
    CoreIoExec cid c sh [clk] { c with pc := BitVec.ofNat 32 (microStubBase fam cid) } sh []
      [0#32] := by
  have h0 : c.pc &&& ~~~1#32 = BitVec.ofNat 32 (4 * 0) := by
    rw [hpc]
    rfl
  obtain ⟨hf16, hf32⟩ := bioFetch32_local cid sh 0 (by decide)
  rw [hloaded.1] at hf16 hf32
  have hdecAll : ∃ d : DecodedBioInstr,
      bioDecode ((microStubTrampWord fam cid).extractLsb' 0 16) (microStubTrampWord fam cid) =
        some d ∧
      bioWellFormedInstr d = true ∧ decodedNoGpio d = true ∧
      d.instr.op = .JAL .x0 (.int64 (Int64.ofNat (microStubBase fam cid))) := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> cases fam <;>
      exact ⟨_, rfl, by decide, by decide, rfl⟩
  obtain ⟨d, hdec0, hwf, hng, hop⟩ := hdecAll
  have hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
    rw [h0, hf16, hf32]
    exact hdec0
  have hstep := coreIoExec_jal_x0 clk hnt hnp hdec hwf hng hop
  have htarget : ((c.pc &&& ~~~1#32) +
      (Int64.ofNat (microStubBase fam cid)).toBitVec.setWidth 32) &&& ~~~1#32 =
      BitVec.ofNat 32 (microStubBase fam cid) := by
    rw [hpc]
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> cases fam <;> decide
  rw [htarget, hpc] at hstep
  exact hstep

/-- Loading ANY Phase-2 firmware payload `ws` with `ws.length ≤ microStubBase fam cid / 4` at
word `0#10` preserves `StubBodyLoaded fam cid` and every upper live-SRAM word `≥ stubBase / 4`! -/
theorem stubBodyLoaded_loadWords_below {fam : MicroStubFamily} {cid : CoreId} {im : Imem}
    (h : StubBodyLoaded fam cid im) {ws : List (BitVec 32)}
    (hfit : ws.length ≤ microStubBase fam cid / 4) :
    StubBodyLoaded fam cid (im.loadWords 0#10 ws) ∧
    (∀ k (hk : k < ws.length), (im.loadWords 0#10 ws).readWord (BitVec.ofNat 10 k) = ws[k]'hk) ∧
    (∀ widx : Nat, microStubBase fam cid / 4 ≤ widx → widx < 1024 →
      (im.loadWords 0#10 ws).readWord (BitVec.ofNat 10 widx) =
        im.readWord (BitVec.ofNat 10 widx)) := by
  have hbaseLe : microStubBase fam cid / 4 ≤ 1024 := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> cases fam <;> decide
  have hbodyEnd : microStubBase fam cid / 4 +
      (packHalfwordsToWords32 (microStubBodyHws fam cid)).length ≤ 1024 := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> cases fam <;> decide
  have hdisj : ∀ widx : Nat, microStubBase fam cid / 4 ≤ widx → widx < 1024 →
      ∀ k, k < ws.length → BitVec.ofNat 10 widx ≠ 0#10 + BitVec.ofNat 10 k := by
    intro widx hlo hhi k hk heq
    have hn := congrArg BitVec.toNat heq
    simp only [BitVec.zero_add, BitVec.toNat_ofNat] at hn
    omega
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun widx hlo hhi =>
    wordMem_readWord_loadWords_disjoint im 0#10 (BitVec.ofNat 10 widx) ws
      (hdisj widx hlo hhi)⟩
  · rw [wordMem_readWord_loadWords_disjoint im 0#10 _ ws (hdisj _ (by omega) (by omega))]
    exact h k hk
  · simpa only [BitVec.zero_add] using
      wordMem_readWord_loadWords_in im 0#10 ws (by omega) hk

/-! ## 4. End-to-End `KahnMultiCore.phase_overlay_compose` across ALL 24 `micro_stub*` Binaries -/

/-- All 4 cores carry their exact `micro_stub` bodies of family `fam` intact in upper IMEM. -/
def AllStubBodiesLoaded (fam : MicroStubFamily) (sys : BioSystem) : Prop :=
  ∀ cid : CoreId, StubBodyLoaded fam cid (sys.shared.imems.get cid)

/-- 4-core host/APB overlay loading `phase2 cid` at `0#10` into each core `cid ∈ 0..3`
while disabling/restarting cores `(mask2, rst2)`. -/
def microStub4CoreOverlayEvs (phase2 : CoreId → List (BitVec 32))
    (mask2 rst2 : BitVec 4) : List BioEvent :=
  [ .host (.setCoreCtrl 0#4 0#4),
    .host (.loadImem 0 0#10 (phase2 0)),
    .host (.loadImem 1 0#10 (phase2 1)),
    .host (.loadImem 2 0#10 (phase2 2)),
    .host (.loadImem 3 0#10 (phase2 3)),
    .host (.setCoreCtrl mask2 rst2) ]

/-- Executing `microStub4CoreOverlayEvs` installs every core's Phase-2 payload below
`microStubBase fam cid / 4` while preserving `AllStubBodiesLoaded fam` and every upper live-SRAM
word across ALL 4 cores and ALL 6 `micro_stub` families (**24/24** concrete binaries)! -/
theorem microStub4CoreOverlay_preserves_stubs_and_live (fam : MicroStubFamily) (sys : BioSystem)
    (phase2 : CoreId → List (BitVec 32)) (mask2 rst2 : BitVec 4)
    (hstubs : AllStubBodiesLoaded fam sys)
    (hfit : ∀ cid : CoreId, (phase2 cid).length ≤ microStubBase fam cid / 4) :
    let sys' := runTrace sys (microStub4CoreOverlayEvs phase2 mask2 rst2)
    BioSystemSteps (microStub4CoreOverlayEvs phase2 mask2 rst2) sys sys' ∧
    AllStubBodiesLoaded fam sys' ∧
    (∀ cid k (hk : k < (phase2 cid).length),
      (sys'.shared.imems.get cid).readWord (BitVec.ofNat 10 k) = (phase2 cid)[k]'hk) ∧
    (∀ cid widx, microStubBase fam cid / 4 ≤ widx → widx < 1024 →
      (sys'.shared.imems.get cid).readWord (BitVec.ofNat 10 widx) =
        (sys.shared.imems.get cid).readWord (BitVec.ofNat 10 widx)) ∧
    (∀ cid : CoreId, sys'.coreEnabled.get cid = mask2.getLsbD cid.val) := by
  dsimp only
  have hIm : ∀ cid : CoreId,
      (runTrace sys (microStub4CoreOverlayEvs phase2 mask2 rst2)).shared.imems.get cid =
        (sys.shared.imems.get cid).loadWords 0#10 (phase2 cid) := fun cid => by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;>
      simp [runTrace, microStub4CoreOverlayEvs, stepSystem, applyHostAction, Vec4.get, Vec4.set]
  refine ⟨bioSystemSteps_of_runTrace _ _, fun cid => ?_, fun cid k hk => ?_,
    fun cid widx hlo hhi => ?_, fun cid => ?_⟩
  · rw [hIm cid]
    exact (stubBodyLoaded_loadWords_below (hstubs cid) (hfit cid)).1
  · rw [hIm cid]
    exact (stubBodyLoaded_loadWords_below (hstubs cid) (hfit cid)).2.1 k hk
  · rw [hIm cid]
    exact (stubBodyLoaded_loadWords_below (hstubs cid) (hfit cid)).2.2 widx hlo hhi
  · rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl

/-- **End-to-End `KahnMultiCore.phase_overlay_compose` Headline across ALL 24 `micro_stub*`
Binaries (Zero Kraken TCB in Statement!):**
For EVERY `fam : MicroStubFamily` (`6 × 4 = 24` binaries in `allMlKemHybridSwitchProtoImages`),
composes Phase 1 → quiescent boundary with `AllStubBodiesLoaded fam` → disjoint 4-core overlay
installing `phase2` below `microStubBase fam cid` while preserving all 4 stub bodies and upper
live SRAM → Phase 2 into end-to-end `BioSystemSteps`, nested `Safely cryptoEnvStepTrans`, and
two-phase `FairTerminates`! -/
theorem microStub_all_24_phase_overlay_compose (fam : MicroStubFamily)
    {mask1 : BitVec 4} {LiveSram : BioSystem → Prop} {bio0 : BioSystem}
    {FinalPost : BioSystem → Prop}
    (phase2 : CoreId → List (BitVec 32)) (mask2 rst2 : BitVec 4)
    (hfit : ∀ cid : CoreId, (phase2 cid).length ≤ microStubBase fam cid / 4)
    (hLivePres : ∀ bio, AllStubBodiesLoaded fam bio → LiveSram bio →
      LiveSram (runTrace bio (microStub4CoreOverlayEvs phase2 mask2 rst2)))
    (Inv1 Done1 : BioSystem → Prop) (rank1 : BioSystem → Nat)
    (hInit1 : Inv1 bio0)
    (hStep1 : ∀ bio ev, Inv1 bio → IsCryptoEnvBioEvent ev →
      Inv1 (stepSystem bio ev).1 ∧ rank1 (stepSystem bio ev).1 ≤ rank1 bio)
    (hRz1 : ∀ bio, Inv1 bio → rank1 bio = 0 → Done1 bio)
    (hQuiesc : ∀ bio, Inv1 bio → Done1 bio →
      PhaseQuiescent mask1 (fun b => AllStubBodiesLoaded fam b ∧ LiveSram b) bio)
    (evs1 : List BioEvent) (hEvs1 : ∀ ev ∈ evs1, IsCryptoEnvBioEvent ev)
    (hExec1 : ∃ bio1, BioSystemSteps evs1 bio0 bio1 ∧ Done1 bio1)
    (hPhase2 : ∀ bio1, Done1 bio1 →
      PhaseQuiescent mask1 (fun b => AllStubBodiesLoaded fam b ∧ LiveSram b) bio1 →
      let bio2 := runTrace bio1 (microStub4CoreOverlayEvs phase2 mask2 rst2)
      AllStubBodiesLoaded fam bio2 → LiveSram bio2 →
      (∀ cid k (hk : k < (phase2 cid).length),
        (bio2.shared.imems.get cid).readWord (BitVec.ofNat 10 k) = (phase2 cid)[k]'hk) →
      ∃ (Inv2 Done2 : BioSystem → Prop) (rank2 : BioSystem → Nat),
        Inv2 bio2 ∧
        (∀ bio ev, Inv2 bio → IsCryptoEnvBioEvent ev →
          Inv2 (stepSystem bio ev).1 ∧ rank2 (stepSystem bio ev).1 ≤ rank2 bio) ∧
        (∀ bio, Inv2 bio → rank2 bio = 0 → Done2 bio) ∧
        (∀ bio, Inv2 bio → Done2 bio → FinalPost bio) ∧
        (∃ evs2 bioFinal, (∀ ev ∈ evs2, IsCryptoEnvBioEvent ev) ∧
          BioSystemSteps evs2 bio2 bioFinal ∧ Done2 bioFinal)) :
    let LiveData := fun b => AllStubBodiesLoaded fam b ∧ LiveSram b
    let ovEvs := microStub4CoreOverlayEvs phase2 mask2 rst2
    (∃ bio1 bio2 evs2 bioFinal,
      BioSystemSteps (evs1 ++ ovEvs ++ evs2) bio0 bioFinal ∧
      Done1 bio1 ∧ PhaseQuiescent mask1 LiveData bio1 ∧
      LiveData bio2 ∧ FinalPost bioFinal) ∧
    Safely cryptoEnvStepTrans
      (fun b1 => Done1 b1 ∧ PhaseQuiescent mask1 LiveData b1 ∧
        ∃ b2, BioSystemSteps ovEvs b1 b2 ∧ LiveData b2 ∧
          Safely cryptoEnvStepTrans FinalPost b2)
      bio0 ∧
    FairTerminates rank1 bio0 (fun b1 =>
      Done1 b1 ∧ PhaseQuiescent mask1 LiveData b1 ∧
      ∃ b2, BioSystemSteps ovEvs b1 b2 ∧ LiveData b2 ∧
        ∃ rank2 : BioSystem → Nat, FairTerminates rank2 b2 FinalPost) :=
  phase_overlay_compose
    { Inv1 := Inv1, Done1 := Done1, rank1 := rank1
      init1 := hInit1, step1 := hStep1, rank1_zero := hRz1, done1_quiescent := hQuiesc
      evs1 := evs1, evs1_crypto := hEvs1, exec1 := hExec1
      overlayEvs := microStub4CoreOverlayEvs phase2 mask2 rst2
      overlay_step := fun bio1 hD1 hQ1 => by
        obtain ⟨hStepsOv, hStubs2, hP2Loaded, _, _⟩ :=
          microStub4CoreOverlay_preserves_stubs_and_live fam bio1 phase2 mask2 rst2 hQ1.2.2.2.1 hfit
        have hLive2 := hLivePres bio1 hQ1.2.2.2.1 hQ1.2.2.2.2
        exact ⟨_, hStepsOv, ⟨hStubs2, hLive2⟩, hPhase2 bio1 hD1 hQ1 hStubs2 hLive2 hP2Loaded⟩ }

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem
