/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.ProtocolSpec

/-!
# Baochip-1x 4-BIO ML-DSA Session Parameters & Zero-Kraken Completion Predicates
(`BioCrypto.Pqc.MlDsa4Bio.SessionSpec`)

Pure zero-Kraken-TCB session configuration, FIFO feeders, SRAM write-window bounds, canonical
multi-core schedules, and architectural postconditions for ALL **76** Baochip-1x 4-BIO ML-DSA
binaries (`w6_shrink_4bio_det`, `w6_shrink_online_uncached`, `w7_xp_mldsa`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. Pure FIFO Feeders & SRAM Scratch Windows -/

/-- Feed a single host command word `w` into `fifo0` (used by broadcast and overlay families). -/
def feedFifo0 (w : BitVec 32) (bio : BioSystem) : BioSystem :=
  let fs := bio.shared.fifos
  { bio with shared := { bio.shared with fifos := fs.set 0 ((fs.get 0).push w) } }

/-- Feed a single host command word `w` into every private FIFO `fifo0..3` (used by `sign`). -/
def feedAllFifos (w : BitVec 32) (bio : BioSystem) : BioSystem :=
  let fs := bio.shared.fifos
  let fs' : Vec4 BioFifo :=
    ⟨(fs.get 0).push w, (fs.get 1).push w, (fs.get 2).push w, (fs.get 3).push w⟩
  { bio with shared := { bio.shared with fifos := fs' } }

/-- Stack scratch word window `[minWrW, maxWrW)` touched during broadcast halt sessions. -/
def bcastMinWrW : MlDsa4BioBroadcastFam → Nat
  | .dz4487 => 432
  | .dz65 => 208
  | .check3 => 824
  | .uncached4 => 507

def bcastMaxWrW : MlDsa4BioBroadcastFam → Nat
  | .dz4487 => 434
  | .dz65 => 210
  | .check3 => 826
  | .uncached4 => 508

/-- Stack scratch word window `[minWrW, maxWrW)` touched during unified-sign halt sessions. -/
def signMinWrW (fam : MlDsa4BioSignFam) (cid : CoreId) : Nat :=
  if cid == 0 then match fam with | .u44 => 688 | .u65 => 628 else 0

def signMaxWrW (fam : MlDsa4BioSignFam) (cid : CoreId) : Nat :=
  if cid == 0 then match fam with | .u44 => 689 | .u65 => 629 else 0

/-! ## 2. Exact Broadcast Milestone Layout & Canonical 19-Wave Schedule -/

/-- Exact step indices of all barrier/FIFO milestones for a 4-core broadcast family. -/
structure BcastLayout where
  len0 : Nat
  len1 : Nat
  len2 : Nat
  len3 : Nat
  c0Pop0 : Nat
  c0W2a : Nat
  c0Clr87a : Nat
  c0Set3a : Nat
  c0W6a : Nat
  c0Clr78a : Nat
  c0Set7a : Nat
  c0Push1 : Nat
  c0W2b : Nat
  c0Clr87b : Nat
  c0Set3b : Nat
  c0W6b : Nat
  c0Clr78b : Nat
  c0Set7b : Nat
  c1Set0a : Nat
  c1W3a : Nat
  c1Set4a : Nat
  c1W7a : Nat
  c1Pop1 : Nat
  c1Push2 : Nat
  c1Set0b : Nat
  c1W3b : Nat
  c1Set4b : Nat
  c1W7b : Nat
  c2W0a : Nat
  c2Set1a : Nat
  c2W3a : Nat
  c2W4a : Nat
  c2Set5a : Nat
  c2W7a : Nat
  c2Pop2 : Nat
  c2Push3 : Nat
  c2W0b : Nat
  c2Set1b : Nat
  c2W3b : Nat
  c2W4b : Nat
  c2Set5b : Nat
  c2W7b : Nat
  c3W1a : Nat
  c3Set2a : Nat
  c3W3a : Nat
  c3W5a : Nat
  c3Set6a : Nat
  c3W7a : Nat
  c3Pop3 : Nat
  c3W1b : Nat
  c3Set2b : Nat
  c3W3b : Nat
  c3W5b : Nat
  c3Set6b : Nat
  c3W7b : Nat
  deriving DecidableEq, Repr

/-- Exact verified milestone table for each of the 4 broadcast families (16 binaries). -/
def bcastLayout : MlDsa4BioBroadcastFam → BcastLayout
  | .dz4487 =>
    { len0 := 52, len1 := 45, len2 := 57, len3 := 55
      c0Pop0 := 3, c0W2a := 7, c0Clr87a := 9, c0Set3a := 11, c0W6a := 14, c0Clr78a := 16
      c0Set7a := 18, c0Push1 := 20, c0W2b := 28, c0Clr87b := 30, c0Set3b := 32, c0W6b := 35
      c0Clr78b := 37, c0Set7b := 39
      c1Set0a := 5, c1W3a := 8, c1Set4a := 10, c1W7a := 13, c1Pop1 := 16, c1Push2 := 17
      c1Set0b := 24, c1W3b := 27, c1Set4b := 29, c1W7b := 32
      c2W0a := 6, c2Set1a := 8, c2W3a := 11, c2W4a := 14, c2Set5a := 16, c2W7a := 19
      c2Pop2 := 22, c2Push3 := 23, c2W0b := 31, c2Set1b := 33, c2W3b := 36, c2W4b := 39
      c2Set5b := 41, c2W7b := 44
      c3W1a := 6, c3Set2a := 8, c3W3a := 11, c3W5a := 14, c3Set6a := 16, c3W7a := 19
      c3Pop3 := 21, c3W1b := 29, c3Set2b := 31, c3W3b := 34, c3W5b := 37, c3Set6b := 39
      c3W7b := 42 }
  | .dz65 =>
    { len0 := 52, len1 := 44, len2 := 56, len3 := 55
      c0Pop0 := 3, c0W2a := 7, c0Clr87a := 9, c0Set3a := 11, c0W6a := 14, c0Clr78a := 16
      c0Set7a := 18, c0Push1 := 20, c0W2b := 28, c0Clr87b := 30, c0Set3b := 32, c0W6b := 35
      c0Clr78b := 37, c0Set7b := 39
      c1Set0a := 5, c1W3a := 8, c1Set4a := 10, c1W7a := 13, c1Pop1 := 15, c1Push2 := 16
      c1Set0b := 23, c1W3b := 26, c1Set4b := 28, c1W7b := 31
      c2W0a := 6, c2Set1a := 8, c2W3a := 11, c2W4a := 14, c2Set5a := 16, c2W7a := 19
      c2Pop2 := 21, c2Push3 := 22, c2W0b := 30, c2Set1b := 32, c2W3b := 35, c2W4b := 38
      c2Set5b := 40, c2W7b := 43
      c3W1a := 6, c3Set2a := 8, c3W3a := 11, c3W5a := 14, c3Set6a := 16, c3W7a := 19
      c3Pop3 := 21, c3W1b := 29, c3Set2b := 31, c3W3b := 34, c3W5b := 37, c3Set6b := 39
      c3W7b := 42 }
  | .check3 =>
    { len0 := 52, len1 := 44, len2 := 57, len3 := 55
      c0Pop0 := 4, c0W2a := 8, c0Clr87a := 10, c0Set3a := 12, c0W6a := 15, c0Clr78a := 17
      c0Set7a := 19, c0Push1 := 21, c0W2b := 29, c0Clr87b := 31, c0Set3b := 33, c0W6b := 36
      c0Clr78b := 38, c0Set7b := 40
      c1Set0a := 6, c1W3a := 9, c1Set4a := 11, c1W7a := 14, c1Pop1 := 16, c1Push2 := 17
      c1Set0b := 24, c1W3b := 27, c1Set4b := 29, c1W7b := 32
      c2W0a := 7, c2Set1a := 9, c2W3a := 12, c2W4a := 15, c2Set5a := 17, c2W7a := 20
      c2Pop2 := 22, c2Push3 := 23, c2W0b := 31, c2Set1b := 33, c2W3b := 36, c2W4b := 39
      c2Set5b := 41, c2W7b := 44
      c3W1a := 7, c3Set2a := 9, c3W3a := 12, c3W5a := 15, c3Set6a := 17, c3W7a := 20
      c3Pop3 := 22, c3W1b := 30, c3Set2b := 32, c3W3b := 35, c3W5b := 38, c3Set6b := 40
      c3W7b := 43 }
  | .uncached4 =>
    { len0 := 49, len1 := 41, len2 := 53, len3 := 52
      c0Pop0 := 5, c0W2a := 10, c0Clr87a := 11, c0Set3a := 13, c0W6a := 17, c0Clr78a := 19
      c0Set7a := 20, c0Push1 := 24, c0W2b := 32, c0Clr87b := 33, c0Set3b := 35, c0W6b := 39
      c0Clr78b := 41, c0Set7b := 42
      c1Set0a := 7, c1W3a := 10, c1Set4a := 12, c1W7a := 15, c1Pop1 := 19, c1Push2 := 20
      c1Set0b := 26, c1W3b := 29, c1Set4b := 31, c1W7b := 34
      c2W0a := 9, c2Set1a := 11, c2W3a := 14, c2W4a := 17, c2Set5a := 18, c2W7a := 21
      c2Pop2 := 25, c2Push3 := 26, c2W0b := 34, c2Set1b := 36, c2W3b := 39, c2W4b := 42
      c2Set5b := 43, c2W7b := 46
      c3W1a := 9, c3Set2a := 11, c3W3a := 14, c3W5a := 17, c3Set6a := 18, c3W7a := 21
      c3Pop3 := 25, c3W1b := 33, c3Set2b := 35, c3W3b := 38, c3W5b := 41, c3Set6b := 42
      c3W7b := 45 }

/-- Constructive 19-wave non-blocking schedule executing any broadcast family to completion. -/
def bcastCanonicalEvs (fam : MlDsa4BioBroadcastFam) (clk : BitVec 30) : List BioEvent :=
  let L := bcastLayout fam
  let rep (c : CoreId) (n : Nat) := List.replicate n (BioEvent.coreStep c clk)
  rep 1 L.c1W3a ++ rep 2 L.c2W3a ++ rep 3 L.c3W3a ++ rep 0 L.c0W6a ++
  rep 1 (L.c1W7a - L.c1W3a) ++ rep 2 (L.c2W7a - L.c2W3a) ++ rep 3 (L.c3W7a - L.c3W3a) ++
  rep 0 (L.c0W2b - L.c0W6a) ++
  rep 1 (L.c1W3b - L.c1W7a) ++ rep 2 (L.c2W3b - L.c2W7a) ++ rep 3 (L.c3W3b - L.c3W7a) ++
  rep 0 (L.c0W6b - L.c0W2b) ++
  rep 1 (L.c1W7b - L.c1W3b) ++ rep 2 (L.c2W7b - L.c2W3b) ++ rep 3 (L.c3W7b - L.c3W3b) ++
  rep 0 (L.len0 - L.c0W6b) ++
  rep 1 (L.len1 - L.c1W7b) ++ rep 2 (L.len2 - L.c2W7b) ++ rep 3 (L.len3 - L.c3W7b)

/-- Constructive 4-wave non-blocking schedule executing `w6_overlay_c{0..3}` to completion. -/
def overlayCanonicalEvs (clk : BitVec 30) : List BioEvent :=
  List.replicate 7 (.coreStep 0 clk) ++ List.replicate 6 (.coreStep 1 clk) ++
  List.replicate 6 (.coreStep 2 clk) ++ List.replicate 5 (.coreStep 3 clk)

/-- Constructive 4-wave non-blocking schedule executing `w7_u{44,65}_sign_c{0..3}` to completion. -/
def signCanonicalEvs (clk : BitVec 30) : List BioEvent :=
  List.replicate 15 (.coreStep 0 clk) ++ List.replicate 13 (.coreStep 1 clk) ++
  List.replicate 13 (.coreStep 2 clk) ++ List.replicate 13 (.coreStep 3 clk)

/-! ## 3. Pure Zero-Kraken-TCB Completion Predicates -/

/-- Expected initial stack pointer for each broadcast family. -/
def bcastExpectedSp : MlDsa4BioBroadcastFam → BitVec 32
  | .dz4487 => 0x06c0#32
  | .dz65 => 0x0340#32
  | .check3 => 0x0ce0#32
  | .uncached4 => 0x07e8#32

/-- Whether a broadcast family pins `x26 = mldsa4Q32`. -/
def bcastPinsQ : MlDsa4BioBroadcastFam → Bool
  | .dz4487 | .dz65 => false
  | .check3 | .uncached4 => true

/-- Pure zero-Kraken-TCB completion predicate for any 4-core broadcast family. -/
def BroadcastAllDone (fam : MlDsa4BioBroadcastFam) (bio : BioSystem) : Prop :=
  ImemsMatch4 (broadcastImg fam) bio.shared.imems ∧
  bio.shared.eventBits = 0x80#24 ∧
  (∀ fid : FifoId, (bio.shared.fifos.get fid).entries = []) ∧
  ∀ cid : CoreId,
    (bio.cores.get cid).trapped = true ∧
    (bio.cores.get cid).regs.X2 = bcastExpectedSp fam ∧
    (bcastPinsQ fam = true → (bio.cores.get cid).gpioMask = mldsa4Q32)

/-- Pure zero-Kraken-TCB completion predicate for `w6_overlay_c{0..3}`. -/
def OverlayAllDone (bio : BioSystem) : Prop :=
  ImemsMatch4 w6OverlayImg bio.shared.imems ∧
  bio.shared.eventBits = 0#24 ∧
  (∀ fid : FifoId, (bio.shared.fifos.get fid).entries = []) ∧
  ∀ cid : CoreId, (bio.cores.get cid).trapped = true

/-- Expected initial stack pointer for each unified sign family. -/
def signExpectedSp : MlDsa4BioSignFam → BitVec 32
  | .u44 => 0x0ac0#32
  | .u65 => 0x09d0#32

/-- Pure zero-Kraken-TCB completion predicate for `w7_u{44,65}_sign_c{0..3}`. -/
def SignAllDone (fam : MlDsa4BioSignFam) (bio : BioSystem) : Prop :=
  ImemsMatch4 (signImg fam) bio.shared.imems ∧
  bio.shared.eventBits = 0#24 ∧
  (∀ fid : FifoId, (bio.shared.fifos.get fid).entries = []) ∧
  ∀ cid : CoreId,
    (bio.cores.get cid).trapped = true ∧
    (bio.cores.get cid).regs.X2 = signExpectedSp fam ∧
    (bio.cores.get cid).gpioMask = mldsa4Q32

/-! ## 4. Unified All-76 Boot/Session Lift Parameters (`qPicoRv32` & Streaming 4-Core Boot) -/

/-- Exact verified `qPicoRv32` execution step count from hardware reset for EVERY one of the 76
binaries (full reset-to-halt for C1..3 of broadcast, all 4 overlay, all 4 sign, and
`w6_uncached_1bio`; full reset-through-barrier1+broadcast for C0 of broadcast; full boot/probe
prefix for `ovlProbe`, `fnt257Fused`, `ntt769Fused`, `rowMajor`, `ver`, and `nttc`). -/
def binLiftLen : MlDsa4BioBinary → Nat
  | .broadcast fam c =>
    let L := bcastLayout fam
    match c.val with
    | 0 => L.c0W2b
    | 1 => L.len1
    | 2 => L.len2
    | _ => L.len3
  | .overlay c => match c.val with | 0 => 7 | 1 => 6 | 2 => 6 | _ => 5
  | .sign _ c => if c == 0 then 15 else 13
  | .rowMajor fam c =>
    match fam with
    | .rm87I32 | .rm87Ovl => 12
    | _ => if c == 0 then 11 else 9
  | .ver fam c =>
    match fam with
    | .ver44 => if c == 0 then 18 else 16
    | .ver65 => if c == 0 then 18 else 17
    | .ver87 => 18
  | .nttc _ _ => 14
  | .single .ovlProbe => 8
  | .single .uncached1Bio => 13
  | .single .fnt257Fused => 38
  | .single .ntt769Fused => 36

/-- Initial FIFO entries required on `b.coreId` for the `qPicoRv32` lift of binary `b`. -/
def binLiftInitFifo : MlDsa4BioBinary → List (BitVec 32)
  | .broadcast _ _ => [canonicalHaltCmd]
  | .overlay _ => [0#32]
  | .sign _ _ => [canonicalHaltCmd]
  | .single .uncached1Bio => [canonicalHaltCmd]
  | _ => []

/-- Initial `eventBits` required for the standalone `qPicoRv32` lift of binary `b`. -/
def binLiftInitEv : MlDsa4BioBinary → BitVec 24
  | .broadcast _ _ => 0xff#24
  | _ => 0#24

/-- Scratch SRAM write-window `[minWrW, maxWrW)` for each of the 76 binaries. -/
def binLiftMinWrW : MlDsa4BioBinary → Nat
  | .broadcast fam _ => bcastMinWrW fam
  | .overlay _ => 0
  | .sign fam c => signMinWrW fam c
  | .single .uncached1Bio => 760
  | .single .ovlProbe => 0
  | b => b.image.imageBytes / 4

def binLiftMaxWrW : MlDsa4BioBinary → Nat
  | .broadcast fam _ => bcastMaxWrW fam
  | .overlay _ => 0
  | .sign fam c => signMaxWrW fam c
  | .single .uncached1Bio => 761
  | .single .ovlProbe => 0
  | _ => 1024

/-- Architectural postcondition guaranteed after `binLiftLen b` steps from hardware reset for EVERY
binary `b : MlDsa4BioBinary` (all 76 binaries, pure zero-Kraken-TCB). -/
def BinLiftPost (b : MlDsa4BioBinary) (core' : BioCoreState) (sh' : BioSharedState) : Prop :=
  ImemMatchesDsaImg b.image (sh'.imems.get b.coreId) ∧
  match b with
  | .broadcast fam c =>
    core'.regs.X2 = bcastExpectedSp fam ∧
    (bcastPinsQ fam = true → core'.gpioMask = mldsa4Q32) ∧
    (sh'.fifos.get c).entries = [] ∧
    (c ≠ 0 → core'.trapped = true)
  | .overlay c =>
    core'.trapped = true ∧ (sh'.fifos.get c).entries = []
  | .sign fam c =>
    core'.trapped = true ∧ core'.regs.X2 = signExpectedSp fam ∧
    core'.gpioMask = mldsa4Q32 ∧ (sh'.fifos.get c).entries = []
  | .rowMajor _ _ => core'.gpioMask = mldsa4Q32
  | .ver _ _ => core'.gpioMask = mldsa4Q32
  | .nttc fam _ =>
    core'.regs.X2 = 0x0ce0#32 ∧
    core'.regs.X3 = match fam with | .fnt257 => 257#32 | .ntt769 => 769#32
  | .single .ovlProbe => core'.pc = 0x0eb8#32
  | .single .uncached1Bio =>
    core'.trapped = true ∧ core'.regs.X2 = 0x0bc0#32 ∧
    core'.gpioMask = mldsa4Q32 ∧ core'.eventMask = mldsa4QInv32 ∧
    (sh'.fifos.get 0).entries = []
  | .single .fnt257Fused => core'.regs.X2 = 0x07b0#32 ∧ core'.eventMask = 257#32
  | .single .ntt769Fused => core'.regs.X2 = 0x07b0#32 ∧ core'.eventMask = 769#32

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio
