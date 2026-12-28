/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.SessionSpec

/-!
# Streaming 4-Core ML-DSA Boot Specification (`MlDsa4Bio.StreamingSpec`)

Pure zero-Kraken-TCB specification for ALL **11** remaining 4-core streaming families
(**44 SHA-256-pinned binaries**):
- 6 `MlDsa4BioRowMajorFam` (`w7_rm{44,65,87}_{i32,ovl}_c{0..3}`, 24 binaries)
- 3 `MlDsa4BioVerFam` (`w7_ver{44,65,87}_c{0..3}`, 12 binaries)
- 2 `MlDsa4BioNttcFam` (`w7_fnt257_nttc_c{0..3}`, `w7_ntt769_nttc_c{0..3}`, 8 binaries).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-- Enumeration of ALL **11** four-core streaming ML-DSA families (44 binaries). -/
inductive Streaming4Fam where
  | rowMajor (fam : MlDsa4BioRowMajorFam)
  | ver (fam : MlDsa4BioVerFam)
  | nttc (fam : MlDsa4BioNttcFam)
  deriving DecidableEq, Repr

/-- Per-core SHA-256-pinned `BioCryptoImage` for any of the 11 streaming 4-core families. -/
def streaming4Img : Streaming4Fam → CoreId → BioCryptoImage
  | .rowMajor f, c => rowMajorImg f c
  | .ver f, c => verImg f c
  | .nttc f, c => nttcImg f c

/-- Member `MlDsa4BioBinary` for `(sf, cid)`. -/
def streaming4Bin : Streaming4Fam → CoreId → MlDsa4BioBinary
  | .rowMajor f, c => .rowMajor f c
  | .ver f, c => .ver f c
  | .nttc f, c => .nttc f c

/-- Verified boot prefix step count per core for any streaming 4-core family. -/
def streaming4BootLen (sf : Streaming4Fam) (c : CoreId) : Nat :=
  binLiftLen (streaming4Bin sf c)

/-- Constructive 4-core boot schedule executing all 4 cores through their verified boot prefix. -/
def streaming4CanonicalEvs (sf : Streaming4Fam) (clk : BitVec 30) : List BioEvent :=
  List.replicate (streaming4BootLen sf 0) (.coreStep 0 clk) ++
  List.replicate (streaming4BootLen sf 1) (.coreStep 1 clk) ++
  List.replicate (streaming4BootLen sf 2) (.coreStep 2 clk) ++
  List.replicate (streaming4BootLen sf 3) (.coreStep 3 clk)

/-- Pure zero-Kraken-TCB architectural postcondition after 4-core streaming boot. -/
def Streaming4BootPost (sf : Streaming4Fam) (bio : BioSystem) : Prop :=
  ImemsMatch4 (streaming4Img sf) bio.shared.imems ∧
  ∀ cid : CoreId,
    match sf with
    | .rowMajor _ | .ver _ => (bio.cores.get cid).gpioMask = mldsa4Q32
    | .nttc fam =>
      (bio.cores.get cid).regs.X2 = 0x0ce0#32 ∧
      (bio.cores.get cid).regs.X3 = match fam with | .fnt257 => 257#32 | .ntt769 => 769#32

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio
