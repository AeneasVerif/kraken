/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash.ImageDataGhash

/-!
# Static Certificates for BaoWeb Core 3 Shoup-22 GHASH (`BioCrypto.Ghash.StaticCertsGhash`)

Kernel-checked static certificates (`by decide` / `by rfl`, zero `native_decide`, strictly
`<= [propext, Classical.choice, Quot.sound]`) for BaoWeb's live-deployed Core 3 persistent
`IFRAM0`-DMA Shoup-22 GHASH binary **`ghash_shoup22_dma_c3`** (`708 B` code + `3,376 B` stack =
`4,084 / 4,096 B` private SRAM):

- **`BLEP-001 == 0`**: passes both Tier-2 `BioIsa.checkBioHalfwords` and strict raw-encoding
  `P256.checkBlep001RawHalfwords` on the entire `.text` stream (zero halt traps, zero inline
  pools).
- **`0` `x16..x30` instructions** (both raw 16/32-bit encoding check `checkNoX16To30RawHalfwords`
  and decoded architectural check `isGhashAllowedBioInstr`): strictly `0` FIFO (`x16..x19`),
  `0` quantum (`x20`), `0` GPIO (`x21..x26`), and `0` event (`x27..x30`) instructions — guaranteeing
  zero FIFO/event/GPIO contention with Cores `0..2` (`StaticThreePlusOne`).
- **`0` `DIV/DIVU/REM/REMU`** (`checkNoDivRemRawHalfwords`).
- **`0` `fence`/`fence.i`/`SYSTEM`** (`checkNoFenceOrSystemRawHalfwords`).
- **4 KiB SRAM budget**: `708 + 3,376 = 4,084 ≤ 4,096 B` (`12 B` headroom), 4-byte aligned.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

@[expose] public section

/-! ## 1. Raw-Encoding & Decoded `x16..x30`-Free and `fence/SYSTEM`-Free Validators -/

/-- True iff register index `r` lies in the forbidden BIO device range `x16..x30`
(FIFOs `x16..x19`, quantum `x20`, GPIO `x21..x26`, events `x27..x30`). -/
noncomputable def isX16To30Nat (r : Nat) : Bool :=
  16 <= r && r <= 30

/-- Raw 32-bit check rejecting any reference to `x16..x30` (`rd`, `rs1`, or `rs2`, including
phantom U/J `rs1` fields) in an RV32IM instruction word. -/
noncomputable def noX16To30Word32Nat (v : Nat) : Bool :=
  let op := v % 128
  let rd := (v / 128) % 32
  let rs1 := (v / 32768) % 32
  let rs2 := (v / 1048576) % 32
  let isUj := op == 0x17 || op == 0x37 || op == 0x6F
  let hasRd :=
    op == 0x37 || op == 0x17 || op == 0x6F || op == 0x67 ||
    op == 0x03 || op == 0x13 || op == 0x33
  let hasRs1 :=
    op == 0x67 || op == 0x63 || op == 0x03 || op == 0x23 || op == 0x13 || op == 0x33
  let hasRs2 := op == 0x63 || op == 0x23 || op == 0x33
  !((hasRd && isX16To30Nat rd) ||
    ((hasRs1 || isUj) && isX16To30Nat rs1) ||
    (hasRs2 && isX16To30Nat rs2))

/-- Raw 16-bit RV32C check rejecting any instruction referencing `x16..x30`. -/
noncomputable def noX16To30Half16Ok (hw : BitVec 16) : Bool :=
  let v := hw.toNat
  let q := v % 4
  let f3 := (v / 8192) % 8
  let rd5 := (v / 128) % 32
  let rs25 := (v / 4) % 32
  let badQ2 :=
    q == 2 &&
    ((f3 == 0 || f3 == 2) && isX16To30Nat rd5 ||
      f3 == 4 && (isX16To30Nat rd5 || isX16To30Nat rs25) ||
      f3 == 6 && isX16To30Nat rs25)
  let badQ1 := q == 1 && (f3 == 0 || f3 == 2 || f3 == 3) && isX16To30Nat rd5
  !(badQ2 || badQ1)

/-- Pure halfword-stream check that zero instructions touch `x16..x30`. -/
noncomputable def checkNoX16To30RawHalfwords : List (BitVec 16) → Bool :=
  checkRawHalfwordsWith noX16To30Word32Nat noX16To30Half16Ok

/-- Raw 32-bit check forbidding `FENCE`/`FENCE.I` (`0x0F`) and `SYSTEM` (`0x73`). -/
noncomputable def noFenceOrSystemWord32Nat (v : Nat) : Bool :=
  let op := v % 128
  op != 0x0F && op != 0x73

/-- Pure halfword-stream check that zero instructions are `FENCE`, `FENCE.I`, or `SYSTEM`. -/
noncomputable def checkNoFenceOrSystemRawHalfwords : List (BitVec 16) → Bool :=
  checkRawHalfwordsWith noFenceOrSystemWord32Nat (fun _ => true)

/-- True iff `r` is an RV32E GPR (`x0..x15`) or read-only cycle counter `x31` (never `x16..x30`). -/
noncomputable def isRv32eOrClkReg (r : Kraken.RISCV.Reg) : Bool :=
  r.toNat < 16 || r == .x31

/-- Decoded architectural check: errata-free BIO instruction touching strictly `{x0..x15, x31}`
(never `x16..x30`) with no `FENCE`. -/
noncomputable def isGhashAllowedBioInstr (d : DecodedBioInstr) : Bool :=
  let (s1, s2) := opSrcRegs d.instr.op
  let notFence := match d.instr.op with | .FENCE _ _ => false | _ => true
  bioWellFormedInstr d && notFence &&
  (match opArchRd d.instr.op with | none => true | some r => r.toNat < 16) &&
  (match s1 with | none => true | some r => isRv32eOrClkReg r) &&
  (match s2 with | none => true | some r => isRv32eOrClkReg r)

/-- Combined halfword-chunk static check for `ghash_shoup22_dma_c3`. -/
noncomputable def checkGhashChunk (hws : List (BitVec 16)) : Bool :=
  checkBioHalfwords hws &&
  checkBlep001RawHalfwords hws &&
  checkNoX16To30RawHalfwords hws &&
  checkNoDivRemRawHalfwords hws &&
  checkNoFenceOrSystemRawHalfwords hws &&
  checkBioHalfwordsWith isGhashAllowedBioInstr hws

private theorem ghash_textRegions_pure :
    ∃ cs, ghash_shoup22_dma_c3.textRegions = [.exec cs] ∧ cs.all checkGhashChunk = true :=
  ⟨ghash_shoup22_dma_c3.execChunks, rfl, by decide⟩

private theorem ghash_chunks_split {cs : List (List (BitVec 16))}
    (h : cs.all checkGhashChunk = true) :
    cs.all checkBioHalfwords = true ∧
    cs.all checkBlep001RawHalfwords = true ∧
    cs.all checkNoX16To30RawHalfwords = true ∧
    cs.all checkNoDivRemRawHalfwords = true ∧
    cs.all checkNoFenceOrSystemRawHalfwords = true ∧
    cs.all (checkBioHalfwordsWith isGhashAllowedBioInstr) = true := by
  have hall := List.all_eq_true.mp h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact List.all_eq_true.mpr fun c hc => by
      have h1 := hall c hc
      simp only [checkGhashChunk, Bool.and_eq_true] at h1
      grind

private theorem checkBioHalfwordsWith_flatten {p : DecodedBioInstr → Bool} :
    ∀ (cs : List (List (BitVec 16))),
      cs.all (checkBioHalfwordsWith p) = true →
      checkBioHalfwordsWith p cs.flatten = true
  | [], _ => rfl
  | c :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact checkBioHalfwordsWith_append c rest.flatten h.1 (checkBioHalfwordsWith_flatten rest h.2)

/-! ## 2. Headline Static Certificate for `ghash_shoup22_dma_c3` -/

/-- Exact static layout, alignment, SHA-256, and 4 KiB SRAM budget facts for
`ghash_shoup22_dma_c3` (`708 + 3,376 = 4,084 ≤ 4,096 B`, `12 B` headroom). -/
theorem ghash_shoup22_dma_c3_layout :
    ghash_shoup22_dma_c3.textBytes = 706 ∧
    ghash_shoup22_dma_c3.padBytes = 0 ∧
    ghash_shoup22_dma_c3.rodataBytes = 0 ∧
    ghash_shoup22_dma_c3.rodataBase = 0 ∧
    ghash_shoup22_dma_c3.imageBytes = 708 ∧
    ghash_shoup22_dma_c3.peakStackBytes = 3376 ∧
    ghash_shoup22_dma_c3.imageBytes + ghash_shoup22_dma_c3.peakStackBytes = 4084 ∧
    ghash_shoup22_dma_c3.imageBytes + ghash_shoup22_dma_c3.peakStackBytes ≤ 4096 ∧
    ghash_shoup22_dma_c3.imageBytes % 4 = 0 ∧
    ghash_shoup22_dma_c3.textHalfwords.length * 2 = 706 ∧
    ghash_shoup22_dma_c3.binSha256 =
      "81d4870caedc06e01d8e3555e3871d417a405f09b24e1f0f41436ce7071b78c8" := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, rfl, ?_, rfl⟩
  rw [BioCryptoImage.textHalfwords, regionsToHalfwords_length]
  decide

/-- Full raw-encoding & decoded static certificate on `ghash_shoup22_dma_c3.textHalfwords`:
`BLEP-001 == 0`, `0` `x16..x30` instructions (raw & decoded), `0` `DIV/REM`, `0` `fence/SYSTEM`. -/
theorem ghash_shoup22_dma_c3_static_checks :
    checkBioHalfwords ghash_shoup22_dma_c3.textHalfwords = true ∧
    checkBlep001RawHalfwords ghash_shoup22_dma_c3.textHalfwords = true ∧
    checkNoX16To30RawHalfwords ghash_shoup22_dma_c3.textHalfwords = true ∧
    checkNoDivRemRawHalfwords ghash_shoup22_dma_c3.textHalfwords = true ∧
    checkNoFenceOrSystemRawHalfwords ghash_shoup22_dma_c3.textHalfwords = true ∧
    checkBioHalfwordsWith isGhashAllowedBioInstr ghash_shoup22_dma_c3.textHalfwords = true := by
  obtain ⟨cs, hreg, hall⟩ := ghash_textRegions_pure
  have htext : ghash_shoup22_dma_c3.textHalfwords = cs.flatten := by
    simp [BioCryptoImage.textHalfwords, regionsToHalfwords, BioTextRegion.toHalfwords, hreg]
  have ⟨hbio, hblep, hnox, hdiv, hfnc, harch⟩ := ghash_chunks_split hall
  rw [htext]
  exact ⟨checkBioHalfwords_flatten cs hbio,
    checkBlep001RawHalfwords_flatten cs hblep,
    checkRawHalfwordsWith_flatten cs hnox,
    checkRawHalfwordsWith_flatten cs hdiv,
    checkRawHalfwordsWith_flatten cs hfnc,
    checkBioHalfwordsWith_flatten cs harch⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ghash
