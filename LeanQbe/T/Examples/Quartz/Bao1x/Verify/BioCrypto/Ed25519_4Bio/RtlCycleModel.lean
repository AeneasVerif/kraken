/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Core0Ops
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Core1Ops
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Core2FieldOps

/-!
# Zero-Kraken-TCB PicoRV32 Hardware Cycle Model for `ed25519_4bio` (`Ed25519_4Bio.RtlCycleModel`)

Pure, zero-Kraken-TCB RV32IMC machine-word cycle model aligned identically with
`Ed25519_3Bio.RtlCycleModel` (`qPicoRv32` with `COMPRESSED_ISA = 1`, `BARREL_SHIFTER = 1`,
`ENABLE_FAST_MUL = 1`, `LATCHED_MEM_RDATA = 0`, 1-cycle-latency private BIO SRAM):
- Decodes exact 16-bit / 32-bit machine instructions directly from checked-in
  `BioCryptoImage.textHalfwords` (`ed25519_4core_c{0,1,2,3}`),
- Tracks PicoRV32's `prefetched_high_word` state across sequential vs taken-branch/jump fetches,
- Certifies exact 0-cycle hardware balance directly from the checked-in binaries:
  - Core 0 `c0_addsub_ct` (`0x064c`): `467 == 467` cycles (`455 == 455` body + `12 == 12` dispatch),
  - Core 1 `c1_addsub_ct` (`0x063c`): `467 == 467` cycles (`455 == 455` body + `12 == 12` dispatch),
  - Core 2 `c2_madd` F-arm + G-arm (`0x0c20..0x0c50`): `366 + 372 == 372 + 366 == 738` cycles.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. Pure RV32IMC Instruction-Class & Prefetch-Aware PicoRV32 Cycle Model -/

/-- Coarse PicoRV32 RTL timing class decoded directly from raw RV32IMC halfword(s). -/
inductive PicoCycleClass where
  | alu
  | load
  | store
  | mul
  | jal
  | jalr
  | branch
  deriving DecidableEq, Repr

/-- Fetch the 16-bit halfword at byte offset `pc` of `img.textHalfwords`. -/
def fetchHalfAt (img : BioCryptoImage) (pc : BitVec 32) : BitVec 16 :=
  img.textHalfwords.getD (pc.toNat / 2) 0#16

/-- Decode `(instrSizeBytes, PicoCycleClass)` directly from raw RV32IMC bits in `img`. -/
def classifyRv32imcAt (img : BioCryptoImage) (pc : BitVec 32) : Nat × PicoCycleClass :=
  let lo := fetchHalfAt img pc
  if lo &&& 3#16 == 3#16 then
    let hi := fetchHalfAt img (pc + 2#32)
    let w : BitVec 32 := hi ++ lo
    let opc := w &&& 0x7f#32
    let f7 := w.extractLsb' 25 7
    let cls : PicoCycleClass :=
      if opc == 0x03#32 then .load
      else if opc == 0x23#32 then .store
      else if opc == 0x6f#32 then .jal
      else if opc == 0x67#32 then .jalr
      else if opc == 0x63#32 then .branch
      else if opc == 0x33#32 && f7 == 1#7 then .mul
      else .alu
    (4, cls)
  else
    let q := lo &&& 3#16
    let f3 := lo.extractLsb' 13 3
    let rs2c := lo.extractLsb' 2 5
    let cls : PicoCycleClass :=
      if q == 0#16 then
        if f3 == 2#3 then .load
        else if f3 == 6#3 then .store
        else .alu
      else if q == 1#16 then
        if f3 == 1#3 || f3 == 5#3 then .jal
        else if f3 == 6#3 || f3 == 7#3 then .branch
        else .alu
      else
        if f3 == 2#3 then .load
        else if f3 == 6#3 then .store
        else if f3 == 4#3 && rs2c == 0#5 then .jalr
        else .alu
    (2, cls)

/-- Single-instruction PicoRV32 hardware cycle count (`qPicoRv32` with 1-cycle BIO SRAM),
aligned identically with `Ed25519_3Bio.RtlCycleModel.picoStepCycles`. -/
def picoStepCycles (cls : PicoCycleClass) (taken hit : Bool) : Nat :=
  match cls with
  | .alu => 4
  | .load => 7
  | .store => if hit then 5 else 6
  | .mul => 9
  | .jal => if hit then 4 else 5
  | .jalr => 7
  | .branch => if taken then 7 else 4

/-- Prefetch-aware PicoRV32 cycle accumulator over a retired PC trace `pcs` on `img`. -/
def picoCyclesAux (img : BioCryptoImage) : Bool → Option (BitVec 32) → List (BitVec 32) →
    Nat × Bool × Option (BitVec 32)
  | pref, pend, [] => (0, pref, pend)
  | pref, pend, pc :: rest =>
    let (sz, cls) := classifyRv32imcAt img pc
    let seq := pend == some pc
    let hit := seq && pref && (pc.toNat % 4 == 2) && (sz == 2)
    let nextSeq := pc + BitVec.ofNat 32 sz
    let taken :=
      match rest with
      | [] => false
      | pc' :: _ => pc' != nextSeq
    let c := picoStepCycles cls taken hit
    let pref' :=
      match cls with
      | .jal | .jalr => false
      | .branch => if taken then false else (pc.toNat % 4 == 0 && sz == 2)
      | _ => pc.toNat % 4 == 0 && sz == 2
    let (cRest, pf, pe) := picoCyclesAux img pref' (some nextSeq) rest
    (c + cRest, pf, pe)

/-- Total PicoRV32 hardware cycle count for a retired PC trace on active core `c : CoreId`. -/
def ed4PicoCycles (c : CoreId) (pcs : List (BitVec 32)) : Nat :=
  (picoCyclesAux (imgOfCore c) false none pcs).1

theorem picoCyclesAux_append_reset (img : BioCryptoImage) (pref : Bool) (pend : Option (BitVec 32))
    (a b : List (BitVec 32)) (hFlush : (picoCyclesAux img pref pend a).2.1 = false)
    (hb : match a.getLast? with
      | none => True
      | some pcLast => (classifyRv32imcAt img pcLast).2 ≠ .branch) :
    (picoCyclesAux img pref pend (a ++ b)).1 =
      (picoCyclesAux img pref pend a).1 + (picoCyclesAux img false none b).1 := by
  induction a generalizing pref pend with
  | nil =>
    cases b with
    | nil => simp [picoCyclesAux]
    | cons pc' rest =>
      dsimp only [picoCyclesAux] at hFlush ⊢
      subst hFlush
      simp only [List.nil_append, picoCyclesAux, Bool.and_false, Bool.false_and, Nat.zero_add]
  | cons pc rest ih =>
    cases rest with
    | nil =>
      dsimp only [List.cons_append, List.nil_append, picoCyclesAux] at hFlush ⊢
      cases b with
      | nil => simp [picoCyclesAux]
      | cons pc' bRest =>
        have hb' : (classifyRv32imcAt img pc).2 ≠ .branch := by
          simpa [List.getLast?_singleton] using hb
        have hRestEq : ∀ p, (picoCyclesAux img false p (pc' :: bRest)).1 =
            (picoCyclesAux img false none (pc' :: bRest)).1 := fun p => by
          simp only [picoCyclesAux, Bool.and_false, Bool.false_and]
        cases hc : (classifyRv32imcAt img pc).2 <;>
          simp only [hc, picoStepCycles, Nat.add_zero] at hFlush hb' ⊢
        · rw [hFlush, hRestEq]
        · rw [hFlush, hRestEq]
        · rw [hFlush, hRestEq]
        · rw [hFlush, hRestEq]
        · rw [hRestEq]
        · rw [hRestEq]
        · exact absurd rfl hb'
    | cons pc2 rest2 =>
      have hL : (picoCyclesAux img pref pend ((pc :: pc2 :: rest2) ++ b)).1 =
          let (sz, cls) := classifyRv32imcAt img pc
          let hit := (pend == some pc) && pref && (pc.toNat % 4 == 2) && (sz == 2)
          let nextSeq := pc + BitVec.ofNat 32 sz
          let taken := pc2 != nextSeq
          let pref' := match cls with
            | .jal | .jalr => false
            | .branch => if taken then false else (pc.toNat % 4 == 0 && sz == 2)
            | _ => pc.toNat % 4 == 0 && sz == 2
          picoStepCycles cls taken hit +
            (picoCyclesAux img pref' (some nextSeq) ((pc2 :: rest2) ++ b)).1 := rfl
      have hR : (picoCyclesAux img pref pend (pc :: pc2 :: rest2)).1 =
          let (sz, cls) := classifyRv32imcAt img pc
          let hit := (pend == some pc) && pref && (pc.toNat % 4 == 2) && (sz == 2)
          let nextSeq := pc + BitVec.ofNat 32 sz
          let taken := pc2 != nextSeq
          let pref' := match cls with
            | .jal | .jalr => false
            | .branch => if taken then false else (pc.toNat % 4 == 0 && sz == 2)
            | _ => pc.toNat % 4 == 0 && sz == 2
          picoStepCycles cls taken hit +
            (picoCyclesAux img pref' (some nextSeq) (pc2 :: rest2)).1 := rfl
      have hF' : (picoCyclesAux img
          (match (classifyRv32imcAt img pc).2 with
           | .jal | .jalr => false
           | .branch =>
             if (pc2 != pc + BitVec.ofNat 32 (classifyRv32imcAt img pc).1) then false
             else (pc.toNat % 4 == 0 && (classifyRv32imcAt img pc).1 == 2)
           | _ => pc.toNat % 4 == 0 && (classifyRv32imcAt img pc).1 == 2)
          (some (pc + BitVec.ofNat 32 (classifyRv32imcAt img pc).1)) (pc2 :: rest2)).2.1 = false :=
            hFlush
      have hb' : match (pc2 :: rest2).getLast? with
          | none => True
          | some pcLast => (classifyRv32imcAt img pcLast).2 ≠ .branch := by
        simpa [List.getLast?_cons_cons] using hb
      rw [hL, hR]
      dsimp only
      rw [ih _ _ hF' hb', Nat.add_assoc]

theorem ed4PicoCycles_append_reset (c : CoreId) (a b : List (BitVec 32))
    (hFlush : (picoCyclesAux (imgOfCore c) false none a).2.1 = false)
    (hb : match a.getLast? with
      | none => True
      | some pcLast => (classifyRv32imcAt (imgOfCore c) pcLast).2 ≠ .branch) :
    ed4PicoCycles c (a ++ b) = ed4PicoCycles c a + ed4PicoCycles c b :=
  picoCyclesAux_append_reset (imgOfCore c) false none a b hFlush hb

/-! ## 2. Exact Hardware Cycle Balance Certs on `c0`, `c1`, and `c2` -/

/-- Exact retired PC sequence of `fe_sub_ba_fifo` (`0x0014..0x0084`) on Cores 0 & 1. -/
def feSubBaFifo4Pcs : List (BitVec 32) :=
  let pre := [0x14,0x16,0x18,0x1a,0x1c,0x20,0x22,0x24,0x28,0x2a,0x2c,0x30,0x34,0x38,0x3a,0x3c,0x40]
  let s0  := [0x42,0x44,0x46,0x48,0x4c,0x50,0x54,0x56,0x58]
  let s1  := [0x5a,0x5c,0x5e,0x60,0x64,0x68,0x6c,0x6e,0x70,0x72,0x74,0x76,0x78]
  let epi := [0x7a,0x7c,0x80,0x82,0x84]
  (pre ++ s1 ++ s0 ++ s1 ++ s0 ++ s1 ++ s0 ++ s1 ++ epi).map (BitVec.ofNat 32)

/-- Exact retired PC sequence of `fe_add_fifo` (`0x0088..0x00ea`, `0x0080..0x0084`) on Cores 0/1. -/
def feAddFifo4Pcs : List (BitVec 32) :=
  let pre := [0x88,0x8a,0x8c,0x8e,0x90,0x94,0x98,0x9c,0x9e,0xa0,0xa4,0xa8,0xaa,0xac,0xae,0xb0]
  let s0  := [0xb4,0xb6,0xb8,0xba,0xbc,0xc0,0xc2,0xc4,0xc8]
  let s1  := [0xca,0xcc,0xce,0xd0,0xd2,0xd4,0xd8,0xdc,0xde,0xe0,0xe2,0xe4,0xe6]
  let epi := [0xe8,0xea,0x80,0x82,0x84]
  (pre ++ s1 ++ s0 ++ s1 ++ s0 ++ s1 ++ s0 ++ s1 ++ epi).map (BitVec.ofNat 32)

/-- Exact retired PC sequence of `c0_addsub_ct` (`0x064c`) for `neg = false` vs `neg = true`. -/
def c0AddSubCt4Pcs (neg : Bool) : List (BitVec 32) :=
  if neg then [0x064c#32, 0x0654#32] ++ feAddFifo4Pcs
  else [0x064c#32, 0x0650#32, 0x0652#32] ++ feSubBaFifo4Pcs

/-- Exact retired PC sequence of `c1_addsub_ct` (`0x063c`) for `neg = false` vs `neg = true`. -/
def c1AddSubCt4Pcs (neg : Bool) : List (BitVec 32) :=
  if neg then [0x063c#32, 0x0644#32] ++ feSubBaFifo4Pcs
  else [0x063c#32, 0x0640#32, 0x0642#32] ++ feAddFifo4Pcs

/-- Exact retired PC sequence of Core 2 `fe_add` (`0x0054..0x0106`). -/
def c2FeAdd4Pcs : List (BitVec 32) :=
  let step (pc : Nat) := [pc, pc + 2, pc + 4, pc + 6, pc + 8, pc + 12, pc + 16, pc + 18]
  ([0x54, 0x56, 0x58, 0x5c, 0x60, 0x64, 0x66, 0x68, 0x6c, 0x6e, 0x70] ++
    step 0x74 ++ step 0x88 ++ step 0x9c ++ step 0xb0 ++ step 0xc4 ++ step 0xd8 ++ step 0xec ++
    [0x100, 0x102, 0x104, 0x106]).map (BitVec.ofNat 32)

/-- Exact retired PC sequence of Core 2 `fe_sub` (`0x0108..0x01ba`). -/
def c2FeSub4Pcs : List (BitVec 32) :=
  let step (pc : Nat) := [pc, pc + 2, pc + 6, pc + 8, pc + 10, pc + 14, pc + 16, pc + 18]
  ([0x108, 0x10a, 0x10c, 0x110, 0x112, 0x114, 0x118, 0x11a, 0x11c, 0x120, 0x124, 0x128] ++
    step 0x12a ++ step 0x13e ++ step 0x152 ++ step 0x166 ++ step 0x17a ++ step 0x18e ++
      step 0x1a2 ++
    [0x1b6, 0x1b8, 0x1ba]).map (BitVec.ofNat 32)

theorem c2FeAddTr_pcs_eq : c2FeAddTr.map Prod.fst = c2FeAdd4Pcs := by
  decide +kernel

theorem c2FeSubTr_pcs_eq : c2FeSubTr.map Prod.fst = c2FeSub4Pcs := by
  decide +kernel

/-- Exact retired PC sequence of Core 2 `c2_madd` F-arm (`0x0c20..0x0c30`). -/
def c2MaddFArmPcs (neg : Bool) : List (BitVec 32) :=
  if neg then [0x0c20#32, 0x0c2c#32] ++ c2FeAdd4Pcs ++ [0x0c30#32]
  else [0x0c20#32, 0x0c24#32] ++ c2FeSub4Pcs ++ [0x0c28#32, 0x0c2a#32]

/-- Exact retired PC sequence of Core 2 `c2_madd` G-arm (`0x0c40..0x0c50`). -/
def c2MaddGArmPcs (neg : Bool) : List (BitVec 32) :=
  if neg then [0x0c40#32, 0x0c4c#32] ++ c2FeSub4Pcs ++ [0x0c50#32]
  else [0x0c40#32, 0x0c44#32] ++ c2FeAdd4Pcs ++ [0x0c48#32, 0x0c4a#32]

theorem feSubBaFifo4_cycles_c0 : ed4PicoCycles 0 feSubBaFifo4Pcs = 455 := by decide +kernel
theorem feAddFifo4_cycles_c0   : ed4PicoCycles 0 feAddFifo4Pcs   = 455 := by decide +kernel
theorem feSubBaFifo4_cycles_c1 : ed4PicoCycles 1 feSubBaFifo4Pcs = 455 := by decide +kernel
theorem feAddFifo4_cycles_c1   : ed4PicoCycles 1 feAddFifo4Pcs   = 455 := by decide +kernel

/-- **Exact PicoRV32 RTL Cycle Balance on Core 0 `c0_addsub_ct` (`467 == 467` cyc, 0-cyc delta)!**
-/
theorem c0AddSubCt4_cycles_eq (neg : Bool) :
    ed4PicoCycles 0 (c0AddSubCt4Pcs neg) = 467 ∧
    (picoCyclesAux (imgOfCore 0) false none (c0AddSubCt4Pcs neg)).2.1 = false := by
  cases neg <;> decide +kernel

/-- **Exact PicoRV32 RTL Cycle Balance on Core 1 `c1_addsub_ct` (`467 == 467` cyc, 0-cyc delta)!**
-/
theorem c1AddSubCt4_cycles_eq (neg : Bool) :
    ed4PicoCycles 1 (c1AddSubCt4Pcs neg) = 467 ∧
    (picoCyclesAux (imgOfCore 1) false none (c1AddSubCt4Pcs neg)).2.1 = false := by
  cases neg <;> decide +kernel

/-- **Exact PicoRV32 RTL Cycle Balance on Core 2 `c2_madd` F-arm + G-arm (`738 == 738` cyc,
0-cycle delta across `neg = false` vs `neg = true`)!** -/
theorem c2MaddArms4_cycles_eq (neg : Bool) :
    ed4PicoCycles 2 (c2MaddFArmPcs neg) + ed4PicoCycles 2 (c2MaddGArmPcs neg) = 738 ∧
    (picoCyclesAux (imgOfCore 2) false none (c2MaddFArmPcs neg)).2.1 = false ∧
    (picoCyclesAux (imgOfCore 2) false none (c2MaddGArmPcs neg)).2.1 = false := by
  cases neg <;> decide +kernel

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
