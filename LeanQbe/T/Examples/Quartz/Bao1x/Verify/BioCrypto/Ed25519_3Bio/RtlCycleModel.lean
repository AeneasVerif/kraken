/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.KahnExecCt

/-!
# Zero-Kraken-TCB PicoRV32 Hardware Cycle Model for `ed25519_3core` (`Ed25519_3Bio.RtlCycleModel`)

Pure, zero-Kraken-TCB RV32IMC machine-word cycle model matching Baochip-1x's fabricated
`qPicoRv32` (`COMPRESSED_ISA = 1`, `BARREL_SHIFTER = 1`, `ENABLE_FAST_MUL = 1`,
`LATCHED_MEM_RDATA = 0`, 1-cycle-latency private BIO SRAM):
- Reads the exact 16-bit / 32-bit machine instruction directly from the checked-in
  `BioCryptoImage.textHalfwords` (`ed25519_3core_c{0,1,2}`),
- Tracks PicoRV32's `prefetched_high_word` state across sequential vs taken-branch/jump fetches,
- Proves exact hardware cycle balance (`467 == 467` cycles, including `455 == 455` cycles inside
  `fe_sub_ba_fifo` vs `fe_add_fifo` + `12 == 12` dispatch) for BOTH `c0_addsub_ct` (`0x05c8`) and
  `c1_addsub_ct` (`0x0500`) directly from the checked-in binaries.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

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
    -- 32-bit RV32IM instruction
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
    -- 16-bit RVC instruction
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
        -- q == 2
        if f3 == 2#3 then .load
        else if f3 == 6#3 then .store
        else if f3 == 4#3 && rs2c == 0#5 then .jalr
        else .alu
    (2, cls)

/-- Single-instruction PicoRV32 hardware cycle count (`qPicoRv32` with 1-cycle BIO SRAM). -/
def picoStepCycles (cls : PicoCycleClass) (taken hit : Bool) : Nat :=
  match cls with
  | .alu => 4
  | .load => 7
  | .store => if hit then 5 else 6
  | .mul => 9
  | .jal => if hit then 4 else 5
  | .jalr => 7
  | .branch => if taken then 7 else 4

/-- Prefetch-aware PicoRV32 cycle accumulator over a retired PC trace `pcs` on `img`.
State `(prefetched, prevEnd)` tracks whether the upper halfword at `prevEnd` (`% 4 == 2`)
is already buffered in `prefetched_high_word`. -/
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

/-- Total PicoRV32 hardware cycle count for a retired PC trace on active core `c : Fin 3`. -/
noncomputable def ed3PicoCycles (c : Fin 3) (pcs : List (BitVec 32)) : Nat :=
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

theorem ed3PicoCycles_append_reset (c : Fin 3) (a b : List (BitVec 32))
    (hFlush : (picoCyclesAux (imgOfCore c) false none a).2.1 = false)
    (hb : match a.getLast? with
      | none => True
      | some pcLast => (classifyRv32imcAt (imgOfCore c) pcLast).2 ≠ .branch) :
    ed3PicoCycles c (a ++ b) = ed3PicoCycles c a + ed3PicoCycles c b :=
  picoCyclesAux_append_reset (imgOfCore c) false none a b hFlush hb

/-! ## 2. Exact `467 == 467` Cycle Balance Certs for `c0_addsub_ct` & `c1_addsub_ct` -/

/-- Exact retired PC sequence of `fe_sub_ba_fifo` (`0x0008..0x0078`) on Cores 0 & 1. -/
def feSubBaFifoPcs : List (BitVec 32) :=
  let pre := [0x08,0x0a,0x0c,0x0e,0x10,0x14,0x16,0x18,0x1c,0x1e,0x20,0x24,0x28,0x2c,0x2e,0x30,0x34]
  let s0  := [0x36,0x38,0x3a,0x3c,0x40,0x44,0x48,0x4a,0x4c]
  let s1  := [0x4e,0x50,0x52,0x54,0x58,0x5c,0x60,0x62,0x64,0x66,0x68,0x6a,0x6c]
  let epi := [0x6e,0x70,0x74,0x76,0x78]
  (pre ++ s1 ++ s0 ++ s1 ++ s0 ++ s1 ++ s0 ++ s1 ++ epi).map (BitVec.ofNat 32)

/-- Exact retired PC sequence of `fe_add_fifo` (`0x007c..0x00de`, `0x0074..0x0078`) on Cores 0/1. -/
def feAddFifoPcs : List (BitVec 32) :=
  let pre := [0x7c,0x7e,0x80,0x82,0x84,0x88,0x8c,0x90,0x92,0x94,0x98,0x9c,0x9e,0xa0,0xa2,0xa4]
  let s0  := [0xa8,0xaa,0xac,0xae,0xb0,0xb4,0xb6,0xb8,0xbc]
  let s1  := [0xbe,0xc0,0xc2,0xc4,0xc6,0xc8,0xcc,0xd0,0xd2,0xd4,0xd6,0xd8,0xda]
  let epi := [0xdc,0xde,0x74,0x76,0x78]
  (pre ++ s1 ++ s0 ++ s1 ++ s0 ++ s1 ++ s0 ++ s1 ++ epi).map (BitVec.ofNat 32)

/-- Exact retired PC sequence of `c0_addsub_ct` (`0x05c8`) for `neg = false` vs `neg = true`. -/
def c0AddSubCtPcs (neg : Bool) : List (BitVec 32) :=
  if neg then [0x05c8#32, 0x05d0#32] ++ feAddFifoPcs
  else [0x05c8#32, 0x05cc#32, 0x05ce#32] ++ feSubBaFifoPcs

/-- Exact retired PC sequence of `c1_addsub_ct` (`0x0500`) for `neg = false` vs `neg = true`. -/
def c1AddSubCtPcs (neg : Bool) : List (BitVec 32) :=
  if neg then [0x0500#32, 0x0508#32] ++ feSubBaFifoPcs
  else [0x0500#32, 0x0504#32, 0x0506#32] ++ feAddFifoPcs

theorem feSubBaFifo_cycles_c0 : ed3PicoCycles 0 feSubBaFifoPcs = 455 := by decide +kernel
theorem feAddFifo_cycles_c0   : ed3PicoCycles 0 feAddFifoPcs   = 455 := by decide +kernel
theorem feSubBaFifo_cycles_c1 : ed3PicoCycles 1 feSubBaFifoPcs = 455 := by decide +kernel
theorem feAddFifo_cycles_c1   : ed3PicoCycles 1 feAddFifoPcs   = 455 := by decide +kernel

/-- **Exact PicoRV32 RTL Cycle Balance on `c0_addsub_ct` (`467 == 467` cycles, 0-cycle delta)!** -/
theorem c0AddSubCt_cycles_eq (neg : Bool) :
    ed3PicoCycles 0 (c0AddSubCtPcs neg) = 467 ∧
    (picoCyclesAux (imgOfCore 0) false none (c0AddSubCtPcs neg)).2.1 = false := by
  cases neg <;> decide +kernel

/-- **Exact PicoRV32 RTL Cycle Balance on `c1_addsub_ct` (`467 == 467` cycles, 0-cycle delta)!** -/
theorem c1AddSubCt_cycles_eq (neg : Bool) :
    ed3PicoCycles 1 (c1AddSubCtPcs neg) = 467 ∧
    (picoCyclesAux (imgOfCore 1) false none (c1AddSubCtPcs neg)).2.1 = false := by
  cases neg <;> decide +kernel

/-- `c0AddSubCtPcs` has identical filtered PCs (`[0x05c8#32]`) outside `isAddSubCtPc 0`. -/
theorem c0AddSubCt_filtered_pcs (neg : Bool) :
    (c0AddSubCtPcs neg).filter (fun pc => !isAddSubCtPc 0 pc) = [0x05c8#32] := by
  cases neg <;> decide +kernel

/-- `c1AddSubCtPcs` has identical filtered PCs (`[0x0500#32]`) outside `isAddSubCtPc 1`. -/
theorem c1AddSubCt_filtered_pcs (neg : Bool) :
    (c1AddSubCtPcs neg).filter (fun pc => !isAddSubCtPc 1 pc) = [0x0500#32] := by
  cases neg <;> decide +kernel

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
