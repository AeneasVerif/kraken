/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0Step
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 0 BIO IO Lifter & Unified 1-Step IO Rules (`MlKem3Prod.Core0BioLift`)

Connects `Kraken.RISCV.CTByteSem` (`CtProfile.bao1x`) compute proofs directly to pure
`BioIsa.stepCore` / `KrakenKit.CoreIoExec` over Core 0's contiguous local SRAM block
`[0xa04, 0x1000)` (`383` words = `.rodata[84] ++ gap[27] ++ stack[16] ++ polyA[128] ++
vecBuf[128]`):
1. **`c0_lift_subr`**: one-shot lifter from any `Eventually (byteStepCT ... (c0Subr lo hi) ...)`
   directly to `CoreIoExec 0` + `Core0SramState` + `C0ImemOk` preservation (zero `ExtHashMap.union`
   or `import all` boilerplate!).
2. **Unified 1-Step BIO IO Rules** supporting BOTH 32-bit `ADDI` and 16-bit `c.mv` (`ADD rd x0 rs`)
   and all scratch GPRs `{x0..x15, x26, x27}`:
   `c0_step_fifoPop`, `c0_step_fifoPush`, `c0_step_setEvMask`, `c0_step_evWait`,
   `c0_step_evClr`, `c0_step_evSet`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Pure `BioIsa` Core 0 SRAM State & Contiguous `[0xa04, 0x1000)` Model -/

/-- Zero-Kraken-TCB architectural SRAM & IMEM state for Core 0 (`k4_mlkem3_768_prod_c0`). -/
def Core0SramState (c : BioCoreState) (sh : BioSharedState)
    (st polyA vecBuf : List (BitVec 32)) : Prop :=
  c.trapped = false ∧ c.pendingWb = none ∧
  C0ImemOk sh.imems ∧
  st.length = 16 ∧ polyA.length = 128 ∧ vecBuf.length = 128 ∧
  readBioWords 0 sh c0StackBase 16 = st ∧
  readBioWords 0 sh c0PolyABase 128 = polyA ∧
  readBioWords 0 sh c0VecBufBase 128 = vecBuf

/-- Read an RV32E+scratch (`x0..x15, x26, x27`) register from `BioCoreState`. -/
def getBioScratch (c : BioCoreState) : Reg → BitVec 32
  | .x26 => c.gpioMask
  | .x27 => c.eventMask
  | r => c.regs.get r

/-- Write an RV32E+scratch (`x0..x15, x26, x27`) register in `BioCoreState`. -/
def setBioScratch (c : BioCoreState) (r : Reg) (v : BitVec 32) : BioCoreState :=
  match r with
  | .x26 => { c with gpioMask := v }
  | .x27 => { c with eventMask := v }
  | _ => { c with regs := c.regs.set r v }

/-- Unused 108-byte gap `[0xb54, 0xbc0)` (`27` words) between `.rodata` and stack. -/
def c0GapBase : BitVec 32 := 0xb54#32

/-- Proof-only contiguous `[0xa04, 0x1000)` `Kraken.Mem 32` snapshot of Core 0 local SRAM. -/
noncomputable def c0Dmem (gap st polyA vecBuf : List (BitVec 32)) : Mem 32 :=
  (words32ToBytes (c0RodataWords ++ gap ++ st ++ polyA ++ vecBuf)).At c0RodataBase

private theorem readBioWords_append_split (sh : BioSharedState) (base : BitVec 32) (m n : Nat) :
    readBioWords 0 sh base (m + n) =
      readBioWords 0 sh base m ++ readBioWords 0 sh (base + BitVec.ofNat 32 (4 * m)) n := by
  apply List.ext_getElem (by simp [readBioWords_length])
  intro i hi _
  have hi' : i < m + n := by simpa [readBioWords_length] using hi
  rw [readBioWords_getElem 0 sh base hi']
  by_cases hlt : i < m
  · rw [List.getElem_append_left (by rw [readBioWords_length]; exact hlt),
      readBioWords_getElem 0 sh base hlt]
  · rw [List.getElem_append_right (by rw [readBioWords_length]; omega),
      readBioWords_getElem 0 sh _ (by rw [readBioWords_length]; omega),
      readBioWords_length, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 4 * m + 4 * (i - m) = 4 * i by omega]

theorem c0Dmem_sep {gap st polyA vecBuf : List (BitVec 32)}
    (hgap : gap.length = 27) (hst : st.length = 16)
    (hp : polyA.length = 128) (hv : vecBuf.length = 128) :
    c0Dmem gap st polyA vecBuf =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆
      Eq ((words32ToBytes gap).At c0GapBase) := by
  have hroL := c0RodataWords_length
  have h1 : Eq (c0Dmem gap st polyA vecBuf) =
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes (gap ++ st ++ polyA ++ vecBuf)).At c0GapBase) := by
    unfold c0Dmem
    rw [show c0RodataWords ++ gap ++ st ++ polyA ++ vecBuf =
        c0RodataWords ++ (gap ++ st ++ polyA ++ vecBuf) by simp [List.append_assoc],
      words32ToBytes_append, Mem.At_append_sep _ _ c0RodataBase (by
        simp [words32ToBytes_length, hroL, hgap, hst, hp, hv]),
      words32ToBytes_length, hroL]
    rfl
  have h2 : Eq ((words32ToBytes (gap ++ st ++ polyA ++ vecBuf)).At c0GapBase) =
      Eq ((words32ToBytes gap).At c0GapBase) ⋆
      Eq ((words32ToBytes (st ++ polyA ++ vecBuf)).At c0StackBase) := by
    rw [show gap ++ st ++ polyA ++ vecBuf = gap ++ (st ++ polyA ++
      vecBuf) by simp [List.append_assoc],
      words32ToBytes_append, Mem.At_append_sep _ _ c0GapBase (by
        simp [words32ToBytes_length, hgap, hst, hp, hv]),
      words32ToBytes_length, hgap]
    rfl
  have h3 : Eq ((words32ToBytes (st ++ polyA ++ vecBuf)).At c0StackBase) =
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes (polyA ++ vecBuf)).At c0PolyABase) := by
    rw [List.append_assoc, words32ToBytes_append, Mem.At_append_sep _ _ c0StackBase (by
        simp [words32ToBytes_length, hst, hp, hv]),
      words32ToBytes_length, hst]
    rfl
  have h4 : Eq ((words32ToBytes (polyA ++ vecBuf)).At c0PolyABase) =
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) := by
    rw [words32ToBytes_append, Mem.At_append_sep _ _ c0PolyABase (by
        simp [words32ToBytes_length, hp, hv]),
      words32ToBytes_length, hp]
    rfl
  have h0 : (Eq (c0Dmem gap st polyA vecBuf)) (c0Dmem gap st polyA vecBuf) := rfl
  rw [h1, h2, h3, h4] at h0
  rw [Std.ExtHashMap.sep_comm (Eq ((words32ToBytes gap).At c0GapBase)),
    ← Std.ExtHashMap.sep_assoc, ← Std.ExtHashMap.sep_assoc,
    ← Std.ExtHashMap.sep_assoc] at h0
  exact h0

theorem c0Dmem_local {gap st polyA vecBuf : List (BitVec 32)}
    (hgap : gap.length = 27) (hst : st.length = 16)
    (hp : polyA.length = 128) (hv : vecBuf.length = 128) :
    BioLocalSramDom (c0Dmem gap st polyA vecBuf) :=
  bioLocalSramDom_words _ c0RodataBase (by
    simp only [List.length_append, c0RodataWords_length, hgap, hst, hp, hv]; decide)

theorem c0Dmem_disj_text {gap st polyA vecBuf : List (BitVec 32)}
    (hgap : gap.length = 27) (hst : st.length = 16)
    (hp : polyA.length = 128) (hv : vecBuf.length = 128) :
    ∀ a : BitVec 32, a ∈ c0Dmem gap st polyA vecBuf → ¬ (a.toNat < 2564) := by
  intro a ha
  unfold c0Dmem at ha
  rw [_root_.mem_At_iff, words32ToBytes_length] at ha
  rcases ha with ⟨i, hi, rfl⟩
  simp only [List.length_append, c0RodataWords_length, hgap, hst, hp, hv] at hi
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show c0RodataBase.toNat = 2564 by decide]
  omega

theorem c0Dmem_memAgrees {c : BioCoreState} {sh : BioSharedState}
    {st polyA vecBuf : List (BitVec 32)} (hs : Core0SramState c sh st polyA vecBuf) :
    bioMemAgrees 0 sh (c0Dmem (readBioWords 0 sh c0GapBase 27) st polyA vecBuf) := by
  rcases hs with ⟨_, _, him, _, _, _, hst, hp, hv⟩
  have hall : readBioWords 0 sh c0RodataBase 383 =
      c0RodataWords ++ readBioWords 0 sh c0GapBase 27 ++ st ++ polyA ++ vecBuf := by
    have h1 := readBioWords_append_split sh c0RodataBase 84 299
    have h2 := readBioWords_append_split sh c0GapBase 27 272
    have h3 := readBioWords_append_split sh c0StackBase 16 256
    have h4 := readBioWords_append_split sh c0PolyABase 128 128
    rw [show c0RodataBase + BitVec.ofNat 32 (4 * 84) = c0GapBase by decide] at h1
    rw [show c0GapBase + BitVec.ofNat 32 (4 * 27) = c0StackBase by decide] at h2
    rw [show c0StackBase + BitVec.ofNat 32 (4 * 16) = c0PolyABase by decide] at h3
    rw [show c0PolyABase + BitVec.ofNat 32 (4 * 128) = c0VecBufBase by decide] at h4
    rw [show (383 : Nat) = 84 + 299 by decide, h1, show (299 : Nat) = 27 + 272 by decide, h2,
      show (272 : Nat) = 16 + 256 by decide, h3, show (256 : Nat) = 128 + 128 by decide, h4,
      c0_readBioWords_rodata_of_imem him, hst, hp, hv]
    simp [List.append_assoc]
  unfold c0Dmem
  rw [← hall]
  exact bioMemAgrees_of_readBioWords 0 sh c0RodataBase 383 (by decide) (by decide)

theorem int64_ofNat_eq_zeroExtend (pc : Nat) (hlt : pc < 2 ^ 32) :
    Int64.ofBitVec ((BitVec.ofNat 32 pc).zeroExtend 64) = Int64.ofNat pc := by
  apply Int64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofNat 32 pc).zeroExtend 64).toNat = (BitVec.ofNat 64 pc).toNat
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt (by omega : pc < 2 ^ 64)]

private theorem pc_of_rel_ofBitVec {c : BioCoreState} {ra : BitVec 32}
    (h : Int64.ofBitVec (c.pc.zeroExtend 64) = Int64.ofBitVec (ra.zeroExtend 64)) :
    c.pc = ra := by
  have h1 := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
  simpa [int64_ofBitVec_setWidth32] using h1

/-- **One-Shot Sub-Image Lifter for Core 0 (`c0_lift_subr`):**
lifts ANY `Eventually (byteStepCT .rv32imc CtProfile.bao1x (c0Subr lo hi) ...)` (parameterized
over arbitrary frame `R : Mem 32 → Prop`) directly to `CoreIoExec 0` (exact PC trace
`fetchPcsOfLeak L`, zero IO ops), preserving `Core0SramState` and `C0ImemOk`! -/
theorem c0_lift_subr {lo hi pc₀ : Nat} {ra : BitVec 32}
    {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st₀ polyA₀ vecBuf₀ : List (BitVec 32)} {L : LeakTrace 32}
    (P : RegFile 32 → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) → Prop)
    (hle : lo ≤ hi) (hhi : hi ≤ 2564) (hpc₀ : pc₀ < 2564) (hev₀ : pc₀ % 2 = 0)
    (hpure : BioImagePureRv32eScratch (c0Subr lo hi) (BitVec.ofNat 32 lo))
    (hs₀ : Core0SramState c₀ sh₀ st₀ polyA₀ vecBuf₀)
    (hpc : c₀.pc = BitVec.ofNat 32 pc₀)
    (hev : ∀ (d : MachineData 32) (R : Mem 32 → Prop),
      d.regs = c₀.toScratchRegFile →
      (d.dmem =⋆
        Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
        Eq ((words32ToBytes st₀).At c0StackBase) ⋆
        Eq ((words32ToBytes polyA₀).At c0PolyABase) ⋆
        Eq ((words32ToBytes vecBuf₀).At c0VecBufBase) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr lo hi) (BitVec.ofNat 32 lo))
        (fun st =>
          st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
          (∃ st₁ polyA₁ vecBuf₁ : List (BitVec 32),
            st₁.length = 16 ∧ polyA₁.length = 128 ∧ vecBuf₁.length = 128 ∧
            (st.ms.data.dmem =⋆
              Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
              Eq ((words32ToBytes st₁).At c0StackBase) ⋆
              Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
              Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R) ∧
            P st.ms.data.regs st₁ polyA₁ vecBuf₁) ∧
          st.leak = [] ++ L)
        ⟨⟨d, Int64.ofNat pc₀⟩, []⟩) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (st₁ polyA₁ vecBuf₁ : List (BitVec 32))
      (rf₁ : RegFile 32),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
        CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ [] (fetchPcsOfLeak L)) ∧
      Core0SramState c₁ sh₁ st₁ polyA₁ vecBuf₁ ∧
      c₁.pc = ra ∧
      (∀ r : Reg, r.toNat < 16 → c₁.regs.get r = rf₁.get r) ∧
      c₁.gpioMask = rf₁.get .x26 ∧ c₁.eventMask = rf₁.get .x27 ∧
      P rf₁ st₁ polyA₁ vecBuf₁ ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  have hstL := hs₀.2.2.2.1; have hpL := hs₀.2.2.2.2.1; have hvL := hs₀.2.2.2.2.2.1
  let gap := readBioWords 0 sh₀ c0GapBase 27
  have hgapL : gap.length = 27 := readBioWords_length 0 sh₀ c0GapBase 27
  let d₀ : MachineData 32 := ⟨c₀.toScratchRegFile, c0Dmem gap st₀ polyA₀ vecBuf₀, {}⟩
  let R₀ : Mem 32 → Prop := Eq ((words32ToBytes gap).At c0GapBase)
  have hrel₀ : BioKrakenRelScratch 0 c0TextBytes 0#32 c₀ sh₀ ⟨d₀, Int64.ofNat pc₀⟩ :=
    ⟨⟨hs₀.1, hs₀.2.1,
      (by rw [hpc]; simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_zero,
            decide_eq_false_iff_not]; omega),
      (by rw [hpc]; exact (int64_ofNat_eq_zeroExtend pc₀ (by omega)).symm),
      fun r hr => c₀.toScratchRegFile_get_lt16 hr,
      c0Dmem_memAgrees hs₀,
      bioLocalSramDom_implies_noAliasDom (c0Dmem_local hgapL hstL hpL hvL),
      c0_bioCodeMatchesImage_of_imem hs₀.2.2.1,
      fun a ha ⟨_, hlt⟩ => c0Dmem_disj_text hgapL hstL hpL hvL a ha
        (by rw [c0TextBytes_size] at hlt; simp at hlt; omega)⟩,
     c₀.toScratchRegFile_get_x26, c₀.toScratchRegFile_get_x27⟩
  obtain ⟨c₁, sh₁, ks₁, hExec, hrel₁, hpc₁, ⟨st₁, polyA₁, vecBuf₁, hst₁L, hp₁L, hv₁L, hdm₁, hP⟩,
      _, hoff₁⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms => ∃ st₁ polyA₁ vecBuf₁ : List (BitVec 32),
        st₁.length = 16 ∧ polyA₁.length = 128 ∧ vecBuf₁.length = 128 ∧
        (ms.data.dmem =⋆
          Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
          Eq ((words32ToBytes st₁).At c0StackBase) ⋆
          Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
          Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R₀) ∧
        P ms.data.regs st₁ polyA₁ vecBuf₁)
      (c0Subr_subImageAt lo hi hle hhi) hpure hrel₀ (c0Dmem_local hgapL hstL hpL hvL)
      (hev d₀ R₀ rfl (c0Dmem_sep hgapL hstL hpL hvL))
  have hpcEq : c₁.pc = ra := pc_of_rel_ofBitVec (hrel₁.pcEq.symm.trans hpc₁)
  have him₁ : C0ImemOk sh₁.imems :=
    c0_imemOk_preserved hs₀.2.2.1 (c0Dmem_disj_text hgapL hstL hpL hvL) hoff₁ hrel₁.memEq
      (by have : ks₁.data.dmem =⋆ Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            (Eq ((words32ToBytes st₁).At c0StackBase) ⋆
             Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
             Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R₀) := by ecancel
          exact this)
  have hstR : readBioWords 0 sh₁ c0StackBase 16 = st₁ := by
    have hsep : ks₁.data.dmem =⋆ Eq ((words32ToBytes st₁).At c0StackBase) ⋆
        (Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
         Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
         Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R₀) := by ecancel
    simpa [hst₁L] using bioMemAgrees_readBioWords_sep (by decide) (by rw [hst₁L]; decide)
      hrel₁.memEq hsep
  have hpR : readBioWords 0 sh₁ c0PolyABase 128 = polyA₁ := by
    have hsep : ks₁.data.dmem =⋆ Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆
        (Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
         Eq ((words32ToBytes st₁).At c0StackBase) ⋆
         Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆ R₀) := by ecancel
    simpa [hp₁L] using bioMemAgrees_readBioWords_sep (by decide) (by rw [hp₁L]; decide)
      hrel₁.memEq hsep
  have hvR : readBioWords 0 sh₁ c0VecBufBase 128 = vecBuf₁ := by
    have hsep : ks₁.data.dmem =⋆ Eq ((words32ToBytes vecBuf₁).At c0VecBufBase) ⋆
        (Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
         Eq ((words32ToBytes st₁).At c0StackBase) ⋆
         Eq ((words32ToBytes polyA₁).At c0PolyABase) ⋆ R₀) := by ecancel
    simpa [hv₁L] using bioMemAgrees_readBioWords_sep (by decide) (by rw [hv₁L]; decide)
      hrel₁.memEq hsep
  have hcomm :=
    (hExec (List.replicate (fetchPcsOfLeak L).length 0#30) List.length_replicate).comm_eq
  exact ⟨c₁, sh₁, st₁, polyA₁, vecBuf₁, ks₁.data.regs, hExec,
    ⟨hrel₁.notTrapped, hrel₁.noPending, him₁, hst₁L, hp₁L, hv₁L, hstR, hpR, hvR⟩,
    hpcEq, fun r hr => (hrel₁.regsEq r hr).symm, hrel₁.x26Eq.symm, hrel₁.x27Eq.symm, hP,
    hcomm.1, hcomm.2.1, hcomm.2.2.1⟩

/-! ## 2. Exact Fetch/Decode & Unified 1-Step BIO IO Rules (`ADDI` & `c.mv`/`ADD`) -/

theorem c0_bioFetchHalf_eq {sh : BioSharedState} (him : C0ImemOk sh.imems)
    (pcNat : Nat) (hhi : pcNat + 2 ≤ 2564) (hev : pcNat % 2 = 0) :
    bioFetchHalf 0 sh (BitVec.ofNat 32 pcNat &&& ~~~1#32) = c0HwAt (pcNat / 2) := by
  have hcode := c0_bioCodeMatchesImage_of_imem him
  have hal : BitVec.ofNat 32 pcNat &&& ~~~1#32 = BitVec.ofNat 32 pcNat := by wnf_omega
  rw [hal]
  have hbyte : ∀ k, pcNat + k < 2564 →
      bioReadByte 0 sh (BitVec.ofNat 32 (pcNat + k)) = (c0ByteAt (pcNat + k)).toBitVec :=
    fun k hk => by
      have h := hcode.2.2 (pcNat + k) (by rw [c0TextBytes_size]; exact hk)
      rw [BitVec.zero_add, byteAt_c0TextBytes (pcNat + k) hk] at h
      exact h
  have hword : bioReadWord32 0 sh (BitVec.ofNat 32 (pcNat + 1)) =
      bioReadWord32 0 sh (BitVec.ofNat 32 pcNat) := by
    unfold bioReadWord32 routeAddr
    have : BitVec.ofNat 32 (pcNat + 1) &&& ~~~3#32 = BitVec.ofNat 32 pcNat &&& ~~~3#32 := by
      wnf_omega
    rw [this]
  have h0 := hbyte 0 (by omega)
  have h1 := hbyte 1 (by omega)
  simp only [Nat.add_zero] at h0
  unfold bioFetchHalf bioReadHalf
  unfold bioReadByte at h0 h1
  rw [hword] at h1
  have hl0 : ((BitVec.ofNat 32 pcNat).extractLsb' 0 2).toNat = pcNat % 4 := by wnf_omega
  have hl1 : ((BitVec.ofNat 32 (pcNat + 1)).extractLsb' 0 2).toNat = (pcNat + 1) % 4 := by
    wnf_omega
  have hbit1 : (BitVec.ofNat 32 pcNat).getLsbD 1 = decide ((pcNat / 2) % 2 = 1) := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pcNat < 2 ^ 32),
      Nat.testBit_eq_decide_div_mod_eq]
  rw [hl0] at h0; rw [hl1] at h1; rw [hbit1]
  have hmod : pcNat % 4 = 0 ∨ pcNat % 4 = 2 := by omega
  rcases hmod with hm | hm
  · have h1m : (pcNat + 1) % 4 = 1 := by omega
    have hb : decide ((pcNat / 2) % 2 = 1) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [hm] at h0; rw [h1m] at h1; rw [hb]
    change (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 0 8 = _ at h0
    change (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 8 8 = _ at h1
    change (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 0 16 = _
    have heq : (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 0 16 =
        (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 8 8 ++
        (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 0 8 := by wnf_bv
    rw [heq, h1, h0]
    unfold c0ByteAt
    simp only [show (pcNat + 1) / 2 = pcNat / 2 by omega,
      show ¬((pcNat + 1) % 2 = 0) by omega, hev, ↓reduceIte]
    generalize c0HwAt (pcNat / 2) = hw; wnf_bv
  · have h1m : (pcNat + 1) % 4 = 3 := by omega
    have hb : decide ((pcNat / 2) % 2 = 1) = true := by
      simp only [decide_eq_true_eq]; omega
    rw [hm] at h0; rw [h1m] at h1; rw [hb]
    change (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 16 8 = _ at h0
    change (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 24 8 = _ at h1
    change (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 16 16 = _
    have heq : (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 16 16 =
        (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 24 8 ++
        (bioReadWord32 0 sh (BitVec.ofNat 32 pcNat)).extractLsb' 16 8 := by wnf_bv
    rw [heq, h1, h0]
    unfold c0ByteAt
    simp only [show (pcNat + 1) / 2 = pcNat / 2 by omega,
      show ¬((pcNat + 1) % 2 = 0) by omega, hev, ↓reduceIte]
    generalize c0HwAt (pcNat / 2) = hw; wnf_bv

theorem c0_bioFetchWord32_eq {sh : BioSharedState} (him : C0ImemOk sh.imems)
    (pcNat : Nat) (hhi : pcNat + 4 ≤ 2564) (hev : pcNat % 2 = 0) :
    bioFetchWord32 0 sh (BitVec.ofNat 32 pcNat &&& ~~~1#32) =
      c0HwAt (pcNat / 2 + 1) ++ c0HwAt (pcNat / 2) := by
  have hal : BitVec.ofNat 32 pcNat &&& ~~~1#32 = BitVec.ofNat 32 pcNat := by wnf_omega
  have hal2 : BitVec.ofNat 32 (pcNat + 2) &&& ~~~1#32 = BitVec.ofNat 32 (pcNat + 2) := by wnf_omega
  have h1 := c0_bioFetchHalf_eq him pcNat (by omega) hev
  have h2 := c0_bioFetchHalf_eq him (pcNat + 2) (by omega) (by omega)
  rw [hal] at h1 ⊢; rw [hal2] at h2
  unfold bioFetchWord32
  rw [show BitVec.ofNat 32 pcNat + 2#32 = BitVec.ofNat 32 (pcNat + 2) from
    (BitVec.ofNat_add pcNat 2).symm]
  change bioFetchHalf 0 sh (BitVec.ofNat 32 (pcNat + 2)) ++
    bioFetchHalf 0 sh (BitVec.ofNat 32 pcNat) = c0HwAt (pcNat / 2 + 1) ++ c0HwAt (pcNat / 2)
  rw [h2, h1, show (pcNat + 2) / 2 = pcNat / 2 + 1 by omega]

/-- Decidable check that Core 0 instruction at `pcNat` decodes to a well-formed `(sz, op)`. -/
def checkC0Decode (pcNat sz : Nat) (op : Operation) : Bool :=
  let loHw := c0HwAt (pcNat / 2)
  let w32 := if sz == 4 then c0HwAt (pcNat / 2 + 1) ++ loHw else 0#16 ++ loHw
  match bioDecode loHw w32 with
  | some d => decide (d.size = sz ∧ d.instr.op = op) && bioWellFormedInstr d
  | none => false

theorem c0_bioDecode_spec {sh : BioSharedState} (him : C0ImemOk sh.imems)
    (pcNat sz : Nat) (op : Operation)
    (hsz : sz = 2 ∨ sz = 4) (hhi : pcNat + sz ≤ 2564) (hev : pcNat % 2 = 0)
    (hchk : checkC0Decode pcNat sz op = true) :
    ∃ d : DecodedBioInstr,
      bioDecode (bioFetchHalf 0 sh (BitVec.ofNat 32 pcNat &&& ~~~1#32))
        (bioFetchWord32 0 sh (BitVec.ofNat 32 pcNat &&& ~~~1#32)) = some d ∧
      d.size = sz ∧ d.instr.op = op ∧ bioWellFormedInstr d = true := by
  unfold checkC0Decode at hchk
  rcases hsz with rfl | rfl
  · simp only [show (2 == 4) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hchk
    cases hd : bioDecode (c0HwAt (pcNat / 2)) (0#16 ++ c0HwAt (pcNat / 2)) with
    | none => rw [hd] at hchk; exact absurd hchk Bool.false_ne_true
    | some d =>
      rw [hd] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      have h16 : ((c0HwAt (pcNat / 2)).extractLsb' 0 2 == 3#2) = false := by
        unfold bioDecode at hd
        cases hq : ((c0HwAt (pcNat / 2)).extractLsb' 0 2 == 3#2)
        · rfl
        · rw [hq] at hd; dsimp only at hd
          cases h32 : decode32 .RV32 (0#16 ++ c0HwAt (pcNat / 2)) <;> rw [h32] at hd
          · cases hd
          · rename_i ins
            cases hs : isBioSupportedOp ins.op
            · simp [hs] at hd
            · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd
              rw [← hd] at hchk; cases hchk.1.1
      rw [c0_bioFetchHalf_eq him pcNat hhi hev]
      refine ⟨d, ?_, hchk.1.1, hchk.1.2, hchk.2⟩
      unfold bioDecode at hd ⊢
      simp only [h16, Bool.false_eq_true, ↓reduceIte] at hd ⊢
      exact hd
  · simp only [beq_self_eq_true, ↓reduceIte] at hchk
    cases hd : bioDecode (c0HwAt (pcNat / 2)) (c0HwAt (pcNat / 2 + 1) ++ c0HwAt (pcNat / 2)) with
    | none => rw [hd] at hchk; exact absurd hchk Bool.false_ne_true
    | some d =>
      rw [hd] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rw [c0_bioFetchHalf_eq him pcNat (by omega) hev, c0_bioFetchWord32_eq him pcNat hhi hev]
      exact ⟨d, hd, hchk.1.1, hchk.1.2, hchk.2⟩

private theorem and_not1_idemp (a : BitVec 32) : (a &&& ~~~1#32) &&& ~~~1#32 = a &&& ~~~1#32 := by
  wnf_bv

private theorem execBioDatapathOp_mvForm (cid : CoreId) (s : BioSharedState) (er : RegFile 32)
    (pc : BitVec 32) (rd rs : Reg) (sz : Nat) (hrd0 : rd ≠ .x0) (isAdd : Bool) :
    let op := if isAdd then Operation.ADD rd .x0 rs else Operation.ADDI rd rs (.int64 0)
    let nextPc := (pc + BitVec.ofNat 32 sz) &&& ~~~1#32
    execBioDatapathOp cid s er pc op sz (some rd) = some (nextPc, some (er.get rs), s) := by
  cases isAdd
  · change execBioDatapathOp cid s er pc (.ADDI rd rs (.int64 0)) sz (some rd) = _
    dsimp only [execBioDatapathOp, Operation.interp, MachineData.setReg, evalBioEffects,
      ConstExpr.interp!, Config.bits, Xlen.bits, isFenceOp, Option.map]
    simp only [int64_ofBitVec_setWidth32, and_not1_idemp, Bool.false_eq_true, ↓reduceIte,
      RegFile.get_set_same _ hrd0, int64_zero_setWidth32, BitVec.add_zero]
  · change execBioDatapathOp cid s er pc (.ADD rd .x0 rs) sz (some rd) = _
    dsimp only [execBioDatapathOp, Operation.interp, MachineData.setReg, evalBioEffects,
      Config.bits, Xlen.bits, isFenceOp, Option.map]
    simp only [int64_ofBitVec_setWidth32, and_not1_idemp, Bool.false_eq_true, ↓reduceIte,
      RegFile.get_set_same _ hrd0, RegFile.get_x0, BitVec.zero_add]

private theorem opArchRd_mvForm (rd rs : Reg) (hrd0 : rd ≠ .x0) (isAdd : Bool) :
    opArchRd (if isAdd then Operation.ADD rd .x0 rs else Operation.ADDI rd rs (.int64 0)) =
      some rd := by
  cases isAdd <;> (cases rd <;> first | exact absurd rfl hrd0 | rfl)

private theorem archFifoRdMask_mvForm (rd rs : Reg) (isAdd : Bool) :
    archFifoRdMask (if isAdd then Operation.ADD rd .x0 rs else Operation.ADDI rd rs (.int64 0)) =
      fifoMaskOfReg rs := by
  cases isAdd
  · change (fifoMaskOfReg rs ||| 0#4) = fifoMaskOfReg rs
    exact BitVec.or_zero
  · change (fifoMaskOfReg .x0 ||| fifoMaskOfReg rs) = fifoMaskOfReg rs
    exact BitVec.zero_or

private theorem archEventRd_mvForm (rd rs : Reg) (isAdd : Bool) :
    archEventRd (if isAdd then Operation.ADD rd .x0 rs else Operation.ADDI rd rs (.int64 0)) =
      (rs == .x30) := by
  cases isAdd
  · change ((rs == .x30) || false) = (rs == .x30)
    exact Bool.or_false _
  · change ((Reg.x0 == Reg.x30) || (rs == Reg.x30)) = _
    rfl

private theorem archEvalRegs_mvForm_get (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (rd rs : Reg) (isAdd : Bool) :
    (archEvalRegs cid c sh env
      (if isAdd then Operation.ADD rd .x0 rs else Operation.ADDI rd rs (.int64 0))).get rs =
      readBioReg cid c sh env rs := by
  cases isAdd
  · change (archEvalRegs cid c sh env (.ADDI rd rs (.int64 0))).get rs = _
    unfold archEvalRegs; dsimp only [opSrcRegs]
    by_cases h16 : rs.toNat ≥ 16
    · have hne0 : rs ≠ .x0 := fun h => by rw [h] at h16; exact absurd h16 (by decide)
      rw [ite_eq_left h16, RegFile.get_set_same _ hne0]
    · rw [ite_eq_right h16, BioRegs.toRegFile_get_lt16 _ (by omega)]
      cases rs <;> first | rfl | exact absurd (by decide) h16
  · change (archEvalRegs cid c sh env (.ADD rd .x0 rs)).get rs = _
    unfold archEvalRegs; dsimp only [opSrcRegs]
    rw [ite_eq_right (by decide : ¬ Reg.toNat .x0 ≥ 16)]
    by_cases h16 : rs.toNat ≥ 16
    · have hne0 : rs ≠ .x0 := fun h => by rw [h] at h16; exact absurd h16 (by decide)
      rw [ite_eq_left h16, RegFile.get_set_same _ hne0]
    · rw [ite_eq_right h16, BioRegs.toRegFile_get_lt16 _ (by omega)]
      cases rs <;> first | rfl | exact absurd (by decide) h16

private theorem readBioReg_scratch (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (r : Reg) (hr : isRv32eScratchReg r = true) :
    readBioReg cid c sh env r = getBioScratch c r := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem applyDeviceWrite_scratch (c : BioCoreState) (sh : BioSharedState) (r : Reg)
    (v : BitVec 32) (hr : isRv32eScratchReg r = true) (hr0 : r ≠ .x0) :
    applyDeviceWrite c sh r v = (setBioScratch c r v, sh) := by
  cases r <;> first | exact absurd rfl hr0 | rfl | exact absurd hr (by decide)

private theorem checkWriteBlock_scratch (sh : BioSharedState) (env : BioCoreEnv) (r : Reg)
    (hr : isRv32eScratchReg r = true) : checkWriteBlock sh env r = none := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem fifoMaskOfReg_scratch (r : Reg) (hr : isRv32eScratchReg r = true) :
    fifoMaskOfReg r = 0#4 := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem scratch_not_x30 (r : Reg) (hr : isRv32eScratchReg r = true) : (r == .x30) =
  false := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem firstEmptyFifo_zero' (sh : BioSharedState) : firstEmptyFifo sh 0#4 = none := rfl

private theorem popMaskedFifos_zero' (sh : BioSharedState) : popMaskedFifos sh 0#4 = sh := by
  cases sh; rfl

private theorem fifoReg_ne_x0 (fid : FifoId) : fifoReg fid ≠ .x0 := by
  revert fid; decide

/-- General 1-step Core 0 FIFO pop (`ADDI rd, x(16+fid), 0` or `c.mv rd, x(16+fid)`) into ANY
scratch reg `rd ∈ {x1..x15, x26, x27}`. -/
theorem c0_step_fifoPop {c : BioCoreState} {sh : BioSharedState} {d : DecodedBioInstr}
    {fid : FifoId} {rd : Reg} {isAdd : Bool} {v : BitVec 32} {rest : List (BitVec 32)}
    (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op =
      if isAdd then .ADD rd .x0 (fifoReg fid) else .ADDI rd (fifoReg fid) (.int64 0))
    (hrd0 : rd ≠ .x0) (hrdSc : isRv32eScratchReg rd = true)
    (hent : (sh.fifos.get fid).entries = v :: rest) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec 0 c sh [clk] { setBioScratch c rd v with pc := nextPc }
      { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
      [.fifoPop fid v] [c.pc] := by
  have hr : (sh.fifos.get fid).readable = true := by simp [BioFifo.readable, hent]
  have hv : (sh.fifos.get fid).peek = v := by
    cases hf : sh.fifos.get fid with | mk es _ => simp only [hf] at hent; simp [BioFifo.peek, hent]
  have hstepG : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore 0 c { sh with gpio := g } e =
        ({ setBioScratch c rd v with
            pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2, gpio := g }, .stepped) := by
    intro g e
    let shg : BioSharedState := { sh with gpio := g }
    have hdecg : bioDecode (bioFetchHalf 0 shg (c.pc &&& ~~~1#32))
        (bioFetchWord32 0 shg (c.pc &&& ~~~1#32)) = some d := hdec
    rw [stepCore_eq_clean_of_wellFormed 0 c shg e hnt hnp hdecg hwf, hop]
    unfold stepCoreCleanOp
    have hrb : checkArchReadBlock c shg
        (if isAdd then .ADD rd .x0 (fifoReg fid) else .ADDI rd (fifoReg fid) (.int64 0)) = none :=
          by
      unfold checkArchReadBlock
      rw [archFifoRdMask_mvForm, archEventRd_mvForm]
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ =>
        change (match firstEmptyFifo shg 0b0001#4 with
          | some f => some (BlockReason.fifoEmpty f) | none => none) = none
        unfold firstEmptyFifo; rw [show (shg.fifos.get ⟨0, by decide⟩).readable = true from hr]; rfl
      | 1, _ =>
        change (match firstEmptyFifo shg 0b0010#4 with
          | some f => some (BlockReason.fifoEmpty f) | none => none) = none
        unfold firstEmptyFifo; rw [show (shg.fifos.get ⟨1, by decide⟩).readable = true from hr]; rfl
      | 2, _ =>
        change (match firstEmptyFifo shg 0b0100#4 with
          | some f => some (BlockReason.fifoEmpty f) | none => none) = none
        unfold firstEmptyFifo; rw [show (shg.fifos.get ⟨2, by decide⟩).readable = true from hr]; rfl
      | 3, _ =>
        change (match firstEmptyFifo shg 0b1000#4 with
          | some f => some (BlockReason.fifoEmpty f) | none => none) = none
        unfold firstEmptyFifo; rw [show (shg.fifos.get ⟨3, by decide⟩).readable = true from hr]; rfl
      | _ + 4, hn => omega
    have hpop : popMaskedFifos shg (archFifoRdMask
        (if isAdd then .ADD rd .x0 (fifoReg fid) else .ADDI rd (fifoReg fid) (.int64 0))) =
        { shg with fifos := shg.fifos.set fid (shg.fifos.get fid).pop.2 } := by
      rw [archFifoRdMask_mvForm]
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ => change popMaskedFifos shg 0b0001#4 = _; unfold popMaskedFifos; rfl
      | 1, _ => change popMaskedFifos shg 0b0010#4 = _; unfold popMaskedFifos; rfl
      | 2, _ => change popMaskedFifos shg 0b0100#4 = _; unfold popMaskedFifos; rfl
      | 3, _ => change popMaskedFifos shg 0b1000#4 = _; unfold popMaskedFifos; rfl
      | _ + 4, hn => omega
    have hread : readBioReg 0 c shg e (fifoReg fid) = v := by
      rw [← hv]
      rcases fid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      | _ + 4, hn => omega
    rw [hrb, hpop, opArchRd_mvForm rd _ hrd0 isAdd]
    dsimp only
    rw [execBioDatapathOp_mvForm 0 _ _ _ rd _ d.size hrd0 isAdd, archEvalRegs_mvForm_get, hread]
    dsimp only
    rw [checkWriteBlock_scratch _ _ rd hrdSc]
    dsimp only
    rw [applyDeviceWrite_scratch c _ rd v hrdSc hrd0]
  have hstep : ∀ e, stepCore 0 c sh e =
      ({ setBioScratch c rd v with
          pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
       { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped) := fun e => by
    simpa using hstepG sh.gpio e
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum 0 c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (fun env g => by dsimp only; rw [hstep env, hstepG g env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- General 1-step Core 0 FIFO push (`ADDI x(16+fid), rs, 0` or `c.mv x(16+fid), rs`) from ANY
scratch reg `rs ∈ {x0..x15, x26, x27}`. -/
theorem c0_step_fifoPush {c : BioCoreState} {sh : BioSharedState} {d : DecodedBioInstr}
    {fid : FifoId} {rs : Reg} {isAdd : Bool} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op =
      if isAdd then .ADD (fifoReg fid) .x0 rs else .ADDI (fifoReg fid) rs (.int64 0))
    (hrsSc : isRv32eScratchReg rs = true) (hw : (sh.fifos.get fid).writable = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let v := getBioScratch c rs
    CoreIoExec 0 c sh [clk] { c with pc := nextPc }
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }
      [.fifoPush fid v] [c.pc] := by
  have hstepG : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore 0 c { sh with gpio := g } e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (getBioScratch c rs)),
                   gpio := g }, .stepped) := by
    intro g e
    let shg : BioSharedState := { sh with gpio := g }
    rw [stepCore_eq_clean_of_wellFormed 0 c shg e hnt hnp hdec hwf, hop]
    unfold stepCoreCleanOp
    have hrb : checkArchReadBlock c shg
        (if isAdd then .ADD (fifoReg fid) .x0 rs else .ADDI (fifoReg fid) rs (.int64 0)) = none :=
          by
      unfold checkArchReadBlock
      rw [archFifoRdMask_mvForm, fifoMaskOfReg_scratch rs hrsSc, firstEmptyFifo_zero',
        archEventRd_mvForm, scratch_not_x30 rs hrsSc]; rfl
    have hpop : popMaskedFifos shg (archFifoRdMask
        (if isAdd then .ADD (fifoReg fid) .x0 rs else .ADDI (fifoReg fid) rs (.int64 0))) = shg :=
          by
      rw [archFifoRdMask_mvForm, fifoMaskOfReg_scratch rs hrsSc, popMaskedFifos_zero']
    rw [hrb, hpop, opArchRd_mvForm _ rs (fifoReg_ne_x0 fid) isAdd]
    dsimp only
    rw [execBioDatapathOp_mvForm 0 _ _ _ _ rs d.size (fifoReg_ne_x0 fid) isAdd,
      archEvalRegs_mvForm_get, readBioReg_scratch 0 c shg e rs hrsSc]
    dsimp only
    rcases fid with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ => dsimp only [fifoReg, checkWriteBlock]; rw [hw]; rfl
    | _ + 4, hn => omega
  have hstep : ∀ e, stepCore 0 c sh e =
      ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
       { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (getBioScratch c rs)) },
       .stepped) := fun e => by simpa using hstepG sh.gpio e
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum 0 c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (fun env g => by dsimp only; rw [hstep env, hstepG g env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- General 1-step Core 0 `setEvMask` (`ADDI x27, rs, 0` or `c.mv x27, rs`). -/
theorem c0_step_setEvMask {c : BioCoreState} {sh : BioSharedState} {d : DecodedBioInstr}
    {rs : Reg} {isAdd : Bool} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = if isAdd then .ADD .x27 .x0 rs else .ADDI .x27 rs (.int64 0))
    (hrsSc : isRv32eScratchReg rs = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec 0 c sh [clk]
      { c with pc := nextPc, eventMask := getBioScratch c rs } sh [] [c.pc] := by
  have hstepG : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore 0 c { sh with gpio := g } e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  eventMask := getBioScratch c rs }, { sh with gpio := g }, .stepped) := by
    intro g e
    let shg : BioSharedState := { sh with gpio := g }
    rw [stepCore_eq_clean_of_wellFormed 0 c shg e hnt hnp hdec hwf, hop]
    unfold stepCoreCleanOp
    have hrb : checkArchReadBlock c shg
        (if isAdd then .ADD .x27 .x0 rs else .ADDI .x27 rs (.int64 0)) = none := by
      unfold checkArchReadBlock
      rw [archFifoRdMask_mvForm, fifoMaskOfReg_scratch rs hrsSc, firstEmptyFifo_zero',
        archEventRd_mvForm, scratch_not_x30 rs hrsSc]; rfl
    have hpop : popMaskedFifos shg (archFifoRdMask
        (if isAdd then .ADD .x27 .x0 rs else .ADDI .x27 rs (.int64 0))) = shg := by
      rw [archFifoRdMask_mvForm, fifoMaskOfReg_scratch rs hrsSc, popMaskedFifos_zero']
    rw [hrb, hpop, opArchRd_mvForm .x27 rs (by decide) isAdd]
    dsimp only
    rw [execBioDatapathOp_mvForm 0 _ _ _ .x27 rs d.size (by decide) isAdd,
      archEvalRegs_mvForm_get, readBioReg_scratch 0 c shg e rs hrsSc]
    rfl
  have hstep : ∀ e, stepCore 0 c sh e =
      ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                eventMask := getBioScratch c rs }, sh, .stepped) := fun e => by
    simpa using hstepG sh.gpio e
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum 0 c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (fun env g => by dsimp only; rw [hstep env, hstepG g env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- General 1-step Core 0 `evWait` (`ADDI rd, x30, 0` or `c.mv rd, x30`). -/
theorem c0_step_evWait {c : BioCoreState} {sh : BioSharedState} {d : DecodedBioInstr}
    {rd : Reg} {isAdd : Bool} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = if isAdd then .ADD rd .x0 .x30 else .ADDI rd .x30 (.int64 0))
    (hrd0 : rd ≠ .x0) (hrdSc : isRv32eScratchReg rd = true)
    (hready : c.eventMask = 0#32 ∨ (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec 0 c sh [clk] { setBioScratch c rd sh.aggregatedEvents with pc := nextPc } sh
      [.evWait c.eventMask sh.aggregatedEvents] [c.pc] := by
  have hstepG : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore 0 c { sh with gpio := g } e =
        ({ setBioScratch c rd sh.aggregatedEvents with
            pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         { sh with gpio := g }, .stepped) := by
    intro g e
    let shg : BioSharedState := { sh with gpio := g }
    rw [stepCore_eq_clean_of_wellFormed 0 c shg e hnt hnp hdec hwf, hop]
    unfold stepCoreCleanOp
    have hrb : checkArchReadBlock c shg
        (if isAdd then .ADD rd .x0 .x30 else .ADDI rd .x30 (.int64 0)) = none := by
      unfold checkArchReadBlock
      rw [archFifoRdMask_mvForm, show fifoMaskOfReg .x30 = 0#4 from rfl, firstEmptyFifo_zero',
        archEventRd_mvForm]
      dsimp only
      rcases hready with h0 | hnz
      · rw [h0]; rfl
      · rw [show shg.aggregatedEvents = sh.aggregatedEvents from rfl, beq_false_of_ne hnz,
          Bool.and_false]; rfl
    have hpop : popMaskedFifos shg (archFifoRdMask
        (if isAdd then .ADD rd .x0 .x30 else .ADDI rd .x30 (.int64 0))) = shg := by
      rw [archFifoRdMask_mvForm, show fifoMaskOfReg .x30 = 0#4 from rfl, popMaskedFifos_zero']
    rw [hrb, hpop, opArchRd_mvForm rd .x30 hrd0 isAdd]
    dsimp only
    rw [execBioDatapathOp_mvForm 0 _ _ _ rd .x30 d.size hrd0 isAdd,
      archEvalRegs_mvForm_get, show readBioReg 0 c shg e .x30 = sh.aggregatedEvents from rfl]
    dsimp only
    rw [checkWriteBlock_scratch _ _ rd hrdSc]
    dsimp only
    rw [applyDeviceWrite_scratch c shg rd sh.aggregatedEvents hrdSc hrd0]
  have hstep : ∀ e, stepCore 0 c sh e =
      ({ setBioScratch c rd sh.aggregatedEvents with
          pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 }, sh, .stepped) :=
    fun e => by simpa using hstepG sh.gpio e
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum 0 c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (fun env g => by dsimp only; rw [hstep env, hstepG g env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- General 1-step Core 0 `evClr` (`ADDI x29, rs, 0` or `c.mv x29, rs`). -/
theorem c0_step_evClr {c : BioCoreState} {sh : BioSharedState} {d : DecodedBioInstr}
    {rs : Reg} {isAdd : Bool} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = if isAdd then .ADD .x29 .x0 rs else .ADDI .x29 rs (.int64 0))
    (hrsSc : isRv32eScratchReg rs = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let m24 := (getBioScratch c rs).extractLsb' 0 24
    CoreIoExec 0 c sh [clk] { c with pc := nextPc }
      { sh with eventBits := sh.eventBits &&& ~~~m24 } [.evClr m24] [c.pc] := by
  have hstepG : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore 0 c { sh with gpio := g } e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         { sh with eventBits := sh.eventBits &&& ~~~((getBioScratch c rs).extractLsb' 0 24),
                   gpio := g }, .stepped) := by
    intro g e
    let shg : BioSharedState := { sh with gpio := g }
    rw [stepCore_eq_clean_of_wellFormed 0 c shg e hnt hnp hdec hwf, hop]
    unfold stepCoreCleanOp
    have hrb : checkArchReadBlock c shg
        (if isAdd then .ADD .x29 .x0 rs else .ADDI .x29 rs (.int64 0)) = none := by
      unfold checkArchReadBlock
      rw [archFifoRdMask_mvForm, fifoMaskOfReg_scratch rs hrsSc, firstEmptyFifo_zero',
        archEventRd_mvForm, scratch_not_x30 rs hrsSc]; rfl
    have hpop : popMaskedFifos shg (archFifoRdMask
        (if isAdd then .ADD .x29 .x0 rs else .ADDI .x29 rs (.int64 0))) = shg := by
      rw [archFifoRdMask_mvForm, fifoMaskOfReg_scratch rs hrsSc, popMaskedFifos_zero']
    rw [hrb, hpop, opArchRd_mvForm .x29 rs (by decide) isAdd]
    dsimp only
    rw [execBioDatapathOp_mvForm 0 _ _ _ .x29 rs d.size (by decide) isAdd,
      archEvalRegs_mvForm_get, readBioReg_scratch 0 c shg e rs hrsSc]
    rfl
  have hstep : ∀ e, stepCore 0 c sh e =
      ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
       { sh with eventBits := sh.eventBits &&& ~~~((getBioScratch c rs).extractLsb' 0 24) },
       .stepped) := fun e => by simpa using hstepG sh.gpio e
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum 0 c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (fun env g => by dsimp only; rw [hstep env, hstepG g env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- General 1-step Core 0 `evSet` (`ADDI x28, rs, 0` or `c.mv x28, rs`). -/
theorem c0_step_evSet {c : BioCoreState} {sh : BioSharedState} {d : DecodedBioInstr}
    {rs : Reg} {isAdd : Bool} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = if isAdd then .ADD .x28 .x0 rs else .ADDI .x28 rs (.int64 0))
    (hrsSc : isRv32eScratchReg rs = true) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let m24 := (getBioScratch c rs).extractLsb' 0 24
    CoreIoExec 0 c sh [clk] { c with pc := nextPc }
      { sh with eventBits := sh.eventBits ||| m24 } [.evSet m24] [c.pc] := by
  have hstepG : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore 0 c { sh with gpio := g } e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         { sh with eventBits := sh.eventBits ||| (getBioScratch c rs).extractLsb' 0 24,
                   gpio := g }, .stepped) := by
    intro g e
    let shg : BioSharedState := { sh with gpio := g }
    rw [stepCore_eq_clean_of_wellFormed 0 c shg e hnt hnp hdec hwf, hop]
    unfold stepCoreCleanOp
    have hrb : checkArchReadBlock c shg
        (if isAdd then .ADD .x28 .x0 rs else .ADDI .x28 rs (.int64 0)) = none := by
      unfold checkArchReadBlock
      rw [archFifoRdMask_mvForm, fifoMaskOfReg_scratch rs hrsSc, firstEmptyFifo_zero',
        archEventRd_mvForm, scratch_not_x30 rs hrsSc]; rfl
    have hpop : popMaskedFifos shg (archFifoRdMask
        (if isAdd then .ADD .x28 .x0 rs else .ADDI .x28 rs (.int64 0))) = shg := by
      rw [archFifoRdMask_mvForm, fifoMaskOfReg_scratch rs hrsSc, popMaskedFifos_zero']
    rw [hrb, hpop, opArchRd_mvForm .x28 rs (by decide) isAdd]
    dsimp only
    rw [execBioDatapathOp_mvForm 0 _ _ _ .x28 rs d.size (by decide) isAdd,
      archEvalRegs_mvForm_get, readBioReg_scratch 0 c shg e rs hrsSc]
    rfl
  have hstep : ∀ e, stepCore 0 c sh e =
      ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
       { sh with eventBits := sh.eventBits ||| (getBioScratch c rs).extractLsb' 0 24 },
       .stepped) := fun e => by simpa using hstepG sh.gpio e
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum 0 c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (fun env g => by dsimp only; rw [hstep env, hstepG g env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step Core 0 pure reg-only `ADDI`/`ANDI`/`OR` (`rd, rs1, rs2 < 16`, `rd ≠ x0`) rule. -/
theorem c0_step_pureAlu {c : BioCoreState} {sh : BioSharedState} {d : DecodedBioInstr}
    {rd rs1 : Reg} {rhs : BitVec 32} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs1 : rs1.toNat < 16)
    (hop : (∃ imm : Int64, d.instr.op = .ADDI rd rs1 (.int64 imm) ∧
              rhs = c.regs.get rs1 + imm.toBitVec.setWidth 32) ∨
           (∃ imm : Int64, d.instr.op = .ANDI rd rs1 (.int64 imm) ∧
              rhs = c.regs.get rs1 &&& imm.toBitVec.setWidth 32) ∨
           (∃ rs2 : Reg, rs2.toNat < 16 ∧ d.instr.op = .OR rd rs1 rs2 ∧
              rhs = c.regs.get rs1 ||| c.regs.get rs2)) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec 0 c sh [clk] { c with pc := nextPc, regs := c.regs.set rd rhs } sh [] [c.pc] := by
  have hrdSc : isRv32eScratchReg rd = true := isRv32eScratchReg_of_lt16 hrd16
  have hrs1Sc : isRv32eScratchReg rs1 = true := isRv32eScratchReg_of_lt16 hrs1
  have hstepG : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore 0 c { sh with gpio := g } e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set rd rhs }, { sh with gpio := g }, .stepped) := by
    intro g e
    let shg : BioSharedState := { sh with gpio := g }
    rw [stepCore_eq_clean_of_wellFormed 0 c shg e hnt hnp hdec hwf]
    unfold stepCoreCleanOp
    rcases hop with ⟨imm, hop, rfl⟩ | ⟨imm, hop, rfl⟩ | ⟨rs2, hrs2, hop, rfl⟩
    · rw [hop]
      have hrb : checkArchReadBlock c shg (.ADDI rd rs1 (.int64 imm)) = none := by
        unfold checkArchReadBlock archFifoRdMask archEventRd opSrcRegs; dsimp only
        rw [fifoMaskOfReg_scratch rs1 hrs1Sc, BitVec.or_zero, firstEmptyFifo_zero']
        cases rs1 <;> first | rfl | exact absurd hrs1 (by decide)
      have hpop : popMaskedFifos shg (archFifoRdMask (.ADDI rd rs1 (.int64 imm))) = shg := by
        unfold archFifoRdMask opSrcRegs; dsimp only
        rw [fifoMaskOfReg_scratch rs1 hrs1Sc, BitVec.or_zero, popMaskedFifos_zero']
      have hrdEq : opArchRd (.ADDI rd rs1 (.int64 imm)) = some rd :=
        by cases rd <;> first | exact absurd rfl hrd0 | rfl
      have heval : archEvalRegs 0 c shg e (.ADDI rd rs1 (.int64 imm)) = c.regs.toRegFile := by
        unfold archEvalRegs opSrcRegs; dsimp only; rw [ite_eq_right (by omega)]
      rw [hrb, hpop, hrdEq, heval]; dsimp only [execBioDatapathOp, Operation.interp,
        MachineData.setReg, evalBioEffects, ConstExpr.interp!, Config.bits, Xlen.bits,
        isFenceOp, Option.map]
      simp only [int64_ofBitVec_setWidth32, and_not1_idemp, Bool.false_eq_true, ↓reduceIte,
        RegFile.get_set_same _ hrd0, BioRegs.toRegFile_get_lt16 _ hrs1]
      rw [checkWriteBlock_scratch _ _ rd hrdSc]; dsimp only
      rw [applyDeviceWrite_scratch c shg rd _ hrdSc hrd0]
      cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
    · rw [hop]
      have hrb : checkArchReadBlock c shg (.ANDI rd rs1 (.int64 imm)) = none := by
        unfold checkArchReadBlock archFifoRdMask archEventRd opSrcRegs; dsimp only
        rw [fifoMaskOfReg_scratch rs1 hrs1Sc, BitVec.or_zero, firstEmptyFifo_zero']
        cases rs1 <;> first | rfl | exact absurd hrs1 (by decide)
      have hpop : popMaskedFifos shg (archFifoRdMask (.ANDI rd rs1 (.int64 imm))) = shg := by
        unfold archFifoRdMask opSrcRegs; dsimp only
        rw [fifoMaskOfReg_scratch rs1 hrs1Sc, BitVec.or_zero, popMaskedFifos_zero']
      have hrdEq : opArchRd (.ANDI rd rs1 (.int64 imm)) = some rd :=
        by cases rd <;> first | exact absurd rfl hrd0 | rfl
      have heval : archEvalRegs 0 c shg e (.ANDI rd rs1 (.int64 imm)) = c.regs.toRegFile := by
        unfold archEvalRegs opSrcRegs; dsimp only; rw [ite_eq_right (by omega)]
      rw [hrb, hpop, hrdEq, heval]; dsimp only [execBioDatapathOp, Operation.interp,
        MachineData.setReg, evalBioEffects, ConstExpr.interp!, Config.bits, Xlen.bits,
        isFenceOp, Option.map]
      simp only [int64_ofBitVec_setWidth32, and_not1_idemp, Bool.false_eq_true, ↓reduceIte,
        RegFile.get_set_same _ hrd0, BioRegs.toRegFile_get_lt16 _ hrs1]
      rw [checkWriteBlock_scratch _ _ rd hrdSc]; dsimp only
      rw [applyDeviceWrite_scratch c shg rd _ hrdSc hrd0]
      cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
    · have hrs2Sc : isRv32eScratchReg rs2 = true := isRv32eScratchReg_of_lt16 hrs2
      rw [hop]
      have hrb : checkArchReadBlock c shg (.OR rd rs1 rs2) = none := by
        unfold checkArchReadBlock archFifoRdMask archEventRd opSrcRegs; dsimp only
        rw [fifoMaskOfReg_scratch rs1 hrs1Sc, fifoMaskOfReg_scratch rs2 hrs2Sc,
          BitVec.or_self, firstEmptyFifo_zero']
        have h1 : (some rs1 == some Reg.x30) = false := by
          cases rs1 <;> first | rfl | exact absurd hrs1 (by decide)
        have h2 : (some rs2 == some Reg.x30) = false := by
          cases rs2 <;> first | rfl | exact absurd hrs2 (by decide)
        simp only [h1, h2]; rfl
      have hpop : popMaskedFifos shg (archFifoRdMask (.OR rd rs1 rs2)) = shg := by
        unfold archFifoRdMask opSrcRegs; dsimp only
        rw [fifoMaskOfReg_scratch rs1 hrs1Sc, fifoMaskOfReg_scratch rs2 hrs2Sc,
          BitVec.or_self, popMaskedFifos_zero']
      have hrdEq : opArchRd (.OR rd rs1 rs2) = some rd :=
        by cases rd <;> first | exact absurd rfl hrd0 | rfl
      have heval : archEvalRegs 0 c shg e (.OR rd rs1 rs2) = c.regs.toRegFile := by
        unfold archEvalRegs opSrcRegs; dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hrb, hpop, hrdEq, heval]; dsimp only [execBioDatapathOp, Operation.interp,
        MachineData.setReg, evalBioEffects, Config.bits, Xlen.bits, isFenceOp, Option.map]
      simp only [int64_ofBitVec_setWidth32, and_not1_idemp, Bool.false_eq_true, ↓reduceIte,
        RegFile.get_set_same _ hrd0, BioRegs.toRegFile_get_lt16 _ hrs1,
        BioRegs.toRegFile_get_lt16 _ hrs2]
      rw [checkWriteBlock_scratch _ _ rd hrdSc]; dsimp only
      rw [applyDeviceWrite_scratch c shg rd _ hrdSc hrd0]
      cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have hstep : ∀ e, stepCore 0 c sh e =
      ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                regs := c.regs.set rd rhs }, sh, .stepped) := fun e => by
    simpa using hstepG sh.gpio e
  exact CoreIoExec.single (by rw [hstep]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum 0 c sh clk
      (by rw [hstep]; intro h; cases h) (by rw [hstep]; intro h; cases h))
    (fun env g => by dsimp only; rw [hstep env, hstepG g env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
