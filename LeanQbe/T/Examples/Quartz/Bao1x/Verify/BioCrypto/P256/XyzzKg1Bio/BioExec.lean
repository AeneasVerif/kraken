/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.StepKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# BIO Core Execution, Pure-Span Lifter & IO Rules for `p256_1core_xyzz_kg` (`XyzzKg1Bio.BioExec`)

Bridges `StepKit.CtReach` (`Kraken.RISCV.CT.byteStepCT` / `CtProfile.bao1x`) and BIO hardware
FIFO/clock/trap instructions into one uniform Core 0 execution judgment **`XyzzExec`**:
1. `XyzzExec` carries `SeqCore.CoreIoExec 0`, per-step `XyzzKgImemLoaded`, and per-step
   `StepPrecondStream` (for direct fabricated `1,202`-FF `qPicoRv32` refinement).
2. Linear O(N) instruction-boundary `NoQuantaRdAt` / branch-safety certificates across all
   1,390 halfwords of `p256_1core_xyzz_kg` (`by decide +kernel`).
3. One-shot pure-span lifter **`xyzzExec_of_ctReach`**: lifts ANY `CtReach` with
   `checkLeakValidPure L = true` directly into `XyzzExec` while preserving `XyzzRel` and `fifos`.
4. Exact 1-step BIO IO rules preserving `XyzzRel` and `StepPrecondStream`:
   `xyzz_step_fifoPush_add`, `xyzz_step_fifoPush_zero`, `xyzz_step_add_fifoPop` (covering both
   `c.mv rd, x(16+fid)` and direct ALU-FIFO pop `add rd, rs1, x16`, including `rd ∈ {x26, x27}`),
   `xyzz_step_addi_fifoPop`, `xyzz_step_clkRead`, `xyzz_step_clkPushFifo3`, and `xyzz_step_halt`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. `XyzzExec`, `XyzzRel`, and Local SRAM / IMEM Helpers -/

/-- Unified Core 0 execution judgment for `p256_1core_xyzz_kg`, carrying `CoreIoExec 0`,
per-step `XyzzKgImemLoaded`, and per-step `StepPrecondStream` (for direct `qPicoRv32` lift). -/
structure XyzzExec (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (clks : List (BitVec 30)) (c₁ : BioCoreState) (sh₁ : BioSharedState)
    (ops : List BioIoOp) (pcs : List (BitVec 32)) : Prop where
  io : CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ ops pcs
  imem_at : ∀ k, k ≤ clks.length →
    XyzzKgImemLoaded (bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs (clks.take k))).2.imems
  pre_at : ∀ k, k < clks.length → ∀ e : BioCoreEnv,
    let (ck, shk) := bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs (clks.take k))
    StepPrecondStream 0 ck shk e

theorem XyzzExec.refl {c : BioCoreState} {sh : BioSharedState}
    (him : XyzzKgImemLoaded sh.imems) :
    XyzzExec c sh [] c sh [] [] :=
  ⟨CoreIoExec.refl 0 c sh, fun k hk => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; exact him,
   fun k hk => by simp at hk⟩

theorem XyzzExec.imem_end {c₀ c₁ sh₀ sh₁ clks ops pcs}
    (h : XyzzExec c₀ sh₀ clks c₁ sh₁ ops pcs) : XyzzKgImemLoaded sh₁.imems := by
  have h1 := h.imem_at clks.length (Nat.le_refl _)
  rwa [List.take_length, h.io.run_eq] at h1

theorem XyzzExec.trans {c₀ c₁ c₂ : BioCoreState} {sh₀ sh₁ sh₂ : BioSharedState}
    {clks₁ clks₂ : List (BitVec 30)} {ops₁ ops₂ : List BioIoOp} {pcs₁ pcs₂ : List (BitVec 32)}
    (h₁ : XyzzExec c₀ sh₀ clks₁ c₁ sh₁ ops₁ pcs₁)
    (h₂ : XyzzExec c₁ sh₁ clks₂ c₂ sh₂ ops₂ pcs₂) :
    XyzzExec c₀ sh₀ (clks₁ ++ clks₂) c₂ sh₂ (ops₁ ++ ops₂) (pcs₁ ++ pcs₂) := by
  have hEnvApp : ∀ a b : List (BitVec 30),
      nonQuantumEnvs (a ++ b) = nonQuantumEnvs a ++ nonQuantumEnvs b := fun a b => by
    simp [nonQuantumEnvs]
  refine ⟨h₁.io.trans h₂.io, fun k hk => ?_, fun k hk e => ?_⟩
  · by_cases hle : k ≤ clks₁.length
    · rw [List.take_append_of_le_length hle]
      exact h₁.imem_at k hle
    · have hk2 : k - clks₁.length ≤ clks₂.length := by
        simp at hk
        omega
      rw [List.take_append, List.take_of_length_le (by omega), hEnvApp, bioCoreSteps_append,
        h₁.io.run_eq]
      exact h₂.imem_at (k - clks₁.length) hk2
  · by_cases hlt : k < clks₁.length
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact h₁.pre_at k hlt e
    · have hk2 : k - clks₁.length < clks₂.length := by
        simp at hk
        omega
      rw [List.take_append, List.take_of_length_le (by omega), hEnvApp, bioCoreSteps_append,
        h₁.io.run_eq]
      exact h₂.pre_at (k - clks₁.length) hk2 e

theorem XyzzExec.single {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {clk : BitVec 30} {ops : List BioIoOp}
    (hio : CoreIoExec 0 c₀ sh₀ [clk] c₁ sh₁ ops [c₀.pc])
    (him0 : XyzzKgImemLoaded sh₀.imems) (him1 : XyzzKgImemLoaded sh₁.imems)
    (hpre : ∀ e : BioCoreEnv, StepPrecondStream 0 c₀ sh₀ e) :
    XyzzExec c₀ sh₀ [clk] c₁ sh₁ ops [c₀.pc] :=
  ⟨hio, fun k hk => by
    cases k with
    | zero => exact him0
    | succ m =>
      have hm : m = 0 := by simp at hk; omega
      subst hm; simpa [List.take_length, hio.run_eq] using him1,
   fun k hk e => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; exact hpre e⟩

/-- State relation bundling `XyzzKgImemLoaded`, Core 0 GPRs (`x0..x15` + `x26=gpioMask`,
`x27=eventMask`), stack words `0x0efc..0x1000`, and current PC `pc < 2780`. -/
noncomputable def XyzzRel (c : BioCoreState) (sh : BioSharedState)
    (regs : RegFile 32) (st : Fin 65 → BitVec 32) (pc : Nat) : Prop :=
  XyzzKgImemLoaded sh.imems ∧
  c.trapped = false ∧ c.pendingWb = none ∧ c.pc = BitVec.ofNat 32 pc ∧
  pc < 2780 ∧ pc % 2 = 0 ∧
  (∀ r : Reg, r.toNat < 16 → c.regs.get r = regs.get r) ∧
  c.gpioMask = regs.get .x26 ∧ c.eventMask = regs.get .x27 ∧
  readBioWords 0 sh 0x0efc#32 65 = List.ofFn st

theorem XyzzRel.toKraken {c : BioCoreState} {sh : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {pc : Nat}
    (h : XyzzRel c sh regs st pc) :
    BioKrakenRelScratch 0 xyzzKgTextImg 0#32 c sh
      ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat pc⟩ := by
  rcases h with ⟨him, hnt, hnp, hpc, hlt, hev, hregs, hx26, hx27, hst⟩
  refine ⟨⟨hnt, hnp, ?_, ?_, fun r hr => (hregs r hr).symm, bioMemAgrees_mkXyzzKgMem him st hst,
    bioLocalSramDom_implies_noAliasDom (bioLocalSramDom_mkXyzzKgMem st),
    xyzzKgText_codeMatches him, codeDisj_mkXyzzKgMem st⟩, hx26.symm, hx27.symm⟩
  · rw [hpc]
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_zero]
    rw [Nat.mod_eq_of_lt (by omega : pc < 2 ^ 32)]
    simp [hev]
  · rw [hpc]
    apply Int64.toBitVec_inj.mp
    have h1 : (Int64.ofNat pc).toBitVec = BitVec.ofNat 64 pc := rfl
    rw [h1, Int64.toBitVec_ofBitVec]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

theorem routeAddr_local_lt (cfg : FilterConfig) {a : BitVec 32} (h : a.toNat < 0x1000) :
    routeAddr cfg a = .localRam ((a &&& ~~~3#32).extractLsb' 2 10) := by
  have htop : ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  unfold routeAddr
  dsimp only
  rw [htop]
  rfl

theorem bioWriteMasked_preserves_imem_and_ext (sh : BioSharedState)
    (addr wdata : BitVec 32) (strb : BitVec 4)
    (hlo : 0x0efc ≤ addr.toNat) (hhi : addr.toNat < 0x1000) :
    (bioWriteMasked 0 sh addr wdata strb).extMem = sh.extMem ∧
    (∀ i : Nat, i < 959 →
      ((bioWriteMasked 0 sh addr wdata strb).imems.get 0).readWord (BitVec.ofNat 10 i) =
        (sh.imems.get 0).readWord (BitVec.ofNat 10 i)) ∧
    (∀ a : BitVec 32, a.toNat < 0x0efc →
      bioReadWord32 0 (bioWriteMasked 0 sh addr wdata strb) a = bioReadWord32 0 sh a) := by
  have hrt := routeAddr_local_lt sh.filter hhi
  have hwidx : ((addr &&& ~~~3#32).extractLsb' 2 10).toNat ≥ 959 := by wnf_omega
  have hEqW : ∀ w : BitVec 10, w.toNat < 959 →
      ((bioWriteMasked 0 sh addr wdata strb).imems.get 0).readWord w =
        (sh.imems.get 0).readWord w := fun w hw => by
    unfold bioWriteMasked
    rw [hrt]
    dsimp only
    rw [Vec4.get_set_same]
    unfold WordMem.writeMasked
    split
    · rfl
    · exact WordMem.readWord_writeWord_ne _
        (fun heq => by have := congrArg BitVec.toNat heq; omega) _
  refine ⟨by unfold bioWriteMasked; rw [hrt], fun i hi => hEqW (BitVec.ofNat 10 i) (by
    simp only [BitVec.toNat_ofNat]; omega), fun a ha => ?_⟩
  unfold bioReadWord32
  rw [show (bioWriteMasked 0 sh addr wdata strb).filter = sh.filter by
        unfold bioWriteMasked; rw [hrt],
    routeAddr_local_lt sh.filter (by omega)]
  exact hEqW _ (by wnf_omega)

private theorem bioReadHalf_eq_bytes_even0 (shared : BioSharedState) (a : BitVec 32)
    (heven : a.getLsbD 0 = false) :
    bioReadHalf 0 shared a = bioReadByte 0 shared (a + 1#32) ++ bioReadByte 0 shared a := by
  have hw : bioReadWord32 0 shared (a + 1#32) = bioReadWord32 0 shared a := by
    unfold bioReadWord32 routeAddr
    rw [show (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 by wnf_omega]
  have hmod0 : a.toNat % 2 = 0 := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at heven
    omega
  have hbit1 : a.getLsbD 1 = decide ((a.toNat / 2) % 2 = 1) := by
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hl0 : (a.extractLsb' 0 2).toNat = if a.getLsbD 1 then 2 else 0 := by
    rw [hbit1]
    simp only [BitVec.extractLsb', Nat.shiftRight_zero, BitVec.toNat_ofNat]
    by_cases h1 : (a.toNat / 2) % 2 = 1 <;> simp [h1] <;> omega
  have hl1 : ((a + 1#32).extractLsb' 0 2).toNat = if a.getLsbD 1 then 3 else 1 := by
    rw [hbit1]
    have := a.isLt
    have hex : ((a + 1#32).extractLsb' 0 2).toNat = (a.toNat + 1) % 4 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_zero]
      omega
    rw [hex]
    by_cases h1 : (a.toNat / 2) % 2 = 1 <;> simp [h1] <;> omega
  unfold bioReadHalf bioReadByte
  rw [hw, hl0, hl1]
  cases a.getLsbD 1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; wnf_omega)

theorem bioFetch_eq_readU_of_imem {sh : BioSharedState} (him : XyzzKgImemLoaded sh.imems)
    {pc : BitVec 32} (hev : pc.getLsbD 0 = false) :
    (pc.toNat + 2 ≤ xyzzKgTextImg.size →
      bioFetchHalf 0 sh pc = readU16LE xyzzKgTextImg pc.toNat) ∧
    (pc.toNat + 4 ≤ xyzzKgTextImg.size →
      bioFetchWord32 0 sh pc = readU32LE xyzzKgTextImg pc.toNat) := by
  have hcode := xyzzKgText_codeMatches him
  have hRB : ∀ k, pc.toNat + k < xyzzKgTextImg.size →
      bioReadByte 0 sh (pc + BitVec.ofNat 32 k) = (byteAt xyzzKgTextImg (pc.toNat + k)).toBitVec :=
    fun k hk => by
      have hsz := xyzzKgTextImg_size
      have ha : pc + BitVec.ofNat 32 k = 0#32 + BitVec.ofNat 32 (pc.toNat + k) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [ha]
      exact hcode.2.2 (pc.toNat + k) hk
  refine ⟨fun h2 => ?_, fun h4 => ?_⟩
  · have h0 : bioReadByte 0 sh pc = (byteAt xyzzKgTextImg pc.toNat).toBitVec := by
      simpa using hRB 0 (by omega)
    unfold bioFetchHalf readU16LE
    rw [bioReadHalf_eq_bytes_even0 sh pc hev,
      show pc + 1#32 = pc + BitVec.ofNat 32 1 from rfl, hRB 1 (by omega), h0]
  · have h0 : bioReadByte 0 sh pc = (byteAt xyzzKgTextImg pc.toNat).toBitVec := by
      simpa using hRB 0 (by omega)
    have he2 : (pc + 2#32).getLsbD 0 = false := by wnf_bv
    unfold bioFetchWord32 readU32LE
    rw [bioReadHalf_eq_bytes_even0 sh pc hev,
      bioReadHalf_eq_bytes_even0 sh (pc + 2#32) he2,
      show pc + 2#32 + 1#32 = pc + BitVec.ofNat 32 3 by wnf_omega,
      show pc + 2#32 = pc + BitVec.ofNat 32 2 from rfl,
      show pc + 1#32 = pc + BitVec.ofNat 32 1 from rfl,
      hRB 3 (by omega), hRB 2 (by omega), hRB 1 (by omega), h0]
    wnf_omega

/-- Direct 16-bit halfword read from `p256_1core_xyzz_kg.textHalfwords`. -/
noncomputable def textHalfAt (i : Nat) : BitVec 16 :=
  if hi : i < p256_1core_xyzz_kg.textHalfwords.length then
    p256_1core_xyzz_kg.textHalfwords[i]'hi
  else 0#16

theorem textHalfs_length : p256_1core_xyzz_kg.textHalfwords.length = 1390 := by
  have hcert := checkP256CryptoImage_sound p256_1core_xyzz_kg p256_1core_xyzz_kg_cert
  have htxt : p256_1core_xyzz_kg.textHalfwords.length * 2 = 2780 := hcert.2.2.2.1
  omega

theorem textHalf1389_not32 : ((textHalfAt 1389).extractLsb' 0 2 == 3#2) = false := by
  decide +kernel

private theorem packHalfwords_getElem : ∀ (hs : List (BitVec 16)) (w : Nat)
    (hw : 2 * w + 1 < hs.length),
    (packHalfwordsToWords32 hs)[w]'(by rw [packHalfwordsToWords32_length]; omega) =
      (hs[2 * w + 1]'hw ++ hs[2 * w]'(by omega)).cast (by decide)
  | [], _, hw => by simp at hw
  | [_], _, hw => by simp at hw
  | _ :: _ :: _, 0, _ => rfl
  | _ :: _ :: tail, w' + 1, hw => by
    simp only [packHalfwordsToWords32, List.getElem_cons_succ]
    have hlt : 2 * w' + 1 < tail.length := by
      simp at hw
      omega
    simpa [show 2 * (w' + 1) = 2 * w' + 2 by omega,
      show 2 * (w' + 1) + 1 = (2 * w' + 1) + 2 by omega] using packHalfwords_getElem tail w' hlt

private theorem byteAt_xyzzKgTextImg {off : Nat} (hoff : off < 2780) :
    byteAt xyzzKgTextImg off =
      UInt8.ofBitVec ((textHalfAt (off / 2)).extractLsb' (8 * (off % 2)) 8) := by
  have hsz := xyzzKgTextImg_size
  have hlen : (xyzzKgImemWords.take 695).length = 695 := by
    rw [List.length_take, xyzzKgImemWords_length]
    decide
  have htake : xyzzKgImemWords.take 695 =
      packHalfwordsToWords32 p256_1core_xyzz_kg.textHalfwords := by
    simp only [xyzzKgImemWords, imemWordsOfImage]
    rw [List.take_append_of_le_length (by rw [xyzzKgTextWords_length]; exact Nat.le_refl _),
      List.take_of_length_le (by rw [xyzzKgTextWords_length]; exact Nat.le_refl _)]
  unfold byteAt
  rw [dite_eq_left (by omega)]
  apply UInt8.toBitVec_inj.mp
  change ((words32ToBytes (xyzzKgImemWords.take 695))[off]'(by
    rw [words32ToBytes_length, hlen]; omega)).toBitVec = _
  have hget : ((words32ToBytes (xyzzKgImemWords.take 695))[off]'(by
      rw [words32ToBytes_length, hlen]; omega)).toBitVec =
      ((xyzzKgImemWords.take 695)[off / 4]'(by rw [hlen]; omega)).extractLsb' (8 * (off % 4)) 8 :=
        by
    have haux : ∀ (ws : List (BitVec 32)) (k : Nat) (hk : k < 4 * ws.length),
        ((words32ToBytes ws)[k]'(by rw [words32ToBytes_length]; exact hk)).toBitVec =
          (ws[k / 4]'(by omega)).extractLsb' (8 * (k % 4)) 8 := fun ws => by
      induction ws with
      | nil =>
        intro k hk
        simp at hk
      | cons w rest ih =>
        intro k hk
        simp only [words32ToBytes, u32ToLEBytes, List.cons_append, List.nil_append]
        match k with
        | 0 | 1 | 2 | 3 => rfl
        | k' + 4 =>
          have ho' : k' < 4 * rest.length := by
            simp at hk
            omega
          simpa [Nat.add_div_right _ (by decide : 0 < 4), Nat.add_mod_right] using ih k' ho'
    exact haux _ off (by rw [hlen]; omega)
  rw [hget]
  have hword : (xyzzKgImemWords.take 695)[off / 4]'(by rw [hlen]; omega) =
      (textHalfAt (2 * (off / 4) + 1) ++ textHalfAt (2 * (off / 4))).cast (by decide) := by
    have hpack := packHalfwords_getElem p256_1core_xyzz_kg.textHalfwords (off / 4)
      (by rw [textHalfs_length]; omega)
    have heq : (xyzzKgImemWords.take 695)[off / 4]'(by rw [hlen]; omega) =
        (packHalfwordsToWords32 p256_1core_xyzz_kg.textHalfwords)[off / 4]'(by
          rw [packHalfwordsToWords32_length, textHalfs_length]; omega) := by
      simp [htake]
    rw [heq, hpack]
    simp only [textHalfAt, textHalfs_length, show 2 * (off / 4) + 1 < 1390 by omega,
      show 2 * (off / 4) < 1390 by omega, ↓reduceDIte]
  rw [hword, UInt8.toBitVec_ofBitVec]
  have h4 : off % 4 = 0 ∨ off % 4 = 1 ∨ off % 4 = 2 ∨ off % 4 = 3 := by omega
  rcases h4 with h | h | h | h
  · have hd : off / 2 = 2 * (off / 4) := by omega
    have hm : off % 2 = 0 := by omega
    rw [h, hd, hm]
    wnf_omega
  · have hd : off / 2 = 2 * (off / 4) := by omega
    have hm : off % 2 = 1 := by omega
    rw [h, hd, hm]
    wnf_omega
  · have hd : off / 2 = 2 * (off / 4) + 1 := by omega
    have hm : off % 2 = 0 := by omega
    rw [h, hd, hm]
    wnf_omega
  · have hd : off / 2 = 2 * (off / 4) + 1 := by omega
    have hm : off % 2 = 1 := by omega
    rw [h, hd, hm]
    wnf_omega

theorem textHalfAt_eq_readU16 {i : Nat} (hi : i < 1390) :
    readU16LE xyzzKgTextImg (2 * i) = textHalfAt i := by
  unfold readU16LE
  rw [byteAt_xyzzKgTextImg (by omega), byteAt_xyzzKgTextImg (by omega)]
  simp only [show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega,
    show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega]
  wnf_omega

theorem textWordAt_eq_readU32 {i : Nat} (hi : i + 1 < 1390) :
    readU32LE xyzzKgTextImg (2 * i) = (textHalfAt (i + 1) ++ textHalfAt i).cast (by decide) := by
  unfold readU32LE
  rw [byteAt_xyzzKgTextImg (by omega), byteAt_xyzzKgTextImg (by omega),
    byteAt_xyzzKgTextImg (by omega), byteAt_xyzzKgTextImg (by omega)]
  simp only [show (2 * i + 3) / 2 = i + 1 by omega, show (2 * i + 3) % 2 = 1 by omega,
    show (2 * i + 2) / 2 = i + 1 by omega, show (2 * i + 2) % 2 = 0 by omega,
    show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega,
    show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega]
  wnf_omega

/-- Decode a concrete instruction directly from `XyzzKgImemLoaded` at byte address `pc`. -/
theorem bioDecode_at_of_imem {sh : BioSharedState} (him : XyzzKgImemLoaded sh.imems)
    {pc : Nat} {d : DecodedBioInstr}
    (hlt : pc + 2 ≤ xyzzKgTextImg.size) (hev : pc % 2 = 0)
    (hdec : bioDecode (readU16LE xyzzKgTextImg pc)
      (if pc + 4 ≤ xyzzKgTextImg.size then readU32LE xyzzKgTextImg pc
       else 0#16 ++ readU16LE xyzzKgTextImg pc) = some d) :
    bioDecode (bioFetchHalf 0 sh (BitVec.ofNat 32 pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (BitVec.ofNat 32 pc &&& ~~~1#32)) = some d := by
  have hsz := xyzzKgTextImg_size
  have hmask : BitVec.ofNat 32 pc &&& ~~~1#32 = BitVec.ofNat 32 pc := by wnf_omega
  have hev0 : (BitVec.ofNat 32 pc).getLsbD 0 = false := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_zero]
    rw [Nat.mod_eq_of_lt (by omega : pc < 2 ^ 32)]
    simp [hev]
  have hpcNat : (BitVec.ofNat 32 pc).toNat = pc := by
    simp only [BitVec.toNat_ofNat]
    omega
  rw [hmask]
  obtain ⟨hh, hw4⟩ := bioFetch_eq_readU_of_imem him hev0
  rw [hh (by omega), hpcNat]
  by_cases h4 : pc + 4 ≤ xyzzKgTextImg.size
  · simp only [h4, ↓reduceIte] at hdec
    rw [hw4 (by omega), hpcNat]
    exact hdec
  · simp only [h4, ↓reduceIte] at hdec
    unfold bioDecode at hdec ⊢
    cases h32 : ((readU16LE xyzzKgTextImg pc).extractLsb' 0 2 == 3#2)
    · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
      exact hdec
    · exfalso
      have hpcEq : pc = 2778 := by omega
      subst hpcEq
      have hlo : readU16LE xyzzKgTextImg 2778 = textHalfAt 1389 := by
        simpa using textHalfAt_eq_readU16 (i := 1389) (by decide)
      rw [hlo, textHalf1389_not32] at h32
      cases h32

/-! ## 2. Instruction-Boundary `NoQuantaRdAt` & Branch-Safety Certificates -/

/-- Decidable instruction-boundary predicate along `p256_1core_xyzz_kg.textHalfwords`. -/
noncomputable def isValidHalfAux (i : Nat) : List (BitVec 16) → Nat → Bool
  | [], _ => false
  | [_], t => i == t
  | lo :: hi :: rest, t =>
    if i == t then true
    else if lo.extractLsb' 0 2 == 3#2 then isValidHalfAux (i + 2) rest t
    else isValidHalfAux (i + 1) (hi :: rest) t

/-- `true` iff `2 * t` is an instruction boundary in `p256_1core_xyzz_kg.textHalfwords`. -/
noncomputable def isValidHalf (t : Nat) : Bool :=
  isValidHalfAux 0 p256_1core_xyzz_kg.textHalfwords t

/-- Check `NoQuantaRdWord` via `decodeStage1Eval` (`picoDecodeAll_eq_direct`). -/
noncomputable def checkNoQuantaWord (m : BitVec 32) : Bool :=
  let dec := decodeStage1Eval m
  (dec.decoded_rs1 != 20#5) && (dec.decoded_rs2 != 20#5)

/-- Linear O(N) checker for `NoQuantaRdAt` at every instruction boundary of `.text`. -/
noncomputable def checkBoundsNoQuanta (i : Nat) (tailHi : BitVec 16) : List (BitVec 16) → Bool
  | [] => true
  | [lo] =>
    let latched :=
      if i % 2 == 1 && (lo.extractLsb' 0 2 != 3#2) then (0#16 ++ lo).cast (by decide)
      else (tailHi ++ lo).cast (by decide)
    checkNoQuantaWord latched
  | lo :: hi :: rest =>
    if lo.extractLsb' 0 2 == 3#2 then
      checkNoQuantaWord ((hi ++ lo).cast (by decide)) && checkBoundsNoQuanta (i + 2) tailHi rest
    else
      let latched := if i % 2 == 1 then (0#16 ++ lo).cast (by decide)
        else (hi ++ lo).cast (by decide)
      checkNoQuantaWord latched && checkBoundsNoQuanta (i + 1) tailHi (hi :: rest)

/-- Linear O(N) checker for branch targets & odd-halfword `nextPc` upper-16 `NoQuanta` at every
instruction boundary of `.text`. -/
noncomputable def checkBoundsBranchSafe (i : Nat) : List (BitVec 16) → Bool
  | [] | [_] => true
  | lo :: hi :: rest =>
    let is32 := lo.extractLsb' 0 2 == 3#2
    let w32 : BitVec 32 := (hi ++ lo).cast (by decide)
    let ok := match bioDecode lo w32 with
      | none => true
      | some d =>
        match d.instr.op with
        | .BEQ _ _ (.int64 imm) | .BNE _ _ (.int64 imm) | .BLT _ _ (.int64 imm)
        | .BGE _ _ (.int64 imm) | .BLTU _ _ (.int64 imm) | .BGEU _ _ (.int64 imm) =>
          let pc := 2 * i
          let tgt := (BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
          let nextW := xyzzKgImemWords[(pc + d.size) / 4]?.getD 0#32
          decide (tgt.toNat < 2780) && isValidHalf (tgt.toNat / 2) &&
            (if tgt.toNat % 4 == 2 then checkNoQuantaWord (0#16 ++
              nextW.extractLsb' 16 16) else true)
        | _ => true
    ok && (if is32 then checkBoundsBranchSafe (i + 2) rest
      else checkBoundsBranchSafe (i + 1) (hi :: rest))

theorem xyzzKg_constN0_lo16 :
    (xyzzKgImemWords[695]'(by rw [xyzzKgImemWords_length]; decide)).extractLsb' 0 16 = 0x2551#16 :=
      by
  decide +kernel

theorem xyzzKg_constN0_noQuanta :
    checkNoQuantaWord (xyzzKgImemWords[695]'(by rw [xyzzKgImemWords_length]; decide)) = true := by
  decide +kernel

theorem xyzzKg_boundsNoQuanta_ok :
    checkBoundsNoQuanta 0 0x2551#16 p256_1core_xyzz_kg.textHalfwords = true := by decide +kernel

theorem xyzzKg_boundsBranchSafe_ok :
    checkBoundsBranchSafe 0 p256_1core_xyzz_kg.textHalfwords = true := by decide +kernel

private theorem isValidHalfAux_le : ∀ {base t : Nat} {hs : List (BitVec 16)},
    isValidHalfAux base hs t = true → base ≤ t ∧ t < base + hs.length
  | _, _, [], hv => by simp [isValidHalfAux] at hv
  | base, t, [_], hv => by
    simp only [isValidHalfAux, beq_iff_eq] at hv
    simp only [List.length_singleton]
    omega
  | base, t, lo :: hi :: tail, hv => by
    unfold isValidHalfAux at hv
    by_cases heq : (base == t) = true
    · simp only [beq_iff_eq] at heq
      simp
      omega
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hv
      by_cases h32 : (lo.extractLsb' 0 2 == 3#2) = true
      · simp only [h32, ↓reduceIte] at hv
        have ⟨h1, h2⟩ := isValidHalfAux_le hv
        simp only [List.length_cons]
        omega
      · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hv
        have ⟨h1, h2⟩ := isValidHalfAux_le hv
        simp only [List.length_cons] at h2 ⊢
        omega

private theorem isValidHalfAux_step : ∀ (base : Nat) (hs : List (BitVec 16)) (t : Nat)
    (hv : isValidHalfAux base hs t = true),
    (∀ x, hs.getLast? = some x → (x.extractLsb' 0 2 == 3#2) = false) →
    let j := t - base
    have hj : j < hs.length := by
      have := isValidHalfAux_le hv
      omega
    let step := if (hs[j]'hj).extractLsb' 0 2 == 3#2 then 2 else 1
    t + step = base + hs.length ∨ isValidHalfAux base hs (t + step) = true
  | _, [], _, hv, _ => by simp [isValidHalfAux] at hv
  | base, [lo], t, hv, hlast => by
    simp only [isValidHalfAux, beq_iff_eq] at hv
    subst hv
    have hnc := hlast lo rfl
    left
    simp [hnc]
  | base, lo :: hi :: tail, t, hv, hlast => by
    unfold isValidHalfAux at hv
    by_cases heq : (base == t) = true
    · simp only [beq_iff_eq] at heq
      subst heq
      simp only [Nat.sub_self, List.getElem_cons_zero]
      by_cases h32 : (lo.extractLsb' 0 2 == 3#2) = true
      · simp only [h32, ↓reduceIte]
        cases tail with
        | nil =>
          left
          simp
        | cons a rest' =>
          right
          unfold isValidHalfAux
          simp only [show (base == base + 2) = false by simp, h32, ↓reduceIte, Bool.false_eq_true]
          cases rest' <;> simp [isValidHalfAux]
      · right
        simp only [h32, Bool.false_eq_true, ↓reduceIte]
        unfold isValidHalfAux
        simp only [show (base == base + 1) = false by simp, h32, Bool.false_eq_true, ↓reduceIte]
        cases tail <;> simp [isValidHalfAux]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hv
      by_cases h32 : (lo.extractLsb' 0 2 == 3#2) = true
      · simp only [h32, ↓reduceIte] at hv
        have hle := isValidHalfAux_le hv
        have hlastT : ∀ x, tail.getLast? = some x → (x.extractLsb' 0 2 == 3#2) = false :=
          fun x hx => hlast x (by
            cases tail with
            | nil => simp at hx
            | cons a b => simpa [List.getLast?] using hx)
        have hstep := isValidHalfAux_step (base + 2) tail t hv hlastT
        have hsub : t - base = (t - (base + 2)) + 2 := by omega
        have hget : (lo :: hi :: tail)[t - base]'(by simp; omega) =
            tail[t - (base + 2)]'(by omega) := by simp [hsub]
        dsimp only at hstep ⊢
        rw [hget]
        rcases hstep with hEnd | hNext
        · left
          simp at hEnd ⊢
          omega
        · right
          unfold isValidHalfAux
          have hne : (base == t + if (tail[t - (base + 2)]'(by omega)).extractLsb' 0 2 == 3#2
              then 2 else 1) = false := by
            simp
            omega
          simp only [hne, Bool.false_eq_true, ↓reduceIte, h32]
          exact hNext
      · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hv
        have hle := isValidHalfAux_le hv
        have hlastT : ∀ x, (hi :: tail).getLast? = some x → (x.extractLsb' 0 2 == 3#2) = false :=
          fun x hx => hlast x (by simpa [List.getLast?] using hx)
        have hstep := isValidHalfAux_step (base + 1) (hi :: tail) t hv hlastT
        have hsub : t - base = (t - (base + 1)) + 1 := by omega
        have hget : (lo :: hi :: tail)[t - base]'(by simp only [List.length_cons] at hle ⊢; omega) =
            (hi :: tail)[t - (base + 1)]'(by simp only [List.length_cons] at hle ⊢; omega) := by
          simp [hsub]
        dsimp only at hstep ⊢
        rw [hget]
        rcases hstep with hEnd | hNext
        · left
          simp at hEnd ⊢
          omega
        · right
          unfold isValidHalfAux
          have hne : (base == t + if ((hi :: tail)[t - (base + 1)]'(by
              simp at hle ⊢; omega)).extractLsb' 0 2 == 3#2 then 2 else 1) = false := by
            simp
            omega
          simp only [hne, Bool.false_eq_true, ↓reduceIte, h32]
          exact hNext

private theorem checkBoundsNoQuanta_at (tailHi : BitVec 16) :
    ∀ (base : Nat) (hs : List (BitVec 16)) (t : Nat)
      (hv : isValidHalfAux base hs t = true),
      checkBoundsNoQuanta base tailHi hs = true →
      let j := t - base
      have hj : j < hs.length := by
        have := isValidHalfAux_le hv
        omega
      let lo := hs[j]'hj
      let hi := if hj1 : j + 1 < hs.length then hs[j + 1]'hj1 else tailHi
      let latched :=
        if t % 2 == 1 && (lo.extractLsb' 0 2 != 3#2) then (0#16 ++ lo).cast (by decide)
        else (hi ++ lo).cast (by decide)
      checkNoQuantaWord latched = true
  | _, [], _, hv, _ => by simp [isValidHalfAux] at hv
  | base, [lo], t, hv, hchk => by
    simp only [isValidHalfAux, beq_iff_eq] at hv
    subst hv
    simpa [checkBoundsNoQuanta] using hchk
  | base, lo :: hi :: tail, t, hv, hchk => by
    unfold isValidHalfAux at hv
    unfold checkBoundsNoQuanta at hchk
    by_cases heq : (base == t) = true
    · simp only [beq_iff_eq] at heq
      subst heq
      simp only [Nat.sub_self, List.getElem_cons_zero]
      have hj1 : 0 + 1 < (lo :: hi :: tail).length := by simp
      simp only [hj1, ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero]
      by_cases h32 : (lo.extractLsb' 0 2 == 3#2) = true
      · simp only [h32, ↓reduceIte, Bool.and_eq_true] at hchk
        have hnb : (lo.extractLsb' 0 2 != 3#2) = false := by simp [bne, h32]
        simp only [hnb, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact hchk.1
      · simp only [h32, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
        have hnb : (lo.extractLsb' 0 2 != 3#2) = true := by simp [bne, h32]
        simp only [hnb, Bool.and_true]
        exact hchk.1
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hv
      by_cases h32 : (lo.extractLsb' 0 2 == 3#2) = true
      · simp only [h32, ↓reduceIte, Bool.and_eq_true] at hv hchk
        have hle := isValidHalfAux_le hv
        have ih := checkBoundsNoQuanta_at tailHi (base + 2) tail t hv hchk.2
        have hsub : t - base = (t - (base + 2)) + 2 := by omega
        have hlen : (lo :: hi :: tail).length = tail.length + 2 := by simp
        dsimp only at ih ⊢
        simp only [hsub, List.getElem_cons_succ]
        by_cases h1 : t - (base + 2) + 1 < tail.length
        · have h1' : t - (base + 2) + 2 + 1 < (lo :: hi :: tail).length := by omega
          simp only [h1, h1', ↓reduceDIte] at ih ⊢
          have hidx : t - (base + 2) + 2 + 1 = (t - (base + 2) + 1) + 2 := by omega
          simpa [hidx] using ih
        · have h1' : ¬ t - (base + 2) + 2 + 1 < (lo :: hi :: tail).length := by omega
          simp only [h1, h1', ↓reduceDIte] at ih ⊢
          exact ih
      · simp only [h32, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hv hchk
        have hle := isValidHalfAux_le hv
        have ih := checkBoundsNoQuanta_at tailHi (base + 1) (hi :: tail) t hv hchk.2
        have hsub : t - base = (t - (base + 1)) + 1 := by omega
        dsimp only at ih ⊢
        simp only [hsub, List.getElem_cons_succ]
        by_cases h1 : t - (base + 1) + 1 < (hi :: tail).length
        · have h1' : t - (base + 1) + 1 + 1 < (lo :: hi :: tail).length := by
            simp at h1 ⊢
            omega
          simp only [h1, h1', ↓reduceDIte] at ih ⊢
          simpa [List.getElem_cons_succ] using ih
        · have h1' : ¬ t - (base + 1) + 1 + 1 < (lo :: hi :: tail).length := by
            simp at h1 ⊢
            omega
          simp only [h1, h1', ↓reduceDIte] at ih ⊢
          exact ih

theorem checkBoundsBranchSafe_at :
    ∀ (base : Nat) (hs : List (BitVec 16)) (t : Nat)
      (hv : isValidHalfAux base hs t = true),
      checkBoundsBranchSafe base hs = true →
      ∀ (hj1 : t - base + 1 < hs.length),
      let j := t - base
      have hj : j < hs.length := by
        have := isValidHalfAux_le hv
        omega
      let lo := hs[j]'hj
      let hi := hs[j + 1]'hj1
      let w32 : BitVec 32 := (hi ++ lo).cast (by decide)
      match bioDecode lo w32 with
      | none => True
      | some d =>
        match d.instr.op with
        | .BEQ _ _ (.int64 imm) | .BNE _ _ (.int64 imm) | .BLT _ _ (.int64 imm)
        | .BGE _ _ (.int64 imm) | .BLTU _ _ (.int64 imm) | .BGEU _ _ (.int64 imm) =>
          let pc := 2 * t
          let tgt := (BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
          let nextW := xyzzKgImemWords[(pc + d.size) / 4]?.getD 0#32
          tgt.toNat < 2780 ∧ isValidHalf (tgt.toNat / 2) = true ∧
            (tgt.toNat % 4 = 2 → checkNoQuantaWord (0#16 ++ nextW.extractLsb' 16 16) = true)
        | _ => True
  | _, [], _, hv, _ => by simp [isValidHalfAux] at hv
  | base, [lo], t, hv, _ => by
    simp only [isValidHalfAux, beq_iff_eq] at hv
    subst hv
    intro h1
    simp at h1
  | base, lo :: hi :: tail, t, hv, hchk => by
    unfold isValidHalfAux at hv
    unfold checkBoundsBranchSafe at hchk
    by_cases heq : (base == t) = true
    · simp only [beq_iff_eq] at heq
      subst heq
      simp only [Nat.sub_self, List.getElem_cons_zero, List.getElem_cons_succ,
        Bool.and_eq_true] at hchk ⊢
      intro _
      have h1 := hchk.1
      cases hdec : bioDecode lo ((hi ++ lo).cast (by decide)) with
      | none => trivial
      | some d =>
        rw [hdec] at h1
        dsimp only at h1 ⊢
        cases h : d.instr.op with
        | BEQ _ _ c | BNE _ _ c | BLT _ _ c | BGE _ _ c | BLTU _ _ c | BGEU _ _ c =>
          rw [h] at h1
          cases c with
          | int64 imm =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
            exact ⟨h1.1.1, h1.1.2, fun hm => by
              have h2 := h1.2; simp only [hm, beq_self_eq_true, ↓reduceIte] at h2; exact h2⟩
          | _ => trivial
        | _ => trivial
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hv
      simp only [Bool.and_eq_true] at hchk
      by_cases h32 : (lo.extractLsb' 0 2 == 3#2) = true
      · simp only [h32, ↓reduceIte] at hv hchk
        have hle := isValidHalfAux_le hv
        have ih := checkBoundsBranchSafe_at (base + 2) tail t hv hchk.2
        intro hlt
        have hsub : t - base = (t - (base + 2)) + 2 := by omega
        have hlt' : t - (base + 2) + 1 < tail.length := by
          simp at hlt
          omega
        have ih' := ih hlt'
        have hget0 : (lo :: hi :: tail)[t - base]'(by simp; omega) =
            tail[t - (base + 2)]'(by omega) := by simp [hsub]
        have hget1 : (lo :: hi :: tail)[t - base + 1]'hlt =
            tail[t - (base + 2) + 1]'hlt' := by
          have : t - base + 1 = (t - (base + 2) + 1) + 2 := by omega
          simp [this]
        dsimp only at ih' ⊢
        rw [hget0, hget1]
        exact ih'
      · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hv hchk
        have hle := isValidHalfAux_le hv
        have ih := checkBoundsBranchSafe_at (base + 1) (hi :: tail) t hv hchk.2
        intro hlt
        have hsub : t - base = (t - (base + 1)) + 1 := by omega
        have hlt' : t - (base + 1) + 1 < (hi :: tail).length := by
          simp at hlt ⊢
          omega
        have ih' := ih hlt'
        have hget0 :
          (lo :: hi :: tail)[t - base]'(by simp only [List.length_cons] at hle ⊢; omega) =
            (hi :: tail)[t - (base + 1)]'(by simp only [List.length_cons] at hle ⊢; omega) := by
          simp [hsub]
        have hget1 : (lo :: hi :: tail)[t - base + 1]'hlt =
            (hi :: tail)[t - (base + 1) + 1]'hlt' := by
          have : t - base + 1 = (t - (base + 1) + 1) + 1 := by omega
          simp [this]
        dsimp only at ih' ⊢
        rw [hget0, hget1]
        exact ih'

theorem noQuantaRdWord_of_check {m : BitVec 32} (h : checkNoQuantaWord m = true) :
    NoQuantaRdWord m := by
  unfold checkNoQuantaWord at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  unfold NoQuantaRdWord
  rw [picoDecodeAll_eq_direct]
  exact h

theorem bioReadWord32_imem_word {sh : BioSharedState} (him : XyzzKgImemLoaded sh.imems)
    {a : BitVec 32} (ha : a.toNat / 4 < 959) :
    bioReadWord32 0 sh a =
      xyzzKgImemWords[a.toNat / 4]'(by rw [xyzzKgImemWords_length]; exact ha) := by
  have hlt : a.toNat < 0x1000 := by omega
  unfold bioReadWord32
  rw [routeAddr_local_lt sh.filter hlt]
  have hidx : ((a &&& ~~~3#32).extractLsb' 2 10) = BitVec.ofNat 10 (a.toNat / 4) := by
    apply BitVec.eq_of_toNat_eq
    wnf_omega
  rw [hidx]
  exact him (a.toNat / 4)
    (by change a.toNat / 4 < xyzzKgImemWords.length; rw [xyzzKgImemWords_length]; exact ha)

theorem noQuantaRdAt_of_valid {sh : BioSharedState} (him : XyzzKgImemLoaded sh.imems)
    {pc : BitVec 32} (hlt : pc.toNat < 2780) (hev : pc.toNat % 2 = 0)
    (hv : isValidHalf (pc.toNat / 2) = true) :
    NoQuantaRdAt 0 sh pc := by
  have hi : pc.toNat / 2 < 1390 := by omega
  have hchk := checkBoundsNoQuanta_at 0x2551#16 0 p256_1core_xyzz_kg.textHalfwords (pc.toNat / 2)
    hv xyzzKg_boundsNoQuanta_ok
  have hpcEq : 2 * (pc.toNat / 2) = pc.toNat := by omega
  have hev0 : pc.getLsbD 0 = false := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not]
    omega
  have hb1 : pc.getLsbD 1 = decide ((pc.toNat / 2) % 2 = 1) := by
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  obtain ⟨hh, hw4⟩ := bioFetch_eq_readU_of_imem him hev0
  have hsz := xyzzKgTextImg_size
  have hloAt : p256_1core_xyzz_kg.textHalfwords[pc.toNat / 2]'(by rw [textHalfs_length]; exact hi) =
      textHalfAt (pc.toNat / 2) := by
    simp [textHalfAt, textHalfs_length, hi]
  have hlo : bioFetchHalf 0 sh pc = textHalfAt (pc.toNat / 2) := by
    rw [hh (by omega)]
    have h1 := textHalfAt_eq_readU16 hi
    rwa [hpcEq] at h1
  dsimp only [Nat.sub_zero] at hchk
  rw [hloAt] at hchk
  unfold NoQuantaRdAt picoLatchedWord
  dsimp only
  rw [hb1, hlo]
  have hcond : (decide ((pc.toNat / 2) % 2 = 1) &&
      ((textHalfAt (pc.toNat / 2)).extractLsb' 0 2 != 3#2)) =
      (((pc.toNat / 2) % 2 == 1) &&
      ((textHalfAt (pc.toNat / 2)).extractLsb' 0 2 != 3#2)) := by
    by_cases h1 : (pc.toNat / 2) % 2 = 1 <;> simp [h1]
  rw [hcond]
  by_cases hc : (((pc.toNat / 2) % 2 == 1) &&
      ((textHalfAt (pc.toNat / 2)).extractLsb' 0 2 != 3#2)) = true
  · simp only [hc, ↓reduceIte] at hchk ⊢
    exact noQuantaRdWord_of_check hchk
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
    by_cases h4 : pc.toNat + 4 ≤ xyzzKgTextImg.size
    · have hlt1 : pc.toNat / 2 + 1 < 1390 := by omega
      have hltLen : pc.toNat / 2 + 1 < p256_1core_xyzz_kg.textHalfwords.length := by
        rw [textHalfs_length]
        exact hlt1
      simp only [hltLen, ↓reduceDIte] at hchk
      have hhiAt : p256_1core_xyzz_kg.textHalfwords[pc.toNat / 2 + 1]'hltLen =
          textHalfAt (pc.toNat / 2 + 1) := by simp [textHalfAt, hltLen]
      rw [hhiAt] at hchk
      have h1 := textWordAt_eq_readU32 hlt1
      rw [hpcEq] at h1
      rw [hw4 h4, h1]
      exact noQuantaRdWord_of_check hchk
    · have hpc2778 : pc = 2778#32 := BitVec.eq_of_toNat_eq (by simp; omega)
      have hnotLt : ¬ pc.toNat / 2 + 1 < p256_1core_xyzz_kg.textHalfwords.length := by
        rw [textHalfs_length]
        omega
      simp only [hnotLt, ↓reduceDIte] at hchk
      have hw : bioFetchWord32 0 sh pc = (0x2551#16 ++
        textHalfAt (pc.toNat / 2)).cast (by decide) := by
        unfold bioFetchWord32
        have hlo2 : bioReadHalf 0 sh pc = textHalfAt (pc.toNat / 2) := hlo
        have hhi2 : bioReadHalf 0 sh (pc + 2#32) = 0x2551#16 := by
          rw [hpc2778, show (2778#32 : BitVec 32) + 2#32 = 2780#32 by decide]
          unfold bioReadHalf
          rw [bioReadWord32_imem_word him (a := 2780#32) (by decide)]
          simpa using xyzzKg_constN0_lo16
        rw [hlo2, hhi2]
        rfl
      rw [hw]
      exact noQuantaRdWord_of_check hchk

theorem noQuantaRdAt_2780 {sh : BioSharedState} (him : XyzzKgImemLoaded sh.imems) :
    NoQuantaRdAt 0 sh 2780#32 := by
  unfold NoQuantaRdAt picoLatchedWord
  have hb1 : (2780#32 : BitVec 32).getLsbD 1 = false := by decide
  simp only [hb1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hfw : bioFetchWord32 0 sh 2780#32 =
      xyzzKgImemWords[695]'(by rw [xyzzKgImemWords_length]; decide) := by
    have hlo : bioReadHalf 0 sh 2780#32 =
        (xyzzKgImemWords[695]'(by rw [xyzzKgImemWords_length]; decide)).extractLsb' 0 16 := by
      unfold bioReadHalf
      rw [bioReadWord32_imem_word him (a := 2780#32) (by decide)]
      simp
    have hhi : bioReadHalf 0 sh (2780#32 + 2#32) =
        (xyzzKgImemWords[695]'(by rw [xyzzKgImemWords_length]; decide)).extractLsb' 16 16 := by
      unfold bioReadHalf
      have h2782 : (2780#32 : BitVec 32) + 2#32 = 2782#32 := by decide
      rw [h2782, bioReadWord32_imem_word him (a := 2782#32) (by decide)]
      simp
    unfold bioFetchWord32
    rw [hlo, hhi]
    generalize xyzzKgImemWords[695]'(by rw [xyzzKgImemWords_length]; decide) = w
    wnf_omega
  rw [hfw]
  exact noQuantaRdWord_of_check xyzzKg_constN0_noQuanta

private theorem textHalfs_getLast_not32 :
    ∀ x, p256_1core_xyzz_kg.textHalfwords.getLast? = some x →
      (x.extractLsb' 0 2 == 3#2) = false := by
  have hlast : p256_1core_xyzz_kg.textHalfwords.getLast? = some 0x8382#16 := by
    decide +kernel
  intro x hx
  rw [hlast] at hx
  cases hx
  decide

theorem noQuantaRdAt_next_of_valid {sh : BioSharedState} (him : XyzzKgImemLoaded sh.imems)
    {pc : BitVec 32} {d : DecodedBioInstr}
    (hlt : pc.toNat < 2780) (hev : pc.toNat % 2 = 0)
    (hv : isValidHalf (pc.toNat / 2) = true)
    (hdec : bioDecode (bioFetchHalf 0 sh (pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (pc &&& ~~~1#32)) = some d) :
    NoQuantaRdAt 0 sh (pc + BitVec.ofNat 32 d.size) := by
  have hstep := isValidHalfAux_step 0 p256_1core_xyzz_kg.textHalfwords (pc.toNat / 2) hv
    textHalfs_getLast_not32
  have hi : pc.toNat / 2 < 1390 := by omega
  have hpcEq : 2 * (pc.toNat / 2) = pc.toNat := by omega
  have hloAt : p256_1core_xyzz_kg.textHalfwords[pc.toNat / 2]'(by rw [textHalfs_length]; exact hi) =
      textHalfAt (pc.toNat / 2) := by simp [textHalfAt, textHalfs_length, hi]
  have hszEq : d.size = 2 * (if (textHalfAt (pc.toNat / 2)).extractLsb' 0 2 == 3#2 then 2 else 1) :=
    by
    have hev0 : pc.getLsbD 0 = false := by
      simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not]
      omega
    have hmask : pc &&& ~~~1#32 = pc := by wnf_omega
    rw [hmask] at hdec
    obtain ⟨hh, _⟩ := bioFetch_eq_readU_of_imem him hev0
    have hsz := xyzzKgTextImg_size
    have h1 := textHalfAt_eq_readU16 hi
    rw [hpcEq] at h1
    rw [hh (by omega), h1] at hdec
    unfold bioDecode at hdec
    by_cases h32 : ((textHalfAt (pc.toNat / 2)).extractLsb' 0 2 == 3#2) = true
    · simp only [h32, ↓reduceIte] at hdec ⊢
      cases hd32 : decode32 .RV32 (bioFetchWord32 0 sh pc) with
      | none =>
        rw [hd32] at hdec
        cases hdec
      | some ins =>
        rw [hd32] at hdec
        dsimp only at hdec
        split at hdec <;> cases hdec
        rfl
    · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
      cases hd16 : decode16 .RV32 (textHalfAt (pc.toNat / 2)) with
      | none =>
        rw [hd16] at hdec
        cases hdec
      | some ins =>
        rw [hd16] at hdec
        dsimp only at hdec
        split at hdec <;> cases hdec
        rfl
  dsimp only [Nat.sub_zero, Nat.zero_add] at hstep
  rw [hloAt, textHalfs_length] at hstep
  rcases hstep with hEnd | hValidNext
  · have hEq2780 : pc + BitVec.ofNat 32 d.size = 2780#32 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [hEq2780]
    exact noQuantaRdAt_2780 him
  · have hle := isValidHalfAux_le hValidNext
    rw [textHalfs_length] at hle
    have hnextLt : (pc + BitVec.ofNat 32 d.size).toNat < 2780 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hnextEv : (pc + BitVec.ofNat 32 d.size).toNat % 2 = 0 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hnextDiv : (pc + BitVec.ofNat 32 d.size).toNat / 2 =
        pc.toNat / 2 + if (textHalfAt (pc.toNat / 2)).extractLsb' 0 2 == 3#2 then 2 else 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hvNext : isValidHalf ((pc + BitVec.ofNat 32 d.size).toNat / 2) = true := by
      rw [hnextDiv]
      exact hValidNext
    exact noQuantaRdAt_of_valid him hnextLt hnextEv hvNext

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
