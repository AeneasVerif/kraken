/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreSliceBridgeBase
import LeanQbe.T.OpsLemmas

/-!
# L3 ↔ L1 Core-Slice, BDMA Filter, & `Kraken.RISCV` Stream Bridge
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreSliceBridge`)

Re-exports `CoreSliceBridgeBase` (filter routing & single-core local-IMEM refinement) and
proves direct `Kraken.RISCV.Eventually` → fabricated `qPicoRv32` stream refinement plus
constructive non-vacuity witnesses (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines

open Kraken.RISCV LeanQbe.T.Examples.Quartz LeanQbe.T.Examples.Quartz.Bao1x.Arch
  LeanQbe.T.Examples.Quartz.Bao1x.Verify LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch
  LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open ApbSfr Axil.Types Axil.Filter BioBdmaTypes BioBdmaWiring Glue.PerCoreGlue ImemRam
  PicoRegsBio PicoFastMul PicoRv32 PicoRv32.Alu PicoRv32.Core PicoRv32.Fsm PicoRv32.MemIf

public section

/-! ## 3. Direct `Kraken.RISCV.Eventually` → Fabricated `qPicoRv32` Stream Bridge -/

/-- Formal unification of `CoreRefines.bioCoreSteps` and `BioIsa.bioCoreRunEnvs` (closing R1 m4 &
R3 Minor 15). -/
theorem bioCoreSteps_eq_bioCoreRunEnvs (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (envs : List BioCoreEnv) :
    bioCoreSteps cid core shared envs = bioCoreRunEnvs cid core shared envs := by
  induction envs generalizing core shared with
  | nil => rfl
  | cons e rest ih =>
    simp only [bioCoreSteps, bioCoreRunEnvs]
    exact ih _ _

/-- Word-level disjointness of a routed BIO address from `dmem`: every canonical byte backing
`bioReadWord32 cid shared addr` lies outside `dmem`, so `bioOffDmemPreserved` preserves
`bioReadWord32 cid _ addr` automatically. -/
@[expose] def BioWordDisjointFromDmem (cfg : FilterConfig) (dmem : Mem 32) (addr : BitVec 32) :
    Prop :=
  match routeAddr cfg addr with
  | .localRam w => ∀ k : Nat, k < 4 → (0#20 ++ w ++ 0#2) + BitVec.ofNat 32 k ∉ dmem
  | .bdmaPeri busAddr _ =>
    ∀ k : Nat, k < 4 → (busAddr.extractLsb' 2 30 ++ 0#2) + BitVec.ofNat 32 k ∉ dmem
  | .bdmaMem busAddr _ =>
    ∀ k : Nat, k < 4 → (busAddr.extractLsb' 2 30 ++ 0#2) + BitVec.ofNat 32 k ∉ dmem
  | .bdmaUnmapped => True

private theorem bioReadWord32_preserved_of_offDmem {cid : CoreId} {dmem : Mem 32}
    {sh1 sh2 : BioSharedState} {addr : BitVec 32}
    (hflt : sh2.filter = sh1.filter)
    (hoff : bioOffDmemPreserved cid dmem sh1 sh2)
    (hdisj : BioWordDisjointFromDmem sh1.filter dmem addr) :
    bioReadWord32 cid sh2 addr = bioReadWord32 cid sh1 addr := by
  unfold bioReadWord32
  unfold BioWordDisjointFromDmem at hdisj
  rw [hflt]
  cases hrt : routeAddr sh1.filter addr with
  | localRam w => rw [hrt] at hdisj; exact hoff.2.1 w hdisj
  | bdmaPeri ba _ => rw [hrt] at hdisj; exact hoff.2.2 (ba.extractLsb' 2 30) hdisj
  | bdmaMem ba _ => rw [hrt] at hdisj; exact hoff.2.2 (ba.extractLsb' 2 30) hdisj
  | bdmaUnmapped => rfl

/-- Static + initial-state stream safety certificate for lifting `Kraken.RISCV.Eventually
(byteStep1 Config.rv32imc img baseAddr)` directly onto fabricated `qPicoRv32` under arbitrary
`BusLive readys` and arbitrary per-cycle `envs : Nat → BioCoreEnv` (closing R5 MAJOR-5 & R122 P1).
Out-of-image conditional branch targets are required to be disjoint from `dmem` (so stores into
`dmem` preserve `NoQuantaRdAt` automatically via `bioOffDmemPreserved`, with zero vacuous
quantification over `dmem` addresses). -/
@[expose] def BioImageStreamSafe (cid : CoreId) (shared : BioSharedState)
    (img : ByteArray) (baseAddr : BitVec 32) (dmem : Mem 32) : Prop :=
  BioImagePureRv32e img baseAddr ∧
  baseAddr.toNat % 4 = 0 ∧
  baseAddr.toNat + img.size + 8 ≤ 2 ^ 32 ∧
  (∀ off : Nat, off < img.size + 8 →
    isFlatBioAddr shared.filter (baseAddr + BitVec.ofNat 32 off)) ∧
  (∀ a : BitVec 32, a ∈ dmem →
    ¬(baseAddr.toNat ≤ a.toNat ∧ a.toNat < baseAddr.toNat + img.size + 8)) ∧
  (∀ off : Nat, off ≤ img.size → off % 2 = 0 →
    NoQuantaRdAt cid shared (baseAddr + BitVec.ofNat 32 off) ∧
    NoQuantaRdWord
      (0#16 ++ (bioReadWord32 cid shared (baseAddr + BitVec.ofNat 32 off)).extractLsb' 16 16)) ∧
  (∀ (off : Nat) (d : DecodedBioInstr) (k : PicoBranchKind) (rs1 rs2 : Reg) (imm64 : Int64),
    off < img.size → off % 2 = 0 →
    bioDecode (bioFetchHalf cid shared (baseAddr + BitVec.ofNat 32 off))
      (bioFetchWord32 cid shared (baseAddr + BitVec.ofNat 32 off)) = some d →
    d.instr.op = k.toOp rs1 rs2 imm64 →
    let tgt := ((baseAddr + BitVec.ofNat 32 off) + imm64.toBitVec.setWidth 32) &&& ~~~1#32
    ¬(baseAddr.toNat ≤ tgt.toNat ∧ tgt.toNat ≤ baseAddr.toNat + img.size) →
    NoQuantaRdAt cid shared tgt ∧
    BioWordDisjointFromDmem shared.filter dmem tgt ∧
    BioWordDisjointFromDmem shared.filter dmem (tgt + 2#32) ∧
    BioWordDisjointFromDmem shared.filter dmem (tgt + 4#32))

private theorem bv32_and_not3_toNat (x : BitVec 32) :
    (x &&& ~~~3#32).toNat = (x.toNat / 4) * 4 := by
  have hbv : x &&& ~~~3#32 = (x >>> 2) <<< 2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    by_cases h2 : 2 ≤ i
    · have h3 : (3#32).getLsbD i = false := by
        have hp : 4 ≤ 2 ^ i :=
          Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) h2)
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit,
          Nat.shiftRight_eq_div_pow, show 3 % 2 ^ 32 = 3 from rfl,
          Nat.div_eq_of_lt (by omega : 3 < 2 ^ i)]; rfl
      simp [h2, h3, show 2 + (i - 2) = i by omega]
    · have hi2 : i = 0 ∨ i = 1 := by omega
      rcases hi2 with rfl | rfl
      · simp
      · simp
  rw [hbv, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; have := x.isLt; omega

private theorem readWord32_preserved_in_img_margin {cid : CoreId} {img : ByteArray}
    {baseAddr : BitVec 32} {dmem : Mem 32} {sh1 sh2 : BioSharedState}
    (hflt : sh2.filter = sh1.filter)
    (hbal4 : baseAddr.toNat % 4 = 0)
    (hbound : baseAddr.toNat + img.size + 8 ≤ 2 ^ 32)
    (hflat : ∀ off : Nat, off < img.size + 8 →
      isFlatBioAddr sh1.filter (baseAddr + BitVec.ofNat 32 off))
    (hdisj : ∀ a : BitVec 32, a ∈ dmem →
      ¬(baseAddr.toNat ≤ a.toNat ∧ a.toNat < baseAddr.toNat + img.size + 8))
    (hoff : bioOffDmemPreserved cid dmem sh1 sh2)
    {off : Nat} (hoffLt : off ≤ img.size + 4) :
    bioReadWord32 cid sh2 (baseAddr + BitVec.ofNat 32 off) =
      bioReadWord32 cid sh1 (baseAddr + BitVec.ofNat 32 off) := by
  refine bioReadWord32_preserved_of_offDmem hflt hoff ?_
  let a := baseAddr + BitVec.ofNat 32 off
  have haNat : a.toNat = baseAddr.toNat + off := by
    simp only [a, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hwNat : (a &&& ~~~3#32).toNat = ((baseAddr.toNat + off) / 4) * 4 := by
    rw [bv32_and_not3_toNat, haNat]
  have hOut : ∀ k < 4, (a &&& ~~~3#32) + BitVec.ofNat 32 k ∉ dmem := fun k hk hm =>
    hdisj _ hm (by simp only [BitVec.toNat_add, hwNat, BitVec.toNat_ofNat]; omega)
  have hflatA := hflat off (by omega)
  have hrecon30 : (a &&& ~~~3#32).extractLsb' 2 30 ++ 0#2 = a &&& ~~~3#32 :=
    BitVec.eq_of_toNat_eq (by
      simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, show (0#2 : BitVec 2).toNat = 0
        from rfl, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.or_zero, hwNat,
        show (2 ^ 2 : Nat) = 4 from rfl, show (2 ^ 30 : Nat) = 1073741824 from rfl]; omega)
  unfold BioWordDisjointFromDmem
  rcases hflatA with hloc | hperi | hmem
  · rw [haNat] at hloc
    have htop : (a &&& ~~~3#32).extractLsb' 28 4 = 0#4 :=
      BitVec.eq_of_toNat_eq (by
        simp only [BitVec.extractLsb'_toNat, show (0#4 : BitVec 4).toNat = 0 from rfl,
          Nat.shiftRight_eq_div_pow, hwNat, show (2 ^ 28 : Nat) = 268435456 from rfl,
          show (2 ^ 4 : Nat) = 16 from rfl]; omega)
    have hrt : routeAddr sh1.filter a = .localRam ((a &&& ~~~3#32).extractLsb' 2 10) := by
      unfold routeAddr; dsimp only; rw [htop]; rfl
    rw [hrt]
    have hrecon10 : 0#20 ++ (a &&& ~~~3#32).extractLsb' 2 10 ++ 0#2 = a &&& ~~~3#32 :=
      BitVec.eq_of_toNat_eq (by
        simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat,
          show (0#2 : BitVec 2).toNat = 0 from rfl, show (0#20 : BitVec 20).toNat = 0 from rfl,
          Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.or_zero, Nat.zero_mul, Nat.zero_or,
          hwNat, show (2 ^ 2 : Nat) = 4 from rfl, show (2 ^ 10 : Nat) = 1024 from rfl]; omega)
    intro k hk; rw [hrecon10]; exact hOut k hk
  · rw [hperi]; intro k hk; rw [hrecon30]; exact hOut k hk
  · rw [hmem]; intro k hk; rw [hrecon30]; exact hOut k hk

private theorem bioReadHalf_eq_bytes_s (cid : CoreId) (shared : BioSharedState) {a : BitVec 32}
    (heven : a.getLsbD 0 = false) :
    bioReadHalf cid shared a = bioReadByte cid shared (a + 1#32) ++ bioReadByte cid shared a := by
  have hm2 : a.toNat % 2 = 0 := by
    rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at heven; omega
  have hlt := a.isLt
  have hsw : (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 := BitVec.eq_of_toNat_eq (by
    rw [bv32_and_not3_toNat, bv32_and_not3_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hw : bioReadWord32 cid shared (a + 1#32) = bioReadWord32 cid shared a := by
    unfold bioReadWord32 routeAddr; rw [hsw]
  have hb1 : a.getLsbD 1 = decide ((a.toNat / 2) % 2 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.one_and_eq_mod_two]
    by_cases h0 : (a.toNat / 2) % 2 = 0
    · rw [h0]; rfl
    · rw [show (a.toNat / 2) % 2 = 1 by omega]; rfl
  have hl0 : (a.extractLsb' 0 2).toNat = if a.getLsbD 1 then 2 else 0 := by
    simp only [BitVec.extractLsb', Nat.shiftRight_zero, BitVec.toNat_ofNat, hb1]
    by_cases h1 : (a.toNat / 2) % 2 = 1
    · rw [decide_eq_true h1]; simp only [↓reduceIte]; omega
    · rw [decide_eq_false h1]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have hl1 : ((a + 1#32).extractLsb' 0 2).toNat = if a.getLsbD 1 then 3 else 1 := by
    have hmod : a.toNat % 4 = if a.getLsbD 1 then 2 else 0 := by
      simpa [BitVec.extractLsb'] using hl0
    have ha1 : (a + 1#32).toNat = a.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]; omega
    simp only [BitVec.extractLsb', Nat.shiftRight_zero, BitVec.toNat_ofNat, ha1,
      show (2 ^ 2 : Nat) = 4 from rfl]
    cases hb : a.getLsbD 1 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hmod ⊢ <;> omega
  unfold bioReadHalf bioReadByte; rw [hw, hl0, hl1]
  cases a.getLsbD 1 <;>
    (simp only [Bool.false_eq_true, ↓reduceIte]; apply BitVec.eq_of_getLsbD_eq; intro i hi
     simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
     by_cases h8 : i < 8
     · simp [h8]
     · simp [h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega,
         show 24 + (i - 8) = 16 + i by omega])

private theorem bioFetchHalf_eq_readU16LE_s {cid : CoreId} {shared : BioSharedState}
    {img : ByteArray} {baseAddr pc : BitVec 32} (heven : pc.getLsbD 0 = false)
    (hcode : bioCodeMatchesImage cid shared img baseAddr) (hle : baseAddr.toNat ≤ pc.toNat)
    (h2 : pc.toNat - baseAddr.toNat + 2 ≤ img.size) :
    bioFetchHalf cid shared pc = readU16LE img (pc.toNat - baseAddr.toNat) := by
  have hbo := hcode.1; let off := pc.toNat - baseAddr.toNat
  have hpc0 : baseAddr + BitVec.ofNat 32 off = pc :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hpc1 : baseAddr + BitVec.ofNat 32 (off + 1) = pc + 1#32 :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  unfold bioFetchHalf readU16LE; conv => lhs; rw [bioReadHalf_eq_bytes_s cid shared heven, ← hpc1,
    ← hpc0, hcode.2.2 off (by omega), hcode.2.2 (off + 1) (by omega)]

private theorem bioFetchWord32_eq_readU32LE_s {cid : CoreId} {shared : BioSharedState}
    {img : ByteArray} {baseAddr pc : BitVec 32} (heven : pc.getLsbD 0 = false)
    (hcode : bioCodeMatchesImage cid shared img baseAddr) (hle : baseAddr.toNat ≤ pc.toNat)
    (h4 : pc.toNat - baseAddr.toNat + 4 ≤ img.size) :
    bioFetchWord32 cid shared pc = readU32LE img (pc.toNat - baseAddr.toNat) := by
  have hbo := hcode.1; let off := pc.toNat - baseAddr.toNat
  have hm2 : pc.toNat % 2 = 0 := by
    rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at heven; omega
  have heven2 : (pc + 2#32).getLsbD 0 = false := by
    rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not, BitVec.toNat_add,
        show (2#32 : BitVec 32).toNat = 2 from rfl]; omega
  have hle2 : baseAddr.toNat ≤ (pc + 2#32).toNat := by
    simp only [BitVec.toNat_add, show (2#32 : BitVec 32).toNat = 2 from rfl]; omega
  have hsub2 : (pc + 2#32).toNat - baseAddr.toNat = off + 2 := by
    simp only [BitVec.toNat_add, show (2#32 : BitVec 32).toNat = 2 from rfl, off]; omega
  have hlo : bioReadHalf cid shared pc = readU16LE img off :=
    bioFetchHalf_eq_readU16LE_s heven hcode hle (by omega)
  have hhi : bioReadHalf cid shared (pc + 2#32) = readU16LE img (off + 2) := by
    have h := bioFetchHalf_eq_readU16LE_s heven2 hcode hle2 (by omega); rwa [hsub2] at h
  unfold bioFetchWord32 readU32LE; rw [hhi, hlo]; unfold readU16LE
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h8 : i < 8
  · simp only [BitVec.getLsbD_append, show i < 24 by omega, show i < 16 by omega, h8, ↓reduceIte]
    rfl
  · by_cases h16 : i < 16
    · simp only [BitVec.getLsbD_append, show i < 24 by omega, h16, h8, ↓reduceIte]; rfl
    · by_cases h24 : i < 24
      · simp only [BitVec.getLsbD_append, show (8 + 8 : Nat) = 16 from rfl, h24, h16,
          show i - 16 < 8 by omega, ↓reduceIte]; rfl
      · simp only [BitVec.getLsbD_append, show (8 + 8 : Nat) = 16 from rfl, h24, h16,
          show ¬(i - 16 < 8) by omega, show i - 16 - 8 = i - 24 by omega,
          show off + 2 + 1 = off + 3 by omega, ↓reduceIte]; rfl

private theorem bioImagePureRv32e_decode_s {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState}
    {ks : Kraken.RISCV.MachineState 32} {Q : Kraken.RISCV.MachineState 32 → Prop}
    (hrel : BioKrakenRel cid img baseAddr core shared ks)
    (hin : pcInImage baseAddr img.size ks.pc)
    (hstep : byteStep1 Config.rv32imc img baseAddr ks Q)
    (hpure : BioImagePureRv32e img baseAddr) :
    ∃ d : DecodedBioInstr,
      bioDecode (bioFetchHalf cid shared core.pc) (bioFetchWord32 cid shared core.pc) = some d ∧
      isPureRv32eBioInstr d = true ∧ core.pc.toNat - baseAddr.toNat + d.size ≤ img.size := by
  obtain ⟨ks1, hr1, _⟩ := byteStepRel_exists hstep
  obtain ⟨sz, ins, hfd, _, _⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr1
  have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
    rw [hrel.pcEq]; change (core.pc.setWidth 64).toNat = core.pc.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := core.pc.isLt; omega)
  have hle : baseAddr.toNat ≤ core.pc.toNat := by have := hin.2.1; omega
  have hin' : pcInImage baseAddr img.size (Int64.ofBitVec (core.pc.zeroExtend 64)) := by
    rwa [← hrel.pcEq]
  unfold fetchDecode at hfd; simp only [hin, ↓reduceIte, hpcNat] at hfd
  split at hfd; rotate_left; · cases hfd
  split at hfd; rotate_left; · cases hfd
  rename_i hal h2
  have himg := hpure core.pc hrel.pcEven hin' h2
  have hlo := bioFetchHalf_eq_readU16LE_s hrel.pcEven hrel.codeEq hle h2
  by_cases h32 : ((readU16LE img (core.pc.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) = true
  · simp only [h32, ↓reduceIte] at hfd himg
    split at hfd; rotate_left; · cases hfd
    rename_i h4; rw [show Config.rv32imc.hasExt32 = false from rfl] at hfd
    have hw32 := bioFetchWord32_eq_readU32LE_s hrel.pcEven hrel.codeEq hle h4
    cases hd32 : decode32 .RV32 (readU32LE img (core.pc.toNat - baseAddr.toNat)) with
    | none => rw [hd32] at hfd; cases hfd
    | some ins0 =>
      have hbio := himg h4 (by rw [hd32]; rfl); rw [hlo, hw32]
      cases hdec : bioDecode (readU16LE img (core.pc.toNat - baseAddr.toNat))
          (readU32LE img (core.pc.toNat - baseAddr.toNat)) with
      | none => rw [hdec] at hbio; exact hbio.elim
      | some d =>
        rw [hdec] at hbio
        have hsz4 : d.size = 4 := by
          unfold bioDecode at hdec; simp only [h32, ↓reduceIte, hd32] at hdec
          split at hdec <;> cases hdec; rfl
        exact ⟨d, rfl, hbio, by rw [hsz4]; exact h4⟩
  · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hfd himg; dsimp only [Config.rv32imc] at hfd
    cases hd16 : decode16 .RV32 (readU16LE img (core.pc.toNat - baseAddr.toNat)) with
    | none => rw [hd16] at hfd; cases hfd
    | some ins0 =>
      have hbio := himg (by rw [hd16]; rfl)
      have hrvc : ((readU16LE img (core.pc.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) =
          false := Bool.eq_false_iff.mpr h32
      rw [hlo, show bioDecode (readU16LE img (core.pc.toNat - baseAddr.toNat))
          (bioFetchWord32 cid shared core.pc) =
          bioDecode (readU16LE img (core.pc.toNat - baseAddr.toNat))
            (0#16 ++ readU16LE img (core.pc.toNat - baseAddr.toNat)) by
          unfold bioDecode; simp [hrvc]]
      cases hdec : bioDecode (readU16LE img (core.pc.toNat - baseAddr.toNat))
          (0#16 ++ readU16LE img (core.pc.toNat - baseAddr.toNat)) with
      | none => rw [hdec] at hbio; exact hbio.elim
      | some d =>
        rw [hdec] at hbio
        have hsz2 : d.size = 2 := by
          unfold bioDecode at hdec; simp only [hrvc, Bool.false_eq_true, ↓reduceIte, hd16] at hdec
          split at hdec <;> cases hdec; rfl
        exact ⟨d, rfl, hbio, by rw [hsz2]; exact h2⟩

private theorem bv32_and_not1_of_even {x : BitVec 32} (heven : x.getLsbD 0 = false) :
    x &&& ~~~1#32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h0 : i = 0
  · subst h0; rw [BitVec.getLsbD_and, heven]; rfl
  · have h1 : (1#32).getLsbD i = false := by
      have hp : 2 ≤ 2 ^ i :=
        Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
        show 1 % 2 ^ 32 = 1 from rfl, Nat.div_eq_of_lt (by omega : 1 < 2 ^ i)]; rfl
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, h1, decide_true, Bool.not_false,
      Bool.and_true]

private theorem store_step_shared_eq {cid : CoreId} {core : BioCoreState} {shared : BioSharedState}
    {env : BioCoreEnv} {d : DecodedBioInstr} {k : PicoStoreKind} {rs1 rs2 : Reg} {imm64 : Int64}
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (heven : core.pc.getLsbD 0 = false)
    (hdec : bioDecode (bioFetchHalf cid shared core.pc) (bioFetchWord32 cid shared core.pc) =
      some d)
    (hbio : isPureRv32eBioInstr d = true)
    (hop : d.instr.op = k.toOp rs1 rs2 imm64) :
    let evalRegs := buildKrakenEvalRegs cid core shared env d
    let sh1 := popMaskedFifos shared (bioFifoRdMask d)
    let addr := evalRegs.get rs1 + imm64.toBitVec.setWidth 32
    sh1 = shared ∧
    (stepCore cid core shared env).2.1 =
      match (generalizing := false) k with
      | .sb => bioWriteByte cid sh1 addr ((evalRegs.get rs2).setWidth 8)
      | .sh => bioWriteHalf cid sh1 addr ((evalRegs.get rs2).setWidth 16)
      | .sw => bioWriteWord32 cid sh1 addr (evalRegs.get rs2) := by
  have hwf : bioWellFormedInstr d = true := ((Bool.and_eq_true _ _).mp hbio).1
  have hpureOp : opUsesOnlyRv32eRegs d.instr.op = true := ((Bool.and_eq_true _ _).mp hbio).2
  have hports := (bioDecode_spec hdec).2.1
  have hpcAnd : core.pc &&& ~~~1#32 = core.pc := bv32_and_not1_of_even heven
  have hs12 : opSrcRegs d.instr.op = (some rs1, some rs2) := by rw [hop]; cases k <;> rfl
  have hr1 : d.raddr1 = rs1 ∧ d.ren1 = true := hports.1 rs1 (by rw [hs12])
  have hr2 : d.raddr2 = rs2 ∧ d.ren2 = true := hports.2.1 rs2 (by rw [hs12])
  have hlt1 : rs1.toNat < 16 := by
    unfold opUsesOnlyRv32eRegs at hpureOp; simp only [Bool.and_eq_true] at hpureOp
    have h := hpureOp.1.2; rw [hs12] at h; simpa using h
  have hlt2 : rs2.toNat < 16 := by
    unfold opUsesOnlyRv32eRegs at hpureOp; simp only [Bool.and_eq_true] at hpureOp
    have h := hpureOp.2; rw [hs12] at h; simpa using h
  have hfm : ∀ r : Reg, r.toNat < 16 → fifoMaskOfReg r = 0#4 := fun r hr => by
    cases r <;> first | rfl | exact absurd hr (by decide)
  have hmask0 : bioFifoRdMask d = 0#4 := by
    have h1 : ∀ (r : Reg) (en : Bool), r.toNat < 16 → (match r with
      | .x16 => if en then 1#4 else 0#4 | .x17 => if en then 2#4 else 0#4
      | .x18 => if en then 4#4 else 0#4 | .x19 => if en then 8#4 else 0#4
      | _ => 0#4) = 0#4 := fun r _ hr => by cases r <;> first | rfl | exact absurd hr (by decide)
    have h2 : ∀ (r : Reg) (en : Bool) (m : BitVec 4), r.toNat < 16 → (match r with
      | .x16 => if en then m ||| 1#4 else m &&& ~~~1#4
      | .x17 => if en then m ||| 2#4 else m &&& ~~~2#4
      | .x18 => if en then m ||| 4#4 else m &&& ~~~4#4
      | .x19 => if en then m ||| 8#4 else m &&& ~~~8#4 | _ => m) = m := fun r _ _ hr => by
      cases r <;> first | rfl | exact absurd hr (by decide)
    unfold bioFifoRdMask; rw [hr1.1, hr2.1]; exact (h2 rs2 d.ren2 _ hlt2).trans (h1 rs1 d.ren1 hlt1)
  have hsh1 : popMaskedFifos shared (bioFifoRdMask d) = shared := by
    rw [hmask0]; exact popMaskedFifos_zero shared
  have hregsEq : buildKrakenEvalRegs cid core shared env d = core.regs.toRegFile := by
    unfold buildKrakenEvalRegs; rw [hr1.1, hr2.1]
    simp [show ¬(rs1.toNat ≥ 16) by omega, show ¬(rs2.toNat ≥ 16) by omega]
  have hdecAnd : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d := by rw [hpcAnd]; exact hdec
  refine ⟨hsh1, ?_⟩
  rw [stepCore_eq_clean_of_wellFormed cid core shared env hnt hnp hdecAnd hwf]
  dsimp only [stepCoreCleanOp]
  have harchMask : archFifoRdMask d.instr.op = 0#4 := by
    unfold archFifoRdMask; rw [hs12]; dsimp only; rw [hfm rs1 hlt1, hfm rs2 hlt2]; rfl
  have hne30 : ∀ r : Reg, r.toNat < 16 → (some r == some .x30) = false := fun r hr => by
    cases r <;> first | rfl | exact absurd hr (by decide)
  have hcrb : checkArchReadBlock core shared d.instr.op = none := by
    unfold checkArchReadBlock; rw [harchMask, show archEventRd d.instr.op = false by
      unfold archEventRd; rw [hs12]; simp [hne30 rs1 hlt1, hne30 rs2 hlt2]]; rfl
  have harchRegs : archEvalRegs cid core shared env d.instr.op = core.regs.toRegFile := by
    unfold archEvalRegs; rw [hs12]
    simp [show ¬(rs1.toNat ≥ 16) by omega, show ¬(rs2.toNat ≥ 16) by omega]
  have hrdNone : opArchRd d.instr.op = none := by rw [hop]; cases k <;> rfl
  rw [hcrb, harchMask, popMaskedFifos_zero, harchRegs, hpcAnd, hrdNone, hsh1, hregsEq]; dsimp only
  let dmc : MemCombIn :=
    { resetn := 1#1
    , mem := { PicoMemState.ofQ (QType.default PicoMemState.qtype) with
        mem_wordsize := storeWordsize k }
    , next_pc_hi := 0#31, reg_op1 := core.regs.toRegFile.get rs1 + imm64.toBitVec.setWidth 32
    , reg_op2 := core.regs.toRegFile.get rs2, latched_branch := 0#1, mem_ready := 1#1
    , mem_rdata := 0#32 }
  rw [datapath_store cid shared core.regs.toRegFile core.pc d.size dmc hop rfl rfl rfl]; dsimp only
  cases k
  · exact memComb_store_eq cid shared dmc .sb rfl
  · exact memComb_store_eq cid shared dmc .sh rfl
  · exact memComb_store_eq cid shared dmc .sw rfl

/-- **Direct `Kraken.RISCV.Eventually` → Fabricated `qPicoRv32` Stream Refinement
(`kraken_eventually_refines_qPicoRv32_stream`, closing R5 MAJOR-5 & R1 m4 & R3 M6):**
Composes any terminating `Kraken.RISCV.Eventually (byteStep1 Config.rv32imc img baseAddr)` proof
directly onto fabricated 1,202-FF `qPicoRv32` under arbitrary per-cycle varying `envs : Nat →
BioCoreEnv` and arbitrary `BusLive readys` (including `REGISTER_RAM` / BDMA wait states), while
preserving ALL BIO device state AND off-`dmem` memory (`bioOffDmemPreserved`)! -/
theorem kraken_eventually_refines_qPicoRv32_stream
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32} {ra : Int64}
    {q₀ : PicoRv32State} {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : Kraken.RISCV.MachineState 32} {P : Kraken.RISCV.MachineState 32 → Prop}
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys)
    (hbdry₀ : CoreBoundaryRel cid q₀ core₀ shared₀)
    (hrel₀ : BioKrakenRel cid img baseAddr core₀ shared₀ ks₀)
    (hsafe₀ : BioImageStreamSafe cid shared₀ img baseAddr ks₀.data.dmem)
    (hev : Eventually (byteStep1 Config.rv32imc img baseAddr)
             (fun ks => ks.pc = ra ∧ P ks) ks₀) :
    ∃ (K n : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State)
      (core' : BioCoreState) (shared' : BioSharedState) (ks' : Kraken.RISCV.MachineState 32),
      K ≥ n ∧ stepEnvs.length = n ∧
      StreamSampleAligned envs t0 K stepEnvs ∧
      bioCoreSteps cid core₀ shared₀ stepEnvs = (core', shared') ∧
      runPicoCoreStream cid q₀ shared₀ envs readys t0 K = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' ∧
      BioKrakenRel cid img baseAddr core' shared' ks' ∧ ks'.pc = ra ∧ P ks' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' ∧
      core'.gpioMask = core₀.gpioMask ∧ core'.eventMask = core₀.eventMask ∧
      shared'.fifos = shared₀.fifos ∧ shared'.gpio = shared₀.gpio ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.fifoEvents = shared₀.fifoEvents ∧
      shared'.filter = shared₀.filter ∧ shared'.irqCfg = shared₀.irqCfg ∧
      (∀ c' : CoreId, c' ≠ cid → shared'.imems.get c' = shared₀.imems.get c') := by
  induction hev generalizing q₀ core₀ shared₀ t0 with
  | done ks hp =>
    exact ⟨0, 0, [], q₀, core₀, shared₀, ks, Nat.le_refl 0, rfl, rfl, rfl, rfl, hbdry₀, hrel₀,
      hp.1, hp.2, fun _ => Iff.rfl, ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | step ks midP hstep _ ih =>
    by_cases hin : pcInImage baseAddr img.size ks.pc
    · rcases hsafe₀ with ⟨hpure, hbal4, hbound, hflat8, hdisj8, hnqrIn, hnqrOut⟩
      have hpcNat : ks.pc.toUInt64.toNat = core₀.pc.toNat := by
        rw [hrel₀.pcEq]; change (core₀.pc.setWidth 64).toNat = core₀.pc.toNat
        rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := core₀.pc.isLt; omega)
      have hpcGe : baseAddr.toNat ≤ core₀.pc.toNat := by have := hin.2.1; omega
      have hpcAnd : core₀.pc &&& ~~~1#32 = core₀.pc := bv32_and_not1_of_even hrel₀.pcEven
      obtain ⟨d, hdec, hbio, hszIn⟩ := bioImagePureRv32e_decode_s hrel₀ hin hstep hpure
      have hwf : bioWellFormedInstr d = true := ((Bool.and_eq_true _ _).mp hbio).1
      have href : bioRefinableInstr d = true := bioWellFormedInstr_implies_refinable hwf
      have hszEven : d.size % 2 = 0 := by
        rcases (bioDecode_spec hdec).2.2.1 with h2 | h4
        · rw [h2]
        · rw [h4]
      have hpcMod2 : core₀.pc.toNat % 2 = 0 := by
        have h := hrel₀.pcEven
        rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at h; omega
      have hnextOff : core₀.pc.toNat - baseAddr.toNat + d.size ≤ img.size ∧
          (core₀.pc.toNat - baseAddr.toNat + d.size) % 2 = 0 := ⟨hszIn, by omega⟩
      have hnextEq : core₀.pc + BitVec.ofNat 32 d.size =
          baseAddr + BitVec.ofNat 32 (core₀.pc.toNat - baseAddr.toNat + d.size) :=
        BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      have hpreS : ∀ t, StepPrecondStream cid core₀ shared₀ (envs t) := by
        intro t
        have hsimT := stepCore_simulates_byteStep1_full (env := envs t) hrel₀ hin hstep
          (by rw [hdec]; exact hbio)
        refine ⟨?_, ?_⟩
        · dsimp only [StepPrecond]
          rw [hrel₀.notTrapped, hrel₀.noPending, hpcAnd, hdec]
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨href, ?_, ?_⟩
          · rw [hnextEq]; exact (hnqrIn _ hnextOff.1 hnextOff.2).1
          · intro k rs1 rs2 imm64 hop
            have hfltS := hsimT.2.2.2.2.2.2.2.1
            have hoffS := hsimT.2.2.2.2.2.2.2.2.2.2.1
            have ⟨hsh1, hshEq⟩ := store_step_shared_eq (env := envs t) hrel₀.notTrapped
              hrel₀.noPending hrel₀.pcEven hdec hbio hop
            rw [hsh1] at hshEq ⊢
            have hgoal :
                bioReadWord32 cid (stepCore cid core₀ shared₀ (envs t)).2.1
                  (core₀.pc + BitVec.ofNat 32 d.size) =
                  bioReadWord32 cid shared₀ (core₀.pc + BitVec.ofNat 32 d.size) ∧
                bioReadWord32 cid (stepCore cid core₀ shared₀ (envs t)).2.1
                  (core₀.pc + BitVec.ofNat 32 d.size + 2#32) =
                  bioReadWord32 cid shared₀ (core₀.pc + BitVec.ofNat 32 d.size + 2#32) ∧
                bioReadWord32 cid (stepCore cid core₀ shared₀ (envs t)).2.1
                  (core₀.pc + BitVec.ofNat 32 d.size + 4#32) =
                  bioReadWord32 cid shared₀ (core₀.pc + BitVec.ofNat 32 d.size + 4#32) := by
              have hnext2 : core₀.pc + BitVec.ofNat 32 d.size + 2#32 =
                  baseAddr + BitVec.ofNat 32 (core₀.pc.toNat - baseAddr.toNat + d.size + 2) :=
                BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
              have hnext4 : core₀.pc + BitVec.ofNat 32 d.size + 4#32 =
                  baseAddr + BitVec.ofNat 32 (core₀.pc.toNat - baseAddr.toNat + d.size + 4) :=
                BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
              rw [hnext2, hnext4, hnextEq]
              exact ⟨readWord32_preserved_in_img_margin hfltS hbal4 hbound hflat8 hdisj8 hoffS
                  (by omega),
                readWord32_preserved_in_img_margin hfltS hbal4 hbound hflat8 hdisj8 hoffS
                  (by omega),
                readWord32_preserved_in_img_margin hfltS hbal4 hbound hflat8 hdisj8 hoffS
                  (by omega)⟩
            cases k <;> (dsimp only at hshEq ⊢; rwa [← hshEq])
        · dsimp only
          rw [hrel₀.notTrapped, hrel₀.noPending, hpcAnd, hdec]
          simp only [Bool.false_eq_true, ↓reduceIte]
          intro k rs1 rs2 imm64 hop _
          have htgtEven : ((core₀.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).getLsbD 0 =
              false := by simp
          refine ⟨?_, fun _ => ?_⟩
          · by_cases hInTgt :
                baseAddr.toNat ≤ ((core₀.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat ∧
                ((core₀.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat ≤
                  baseAddr.toNat + img.size
            · have htMod2 :
                  ((core₀.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat % 2 = 0 := by
                rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at htgtEven; omega
              have htEq : (core₀.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32 =
                  baseAddr + BitVec.ofNat 32
                    (((core₀.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat -
                      baseAddr.toNat) :=
                BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
              rw [htEq]; exact (hnqrIn _ (by omega) (by omega)).1
            · let pOff := core₀.pc.toNat - baseAddr.toNat
              have hpcOff : core₀.pc = baseAddr + BitVec.ofNat 32 pOff :=
                BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
              have hdecOff : bioDecode (bioFetchHalf cid shared₀ (baseAddr + BitVec.ofNat 32 pOff))
                  (bioFetchWord32 cid shared₀ (baseAddr + BitVec.ofNat 32 pOff)) = some d := by
                rw [← hpcOff]; exact hdec
              have hbrSafe := hnqrOut pOff d k rs1 rs2 imm64 (by have := hin.2.2; omega)
                (by omega) hdecOff hop (by rw [← hpcOff]; exact hInTgt)
              rw [← hpcOff] at hbrSafe; exact hbrSafe.1
          · rw [hnextEq]; exact (hnqrIn _ hnextOff.1 hnextOff.2).2
      obtain ⟨k1, tRd, tWb, q1, hk1, htLo, htMid, htHi, hrun1, hbdry1⟩ :=
        qPicoRv32_refines_stepCore_stream cid q₀ core₀ shared₀ envs readys t0 hlive hbdry₀ hpreS
      let e1 : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      have hsim1 := stepCore_simulates_byteStep1_full (env := e1) hrel₀ hin hstep
        (by rw [hdec]; exact hbio)
      have hrun1_e : runPicoCoreStream cid q₀ shared₀ envs readys t0 k1 =
          (q1, (stepCore cid core₀ shared₀ e1).2.1) := hrun1
      have hbdry1_e : CoreBoundaryRel cid q1 (stepCore cid core₀ shared₀ e1).1
          (stepCore cid core₀ shared₀ e1).2.1 := hbdry1
      rcases hstep_res : stepCore cid core₀ shared₀ e1 with ⟨c1, sh1, st1⟩
      rw [hstep_res] at hrun1_e hbdry1_e
      dsimp only at hrun1_e hbdry1_e hsim1; rw [hstep_res] at hsim1
      rcases hsim1 with ⟨hst1, hgm, hem, hfif, hgp, hevb, hfev, hflt, hirq, him, hoff1,
        ks1, hdom1, hrel1, hmid1⟩
      subst hst1
      have hsafe1 : BioImageStreamSafe cid sh1 img baseAddr ks1.data.dmem := by
        refine ⟨hpure, hbal4, hbound, fun off ho => hflt.symm ▸ hflat8 off ho,
          fun a ha => hdisj8 a ((hdom1 a).mp ha), ?_, ?_⟩
        · intro off hoffLe hoffEv
          have hw0 := readWord32_preserved_in_img_margin hflt hbal4 hbound hflat8 hdisj8 hoff1
            (off := off) (by omega)
          have ha2 : baseAddr + BitVec.ofNat 32 off + 2#32 = baseAddr + BitVec.ofNat 32 (off + 2) :=
            BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          have ha4 : baseAddr + BitVec.ofNat 32 off + 4#32 = baseAddr + BitVec.ofNat 32 (off + 4) :=
            BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          have hmeq : InstrMemEqAt cid shared₀ sh1 (baseAddr + BitVec.ofNat 32 off) :=
            ⟨hw0,
             by rw [ha2]; exact readWord32_preserved_in_img_margin hflt hbal4 hbound hflat8 hdisj8
                  hoff1 (off := off + 2) (by omega),
             by rw [ha4]; exact readWord32_preserved_in_img_margin hflt hbal4 hbound hflat8 hdisj8
                  hoff1 (off := off + 4) (by omega)⟩
          exact ⟨by dsimp only [NoQuantaRdAt]; rw [picoLatchedWord_eq_of_mem hmeq]
                    exact (hnqrIn off hoffLe hoffEv).1,
                 by rw [hw0]; exact (hnqrIn off hoffLe hoffEv).2⟩
        · intro off d' k' rs1' rs2' imm64' hoffLt hoffEv hdec1 hop' tgt htgtOut
          have hw0 := readWord32_preserved_in_img_margin hflt hbal4 hbound hflat8 hdisj8 hoff1
            (off := off) (by omega)
          have hw2 := readWord32_preserved_in_img_margin hflt hbal4 hbound hflat8 hdisj8 hoff1
            (off := off + 2) (by omega)
          have hadd2 : baseAddr + BitVec.ofNat 32 off + 2#32 =
              baseAddr + BitVec.ofNat 32 (off + 2) :=
            BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          rw [show bioFetchHalf cid sh1 (baseAddr + BitVec.ofNat 32 off) =
                bioFetchHalf cid shared₀ (baseAddr + BitVec.ofNat 32 off) by
                unfold bioFetchHalf bioReadHalf; rw [hw0],
              show bioFetchWord32 cid sh1 (baseAddr + BitVec.ofNat 32 off) =
                bioFetchWord32 cid shared₀ (baseAddr + BitVec.ofNat 32 off) by
                unfold bioFetchWord32 bioReadHalf; rw [hw0, hadd2, hw2]] at hdec1
          obtain ⟨hnqr0, hd0, hd2, hd4⟩ :=
            hnqrOut off d' k' rs1' rs2' imm64' hoffLt hoffEv hdec1 hop' htgtOut
          have hmeqTgt : InstrMemEqAt cid shared₀ sh1 tgt :=
            ⟨bioReadWord32_preserved_of_offDmem hflt hoff1 hd0,
             bioReadWord32_preserved_of_offDmem hflt hoff1 hd2,
             bioReadWord32_preserved_of_offDmem hflt hoff1 hd4⟩
          have hdisjLift : ∀ a, BioWordDisjointFromDmem shared₀.filter ks.data.dmem a →
              BioWordDisjointFromDmem sh1.filter ks1.data.dmem a := fun a hd => by
            unfold BioWordDisjointFromDmem at hd ⊢; rw [hflt]
            cases hrt : routeAddr shared₀.filter a <;> rw [hrt] at hd <;>
              first | trivial | exact fun k hk hm => hd k hk ((hdom1 _).mp hm)
          exact ⟨by dsimp only [NoQuantaRdAt]; rw [picoLatchedWord_eq_of_mem hmeqTgt]; exact hnqr0,
            hdisjLift _ hd0, hdisjLift _ hd2, hdisjLift _ hd4⟩
      obtain ⟨K2, n2, restEnvs, q2, core', shared', ks', hK2, hlen2, halign2, hbio2, hrun2,
        hbdry2, hrel2, hra2, hP2, hdom2, hoff2, hgm2, hem2, hfif2, hgp2, hevb2, hfev2, hflt2,
        hirq2, him2⟩ := ih ks1 hmid1 (t0 + k1) hbdry1_e hrel1 hsafe1
      refine ⟨k1 + K2, n2 + 1, e1 :: restEnvs, q2, core', shared', ks', by omega,
        by simp [hlen2], ?_, ?_, ?_, hbdry2, hrel2, hra2, hP2,
        fun a => (hdom2 a).trans (hdom1 a), ?_,
        hgm2.trans hgm, hem2.trans hem, hfif2.trans hfif, hgp2.trans hgp,
        hevb2.trans hevb, hfev2.trans hfev, hflt2.trans hflt, hirq2.trans hirq,
        fun c' hne => (him2 c' hne).trans (him c' hne)⟩
      · refine ⟨k1, tRd, tWb, hk1, by omega, htLo, htMid, htHi, rfl, ?_⟩
        simpa [Nat.add_sub_cancel_left] using halign2
      · dsimp only [bioCoreSteps]; rw [hstep_res]; exact hbio2
      · rw [runPicoCoreStream_add, hrun1_e]; exact hrun2
      · exact ⟨fun a hnd hfa =>
            (hoff2.1 a (fun h => hnd ((hdom1 a).mp h)) (hflt ▸ hfa)).trans (hoff1.1 a hnd hfa),
          fun w hnd =>
            (hoff2.2.1 w (fun k hk h => hnd k hk ((hdom1 _).mp h))).trans (hoff1.2.1 w hnd),
          fun w hnd =>
            (hoff2.2.2 w (fun k hk h => hnd k hk ((hdom1 _).mp h))).trans (hoff1.2.2 w hnd)⟩
    · have hmid : midP ks := by
        unfold byteStep1 stepB at hstep
        simp only [hin, ↓reduceIte, Kraken.Effects.All] at hstep
        exact hstep
      exact ih ks hmid t0 hbdry₀ hrel₀ hsafe₀

/-! ## 4. Constructive Non-Vacuity Witnesses (`R122 P1` & `R122 P2`) -/

/-- **Constructive Local-RAM Load Wait-Cycle Non-Vacuity Witness
(`coreSlice_ldmem_refines_stream_nonvacuous`, closing R122 P2):**
For ANY core `cid` and ANY symbolic `(stale, loadVal : BitVec 32)` (including `stale ≠ loadVal`),
instantiates `coreSlice_imem_refines_stepPicoCore_stream` across a 2-cycle local-RAM `LW`
(`cpuStateLdmem` `mem_ready = 0` wait cycle with stale `ram.q = stale` followed by `mem_ready = 1`
commit cycle latching `ram.q = loadVal`), recovering exact bit-for-bit `s2.coreSt = q2`,
`s2.coreSt.core.exec.cpu_state = cpuStateFetch`, and `s2.coreSt.core.exec.reg_out = loadVal`! -/
theorem coreSlice_ldmem_refines_stream_nonvacuous (cid : CoreId) (stale loadVal : BitVec 32) :
    ∃ (s0 : CoreSliceLocalState) (sh0 : BioSharedState) (pins : Nat → CoreSliceHostPins),
      s0.coreSt.core.exec.cpu_state = cpuStateLdmem ∧
      sliceLocalMemReady s0 = false ∧ s0.ram.q = stale ∧ bioReadWord32 cid sh0 0x100#32 = loadVal ∧
      let (s2, sh2) := runCoreSliceClosedLoop cid s0 sh0 pins 0 2
      let (q2, shP) := runPicoCoreStream cid s0.coreSt sh0
        (sliceEnvsStream cid s0 sh0 pins 0) (sliceReadysStream cid s0 sh0 pins 0) 0 2
      s2.coreSt = q2 ∧ sh2 = shP ∧
      s2.coreSt.core.exec.cpu_state = cpuStateFetch ∧ s2.coreSt.core.exec.reg_out = loadVal := by
  let imem0 : WordMem 10 := ({} : WordMem 10).writeWord 64#10 loadVal
  let sh0 : BioSharedState := { ({} : BioSharedState) with
    imems := ({} : BioSharedState).imems.set cid imem0 }
  let m0 : PicoMemState := { PicoMemState.ofQ (QType.default PicoMemState.qtype) with
    mem_valid := 1#1, mem_addr_hi := 64#30, mem_state := 1#2, mem_do_rdata := 1#1 }
  let ex0 : PicoExecState := { PicoExecState.ofQ (QType.default PicoExecState.qtype) with
    reg_op1 := 0x100#32, pcpi_timeout_counter := 0xf#4, cpu_state := cpuStateLdmem
    latched_store := 1#1, latched_is_lu := 1#1, latched_rd := 1#5 }
  let q0 : PicoRv32State :=
    { core := { mem := m0, dec := PicoDecState.ofQ (QType.default PicoDecState.qtype), exec := ex0 }
    , cpuregs := { regs := QVec.replicate 15 0#32, gpio_mask := 0xffffffff#32, event_mask := 0#32 }
    , pcpi_mul := PicoFastMulState.ofQ (QType.default PicoFastMulState.qtype) }
  let q1 : PicoRv32State := { q0 with core := { q0.core with
    mem := { m0 with last_mem_valid := 1#1 },
    exec := { ex0 with reg_out := loadVal, pcpi_timeout_counter := 0xf#4 } } }
  let s0 : CoreSliceLocalState :=
    { coreSt := q0
    , pcSt := { PerCoreGlueState.ofQ (QType.default PerCoreGlueState.qtype) with en_sync := 1#1 }
    , imemSt := { undft_q := 0#32 }
    , ram := { mem := fun idx => (sh0.imems.get cid).readWord idx, q := stale } }
  let pins : Nat → CoreSliceHostPins := fun _ => {}
  have hread100 : bioReadWord32 cid sh0 0x100#32 = loadVal := by
    unfold bioReadWord32 routeAddr; dsimp only [sh0, imem0]
    rw [show ((0x100#32 &&& ~~~3#32).extractLsb' 28 4 == 0#4) = true from rfl]
    simp only [↓reduceIte]; rw [Vec4.get_set_same,
      show (0x100#32 &&& ~~~3#32).extractLsb' 2 10 = 64#10 from rfl,
      WordMem.readWord_writeWord_same]
  have haddr100 : ((m0.mem_addr_hi ++ 0#2).cast (by decide) : BitVec 32) = 0x100#32 := by
    dsimp only [m0]; decide
  have hloc0 : CoreSliceLocalCycleOk cid s0 sh0 :=
    ⟨rfl, rfl, Or.inr ⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩⟩
  have hLocalLa : (stepCoreSliceClosedLoop cid s0 sh0 (pins 0)).2.2.coreOut.mem_la_addr.extractLsb'
      28 4 = 0#4 := by
    dsimp only [stepCoreSliceClosedLoop]; rw [stepCoreSliceFn_eq_eval]
    dsimp only [stepCoreSliceEval, mkCoreSliceLocalIn, s0, q0, m0, ex0, picoRv32EvalStep,
      wbCombEval, memCombEval, PicoMemState.ofQ, PicoMemState.qtype, PicoExecState.ofQ,
      PicoExecState.qtype, PicoDecState.ofQ, PicoDecState.qtype, PerCoreGlueState.ofQ,
      PerCoreGlueState.qtype, QType.default, QType.defaultStruct]
    simp only [QuartzSimp.bv1_zero_ne_zero, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact (by decide :
      ((BitVec.extractLsb' 2 30 256#32 ++ 0#2).cast (by decide) : BitVec 32).extractLsb' 28 4 =
        0#4)
  have htwo := coreSlice_local_imem_two_cycle_ready cid s0 sh0 (pins 0) rfl rfl (Or.inl rfl)
    rfl rfl hLocalLa
  have hrel1 := coreSlice_step_rel_stepPicoCore cid s0 q0 sh0 (pins 0) (Or.inl rfl)
    hloc0.1 hloc0.2.1 hloc0.2.2
  have hrecon32 : BitVec.ofNat 16 (loadVal.toNat >>> 16) ++
      (BitVec.ofNat 8 (loadVal.toNat >>> 8) ++ loadVal.setWidth 8) = loadVal := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h8 : i < 8
    · simp only [BitVec.getLsbD_append, show i < 16 by omega, h8, ↓reduceIte,
        BitVec.getLsbD_setWidth, decide_true, Bool.true_and]
    · by_cases h16 : i < 16
      · simp only [BitVec.getLsbD_append, h16, h8, ↓reduceIte, BitVec.getLsbD_ofNat,
          show i - 8 < 8 by omega, decide_true, Bool.true_and, Nat.testBit_shiftRight,
          show 8 + (i - 8) = i by omega]; rfl
      · simp only [BitVec.getLsbD_append, h16, ↓reduceIte, BitVec.getLsbD_ofNat,
          show i - 16 < 16 by omega, decide_true, Bool.true_and, Nat.testBit_shiftRight,
          show 16 + (i - 16) = i by omega]; rfl
  have hq1Eval :
      stepPicoCore cid q0 sh0 (sliceEnvOf s0.pcSt) (sliceLocalMemReady s0) = (q1, sh0) := by
    rw [stepPicoCore_eq_eval]; dsimp only [mkPicoCoreIn, sliceEnvOf, sliceLocalMemReady, s0]
    rw [haddr100, hread100]
    dsimp only [picoRv32EvalStep, wbCombEval, memCombEval, instrTrapEval, picoAluEval,
      picoRegsBioEvalNext, picoRegsBioEvalOut, picoFastMulEvalNext, picoFastMulEvalOut,
      stepCpuFsmEval, fsmFetchEval, fsmLdRs1Eval, fsmExecMemEval, stepDecodeEval, stepMemIfEval,
      expandRvcMemEval, hwCoreStall, applyHwOutToShared, applyHwWriteOutputsFromCore,
      popMaskedFifos, q0, q1, m0, ex0, PicoMemState.ofQ, PicoMemState.qtype, PicoDecState.ofQ,
      PicoDecState.qtype, PicoClassFlags.ofQ, PicoClassFlags.qtype, PicoInstrFlow.ofQ,
      PicoInstrFlow.qtype, PicoInstrMem.ofQ, PicoInstrMem.qtype, PicoInstrAluImm.ofQ,
      PicoInstrAluImm.qtype, PicoInstrAluReg.ofQ, PicoInstrAluReg.qtype, PicoExecState.ofQ,
      PicoExecState.qtype, PicoFastMulState.ofQ, PicoFastMulState.qtype, PerCoreGlueState.ofQ,
      PerCoreGlueState.qtype, QType.default, QType.defaultStruct, cpuStateLdmem, cpuStateFetch,
      cpuStateLdRs1, cpuStateExec, cpuStateStmem, cpuStateTrap]
    simp [BitVec.extractLsb', BitVec.cast_eq, hrecon32]
  rcases hs1 : stepCoreSliceClosedLoop cid s0 sh0 (pins 0) with ⟨s1, sh1, out1⟩
  rw [hs1] at htwo hrel1; dsimp only at htwo hrel1; rw [hq1Eval] at hrel1; dsimp only at hrel1
  rcases hrel1 with ⟨hrel1Q, rfl⟩
  have hm1Eq : s1.coreSt.core.mem = { m0 with last_mem_valid := 1#1 } := by
    rcases hrel1Q with h | ⟨_, _, _, h⟩
    · rw [h]
    · exact (congrArg (fun x => x.core.mem) h).symm
  have hram1 : s1.ram.q = loadVal := by
    rw [htwo.2.2.2.2.1]; dsimp only [s0, sh0, imem0]
    rw [Vec4.get_set_same, show q0.core.mem.mem_addr_hi.extractLsb' 0 10 = 64#10 from rfl,
      WordMem.readWord_writeWord_same]
  have hLocal : ∀ j < 2,
      let (sj, shj) := runCoreSliceClosedLoop cid s0 sh0 pins 0 j
      CoreSliceLocalCycleOk cid sj shj := by
    intro j hj; have h01 : j = 0 ∨ j = 1 := by omega
    rcases h01 with rfl | rfl
    · exact hloc0
    · dsimp only [runCoreSliceClosedLoop]; rw [hs1]; refine ⟨htwo.1, htwo.2.1, Or.inl ?_⟩
      rw [hram1, hm1Eq]; dsimp only; rw [haddr100]; exact hread100.symm
  have href := coreSlice_imem_refines_stepPicoCore_stream cid s0 sh0 pins 0 2 hLocal
  have hq2Eval : let (q2, _) := stepPicoCore cid q1 sh0 (sliceEnvOf s1.pcSt) true
      q2.core.exec.cpu_state = cpuStateFetch ∧ q2.core.exec.reg_out = loadVal := by
    dsimp only; rw [stepPicoCore_eq_eval]; dsimp only [mkPicoCoreIn, sliceEnvOf, q1]
    rw [haddr100, hread100]
    dsimp only [picoRv32EvalStep, wbCombEval, memCombEval, instrTrapEval, picoAluEval,
      picoRegsBioEvalNext, picoRegsBioEvalOut, picoFastMulEvalNext, picoFastMulEvalOut,
      stepCpuFsmEval, fsmFetchEval, fsmLdRs1Eval, fsmExecMemEval, stepDecodeEval, stepMemIfEval,
      expandRvcMemEval, hwCoreStall, applyHwOutToShared, applyHwWriteOutputsFromCore,
      popMaskedFifos, q0, m0, ex0, PicoMemState.ofQ, PicoMemState.qtype, PicoDecState.ofQ,
      PicoDecState.qtype, PicoExecState.ofQ, PicoExecState.qtype, PicoFastMulState.ofQ,
      PicoFastMulState.qtype, QType.default, QType.defaultStruct, cpuStateLdmem, cpuStateFetch,
      cpuStateLdRs1, cpuStateExec, cpuStateStmem, cpuStateTrap]
    simp [BitVec.extractLsb', BitVec.cast_eq, hrecon32]
  have hrdy1 : sliceReadysStream cid s0 sh0 pins 0 1 = true := by
    unfold sliceReadysStream; rw [show (1 - 0 : Nat) = 1 from rfl]
    dsimp only [runCoreSliceClosedLoop]; rw [hs1]; exact htwo.2.2.2.2.2 (by rw [hm1Eq])
  have hrun2 : runPicoCoreStream cid s0.coreSt sh0 (sliceEnvsStream cid s0 sh0 pins 0)
      (sliceReadysStream cid s0 sh0 pins 0) 0 2 =
      stepPicoCore cid q1 sh0 (sliceEnvOf s1.pcSt) true := by
    dsimp only [runPicoCoreStream, s0]
    rw [show sliceEnvsStream cid s0 sh0 pins 0 0 = sliceEnvOf s0.pcSt from rfl,
        show sliceReadysStream cid s0 sh0 pins 0 0 = sliceLocalMemReady s0 from rfl,
        hq1Eval, hrdy1, show sliceEnvsStream cid s0 sh0 pins 0 1 = sliceEnvOf s1.pcSt by
          unfold sliceEnvsStream; rw [show (1 - 0 : Nat) = 1 from rfl]
          dsimp only [runCoreSliceClosedLoop]; rw [hs1]]
  refine ⟨s0, sh0, pins, rfl, rfl, rfl, hread100, ?_⟩
  dsimp only at href ⊢; rw [hrun2] at href ⊢
  rcases hq2 : stepPicoCore cid q1 sh0 (sliceEnvOf s1.pcSt) true with ⟨q2, shP⟩
  rw [hq2] at href hq2Eval; dsimp only at href hq2Eval ⊢
  have hqEq : (runCoreSliceClosedLoop cid s0 sh0 pins 0 2).1.coreSt = q2 :=
    href.2.2 (by rw [hq2Eval.1]; decide)
  exact ⟨hqEq, href.2.1, by rw [hqEq]; exact hq2Eval.1, by rw [hqEq]; exact hq2Eval.2⟩

private theorem toBytes4_getElem (v : BitVec 32) (k : Nat) (hk : k < 4) :
    ((Int.toBytes 4 v.toInt)[k]'(by rw [Int.toBytes_length]; exact hk)).toBitVec =
      v.extractLsb' (8 * k) 8 := by
  have hv := v.isLt
  have hi : v.toInt = if v.toNat < 2 ^ 31 then (v.toNat : Int) else (v.toNat : Int) - 2 ^ 32 := by
    rw [BitVec.toInt]; split <;> omega
  have hu : ∀ z : Int, ((z.take 8).toNat.toUInt8).toBitVec.toNat = (z % 256).toNat := fun z => by
    change ((z % 256).toNat % 256) = (z % 256).toNat; omega
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;>
    (apply BitVec.eq_of_toNat_eq; simp only [Int.toBytes, List.getElem_cons_zero,
      List.getElem_cons_succ, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      hu, hi]; split <;> omega)

/-- **Constructive Non-Vacuity Witness for `kraken_eventually_refines_qPicoRv32_stream`
(`kraken_eventually_refines_qPicoRv32_stream_nonvacuous`, closing R122 P1):**
Instantiates `kraken_eventually_refines_qPicoRv32_stream` on `bioBridgeDemoImg`
(`mul a2, a0, a1; addi a2, a2, 7; sw a2, 0(a3)` at `0#32`) with a **live local-RAM data word**
`dmem₀ = [0x100..0x103]` (the exact configuration that was vacuous under old `hNoStoreOutside`),
arbitrary symbolic `(a, b, initWord : BitVec 32)`, arbitrary varying `envs : Nat → BioCoreEnv`,
and arbitrary `BusLive readys`! -/
theorem kraken_eventually_refines_qPicoRv32_stream_nonvacuous
    (cid : CoreId) (a b initWord : BitVec 32)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat) (hlive : BusLive readys) :
    ∃ (q₀ : PicoRv32State) (core₀ : BioCoreState) (shared₀ : BioSharedState)
      (K n : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State)
      (core' : BioCoreState) (shared' : BioSharedState),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t0 K stepEnvs ∧
      bioCoreSteps cid core₀ shared₀ stepEnvs = (core', shared') ∧
      runPicoCoreStream cid q₀ shared₀ envs readys t0 K = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' ∧
      core'.pc = 12#32 ∧ core'.regs.get .a2 = a * b + 7#32 ∧
      bioReadWord32 cid shared' 0x100#32 = a * b + 7#32 ∧
      bioReadWord32 cid shared' 0x104#32 = 0#32 ∧
      shared'.fifos = shared₀.fifos ∧ shared'.gpio = shared₀.gpio ∧
      shared'.eventBits = shared₀.eventBits := by
  let w0 := bioBridgeDemoWords[0]'(by decide); let w1 := bioBridgeDemoWords[1]'(by decide)
  let w2 := bioBridgeDemoWords[2]'(by decide)
  let imem₀ : WordMem 10 := ((((({} : WordMem 10).writeWord 0#10 w0).writeWord 1#10 w1).writeWord
    2#10 w2).writeWord 64#10 initWord)
  let shared₀ : BioSharedState := { ({} : BioSharedState) with
    imems := ({} : BioSharedState).imems.set cid imem₀ }
  let core₀ : BioCoreState := { BioCoreState.reset ({} : BioCoreState) with
    regs := { ({} : BioRegs) with X2 := 0#32, X10 := a, X11 := b, X13 := 0x100#32 } }
  let q₀ : PicoRv32State :=
    { core := { mem := PicoMemState.ofQ (QType.default PicoMemState.qtype)
              , dec := PicoDecState.ofQ (QType.default PicoDecState.qtype)
              , exec := { PicoExecState.ofQ (QType.default PicoExecState.qtype) with
                  cpu_state := cpuStateFetch, pcpi_timeout_counter := 0xf#4 } }
    , cpuregs := { regs := writeReg (writeReg (writeReg (QVec.replicate 15 0#32) 10#4 a)
                     11#4 b) 13#4 0x100#32
                 , gpio_mask := 0xffffffff#32, event_mask := 0#32 }
    , pcpi_mul := PicoFastMulState.ofQ (QType.default PicoFastMulState.qtype) }
  let dmem₀ : Mem 32 := (Int.toBytes 4 initWord.toInt).At 0x100#32
  let ks₀ : Kraken.RISCV.MachineState 32 :=
    ⟨{ regs := core₀.regs.toRegFile, dmem := dmem₀, csrs := {} }, Int64.ofNat 0⟩
  have hregs0 : absBioRegs q₀.cpuregs.regs = core₀.regs := by
    have h0 : absBioRegs (QVec.replicate 15 0#32) = { ({} : BioRegs) with X2 := 0#32 } := by
      dsimp only [absBioRegs]; congr 1 <;> decide
    dsimp only [q₀, core₀]
    rw [show (13#4 : BitVec 4) = Reg.x13.toBitVec5.extractLsb' 0 4 from rfl,
      absBioRegs_writeReg _ .x13 (by decide),
      show (11#4 : BitVec 4) = Reg.x11.toBitVec5.extractLsb' 0 4 from rfl,
      absBioRegs_writeReg _ .x11 (by decide),
      show (10#4 : BitVec 4) = Reg.x10.toBitVec5.extractLsb' 0 4 from rfl,
      absBioRegs_writeReg _ .x10 (by decide), h0]; rfl
  have hbdry₀ : CoreBoundaryRel cid q₀ core₀ shared₀ :=
    .clean rfl rfl (.fetchWait ⟨hregs0, rfl, rfl, rfl, rfl, rfl, (by dsimp only [q₀]; decide), rfl⟩
      rfl rfl rfl (by dsimp only [q₀, core₀]; decide)
      (.idle rfl rfl rfl rfl rfl rfl rfl ⟨Or.inl rfl, fun h => by dsimp only [core₀] at h; cases h⟩)
      ⟨by dsimp only [q₀]; decide, by dsimp only [q₀]; decide⟩)
  have hrw : ∀ idx : BitVec 10, (shared₀.imems.get cid).readWord idx =
      if idx = 64#10 then initWord else if idx = 2#10 then w2
      else if idx = 1#10 then w1 else if idx = 0#10 then w0 else 0#32 := by
    intro idx; dsimp only [shared₀, imem₀]; rw [Vec4.get_set_same]
    by_cases h64 : idx = 64#10; · subst h64; simp [WordMem.readWord_writeWord_same]
    rw [WordMem.readWord_writeWord_ne _ (Ne.symm h64)]; simp only [h64, ↓reduceIte]
    by_cases h2 : idx = 2#10; · subst h2; simp [WordMem.readWord_writeWord_same]
    rw [WordMem.readWord_writeWord_ne _ (Ne.symm h2)]; simp only [h2, ↓reduceIte]
    by_cases h1 : idx = 1#10; · subst h1; simp [WordMem.readWord_writeWord_same]
    rw [WordMem.readWord_writeWord_ne _ (Ne.symm h1)]; simp only [h1, ↓reduceIte]
    by_cases h0 : idx = 0#10; · subst h0; simp [WordMem.readWord_writeWord_same]
    rw [WordMem.readWord_writeWord_ne _ (Ne.symm h0)]; simp [h0]; rfl
  have hread : ∀ addr : BitVec 32, addr.toNat < 20 → bioReadWord32 cid shared₀ addr =
      if addr.extractLsb' 2 10 = 2#10 then w2 else if addr.extractLsb' 2 10 = 1#10 then w1
      else if addr.extractLsb' 2 10 = 0#10 then w0 else 0#32 := by
    intro addr ha
    have hrt : routeAddr shared₀.filter addr = .localRam (addr.extractLsb' 2 10) := by
      unfold routeAddr; dsimp only
      have htop : (addr &&& ~~~3#32).extractLsb' 28 4 = 0#4 := BitVec.eq_of_toNat_eq (by
        simp only [BitVec.extractLsb'_toNat, show (0#4 : BitVec 4).toNat = 0 from rfl,
          Nat.shiftRight_eq_div_pow, bv32_and_not3_toNat, show (2 ^ 28 : Nat) = 268435456 from rfl,
          show (2 ^ 4 : Nat) = 16 from rfl]; omega)
      rw [htop]; simp only [beq_self_eq_true, ↓reduceIte]
      congr 1; exact aligned_extractLsb'_hi addr (s := 2) (len := 10) (by omega) (by omega)
    have hne64 : addr.extractLsb' 2 10 ≠ 64#10 := fun h => by
      have := congrArg BitVec.toNat h
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, show (2 ^ 2 : Nat) = 4
        from rfl, show (2 ^ 10 : Nat) = 1024 from rfl, show (64#10 : BitVec 10).toNat = 64
        from rfl] at this; omega
    unfold bioReadWord32; rw [hrt]; dsimp only; rw [hrw]; simp only [hne64, ↓reduceIte]
  have hcode : bioCodeMatchesImage cid shared₀ bioBridgeDemoImg 0#32 := by
    refine ⟨by decide, fun off ho => Or.inl (by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; change off < 12 at ho; omega),
      fun off ho => ?_⟩
    change off < 12 at ho
    have hc : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 ∨ off = 4 ∨ off = 5 ∨ off = 6 ∨
        off = 7 ∨ off = 8 ∨ off = 9 ∨ off = 10 ∨ off = 11 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (unfold bioReadByte; rw [hread _ (by decide)]; decide)
  have hrel₀ : BioKrakenRel cid bioBridgeDemoImg 0#32 core₀ shared₀ ks₀ := by
    refine ⟨rfl, rfl, (by dsimp only [core₀]; decide), rfl,
      fun _ hr => BioRegs.toRegFile_get_lt16 core₀.regs hr, ?_, ?_, hcode, ?_⟩
    · intro addr byte hg
      rw [Std.ExtHashMap.get?_eq_getElem?,
          get?_At _ 0x100#32 addr (by rw [Int.toBytes_length]; decide)] at hg
      have hlt4 : (addr - 0x100#32).toNat < 4 := by
        by_cases h : (addr - 0x100#32).toNat < 4; · exact h
        · rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega)] at hg; cases hg
      rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hlt4)] at hg
      simp only [Option.some.injEq] at hg; subst hg; rw [toBytes4_getElem initWord _ hlt4]
      have h0 : addr = 0x100#32 + (addr - 0x100#32) := by
        rw [BitVec.add_comm, BitVec.sub_add_cancel]
      have hc : (addr - 0x100#32).toNat = 0 ∨ (addr - 0x100#32).toNat = 1 ∨
          (addr - 0x100#32).toNat = 2 ∨ (addr - 0x100#32).toNat = 3 := by omega
      have ha4 : addr = 0x100#32 ∨ addr = 0x101#32 ∨ addr = 0x102#32 ∨ addr = 0x103#32 := by
        rcases hc with h | h | h | h
        · exact Or.inl (by rw [h0, BitVec.eq_of_toNat_eq (y := 0#32) h]; rfl)
        · exact Or.inr (Or.inl (by rw [h0, BitVec.eq_of_toNat_eq (y := 1#32) h]; rfl))
        · exact Or.inr (Or.inr (Or.inl (by rw [h0, BitVec.eq_of_toNat_eq (y := 2#32) h]; rfl)))
        · exact Or.inr (Or.inr (Or.inr (by rw [h0, BitVec.eq_of_toNat_eq (y := 3#32) h]; rfl)))
      rcases ha4 with rfl | rfl | rfl | rfl <;>
        (unfold bioReadByte bioReadWord32 routeAddr; dsimp only
         rw [show ((_ &&& ~~~3#32).extractLsb' 28 4 == 0#4) = true by decide,
             show ((_ &&& ~~~3#32).extractLsb' 2 10) = 64#10 by decide]
         simp only [↓reduceIte, hrw]; rfl)
    · intro addr ha; rw [mem_At_iff, Int.toBytes_length] at ha; rcases ha with ⟨j, hj, rfl⟩
      left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · intro addr ha; rw [mem_At_iff, Int.toBytes_length] at ha; rcases ha with ⟨j, hj, rfl⟩
      change ¬(0 ≤ _ ∧ _ < 0 + 12); simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsafe₀ : BioImageStreamSafe cid shared₀ bioBridgeDemoImg 0#32 dmem₀ := by
    refine ⟨?_, rfl, by decide, fun off ho => Or.inl (by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; change off < 12 + 8 at ho; omega),
      fun addr ha => (by
        rw [mem_At_iff, Int.toBytes_length] at ha; rcases ha with ⟨j, hj, rfl⟩
        change ¬(0 ≤ _ ∧ _ < 0 + 12 + 8); simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
      ?_, ?_⟩
    · intro pc heven hin; dsimp only; intro _
      have hlt : pc.toNat < 12 := by
        have h := hin.2.2; change (pc.setWidth 64).toNat < 0 + 12 at h
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := pc.isLt; omega)] at h; omega
      have hm2 : pc.toNat % 2 = 0 := by
        rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at heven; omega
      have hc : pc.toNat = 0 ∨ pc.toNat = 2 ∨ pc.toNat = 4 ∨
          pc.toNat = 6 ∨ pc.toNat = 8 ∨ pc.toNat = 10 := by omega
      rcases hc with h | h | h | h | h | h <;>
        (rw [h, show ∀ n, n - (0#32).toNat = n from Nat.sub_zero];
         first | (rw [ite_eq_left (by decide)]; intro _ _; rfl)
               | (rw [ite_eq_right (by decide)]; intro _; rfl))
    · intro off ho _; change off ≤ 12 at ho
      have hc : off = 0 ∨ off = 2 ∨ off = 4 ∨ off = 6 ∨ off = 8 ∨ off = 10 ∨ off = 12 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (unfold NoQuantaRdAt NoQuantaRdWord picoLatchedWord bioFetchHalf bioFetchWord32 bioReadHalf
         dsimp only; repeat rw [hread _ (by decide)]
         decide)
    · intro off d k rs1 rs2 imm64 ho _ hdec hop; change off < 12 at ho
      have hc : off = 0 ∨ off = 2 ∨ off = 4 ∨ off = 6 ∨ off = 8 ∨ off = 10 := by omega
      have hchk : (match bioDecode (bioFetchHalf cid shared₀ (0#32 + BitVec.ofNat 32 off))
          (bioFetchWord32 cid shared₀ (0#32 + BitVec.ofNat 32 off)) with
        | some di => match di.instr.op with
          | .BEQ .. | .BNE .. | .BLT .. | .BGE .. | .BLTU .. | .BGEU .. => true | _ => false
        | none => false) = false := by
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (unfold bioFetchHalf bioFetchWord32 bioReadHalf; dsimp only
           repeat rw [hread _ (by decide)]
           decide)
      rw [hdec] at hchk; dsimp only at hchk; rw [hop] at hchk; cases k <;> cases hchk
  let resVal : BitVec 32 := a * b + 7#32
  let ks1 : Kraken.RISCV.MachineState 32 :=
    ⟨{ ks₀.data with regs := ks₀.data.regs.set .a2 (a * b) }, Int64.ofNat 4⟩
  let ks2 : Kraken.RISCV.MachineState 32 :=
    ⟨{ ks1.data with regs := ks1.data.regs.set .a2 resVal }, Int64.ofNat 8⟩
  let ks3 : Kraken.RISCV.MachineState 32 :=
    ⟨{ ks2.data with dmem := Mem.storeInt dmem₀ 0x100#32 4 resVal.toInt }, Int64.ofNat 12⟩
  have hload0 :
      Mem.loadInt dmem₀ 0x100#32 4 = some (Int.ofBytes (Int.toBytes 4 initWord.toInt)) := by
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
    have hg : ∀ k, k < 4 → dmem₀.get? (0x100#32 + BitVec.ofNat 32 k) =
        (Int.toBytes 4 initWord.toInt)[k]? := fun k hk =>
      get?_At_idx _ 0x100#32 k (by omega) (by rw [Int.toBytes_length]; decide)
    have hl0 := hg 0 (by omega); have hl1 := hg 1 (by omega)
    have hl2 := hg 2 (by omega); have hl3 := hg 3 (by omega); rw [BitVec.add_zero] at hl0
    have hlen : (Int.toBytes 4 initWord.toInt).length = 4 := Int.toBytes_length 4 _
    rcases hbs : Int.toBytes 4 initWord.toInt with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩ <;>
      first | (rw [hbs] at hlen; cases hlen) | skip
    rw [hbs] at hl0 hl1 hl2 hl3
    simp only [List.range, List.range.loop, List.map, List.mapM, List.mapM.loop, id_eq,
      BitVec.add_zero, hl0, hl1, hl2, hl3, List.getElem?_cons_zero, List.getElem?_cons_succ]; rfl
  have hstep0 : byteStep1 Config.rv32imc bioBridgeDemoImg 0#32 ks₀ (· = ks1) := by
    refine byteStep1_of_fetch32 (show pcInImage 0#32 12 (Int64.ofNat 0) by decide) rfl
      (show (Int64.ofNat 0).toUInt64.toNat - (0#32).toNat + 4 ≤ 12 by decide)
      (by decide : decode32 .RV32 (readU32LE bioBridgeDemoImg 0) = some ⟨.MUL .a2 .a0 .a1⟩) ?_
    unfold execDecoded; dsimp only [Instr.interp, Directive.interp, Operation.interp,
      MachineData.setReg, Kraken.Effects.All, ks₀]
    rw [BioRegs.toRegFile_get_lt16 _ (by decide), BioRegs.toRegFile_get_lt16 _ (by decide)]; rfl
  have hstep1 : byteStep1 Config.rv32imc bioBridgeDemoImg 0#32 ks1 (· = ks2) := by
    refine byteStep1_of_fetch32 (show pcInImage 0#32 12 (Int64.ofNat 4) by decide)
      (show (Int64.ofNat 4).toUInt64.toNat % 2 = 0 from rfl)
      (show (Int64.ofNat 4).toUInt64.toNat - (0#32).toNat + 4 ≤ 12 by decide)
      (by decide : decode32 .RV32 (readU32LE bioBridgeDemoImg 4) =
        some ⟨.ADDI .a2 .a2 (.int64 7)⟩) ?_
    unfold execDecoded; dsimp only [Instr.interp, Directive.interp, Operation.interp,
      MachineData.setReg, Kraken.Effects.All]; rw [RegFile.get_set_same _ (by decide) (a * b)]; rfl
  have hstep2 : byteStep1 Config.rv32imc bioBridgeDemoImg 0#32 ks2 (· = ks3) := by
    refine byteStep1_of_fetch32 (show pcInImage 0#32 12 (Int64.ofNat 8) by decide)
      (show (Int64.ofNat 8).toUInt64.toNat % 2 = 0 from rfl)
      (show (Int64.ofNat 8).toUInt64.toNat - (0#32).toNat + 4 ≤ 12 by decide)
      (by decide : decode32 .RV32 (readU32LE bioBridgeDemoImg 8) =
        some ⟨.SW .a2 { base := .a3, offset := .int64 0 }⟩) ?_
    unfold execDecoded; dsimp only [Instr.interp, Directive.interp, Operation.interp,
      MachineData.store, MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits]
    have hga3 : ks2.data.regs.get .a3 = 0x100#32 := by
      dsimp only [ks2, ks1, ks₀]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          BioRegs.toRegFile_get_lt16 _ (by decide)]; rfl
    have hme : ∀ [Kraken.Labels] (p : Std.Rco Int64),
        ({ base := Reg.a3, offset := ConstExpr.int64 0 } : MemExpr).eval ks2.data.regs p =
          0x100#32 := by
      intro _ _; unfold MemExpr.eval; dsimp only [ConstExpr.interp!]; rw [hga3]; rfl
    simp only [hme, isAligned,
      show ((0x100#32 : BitVec 32).extractLsb' 0 2 == 0#2) = true from rfl, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All, Kraken.Effects.All_require_write_access]
    change Kraken.Effects.All _ (match Mem.loadInt dmem₀ 0x100#32 4 with | some _ => _ | none => _)
    rw [hload0]; dsimp only [Kraken.Effects.All]; rfl
  have hev : Eventually (byteStep1 Config.rv32imc bioBridgeDemoImg 0#32)
      (fun ks => ks.pc = Int64.ofNat 12 ∧ ks = ks3) ks₀ :=
    .step ks₀ _ hstep0 fun _ h1 => by
      subst h1; exact .step ks1 _ hstep1 fun _ h2 => by
        subst h2; exact .step ks2 _ hstep2 fun _ h3 => by subst h3; exact .done ks3 ⟨rfl, rfl⟩
  obtain ⟨K, n, stepEnvs, q', core', shared', ks', hK, hlen, halign, hbio, hrun, hbdry',
    hrel', _, rfl, _, hoff', _, _, hfif, hgp, hevb, _, hflt, _, _⟩ :=
    kraken_eventually_refines_qPicoRv32_stream envs readys t0 hlive hbdry₀ hrel₀ hsafe₀ hev
  have hpc' : core'.pc = 12#32 := by
    have h := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) hrel'.pcEq
    rw [show (Int64.ofBitVec (core'.pc.zeroExtend 64)).toBitVec = core'.pc.zeroExtend 64 from rfl,
        BitVec.eq_of_toNat_eq (by simp :
          ((core'.pc.zeroExtend 64).setWidth 32).toNat = core'.pc.toNat)] at h; exact h.symm
  have ha2' : core'.regs.get .a2 = resVal := by
    have h := hrel'.regsEq .a2 (by decide)
    rw [RegFile.get_set_same (r := .a2) _ (by decide) resVal] at h; exact h.symm
  have hmem100 : bioReadWord32 cid shared' 0x100#32 = resVal := by
    have hbyte : ∀ k < 4, (bioReadWord32 cid shared' 0x100#32).extractLsb' (8 * k) 8 =
        resVal.extractLsb' (8 * k) 8 := fun k hk => by
      have hg : ks3.data.dmem.get? (0x100#32 + BitVec.ofNat 32 k) =
          some ((Int.toBytes 4 resVal.toInt)[k]'(by rw [Int.toBytes_length]; exact hk)) := by
        dsimp only [ks3]; rw [LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeBytes_def,
          Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
          get?_At _ 0x100#32 _ (by rw [Int.toBytes_length]; decide),
          show (0x100#32 + BitVec.ofNat 32 k - 0x100#32).toNat = k by
            rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega,
          List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hk)]; rfl
      have hrb := (hrel'.memEq _ _ hg).trans (toBytes4_getElem resVal k hk)
      have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;>
        (unfold bioReadByte bioReadWord32 routeAddr at hrb; unfold bioReadWord32 routeAddr
         rw [show ((0x100#32 + _) &&& ~~~3#32) = (0x100#32 &&& ~~~3#32) by decide] at hrb
         exact hrb)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hc : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
    rcases hc with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa [BitVec.getLsbD_extractLsb', h] using congrArg (·.getLsbD i) (hbyte 0 (by omega))
    · simpa [BitVec.getLsbD_extractLsb', show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
        using congrArg (·.getLsbD (i - 8)) (hbyte 1 (by omega))
    · simpa [BitVec.getLsbD_extractLsb', show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega]
        using congrArg (·.getLsbD (i - 16)) (hbyte 2 (by omega))
    · simpa [BitVec.getLsbD_extractLsb', show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]
        using congrArg (·.getLsbD (i - 24)) (hbyte 3 (by omega))
  have hmem104 : bioReadWord32 cid shared' 0x104#32 = 0#32 := by
    rw [bioReadWord32_preserved_of_offDmem hflt hoff' (addr := 0x104#32) (by
      unfold BioWordDisjointFromDmem routeAddr; dsimp only
      rw [show ((0x104#32 &&& ~~~3#32).extractLsb' 28 4 == 0#4) = true by decide]
      simp only [↓reduceIte]
      intro k hk hm; rw [mem_At_iff, Int.toBytes_length] at hm; rcases hm with ⟨j, hj, heq⟩
      have := congrArg BitVec.toNat heq
      rw [show 0#20 ++ (0x104#32 &&& ~~~3#32).extractLsb' 2 10 ++ 0#2 = 0x104#32 by decide] at this
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)]
    unfold bioReadWord32 routeAddr; dsimp only
    rw [show ((0x104#32 &&& ~~~3#32).extractLsb' 28 4 == 0#4) = true by decide,
        show ((0x104#32 &&& ~~~3#32).extractLsb' 2 10) = 65#10 by decide]
    simp only [↓reduceIte, hrw, show (65#10 : BitVec 10) ≠ 64#10 by decide,
      show (65#10 : BitVec 10) ≠ 2#10 by decide, show (65#10 : BitVec 10) ≠ 1#10 by decide,
      show (65#10 : BitVec 10) ≠ 0#10 by decide]
  exact ⟨q₀, core₀, shared₀, K, n, stepEnvs, q', core', shared', hK, hlen, halign, hbio, hrun,
    hbdry', hpc', ha2', hmem100, hmem104, hfif, hgp, hevb⟩

/-! ## 5. Axiom Hygiene Guards (`<= std3`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.routeAddr_agrees_evalFilter'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms routeAddr_agrees_evalFilter

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.coreSlice_imem_refines_bioCoreSteps_stream'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coreSlice_imem_refines_bioCoreSteps_stream

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.coreSlice_ldmem_refines_stream_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coreSlice_ldmem_refines_stream_nonvacuous

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.kraken_eventually_refines_qPicoRv32_stream'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kraken_eventually_refines_qPicoRv32_stream

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
