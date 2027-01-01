/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4.ProtocolSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.ByteCtStep
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem.Templates
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem.PlantardNtt
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem.CodecCbd

/-!
# Landed `Pqc/Subr/MlKem/*` Crypto Kernel & FIPS 203 Math Lifts (All 24 Binaries)
(`BioCrypto.Pqc.MlKemSplit4.SubrLift`)

Connects the 24-binary registry (`mlkem4BioImg`) directly to the landed ML-KEM subroutine
verification modules (`Pqc/Subr/MlKem/{Templates,PlantardNtt,CodecCbd}`):

1. `mlkem4Bio_split4_swarGsPl_coreIoExec_ct`: lifts `subrSplit4SwarGsPl` (`0x0064`, all 12
   `k4_split4_*` binaries) into clock-polymorphic, uniform-PC `CoreIoExec` via
   `KrakenKit.ByteCtStep.coreIoExec_ct_of_subimage`.
2. `mlkem4Bio_subr_math_bundle`: unifies `k4_4bio_shared_subimages` (`subrRow4BasemulCore`,
   `subrSplit4SwarGsPl`, `subrStoreMode`) and exact FIPS 203 `basemul_plantard_equiv_fips203`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem

@[expose] public section

/-- Map `MlKemSecLevel` to `Pqc.Subr.MlKem.MlKemParam`. -/
def MlKemSecLevel.toMlKemParam : MlKemSecLevel → MlKemParam
  | .k512 => .k512
  | .k768 => .k768
  | .k1024 => .k1024

theorem mlkem4BioImg_eq_subr_img (lvl : MlKemSecLevel) (cid : CoreId) :
    mlkem4BioImg .row4 lvl cid = k4_row4_img lvl.toMlKemParam cid ∧
    mlkem4BioImg .split4 lvl cid = k4_split4_img lvl.toMlKemParam cid := by
  cases lvl <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- **Relocated SWAR Plantard GS Kernel `CoreIoExec` CT Lift (All 12 `k4_split4_*` Binaries):**
Lifts landed `Pqc.Subr.MlKem.subrSplit4SwarGsPl_hasPubLeak` (`subrSplit4SwarGsPl` @ `0x0064`,
40B `fn_swar_gs_sp` + `fn_swar_pl`) directly into a clock-polymorphic, uniform-PC `CoreIoExec`
on core `cid` via `KrakenKit.ByteCtStep.coreIoExec_ct_of_subimage`! -/
theorem mlkem4Bio_split4_swarGsPl_coreIoExec_ct (lvl : MlKemSecLevel) (cid : CoreId)
    (hpure : BioImagePureRv32eScratch subrSplit4SwarGsPl 0x0064#32)
    (pub : ValidRa 0x0064#32 40 × BitVec 32) :
    let img := bioCryptoImageBytes (mlkem4BioImg .split4 lvl cid)
    ∃ pcs : List (BitVec 32),
      ∀ (sec : Split4GsSec) (core₀ : BioCoreState) (shared₀ : BioSharedState),
        let (ra, sp) := pub
        let (u, v, zu, bias, R, s) := sec
        let mkMs : MachineState 32 :=
          ⟨{ s with regs := ((((((s.regs.set .ra ra.1).set .sp sp).set .gp 3329#32).set
              .s0 u).set .s1 v).set .a1 0x0000FFFF#32).set .x27 zu }, pc64 0x0064#32⟩
        (isAligned .W32 (sp + 24#32) = true ∧ (s.dmem =⋆ Eq (bias.At (sp + 24#32)) ⋆ R)) →
        BioKrakenRelScratch cid img 0#32 core₀ shared₀ mkMs →
        BioLocalSramDom mkMs.data.dmem →
        ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
          (∀ clks : List (BitVec 30), clks.length = pcs.length →
            CoreIoExec cid core₀ shared₀ clks core' shared' [] pcs) ∧
          BioKrakenRelScratch cid img 0#32 core' shared' ks' ∧
          ks'.pc = pc64 (ra.1 &&& ~~~1#32) ∧
          ks'.data.regs.get .s0 = swarPlantardSpec ((u - v) + bias.toBitVec) zu ∧
          ks'.data.dmem = s.dmem := by
  intro img
  have hsub : SubImageAt img subrSplit4SwarGsPl 0#32 0x0064#32 := by
    have h := (k4_4bio_shared_subimages lvl.toMlKemParam cid).2.2.1
    rwa [← (mlkem4BioImg_eq_subr_img lvl cid).2] at h
  have hpl := subrSplit4SwarGsPl_hasPubLeak 0x0064#32 (by decide) (by decide)
  have hct : ByteIsConstantTimeAt Config.rv32imc CtProfile.bao1x subrSplit4SwarGsPl 0x0064#32
      (fun pub : ValidRa 0x0064#32 40 × BitVec 32 => pc64 (pub.1.1 &&& ~~~1#32))
      (fun pub (sec : Split4GsSec) =>
        let (ra, sp) := pub
        let (u, v, zu, _, _, s) := sec
        ⟨{ s with regs := ((((((s.regs.set .ra ra.1).set .sp sp).set .gp 3329#32).set
            .s0 u).set .s1 v).set .a1 0x0000FFFF#32).set .x27 zu }, pc64 0x0064#32⟩)
      (fun pub sec =>
        let (_, sp) := pub
        let (_, _, _, bias, R, s) := sec
        isAligned .W32 (sp + 24#32) = true ∧ (s.dmem =⋆ Eq (bias.At (sp + 24#32)) ⋆ R))
      (fun pub sec ms' =>
        let (ra, sp) := pub
        let (u, v, zu, bias, _, s) := sec
        ms'.data.regs.get .s0 = swarPlantardSpec ((u - v) + bias.toBitVec) zu ∧
        ms'.data.regs.get .ra = ra.1 ∧ ms'.data.regs.get .sp = sp ∧
        ms'.data.regs.get .gp = 3329#32 ∧ ms'.data.regs.get .a1 = 0x0000FFFF#32 ∧
        ms'.data.regs.get .x27 = zu ∧ ms'.data.dmem = s.dmem) :=
    ⟨fun pub => split4SwarGsPlLeak 0x0064#32 pub.2 pub.1.1, hpl.1, hpl.2⟩
  obtain ⟨pcs, hRun⟩ := coreIoExec_ct_of_subimage hsub hpure hct pub
  refine ⟨pcs, fun sec core₀ shared₀ hval hrel hloc => ?_⟩
  obtain ⟨core', shared', ks', hExec, hrel', hpc', hPost, _, _⟩ :=
    hRun sec core₀ shared₀ hval hrel hloc
  exact ⟨core', shared', ks', hExec, hrel', hpc', hPost.1, hPost.2.2.2.2.2.2⟩

/-- **Shared Subroutine & FIPS 203 Crypto Math Bundle (All 24 Binaries):**
Unifies `k4_4bio_shared_subimages` (`subrRow4BasemulCore` @ `0x006c` across all 12 `k4_row4_*`,
`subrSplit4SwarGsPl` @ `0x0064` across all 12 `k4_split4_*`, `subrStoreMode` across all 24),
and exact FIPS 203 `basemul_plantard_equiv_fips203`. -/
theorem mlkem4Bio_subr_math_bundle (lvl : MlKemSecLevel) (cid : CoreId) :
    let splitSmOff : BitVec 32 := if cid.val == 2 then 0x0174#32 else 0x0178#32
    SubImageAt (bioCryptoImageBytes (mlkem4BioImg .row4 lvl cid))
      subrRow4BasemulCore 0#32 0x006c#32 ∧
    SubImageAt (bioCryptoImageBytes (mlkem4BioImg .row4 lvl cid))
      subrStoreMode 0#32 0x010c#32 ∧
    SubImageAt (bioCryptoImageBytes (mlkem4BioImg .split4 lvl cid))
      subrSplit4SwarGsPl 0#32 0x0064#32 ∧
    SubImageAt (bioCryptoImageBytes (mlkem4BioImg .split4 lvl cid))
      subrStoreMode 0#32 splitSmOff ∧
    (∀ a0 a1 b0 b1 gamma, b1 < mlkemQ →
      ((a0 * b0 + a1 * (plantardMulU32 (BitVec.ofNat 32 b1)
          (plantardZu (plantardTwiddle gamma))).toNat) % mlkemQ,
       (a0 * b1 + a1 * b0) % mlkemQ) = baseCaseMultiply a0 a1 b0 b1 gamma) := by
  have hs := k4_4bio_shared_subimages lvl.toMlKemParam cid
  have heq := mlkem4BioImg_eq_subr_img lvl cid
  rw [← heq.1, ← heq.2] at hs
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2,
    fun a0 a1 b0 b1 g hb => basemul_plantard_equiv_fips203 a0 a1 b0 b1 g hb⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKemSplit4
