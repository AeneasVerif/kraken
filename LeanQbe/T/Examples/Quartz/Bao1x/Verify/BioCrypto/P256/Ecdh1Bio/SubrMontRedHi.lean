/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.SubrMontRedMath

/-!
# 1-Core P-256 ECDH: `.Lmont_red8_fifo_lazy` High Phase (`0x59c..0x6c0`)

Pops `T.hi.l0..l6` from `FIFO1`, computing `(s0, s1, gp, tp, x26, x27, a1) = (u0..u6)` and
`t0 = c15`, leaving `FIFO1 = []` and preserving `sp, t2, a2, dmem, FIFO0/2/3`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

private theorem montHi4_step_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {ks₀ : MachineState 32} {off : Nat} {rA rB rDst : Reg} {y : BitVec 32}
    {rest : List (BitVec 32)}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 off)
    (hDst : rDst ≠ .x0 ∧ rDst ≠ .a3 ∧ rDst ≠ .a4 ∧ rDst ≠ .a5 ∧ rDst ≠ .t0)
    (hA : rA ≠ .a3 ∧ rA ≠ .a4 ∧ rA ≠ .a5 ∧ rA ≠ .t0)
    (hB : rB ≠ .a3 ∧ rB ≠ .a4 ∧ rB ≠ .a5 ∧ rB ≠ .t0 ∧ rB ≠ rDst)
    (hv0 : fastValidEcdhPc (BitVec.ofNat 32 off) = true)
    (hv1 : fastValidEcdhPc (BitVec.ofNat 32 (off + 4)) = true)
    (hv2 : fastValidEcdhPc (BitVec.ofNat 32 (off + 26)) = true)
    (hv3 : fastValidEcdhPc (BitVec.ofNat 32 (off + 48)) = true)
    (hne264 : (BitVec.ofNat 32 off).toNat ≠ 0x0264)
    (hchkPop : checkBioAddFifoAt (BitVec.ofNat 32 off) .a3 .t0 1 4 = true)
    (hfit : off + 48 ≤ 3054)
    (hpure1 : (fetchPcsOfLeak (aluBlockLeak 0#32 (off + 4)
      [(4, .SLTU .t0 .a3 .t0), (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5),
       (2, .ADD .t0 .t0 .a4), (2, .ADD .a3 .a3 rA), (4, .SLTU .a4 .a3 rA),
       (2, .ADD .t0 .t0 .a4)])).all fastPureEcdhPc = true)
    (hpure2 : (fetchPcsOfLeak (aluBlockLeak 0#32 (off + 26)
      [(2, .ADD .a3 .a3 rB), (4, .SLTU .a4 .a3 rB), (2, .ADD .t0 .t0 .a4),
       (2, .ADD rDst rDst .a3), (4, .SLTU .a4 rDst .a3), (4, .ADD .t0 .t0 .a4),
       (4, .XORI .a5 rB (.int64 (-1)))])).all fastPureEcdhPc = true)
    (hslice1 : (bioSliceHws p256_ecdh_1core (off + 4) (off + 26)).length * 2 = 22)
    (hslice2 : (bioSliceHws p256_ecdh_1core (off + 26) (off + 48)).length * 2 = 22)
    (hdec1 : decodeHwsAluBlock (bioSliceHws p256_ecdh_1core (off + 4) (off + 26)) 0 7 =
      some [(4, .SLTU .t0 .a3 .t0), (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5),
       (2, .ADD .t0 .t0 .a4), (2, .ADD .a3 .a3 rA), (4, .SLTU .a4 .a3 rA),
       (2, .ADD .t0 .t0 .a4)])
    (hdec2 : decodeHwsAluBlock (bioSliceHws p256_ecdh_1core (off + 26) (off + 48)) 0 7 =
      some [(2, .ADD .a3 .a3 rB), (4, .SLTU .a4 .a3 rB), (2, .ADD .t0 .t0 .a4),
       (2, .ADD rDst rDst .a3), (4, .SLTU .a4 rDst .a3), (4, .ADD .t0 .t0 .a4),
       (4, .XORI .a5 rB (.int64 (-1)))])
    (hf1 : (sh₀.fifos.get 1).entries = y :: rest) :
    let (pcs, obs) := montHi4PcsObs (BitVec.ofNat 32 off)
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 (off + 48) ∧ ks₁.data.dmem = ks₀.data.dmem ∧
      (sh₁.fifos.get 1).entries = rest ∧
      sh₁.fifos.get 0 = sh₀.fifos.get 0 ∧ sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧
      sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      (ks₁.data.regs.get rDst).toNat + 2 ^ 32 * (ks₁.data.regs.get .t0).toNat =
        y.toNat + (ks₀.data.regs.get .t0).toNat + (ks₀.data.regs.get .a5).toNat +
          (ks₀.data.regs.get rA).toNat + (ks₀.data.regs.get rB).toNat +
          (ks₀.data.regs.get rDst).toNat ∧
      (ks₁.data.regs.get .a5).toNat + (ks₀.data.regs.get rB).toNat + 1 = 2 ^ 32 ∧
      (∀ r, r ≠ rDst → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .t0 →
        ks₁.data.regs.get r = ks₀.data.regs.get r) := by
  have hoffMod : (BitVec.ofNat 32 off).toNat = off := by simp only [BitVec.toNat_ofNat]; omega
  have hpcC0 : c₀.pc = BitVec.ofNat 32 off :=
    EcdhRun.pc_eq_of_rel hrel₀ (by rw [hpc, hoffMod])
  have hnextLt : (BitVec.ofNat 32 off).toNat + 4 < 3054 := by rw [hoffMod]; omega
  have hPop := ecdhRun_addFifo_at (pc := BitVec.ofNat 32 off) (rd := .a3) (rs1 := .t0)
    (fid := 1) (sz := 4) hrel₀ hdom₀ him₀ hpcC0 hv0 hne264 hchkPop (Or.inr rfl)
    (by decide) (by decide) (by decide) hf1 hnextLt
  have hRun : EcdhRun c₀ sh₀ ks₀
      ([BitVec.ofNat 32 off] ++
        (fetchPcsOfLeak (aluBlockLeak 0#32 (off + 4)
          [(4, .SLTU .t0 .a3 .t0), (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5),
           (2, .ADD .t0 .t0 .a4), (2, .ADD .a3 .a3 rA), (4, .SLTU .a4 .a3 rA),
           (2, .ADD .t0 .t0 .a4)]) ++
         fetchPcsOfLeak (aluBlockLeak 0#32 (off + 26)
          [(2, .ADD .a3 .a3 rB), (4, .SLTU .a4 .a3 rB), (2, .ADD .t0 .t0 .a4),
           (2, .ADD rDst rDst .a3), (4, .SLTU .a4 rDst .a3), (4, .ADD .t0 .t0 .a4),
           (4, .XORI .a5 rB (.int64 (-1)))])))
      ([mkStepObs (BitVec.ofNat 32 off)] ++
        (obsTraceOfLeak (aluBlockLeak 0#32 (off + 4)
          [(4, .SLTU .t0 .a3 .t0), (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5),
           (2, .ADD .t0 .t0 .a4), (2, .ADD .a3 .a3 rA), (4, .SLTU .a4 .a3 rA),
           (2, .ADD .t0 .t0 .a4)]) ++
         obsTraceOfLeak (aluBlockLeak 0#32 (off + 26)
          [(2, .ADD .a3 .a3 rB), (4, .SLTU .a4 .a3 rB), (2, .ADD .t0 .t0 .a4),
           (2, .ADD rDst rDst .a3), (4, .SLTU .a4 rDst .a3), (4, .ADD .t0 .t0 .a4),
           (4, .XORI .a5 rB (.int64 (-1)))])))
      (fun ks₁ sh₁ =>
        ks₁.pc = pcAt 0#32 (off + 48) ∧ ks₁.data.dmem = ks₀.data.dmem ∧
        (sh₁.fifos.get 1).entries = rest ∧
        sh₁.fifos.get 0 = sh₀.fifos.get 0 ∧ sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧
        sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
        (ks₁.data.regs.get rDst).toNat + 2 ^ 32 * (ks₁.data.regs.get .t0).toNat =
          y.toNat + (ks₀.data.regs.get .t0).toNat + (ks₀.data.regs.get .a5).toNat +
            (ks₀.data.regs.get rA).toNat + (ks₀.data.regs.get rB).toNat +
            (ks₀.data.regs.get rDst).toNat ∧
        (ks₁.data.regs.get .a5).toNat + (ks₀.data.regs.get rB).toNat + 1 = 2 ^ 32 ∧
        (∀ r, r ≠ rDst → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .t0 →
          ks₁.data.regs.get r = ks₀.data.regs.get r)) := by
    refine hPop.trans fun c1 sh1 ks1 hrel1 hdom1 him1 ⟨hks1, hsh1⟩ => ?_
    have hpc1 : ks1.pc = pcAt 0#32 (off + 4) := by
      rw [hks1]; dsimp only [pcAt]; rw [BitVec.zero_add]; congr 2
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hA1 := ecdhRun_aluBlock_at (off := off + 4) (byteLen := 22)
      [(4, .SLTU .t0 .a3 .t0), (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5),
       (2, .ADD .t0 .t0 .a4), (2, .ADD .a3 .a3 rA), (4, .SLTU .a4 .a3 rA),
       (2, .ADD .t0 .t0 .a4)]
      hrel1 hdom1 him1 hpc1 hv1 hv2 hpure1 rfl (by omega) hslice1 hdec1
    refine hA1.trans fun c2 sh2 ks2 hrel2 hdom2 him2 ⟨hpc2, hdm2, hrf2, hfif2⟩ => ?_
    have hA2 := ecdhRun_aluBlock_at (off := off + 26) (byteLen := 22)
      [(2, .ADD .a3 .a3 rB), (4, .SLTU .a4 .a3 rB), (2, .ADD .t0 .t0 .a4),
       (2, .ADD rDst rDst .a3), (4, .SLTU .a4 rDst .a3), (4, .ADD .t0 .t0 .a4),
       (4, .XORI .a5 rB (.int64 (-1)))]
      hrel2 hdom2 him2 hpc2 hv2 hv3 hpure2 rfl (by omega) hslice2 hdec2
    refine hA2.conseq fun ks3 sh3 ⟨hpc3, hdm3, hrf3, hfif3⟩ => ?_
    have hev := montHi4_eval ks1.data.regs rA rB rDst hDst hA hB y (by
      rw [hks1]; dsimp only
      rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide)])
    dsimp only at hev
    rw [← hrf2, ← hrf3] at hev
    have hget : ∀ r, r ≠ .a3 → ks1.data.regs.get r = ks₀.data.regs.get r := fun r hr => by
      rw [hks1]; dsimp only; rw [RegFile.get_set_of_ne _ hr.symm]
    refine ⟨hpc3, by rw [hdm3, hdm2, hks1],
      by rw [hfif3, hfif2, hsh1, Vec4.get_set_same],
      by rw [hfif3, hfif2, hsh1, Vec4.get_set_of_ne _ (by decide)],
      by rw [hfif3, hfif2, hsh1, Vec4.get_set_of_ne _ (by decide)],
      by rw [hfif3, hfif2, hsh1, Vec4.get_set_of_ne _ (by decide)],
      by rw [hget .t0 (by decide), hget .a5 (by decide), hget rA hA.1, hget rB hB.1,
             hget rDst hDst.2.1] at hev; exact hev.1,
      by rw [hget rB hB.1] at hev; exact hev.2.1,
      fun r h1 h2 h3 h4 h5 => (hev.2.2 r h1 h2 h3 h4 h5).trans (hget r h2)⟩
  have htr : ∀ k : Nat, k ≤ 48 →
      0#32 + BitVec.ofNat 32 (off + k) = BitVec.ofNat 32 off + BitVec.ofNat 32 k := fun k hk => by
    rw [BitVec.zero_add]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hpcsEq : [BitVec.ofNat 32 off] ++
      (fetchPcsOfLeak (aluBlockLeak 0#32 (off + 4)
        [(4, .SLTU .t0 .a3 .t0), (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5),
         (2, .ADD .t0 .t0 .a4), (2, .ADD .a3 .a3 rA), (4, .SLTU .a4 .a3 rA),
         (2, .ADD .t0 .t0 .a4)]) ++
       fetchPcsOfLeak (aluBlockLeak 0#32 (off + 26)
        [(2, .ADD .a3 .a3 rB), (4, .SLTU .a4 .a3 rB), (2, .ADD .t0 .t0 .a4),
         (2, .ADD rDst rDst .a3), (4, .SLTU .a4 rDst .a3), (4, .ADD .t0 .t0 .a4),
         (4, .XORI .a5 rB (.int64 (-1)))])) =
      (montHi4PcsObs (BitVec.ofNat 32 off)).1 := by
    dsimp only [montHi4PcsObs, aluBlockLeak, fetchPcsOfLeak]
    simp only [List.cons_append, List.nil_append, Nat.add_assoc, Nat.reduceAdd,
      htr 4 (by omega), htr 8 (by omega), htr 12 (by omega), htr 16 (by omega),
      htr 18 (by omega), htr 20 (by omega), htr 24 (by omega), htr 26 (by omega),
      htr 28 (by omega), htr 32 (by omega), htr 34 (by omega), htr 36 (by omega),
      htr 40 (by omega), htr 44 (by omega)]
  have hobsEq : [mkStepObs (BitVec.ofNat 32 off)] ++
      (obsTraceOfLeak (aluBlockLeak 0#32 (off + 4)
        [(4, .SLTU .t0 .a3 .t0), (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5),
         (2, .ADD .t0 .t0 .a4), (2, .ADD .a3 .a3 rA), (4, .SLTU .a4 .a3 rA),
         (2, .ADD .t0 .t0 .a4)]) ++
       obsTraceOfLeak (aluBlockLeak 0#32 (off + 26)
        [(2, .ADD .a3 .a3 rB), (4, .SLTU .a4 .a3 rB), (2, .ADD .t0 .t0 .a4),
         (2, .ADD rDst rDst .a3), (4, .SLTU .a4 rDst .a3), (4, .ADD .t0 .t0 .a4),
         (4, .XORI .a5 rB (.int64 (-1)))])) =
      (montHi4PcsObs (BitVec.ofNat 32 off)).2 := by
    dsimp only [montHi4PcsObs, aluBlockLeak, obsTraceOfLeak, mkStepObs, List.map]
    simp only [List.cons_append, List.nil_append, Nat.add_assoc, Nat.reduceAdd,
      htr 4 (by omega), htr 8 (by omega), htr 12 (by omega), htr 16 (by omega),
      htr 18 (by omega), htr 20 (by omega), htr 24 (by omega), htr 26 (by omega),
      htr 28 (by omega), htr 32 (by omega), htr 34 (by omega), htr 36 (by omega),
      htr 40 (by omega), htr 44 (by omega)]
  rw [hpcsEq, hobsEq] at hRun
  exact hRun

private theorem montHi3_step_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {ks₀ : MachineState 32} {off : Nat} {rA rDst : Reg} {y : BitVec 32}
    {rest : List (BitVec 32)}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 off)
    (hDst : rDst ≠ .x0 ∧ rDst ≠ .a3 ∧ rDst ≠ .a4 ∧ rDst ≠ .a5 ∧ rDst ≠ .t0)
    (hA : rA ≠ .a3 ∧ rA ≠ .a4 ∧ rA ≠ .a5 ∧ rA ≠ .t0 ∧ rA ≠ rDst)
    (hv0 : fastValidEcdhPc (BitVec.ofNat 32 off) = true)
    (hv1 : fastValidEcdhPc (BitVec.ofNat 32 (off + 4)) = true)
    (hv2 : fastValidEcdhPc (BitVec.ofNat 32 (off + 24)) = true)
    (hv3 : fastValidEcdhPc (BitVec.ofNat 32 (off + 40)) = true)
    (hne264 : (BitVec.ofNat 32 off).toNat ≠ 0x0264)
    (hchkPop : checkBioAddFifoAt (BitVec.ofNat 32 off) .a3 .t0 1 4 = true)
    (hfit : off + 40 ≤ 3054)
    (hpure1 : (fetchPcsOfLeak (aluBlockLeak 0#32 (off + 4)
      [(4, .SLTU .t0 .a3 .t0), (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5),
       (2, .ADD .t0 .t0 .a4), (2, .ADD .a3 .a3 rA),
         (4, .SLTU .a4 .a3 rA)])).all fastPureEcdhPc = true)
    (hpure2 : (fetchPcsOfLeak (aluBlockLeak 0#32 (off + 24)
      [(2, .ADD .t0 .t0 .a4), (2, .ADD rDst rDst .a3), (4, .SLTU .a4 rDst .a3),
       (4, .ADD .t0 .t0 .a4), (4, .XORI .a5 rA (.int64 (-1)))])).all fastPureEcdhPc = true)
    (hslice1 : (bioSliceHws p256_ecdh_1core (off + 4) (off + 24)).length * 2 = 20)
    (hslice2 : (bioSliceHws p256_ecdh_1core (off + 24) (off + 40)).length * 2 = 16)
    (hdec1 : decodeHwsAluBlock (bioSliceHws p256_ecdh_1core (off + 4) (off + 24)) 0 6 =
      some [(4, .SLTU .t0 .a3 .t0), (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5),
       (2, .ADD .t0 .t0 .a4), (2, .ADD .a3 .a3 rA), (4, .SLTU .a4 .a3 rA)])
    (hdec2 : decodeHwsAluBlock (bioSliceHws p256_ecdh_1core (off + 24) (off + 40)) 0 5 =
      some [(2, .ADD .t0 .t0 .a4), (2, .ADD rDst rDst .a3), (4, .SLTU .a4 rDst .a3),
       (4, .ADD .t0 .t0 .a4), (4, .XORI .a5 rA (.int64 (-1)))])
    (hf1 : (sh₀.fifos.get 1).entries = y :: rest) :
    let (pcs, obs) := montHi3PcsObs (BitVec.ofNat 32 off)
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 (off + 40) ∧ ks₁.data.dmem = ks₀.data.dmem ∧
      (sh₁.fifos.get 1).entries = rest ∧
      sh₁.fifos.get 0 = sh₀.fifos.get 0 ∧ sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧
      sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      (ks₁.data.regs.get rDst).toNat + 2 ^ 32 * (ks₁.data.regs.get .t0).toNat =
        y.toNat + (ks₀.data.regs.get .t0).toNat + (ks₀.data.regs.get .a5).toNat +
          (ks₀.data.regs.get rA).toNat + (ks₀.data.regs.get rDst).toNat ∧
      (ks₁.data.regs.get .a5).toNat + (ks₀.data.regs.get rA).toNat + 1 = 2 ^ 32 ∧
      (∀ r, r ≠ rDst → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .t0 →
        ks₁.data.regs.get r = ks₀.data.regs.get r) := by
  have hoffMod : (BitVec.ofNat 32 off).toNat = off := by simp only [BitVec.toNat_ofNat]; omega
  have hpcC0 : c₀.pc = BitVec.ofNat 32 off :=
    EcdhRun.pc_eq_of_rel hrel₀ (by rw [hpc, hoffMod])
  have hnextLt : (BitVec.ofNat 32 off).toNat + 4 < 3054 := by rw [hoffMod]; omega
  have hPop := ecdhRun_addFifo_at (pc := BitVec.ofNat 32 off) (rd := .a3) (rs1 := .t0)
    (fid := 1) (sz := 4) hrel₀ hdom₀ him₀ hpcC0 hv0 hne264 hchkPop (Or.inr rfl)
    (by decide) (by decide) (by decide) hf1 hnextLt
  have hRun : EcdhRun c₀ sh₀ ks₀
      ([BitVec.ofNat 32 off] ++
        (fetchPcsOfLeak (aluBlockLeak 0#32 (off + 4)
          [(4, .SLTU .t0 .a3 .t0), (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5),
           (2, .ADD .t0 .t0 .a4), (2, .ADD .a3 .a3 rA), (4, .SLTU .a4 .a3 rA)]) ++
         fetchPcsOfLeak (aluBlockLeak 0#32 (off + 24)
          [(2, .ADD .t0 .t0 .a4), (2, .ADD rDst rDst .a3), (4, .SLTU .a4 rDst .a3),
           (4, .ADD .t0 .t0 .a4), (4, .XORI .a5 rA (.int64 (-1)))])))
      ([mkStepObs (BitVec.ofNat 32 off)] ++
        (obsTraceOfLeak (aluBlockLeak 0#32 (off + 4)
          [(4, .SLTU .t0 .a3 .t0), (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5),
           (2, .ADD .t0 .t0 .a4), (2, .ADD .a3 .a3 rA), (4, .SLTU .a4 .a3 rA)]) ++
         obsTraceOfLeak (aluBlockLeak 0#32 (off + 24)
          [(2, .ADD .t0 .t0 .a4), (2, .ADD rDst rDst .a3), (4, .SLTU .a4 rDst .a3),
           (4, .ADD .t0 .t0 .a4), (4, .XORI .a5 rA (.int64 (-1)))])))
      (fun ks₁ sh₁ =>
        ks₁.pc = pcAt 0#32 (off + 40) ∧ ks₁.data.dmem = ks₀.data.dmem ∧
        (sh₁.fifos.get 1).entries = rest ∧
        sh₁.fifos.get 0 = sh₀.fifos.get 0 ∧ sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧
        sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
        (ks₁.data.regs.get rDst).toNat + 2 ^ 32 * (ks₁.data.regs.get .t0).toNat =
          y.toNat + (ks₀.data.regs.get .t0).toNat + (ks₀.data.regs.get .a5).toNat +
            (ks₀.data.regs.get rA).toNat + (ks₀.data.regs.get rDst).toNat ∧
        (ks₁.data.regs.get .a5).toNat + (ks₀.data.regs.get rA).toNat + 1 = 2 ^ 32 ∧
        (∀ r, r ≠ rDst → r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .t0 →
          ks₁.data.regs.get r = ks₀.data.regs.get r)) := by
    refine hPop.trans fun c1 sh1 ks1 hrel1 hdom1 him1 ⟨hks1, hsh1⟩ => ?_
    have hpc1 : ks1.pc = pcAt 0#32 (off + 4) := by
      rw [hks1]; dsimp only [pcAt]; rw [BitVec.zero_add]; congr 2
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hA1 := ecdhRun_aluBlock_at (off := off + 4) (byteLen := 20)
      [(4, .SLTU .t0 .a3 .t0), (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5),
       (2, .ADD .t0 .t0 .a4), (2, .ADD .a3 .a3 rA), (4, .SLTU .a4 .a3 rA)]
      hrel1 hdom1 him1 hpc1 hv1 hv2 hpure1 rfl (by omega) hslice1 hdec1
    refine hA1.trans fun c2 sh2 ks2 hrel2 hdom2 him2 ⟨hpc2, hdm2, hrf2, hfif2⟩ => ?_
    have hA2 := ecdhRun_aluBlock_at (off := off + 24) (byteLen := 16)
      [(2, .ADD .t0 .t0 .a4), (2, .ADD rDst rDst .a3), (4, .SLTU .a4 rDst .a3),
       (4, .ADD .t0 .t0 .a4), (4, .XORI .a5 rA (.int64 (-1)))]
      hrel2 hdom2 him2 hpc2 hv2 hv3 hpure2 rfl (by omega) hslice2 hdec2
    refine hA2.conseq fun ks3 sh3 ⟨hpc3, hdm3, hrf3, hfif3⟩ => ?_
    have hev := montHi3_eval ks1.data.regs rA rDst hDst hA y (by
      rw [hks1]; dsimp only
      rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide)])
    dsimp only at hev
    rw [← hrf2, ← hrf3] at hev
    have hget : ∀ r, r ≠ .a3 → ks1.data.regs.get r = ks₀.data.regs.get r := fun r hr => by
      rw [hks1]; dsimp only; rw [RegFile.get_set_of_ne _ hr.symm]
    refine ⟨hpc3, by rw [hdm3, hdm2, hks1],
      by rw [hfif3, hfif2, hsh1, Vec4.get_set_same],
      by rw [hfif3, hfif2, hsh1, Vec4.get_set_of_ne _ (by decide)],
      by rw [hfif3, hfif2, hsh1, Vec4.get_set_of_ne _ (by decide)],
      by rw [hfif3, hfif2, hsh1, Vec4.get_set_of_ne _ (by decide)],
      by rw [hget .t0 (by decide), hget .a5 (by decide), hget rA hA.1,
             hget rDst hDst.2.1] at hev; exact hev.1,
      by rw [hget rA hA.1] at hev; exact hev.2.1,
      fun r h1 h2 h3 h4 h5 => (hev.2.2 r h1 h2 h3 h4 h5).trans (hget r h2)⟩
  have htr : ∀ k : Nat, k ≤ 40 →
      0#32 + BitVec.ofNat 32 (off + k) = BitVec.ofNat 32 off + BitVec.ofNat 32 k := fun k hk => by
    rw [BitVec.zero_add]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hpcsEq : [BitVec.ofNat 32 off] ++
      (fetchPcsOfLeak (aluBlockLeak 0#32 (off + 4)
        [(4, .SLTU .t0 .a3 .t0), (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5),
         (2, .ADD .t0 .t0 .a4), (2, .ADD .a3 .a3 rA), (4, .SLTU .a4 .a3 rA)]) ++
       fetchPcsOfLeak (aluBlockLeak 0#32 (off + 24)
        [(2, .ADD .t0 .t0 .a4), (2, .ADD rDst rDst .a3), (4, .SLTU .a4 rDst .a3),
         (4, .ADD .t0 .t0 .a4), (4, .XORI .a5 rA (.int64 (-1)))])) =
      (montHi3PcsObs (BitVec.ofNat 32 off)).1 := by
    dsimp only [montHi3PcsObs, aluBlockLeak, fetchPcsOfLeak]
    simp only [List.cons_append, List.nil_append, Nat.add_assoc, Nat.reduceAdd,
      htr 4 (by omega), htr 8 (by omega), htr 12 (by omega), htr 16 (by omega),
      htr 18 (by omega), htr 20 (by omega), htr 24 (by omega), htr 26 (by omega),
      htr 28 (by omega), htr 32 (by omega), htr 36 (by omega)]
  have hobsEq : [mkStepObs (BitVec.ofNat 32 off)] ++
      (obsTraceOfLeak (aluBlockLeak 0#32 (off + 4)
        [(4, .SLTU .t0 .a3 .t0), (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5),
         (2, .ADD .t0 .t0 .a4), (2, .ADD .a3 .a3 rA), (4, .SLTU .a4 .a3 rA)]) ++
       obsTraceOfLeak (aluBlockLeak 0#32 (off + 24)
        [(2, .ADD .t0 .t0 .a4), (2, .ADD rDst rDst .a3), (4, .SLTU .a4 rDst .a3),
         (4, .ADD .t0 .t0 .a4), (4, .XORI .a5 rA (.int64 (-1)))])) =
      (montHi3PcsObs (BitVec.ofNat 32 off)).2 := by
    dsimp only [montHi3PcsObs, aluBlockLeak, obsTraceOfLeak, mkStepObs, List.map]
    simp only [List.cons_append, List.nil_append, Nat.add_assoc, Nat.reduceAdd,
      htr 4 (by omega), htr 8 (by omega), htr 12 (by omega), htr 16 (by omega),
      htr 18 (by omega), htr 20 (by omega), htr 24 (by omega), htr 26 (by omega),
      htr 28 (by omega), htr 32 (by omega), htr 36 (by omega)]
  rw [hpcsEq, hobsEq] at hRun
  exact hRun

theorem montRedHi_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {T : Fe16} {m3 m4 m5 m6 m7 c8in n1 : BitVec 32}
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x59c)
    (hs0 : ks₀.data.regs.get .s0 = T.lo.l0) (hs1 : ks₀.data.regs.get .s1 = T.lo.l1)
    (hgp : ks₀.data.regs.get .gp = T.lo.l2) (htp : ks₀.data.regs.get .tp = m3)
    (hx26 : ks₀.data.regs.get .x26 = m4) (hx27 : ks₀.data.regs.get .x27 = m5)
    (ha1 : ks₀.data.regs.get .a1 = m6) (ha2 : ks₀.data.regs.get .a2 = m7)
    (ht0 : ks₀.data.regs.get .t0 = c8in) (ha5 : ks₀.data.regs.get .a5 = n1)
    (hf1 : (sh₀.fifos.get 1).entries =
      [T.hi.l0, T.hi.l1, T.hi.l2, T.hi.l3, T.hi.l4, T.hi.l5, T.hi.l6]) :
    let (pcs, obs) := montRedHiPcsObs
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 0x6c0 ∧ ks₁.data.dmem = ks₀.data.dmem ∧
      ks₁.data.regs.get .sp = ks₀.data.regs.get .sp ∧
      ks₁.data.regs.get .t2 = ks₀.data.regs.get .t2 ∧
      ks₁.data.regs.get .a2 = m7 ∧
      (sh₁.fifos.get 1).entries = [] ∧
      sh₁.fifos.get 0 = sh₀.fifos.get 0 ∧ sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧
      sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ u0 u1 u2 u3 u4 u5 u6 c9 c10 c11 c12 c13 c14 c15 n2 n3 n4 n5 n6 n7 : BitVec 32,
        ks₁.data.regs.get .s0 = u0 ∧ ks₁.data.regs.get .s1 = u1 ∧
        ks₁.data.regs.get .gp = u2 ∧ ks₁.data.regs.get .tp = u3 ∧
        ks₁.data.regs.get .x26 = u4 ∧ ks₁.data.regs.get .x27 = u5 ∧
        ks₁.data.regs.get .a1 = u6 ∧ ks₁.data.regs.get .t0 = c15 ∧
        n2.toNat + T.lo.l2.toNat + 1 = 2 ^ 32 ∧ n3.toNat + m3.toNat + 1 = 2 ^ 32 ∧
        n4.toNat + m4.toNat + 1 = 2 ^ 32 ∧ n5.toNat + m5.toNat + 1 = 2 ^ 32 ∧
        n6.toNat + m6.toNat + 1 = 2 ^ 32 ∧ n7.toNat + m7.toNat + 1 = 2 ^ 32 ∧
        u0.toNat + 2 ^ 32 * c9.toNat =
          T.hi.l0.toNat + c8in.toNat + n1.toNat + m5.toNat + T.lo.l2.toNat + T.lo.l0.toNat ∧
        u1.toNat + 2 ^ 32 * c10.toNat =
          T.hi.l1.toNat + c9.toNat + n2.toNat + m6.toNat + m3.toNat + T.lo.l1.toNat ∧
        u2.toNat + 2 ^ 32 * c11.toNat =
          T.hi.l2.toNat + c10.toNat + n3.toNat + m7.toNat + m4.toNat + T.lo.l2.toNat ∧
        u3.toNat + 2 ^ 32 * c12.toNat =
          T.hi.l3.toNat + c11.toNat + n4.toNat + m5.toNat + m3.toNat ∧
        u4.toNat + 2 ^ 32 * c13.toNat =
          T.hi.l4.toNat + c12.toNat + n5.toNat + m6.toNat + m4.toNat ∧
        u5.toNat + 2 ^ 32 * c14.toNat =
          T.hi.l5.toNat + c13.toNat + n6.toNat + m7.toNat + m5.toNat ∧
        u6.toNat + 2 ^ 32 * c15.toNat =
          T.hi.l6.toNat + c14.toNat + n7.toNat + m6.toNat := by
  dsimp only [montRedHiPcsObs]
  simp only [List.append_assoc]
  have hH0 := montHi4_step_exec (off := 0x59c) (rA := .x27) (rB := .gp) (rDst := .s0)
    hrel₀ hdom₀ him₀ hpc (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) hf1
  refine hH0.trans fun c1 sh1 ks1 hrel1 hdom1 him1
      ⟨hpc1, hdm1, hf1_1, hf0_1, hf2_1, hf3_1, hL8, hn2, hpr1⟩ => ?_
  rw [ht0, ha5, hx27, hgp, hs0] at hL8
  rw [hgp] at hn2
  have hH1 := montHi4_step_exec (off := 0x5cc) (rA := .a1) (rB := .tp) (rDst := .s1)
    hrel1 hdom1 him1 hpc1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) hf1_1
  refine hH1.trans fun c2 sh2 ks2 hrel2 hdom2 him2
      ⟨hpc2, hdm2, hf1_2, hf0_2, hf2_2, hf3_2, hL9, hn3, hpr2⟩ => ?_
  rw [hpr1 .a1 (by decide) (by decide) (by decide) (by decide) (by decide), ha1,
    hpr1 .tp (by decide) (by decide) (by decide) (by decide) (by decide), htp,
    hpr1 .s1 (by decide) (by decide) (by decide) (by decide) (by decide), hs1] at hL9
  rw [hpr1 .tp (by decide) (by decide) (by decide) (by decide) (by decide), htp] at hn3
  have hH2 := montHi4_step_exec (off := 0x5fc) (rA := .a2) (rB := .x26) (rDst := .gp)
    hrel2 hdom2 him2 hpc2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) hf1_2
  refine hH2.trans fun c3 sh3 ks3 hrel3 hdom3 him3
      ⟨hpc3, hdm3, hf1_3, hf0_3, hf2_3, hf3_3, hL10, hn4, hpr3⟩ => ?_
  rw [hpr2 .a2 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr1 .a2 (by decide) (by decide) (by decide) (by decide) (by decide), ha2,
    hpr2 .x26 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr1 .x26 (by decide) (by decide) (by decide) (by decide) (by decide), hx26,
    hpr2 .gp (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr1 .gp (by decide) (by decide) (by decide) (by decide) (by decide), hgp] at hL10
  rw [hpr2 .x26 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr1 .x26 (by decide) (by decide) (by decide) (by decide) (by decide), hx26] at hn4
  have hH3 := montHi3_step_exec (off := 0x62c) (rA := .x27) (rDst := .tp)
    hrel3 hdom3 him3 hpc3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) hf1_3
  refine hH3.trans fun c4 sh4 ks4 hrel4 hdom4 him4
      ⟨hpc4, hdm4, hf1_4, hf0_4, hf2_4, hf3_4, hL11, hn5, hpr4⟩ => ?_
  rw [hpr3 .x27 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr2 .x27 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr1 .x27 (by decide) (by decide) (by decide) (by decide) (by decide), hx27,
    hpr3 .tp (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr2 .tp (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr1 .tp (by decide) (by decide) (by decide) (by decide) (by decide), htp] at hL11
  rw [hpr3 .x27 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr2 .x27 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr1 .x27 (by decide) (by decide) (by decide) (by decide) (by decide), hx27] at hn5
  have hH4 := montHi3_step_exec (off := 0x654) (rA := .a1) (rDst := .x26)
    hrel4 hdom4 him4 hpc4 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) hf1_4
  refine hH4.trans fun c5 sh5 ks5 hrel5 hdom5 him5
      ⟨hpc5, hdm5, hf1_5, hf0_5, hf2_5, hf3_5, hL12, hn6, hpr5⟩ => ?_
  rw [hpr4 .a1 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr3 .a1 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr2 .a1 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr1 .a1 (by decide) (by decide) (by decide) (by decide) (by decide), ha1,
    hpr4 .x26 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr3 .x26 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr2 .x26 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr1 .x26 (by decide) (by decide) (by decide) (by decide) (by decide), hx26] at hL12
  rw [hpr4 .a1 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr3 .a1 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr2 .a1 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr1 .a1 (by decide) (by decide) (by decide) (by decide) (by decide), ha1] at hn6
  have hH5 := montHi3_step_exec (off := 0x67c) (rA := .a2) (rDst := .x27)
    hrel5 hdom5 him5 hpc5 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) hf1_5
  refine hH5.trans fun c6 sh6 ks6 hrel6 hdom6 him6
      ⟨hpc6, hdm6, hf1_6, hf0_6, hf2_6, hf3_6, hL13, hn7, hpr6⟩ => ?_
  rw [hpr5 .a2 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr4 .a2 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr3 .a2 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr2 .a2 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr1 .a2 (by decide) (by decide) (by decide) (by decide) (by decide), ha2,
    hpr5 .x27 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr4 .x27 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr3 .x27 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr2 .x27 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr1 .x27 (by decide) (by decide) (by decide) (by decide) (by decide), hx27] at hL13
  rw [hpr5 .a2 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr4 .a2 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr3 .a2 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr2 .a2 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpr1 .a2 (by decide) (by decide) (by decide) (by decide) (by decide), ha2] at hn7
  have hPop6 := ecdhRun_addFifo_at (pc := 0x6a4#32) (rd := .a3) (rs1 := .t0) (fid := 1) (sz := 4)
    hrel6 hdom6 him6 (EcdhRun.pc_eq_of_rel hrel6 hpc6) (by decide) (by decide)
    (by decide +kernel) (Or.inr rfl) (by decide) (by decide) (by decide) hf1_6 (by decide)
  refine hPop6.trans fun c7 sh7 ks7 hrel7 hdom7 him7 ⟨hks7, hsh7⟩ => ?_
  have hA6 := ecdhRun_aluBlock_at (off := 0x6a8) (byteLen := 24)
    [(4, .SLTU .t0 .a3 .t0), (4, .ADD .a3 .a3 .a5), (4, .SLTU .a4 .a3 .a5),
     (2, .ADD .t0 .t0 .a4), (2, .ADD .a1 .a1 .a3), (4, .SLTU .a4 .a1 .a3),
     (4, .ADD .t0 .t0 .a4)]
    hrel7 hdom7 him7 (by rw [hks7]; dsimp only [pcAt]; decide)
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
      (by decide +kernel)
  refine hA6.conseq fun ks8 sh8 ⟨hpc8, hdm8, hrf8, hfif8⟩ => ?_
  have hm6 := montHi6_eval ks7.data.regs T.hi.l6 (by
    rw [hks7]; dsimp only
    rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide)])
  dsimp only at hm6
  rw [← hrf8] at hm6
  have hpr8 : ∀ r, r ≠ .a1 → r ≠ .a3 → r ≠ .a4 → r ≠ .t0 →
      ks8.data.regs.get r = ks6.data.regs.get r := fun r h1 h2 h3 h4 => by
    rw [hm6.2 r h1 h2 h3 h4, hks7]; dsimp only; rw [RegFile.get_set_of_ne _ h2.symm]
  have hL14 : (ks8.data.regs.get .a1).toNat + 2 ^ 32 * (ks8.data.regs.get .t0).toNat =
      T.hi.l6.toNat + (ks6.data.regs.get .t0).toNat + (ks6.data.regs.get .a5).toNat + m6.toNat := by
    have h := hm6.1
    rw [hks7] at h; dsimp only at h
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide),
      hpr6 .a1 (by decide) (by decide) (by decide) (by decide) (by decide),
      hpr5 .a1 (by decide) (by decide) (by decide) (by decide) (by decide),
      hpr4 .a1 (by decide) (by decide) (by decide) (by decide) (by decide),
      hpr3 .a1 (by decide) (by decide) (by decide) (by decide) (by decide),
      hpr2 .a1 (by decide) (by decide) (by decide) (by decide) (by decide),
      hpr1 .a1 (by decide) (by decide) (by decide) (by decide) (by decide), ha1] at h
    exact h
  have hdmAll : ks8.data.dmem = ks₀.data.dmem := by
    rw [hdm8, hks7, hdm6, hdm5, hdm4, hdm3, hdm2, hdm1]
  have hpresAll : ∀ r, r = .sp ∨ r = .t2 ∨ r = .a2 → ks8.data.regs.get r = ks₀.data.regs.get r :=
    fun r hr => by
      rcases hr with rfl | rfl | rfl <;>
        rw [hpr8 _ (by decide) (by decide) (by decide) (by decide),
          hpr6 _ (by decide) (by decide) (by decide) (by decide) (by decide),
          hpr5 _ (by decide) (by decide) (by decide) (by decide) (by decide),
          hpr4 _ (by decide) (by decide) (by decide) (by decide) (by decide),
          hpr3 _ (by decide) (by decide) (by decide) (by decide) (by decide),
          hpr2 _ (by decide) (by decide) (by decide) (by decide) (by decide),
          hpr1 _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  refine ⟨hpc8, hdmAll, hpresAll .sp (Or.inl rfl), hpresAll .t2 (Or.inr (Or.inl rfl)),
    (hpresAll .a2 (Or.inr (Or.inr rfl))).trans ha2,
    by rw [hfif8, hsh7, Vec4.get_set_same],
    by rw [hfif8, hsh7, Vec4.get_set_of_ne _ (by decide), hf0_6, hf0_5, hf0_4, hf0_3, hf0_2, hf0_1],
    by rw [hfif8, hsh7, Vec4.get_set_of_ne _ (by decide), hf2_6, hf2_5, hf2_4, hf2_3, hf2_2, hf2_1],
    by rw [hfif8, hsh7, Vec4.get_set_of_ne _ (by decide), hf3_6, hf3_5, hf3_4, hf3_3, hf3_2, hf3_1],
    ks1.data.regs.get .s0, ks2.data.regs.get .s1, ks3.data.regs.get .gp,
    ks4.data.regs.get .tp, ks5.data.regs.get .x26, ks6.data.regs.get .x27,
    ks8.data.regs.get .a1,
    ks1.data.regs.get .t0, ks2.data.regs.get .t0, ks3.data.regs.get .t0,
    ks4.data.regs.get .t0, ks5.data.regs.get .t0, ks6.data.regs.get .t0, ks8.data.regs.get .t0,
    ks1.data.regs.get .a5, ks2.data.regs.get .a5, ks3.data.regs.get .a5,
    ks4.data.regs.get .a5, ks5.data.regs.get .a5, ks6.data.regs.get .a5,
    by rw [hpr8 .s0 (by decide) (by decide) (by decide) (by decide),
        hpr6 .s0 (by decide) (by decide) (by decide) (by decide) (by decide),
        hpr5 .s0 (by decide) (by decide) (by decide) (by decide) (by decide),
        hpr4 .s0 (by decide) (by decide) (by decide) (by decide) (by decide),
        hpr3 .s0 (by decide) (by decide) (by decide) (by decide) (by decide),
        hpr2 .s0 (by decide) (by decide) (by decide) (by decide) (by decide)],
    by rw [hpr8 .s1 (by decide) (by decide) (by decide) (by decide),
        hpr6 .s1 (by decide) (by decide) (by decide) (by decide) (by decide),
        hpr5 .s1 (by decide) (by decide) (by decide) (by decide) (by decide),
        hpr4 .s1 (by decide) (by decide) (by decide) (by decide) (by decide),
        hpr3 .s1 (by decide) (by decide) (by decide) (by decide) (by decide)],
    by rw [hpr8 .gp (by decide) (by decide) (by decide) (by decide),
        hpr6 .gp (by decide) (by decide) (by decide) (by decide) (by decide),
        hpr5 .gp (by decide) (by decide) (by decide) (by decide) (by decide),
        hpr4 .gp (by decide) (by decide) (by decide) (by decide) (by decide)],
    by rw [hpr8 .tp (by decide) (by decide) (by decide) (by decide),
        hpr6 .tp (by decide) (by decide) (by decide) (by decide) (by decide),
        hpr5 .tp (by decide) (by decide) (by decide) (by decide) (by decide)],
    by rw [hpr8 .x26 (by decide) (by decide) (by decide) (by decide),
        hpr6 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)],
    hpr8 .x27 (by decide) (by decide) (by decide) (by decide),
    rfl, rfl, hn2, hn3, hn4, hn5, hn6, hn7, hL8, hL9, hL10, hL11, hL12, hL13, hL14⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
