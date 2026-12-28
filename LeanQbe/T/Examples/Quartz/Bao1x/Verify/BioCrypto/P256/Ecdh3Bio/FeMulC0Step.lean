/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.FeDblKernels
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.FeMulCompactStep

/-!
# Core-0 `fe_mul`/`fe_dbl` & Core-1 `fe_dbl` Kernels (`P256.Ecdh3Bio.FeMulC0DblKernel`)

Verifies the remaining three field-arithmetic kernels specific to `p256_ecdh_3core_c0` and
`p256_ecdh_3core_c1` over `Kraken.RISCV.CT.byteStepCT` (`CtProfile.bao1x`):
1. `reloc_blt_step`: relocatable signed `BLT` branch step lemma.
2. `feDblC0_spec`: Core 0's 4-byte `fe_dbl` (`c0@0x80c`, `mv a2, a1; j fe_add`) composed with
   `P256.Subr.FieldKernels.feAdd_spec`.
3. `feDblC1_spec`: Core 1's single-pass 180-byte alias-safe `fe_dbl` (`c1@0x1d8..0x28c`),
   proving `out.val < 2^256 ∧ out.val % p256 = (2 * x.val) % p256`.
4. `feMulC0_spec`: Core 0's 368-byte 2x-unrolled 4-limb `fe_mul` (`c0@0x818..0x988`, zero-`zero_w`
   Pass 1 via `bltz a0`, read-accumulate Pass 2) composed with `montRed8Lazy_spec`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600
set_option maxRecDepth 4096

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 3. Core-0 2x-Unrolled 4-Limb `fe_mul` (`c0@0x818..0x988`, 368 B) -/

/-- Exact 364-byte Core-0 `fe_mul` body halfwords (`c0@0x818..0x984`, followed by 4B `j
.Lmont_red8_lazy`). -/
noncomputable def feMulC0Hws : List (BitVec 16) :=
  bioSliceHws p256_ecdh_3core_c0 0x818 0x984

noncomputable def feMulC0Subr : ByteArray :=
  bioHalfwordsToBytes feMulC0Hws

theorem feMulC0Subr_size : feMulC0Subr.size = 364 := by
  rw [feMulC0Subr, size_bioHalfwordsToBytes]; decide

theorem feMulC0_subimage_c0 :
    SubImageAt (bioImageBytes p256_ecdh_3core_c0) feMulC0Subr 0#32 0x818#32 :=
  subImageAt_bioImage_of_hwSlice (by decide) (by decide) (by decide) (by decide)

noncomputable def c0StepLeak (base a2Ptr a1Ptr : BitVec 32)
    (off bOff spOff : Nat) (pass1 : Bool) (w0 w1 w2 w3 : Reg) : LeakTrace 32 :=
  [LeakEvent.fetch (base + BitVec.ofNat 32 off) 4, .load (a2Ptr + BitVec.ofNat 32 bOff) .W32] ++
  aluBlockLeak base (off + 4) [(4, .MUL .a3 .s0 .x27), (4, .MULHU .ra .s0 .x27)] ++
  [LeakEvent.fetch (base + BitVec.ofNat 32 (off + 12)) 4, .branch pass1] ++
  (if pass1 then
    [LeakEvent.fetch (base + BitVec.ofNat 32 (off + 44)) 2,
     .fetch (base + BitVec.ofNat 32 (off + 46)) 2, .store (a1Ptr + BitVec.ofNat 32 spOff) .W32,
     .fetch (base + BitVec.ofNat 32 (off + 48)) 4, .fetch (base + BitVec.ofNat 32 (off + 52)) 4]
  else
    [LeakEvent.fetch (base + BitVec.ofNat 32 (off + 16)) 4,
      .load (a1Ptr + BitVec.ofNat 32 spOff) .W32,
     .fetch (base + BitVec.ofNat 32 (off + 20)) 4, .fetch (base + BitVec.ofNat 32 (off + 24)) 4,
     .fetch (base + BitVec.ofNat 32 (off + 28)) 2,
     .fetch (base + BitVec.ofNat 32 (off + 30)) 2, .store (a1Ptr + BitVec.ofNat 32 spOff) .W32,
     .fetch (base + BitVec.ofNat 32 (off + 32)) 4, .fetch (base + BitVec.ofNat 32 (off + 36)) 2,
     .fetch (base + BitVec.ofNat 32 (off + 38)) 2, .fetch (base + BitVec.ofNat 32 (off + 40)) 2,
     .jump]) ++
  aluBlockLeak base (off + 56)
    (wmacOps .s1 w1 .ra .a4 ++ wmacOps .gp w2 .a4 .ra ++ wmacOps .tp w3 .ra w0)

noncomputable def checkC0Step (off bOff spOff : Nat) (w0 w1 w2 w3 : Reg) : Bool :=
  (off % 2 == 0) && (off + 128 ≤ 364) &&
  decide (decodeHwsAt feMulC0Hws (off / 2) =
    some (4, (⟨.LW .x27 ⟨.a2, .int64 (Int64.ofNat bOff)⟩⟩ : Instr))) &&
  decide (decodeHwsAluBlock feMulC0Hws ((off + 4) / 2) 2 =
    some [(4, .MUL .a3 .s0 .x27), (4, .MULHU .ra .s0 .x27)]) &&
  decide (decodeHwsAt feMulC0Hws ((off + 12) / 2) =
    some (4, (⟨.BLT .a0 .x0 (.int64 32)⟩ : Instr))) &&
  decide (decodeHwsAt feMulC0Hws ((off + 16) / 2) =
    some (4, (⟨.LW .a4 ⟨.a1, .int64 (Int64.ofNat spOff)⟩⟩ : Instr))) &&
  decide (decodeHwsAluBlock feMulC0Hws ((off + 20) / 2) 3 =
    some [(4, .ADD .a3 .a3 .a4), (4, .SLTU .a5 .a3 .a4), (2, .ADD .a3 .a3 w0)]) &&
  decide (decodeHwsAt feMulC0Hws ((off + 30) / 2) =
    some (2, (⟨.SW .a3 ⟨.a1, .int64 (Int64.ofNat spOff)⟩⟩ : Instr))) &&
  decide (decodeHwsAluBlock feMulC0Hws ((off + 32) / 2) 3 =
    some [(4, .SLTU .a4 .a3 w0), (2, .ADD .ra .ra .a5), (2, .ADD .ra .ra .a4)]) &&
  decide (decodeHwsAt feMulC0Hws ((off + 40) / 2) =
    some (2, (⟨.JAL .x0 (.int64 16)⟩ : Instr))) &&
  decide (decodeHwsAluBlock feMulC0Hws ((off + 44) / 2) 1 =
    some [(2, .ADD .a3 .a3 w0)]) &&
  decide (decodeHwsAt feMulC0Hws ((off + 46) / 2) =
    some (2, (⟨.SW .a3 ⟨.a1, .int64 (Int64.ofNat spOff)⟩⟩ : Instr))) &&
  decide (decodeHwsAluBlock feMulC0Hws ((off + 48) / 2) 2 =
    some [(4, .SLTU .a4 .a3 w0), (4, .ADD .ra .ra .a4)]) &&
  decide (decodeHwsAluBlock feMulC0Hws ((off + 56) / 2) 24 =
    some (wmacOps .s1 w1 .ra .a4 ++ wmacOps .gp w2 .a4 .ra ++ wmacOps .tp w3 .ra w0))

private theorem checkC0Step_0 : checkC0Step 0x2c 0 0 .t0 .t1 .t2 .x26 = true := by decide
private theorem checkC0Step_1 : checkC0Step 0xac 4 4 .t1 .t2 .x26 .t0 = true := by decide

/-- Factored join tail of `c0Step_spec`: from `off + 56`, executes 3 × `wmacOps` to `off + 128`. -/
private theorem c0Step_join {subrBase sp a1Ptr a2Ptr : BitVec 32}
    {x4 : Fe4} {bVal : BitVec 32} {frame : List (BitVec 32)}
    {off bOff spOff idx : Nat} {pass1 : Bool} {w0 w1 w2 w3 : Reg}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feMulC0Subr.size ≤ 2 ^ 32)
    (hidx : idx < frame.length) (hoffEv : off % 2 = 0) (_hbound : off + 128 ≤ feMulC0Subr.size)
    (hwPerm : (w0 = .t0 ∧ w1 = .t1 ∧ w2 = .t2 ∧ w3 = .x26) ∨
              (w0 = .t1 ∧ w1 = .t2 ∧ w2 = .x26 ∧ w3 = .t0))
    (hwmacs : decodeHwsAluBlock feMulC0Hws ((off + 56) / 2) 24 =
      some (wmacOps .s1 w1 .ra .a4 ++ wmacOps .gp w2 .a4 .ra ++ wmacOps .tp w3 .ra w0))
    (rfJ : RegFile 32) (dmJ : Mem 32) (trJ : LeakTrace 32) (wNew : BitVec 32)
    (hx27J : rfJ.get .x27 = bVal) (hspJ : rfJ.get .sp = sp)
    (ha0J : rfJ.get .a0 = d.regs.get .a0) (ha1J : rfJ.get .a1 = a1Ptr)
    (ha2J : rfJ.get .a2 = a2Ptr) (hs0J : rfJ.get .s0 = x4.l0) (hs1J : rfJ.get .s1 = x4.l1)
    (hgpJ : rfJ.get .gp = x4.l2) (htpJ : rfJ.get .tp = x4.l3)
    (hw0J : rfJ.get w0 = d.regs.get w0) (hw1J : rfJ.get w1 = d.regs.get w1)
    (hw2J : rfJ.get w2 = d.regs.get w2) (hw3J : rfJ.get w3 = d.regs.get w3)
    (hdmJ : dmJ =⋆ wordsAt sp (frame.set idx wNew) ⋆ R)
    (hheadJ : wNew.toNat + 2 ^ 32 * (rfJ.get .ra).toNat =
      x4.l0.toNat * bVal.toNat + (if pass1 then 0 else (frame[idx]'hidx).toNat) +
        (d.regs.get w0).toNat)
    (htrJ : trJ = tr ++
      [LeakEvent.fetch (subrBase + BitVec.ofNat 32 off) 4,
        .load (a2Ptr + BitVec.ofNat 32 bOff) .W32] ++
      aluBlockLeak subrBase (off + 4) [(4, .MUL .a3 .s0 .x27), (4, .MULHU .ra .s0 .x27)] ++
      [LeakEvent.fetch (subrBase + BitVec.ofNat 32 (off + 12)) 4, .branch pass1] ++
      (if pass1 then
        [LeakEvent.fetch (subrBase + BitVec.ofNat 32 (off + 44)) 2,
         .fetch (subrBase + BitVec.ofNat 32 (off + 46)) 2,
           .store (a1Ptr + BitVec.ofNat 32 spOff) .W32,
         .fetch (subrBase + BitVec.ofNat 32 (off + 48)) 4,
           .fetch (subrBase + BitVec.ofNat 32 (off + 52)) 4]
      else
        [LeakEvent.fetch (subrBase + BitVec.ofNat 32 (off + 16)) 4,
          .load (a1Ptr + BitVec.ofNat 32 spOff) .W32,
         .fetch (subrBase + BitVec.ofNat 32 (off + 20)) 4,
           .fetch (subrBase + BitVec.ofNat 32 (off + 24)) 4,
         .fetch (subrBase + BitVec.ofNat 32 (off + 28)) 2,
         .fetch (subrBase + BitVec.ofNat 32 (off + 30)) 2,
           .store (a1Ptr + BitVec.ofNat 32 spOff) .W32,
         .fetch (subrBase + BitVec.ofNat 32 (off + 32)) 4,
           .fetch (subrBase + BitVec.ofNat 32 (off + 36)) 2,
         .fetch (subrBase + BitVec.ofNat 32 (off + 38)) 2,
           .fetch (subrBase + BitVec.ofNat 32 (off + 40)) 2,
         .jump])) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feMulC0Subr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase (off + 128) ∧
        st.ms.data.regs.get .sp = sp ∧ st.ms.data.regs.get .a0 = d.regs.get .a0 ∧
        st.ms.data.regs.get .a1 = a1Ptr ∧ st.ms.data.regs.get .a2 = a2Ptr ∧
        st.ms.data.regs.get .s0 = x4.l0 ∧ st.ms.data.regs.get .s1 = x4.l1 ∧
        st.ms.data.regs.get .gp = x4.l2 ∧ st.ms.data.regs.get .tp = x4.l3 ∧
        (∃ wNew' : BitVec 32,
          (st.ms.data.dmem =⋆ wordsAt sp (frame.set idx wNew') ⋆ R) ∧
          wNew'.toNat + 2 ^ 32 * ((st.ms.data.regs.get w1).toNat +
            2 ^ 32 * (st.ms.data.regs.get w2).toNat + 2 ^ 64 * (st.ms.data.regs.get w3).toNat +
            2 ^ 96 * (st.ms.data.regs.get w0).toNat) =
            (if pass1 then 0 else (frame[idx]'hidx).toNat) +
            ((d.regs.get w0).toNat + 2 ^ 32 * (d.regs.get w1).toNat +
              2 ^ 64 * (d.regs.get w2).toNat + 2 ^ 96 * (d.regs.get w3).toNat) +
            x4.val * bVal.toNat) ∧
        st.leak = tr ++ c0StepLeak subrBase a2Ptr a1Ptr off bOff spOff pass1 w0 w1 w2 w3)
      ⟨⟨{ regs := rfJ, dmem := dmJ, csrs := d.csrs }, pcAt subrBase (off + 56)⟩, trJ⟩ := by
  have hW : ∀ r : Reg, r ≠ .t0 → r ≠ .t1 → r ≠ .t2 → r ≠ .x26 →
      w0 ≠ r ∧ w1 ≠ r ∧ w2 ≠ r ∧ w3 ≠ r := by
    intro r h0 h1 h2 h26
    rcases hwPerm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      exact ⟨by grind, by grind, by grind, by grind⟩
  have hPair : w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 := by
    rcases hwPerm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  have hneW : ∀ r : Reg, r ≠ .t0 → r ≠ .t1 → r ≠ .t2 → r ≠ .x26 →
      r ≠ w0 ∧ r ≠ w1 ∧ r ≠ w2 ∧ r ≠ w3 := fun r h0 h1 h2 h26 =>
    let ⟨a, b, c, d⟩ := hW r h0 h1 h2 h26; ⟨a.symm, b.symm, c.symm, d.symm⟩
  let wOps := wmacOps .s1 w1 .ra .a4 ++ wmacOps .gp w2 .a4 .ra ++ wmacOps .tp w3 .ra w0
  refine reloc_aluBlock_step wOps hal hfit (decodeAluBlock_of_hws (by omega) hwmacs) ?_
  have h128 : off + 56 + blockByteSize wOps = off + 128 := by simp [wOps, wmacOps, blockByteSize]
  rw [h128]
  have ha4W := hW .a4 (by decide) (by decide) (by decide) (by decide)
  have hraW := hW .ra (by decide) (by decide) (by decide) (by decide)
  have ha3W := hW .a3 (by decide) (by decide) (by decide) (by decide)
  have ha5W := hW .a5 (by decide) (by decide) (by decide) (by decide)
  have hx0W := hW .x0 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨rfM1, hrfM1⟩ : ∃ r, evalAluOps rfJ (wmacOps .s1 w1 .ra .a4) = r := ⟨_, rfl⟩
  obtain ⟨rfM2, hrfM2⟩ : ∃ r, evalAluOps rfM1 (wmacOps .gp w2 .a4 .ra) = r := ⟨_, rfl⟩
  obtain ⟨rfM3, hrfM3⟩ : ∃ r, evalAluOps rfM2 (wmacOps .tp w3 .ra w0) = r := ⟨_, rfl⟩
  have hM1 := evalAluOps_wmac (rf := rfJ) (ai := .s1) (wdst := w1) (cin := .ra) (cout := .a4)
    ⟨by decide, by decide, (hneW .s1 (by decide) (by decide) (by decide) (by decide)).2.1,
      by decide⟩
    ⟨by decide, by decide, (hneW .x27 (by decide) (by decide) (by decide) (by decide)).2.1,
      by decide⟩
    ⟨hx0W.2.1, ha3W.2.1, ha5W.2.1, ha4W.2.1⟩
    ⟨by decide, by decide, (hneW .ra (by decide) (by decide) (by decide) (by decide)).2.1,
      by decide⟩
    (by decide)
  have hM2 := evalAluOps_wmac (rf := rfM1) (ai := .gp) (wdst := w2) (cin := .a4) (cout := .ra)
    ⟨by decide, by decide, (hneW .gp (by decide) (by decide) (by decide) (by decide)).2.2.1,
      by decide⟩
    ⟨by decide, by decide, (hneW .x27 (by decide) (by decide) (by decide) (by decide)).2.2.1,
      by decide⟩
    ⟨hx0W.2.2.1, ha3W.2.2.1, ha5W.2.2.1, hraW.2.2.1⟩
    ⟨by decide, by decide, (hneW .a4 (by decide) (by decide) (by decide) (by decide)).2.2.1,
      by decide⟩
    (by decide)
  have hM3 := evalAluOps_wmac (rf := rfM2) (ai := .tp) (wdst := w3) (cin := .ra) (cout := w0)
    ⟨by decide, by decide, (hneW .tp (by decide) (by decide) (by decide) (by decide)).2.2.2,
      (hneW .tp (by decide) (by decide) (by decide) (by decide)).1⟩
    ⟨by decide, by decide, (hneW .x27 (by decide) (by decide) (by decide) (by decide)).2.2.2,
      (hneW .x27 (by decide) (by decide) (by decide) (by decide)).1⟩
    ⟨hx0W.2.2.2, ha3W.2.2.2, ha5W.2.2.2, hPair.2.2.1.symm⟩
    ⟨by decide, by decide, (hneW .ra (by decide) (by decide) (by decide) (by decide)).2.2.2,
      (hneW .ra (by decide) (by decide) (by decide) (by decide)).1⟩
    ⟨hx0W.1, ha3W.1, ha5W.1⟩
  rw [hrfM1] at hM1; rw [hrfM2] at hM2; rw [hrfM3] at hM3
  have hAll : evalAluOps rfJ wOps = rfM3 := by
    dsimp only [wOps]; rw [evalAluOps_append, evalAluOps_append, hrfM1, hrfM2, hrfM3]
  rw [hAll]
  have hPres : ∀ r, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → r ≠ .ra →
      r ≠ .t0 → r ≠ .t1 → r ≠ .t2 → r ≠ .x26 → rfM3.get r = rfJ.get r :=
        fun r h1 h2 h3 h4 ht0 ht1 ht2 h26 =>
    let ⟨hw0, hw1, hw2, hw3⟩ := hneW r ht0 ht1 ht2 h26
    (hM3.2.2 r h1 h3 hw3 hw0).trans ((hM2.2.2 r h1 h3 hw2 h4).trans (hM1.2.2 r h1 h3 hw1 h2))
  have hm1_w1 : rfM3.get w1 = rfM1.get w1 :=
    (hM3.2.2 w1 ha3W.2.1 ha5W.2.1 hPair.2.2.2.2.1 hPair.1.symm).trans
      (hM2.2.2 w1 ha3W.2.1 ha5W.2.1 hPair.2.2.2.1 hraW.2.1)
  have hm2_w2 : rfM3.get w2 = rfM2.get w2 :=
    hM3.2.2 w2 ha3W.2.2.1 ha5W.2.2.1 hPair.2.2.2.2.2 hPair.2.1.symm
  have ha1w := wmac_pp_arith (rfJ.get .s1) (rfJ.get .x27) (rfJ.get w1) (rfJ.get .ra)
  have ha2w := wmac_pp_arith (rfM1.get .gp) (rfM1.get .x27) (rfM1.get w2) (rfM1.get .a4)
  have ha3w := wmac_pp_arith (rfM2.get .tp) (rfM2.get .x27) (rfM2.get w3) (rfM2.get .ra)
  have hgp1 : rfM1.get .gp = x4.l2 :=
    (hM1.2.2 .gp (by decide) (by decide) (hneW .gp (by decide) (by decide) (by decide)
      (by decide)).2.1 (by decide)).trans hgpJ
  have hx27_1 : rfM1.get .x27 = bVal :=
    (hM1.2.2 .x27 (by decide) (by decide) (hneW .x27 (by decide) (by decide) (by decide)
      (by decide)).2.1 (by decide)).trans hx27J
  have hw2_1 : rfM1.get w2 = d.regs.get w2 :=
    (hM1.2.2 w2 ha3W.2.2.1 ha5W.2.2.1 hPair.2.2.2.1.symm ha4W.2.2.1).trans hw2J
  have htp2 : rfM2.get .tp = x4.l3 :=
    (hM2.2.2 .tp (by decide) (by decide) (hneW .tp (by decide) (by decide) (by decide)
      (by decide)).2.2.1 (by decide)).trans
      ((hM1.2.2 .tp (by decide) (by decide) (hneW .tp (by decide) (by decide) (by decide)
        (by decide)).2.1 (by decide)).trans htpJ)
  have hx27_2 : rfM2.get .x27 = bVal :=
    (hM2.2.2 .x27 (by decide) (by decide) (hneW .x27 (by decide) (by decide) (by decide)
      (by decide)).2.2.1 (by decide)).trans hx27_1
  have hw3_2 : rfM2.get w3 = d.regs.get w3 :=
    (hM2.2.2 w3 ha3W.2.2.2 ha5W.2.2.2 hPair.2.2.2.2.2.symm hraW.2.2.2).trans
      ((hM1.2.2 w3 ha3W.2.2.2 ha5W.2.2.2 hPair.2.2.2.2.1.symm ha4W.2.2.2).trans hw3J)
  refine .done _ ⟨rfl,
    (hPres .sp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hspJ,
    (hPres .a0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans ha0J,
    (hPres .a1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans ha1J,
    (hPres .a2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans ha2J,
    (hPres .s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hs0J,
    (hPres .s1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hs1J,
    (hPres .gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hgpJ,
    (hPres .tp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans htpJ,
    ⟨wNew, hdmJ, ?_⟩, ?_⟩
  · dsimp only
    rw [hm1_w1, hm2_w2]
    dsimp only at ha1w ha2w ha3w hM1 hM2 hM3
    rw [← hM1.2.1, ← hM1.1] at ha1w
    rw [← hM2.2.1, ← hM2.1] at ha2w
    rw [← hM3.2.1, ← hM3.1] at ha3w
    rw [hs1J, hx27J, hw1J] at ha1w
    rw [hgp1, hx27_1, hw2_1] at ha2w
    rw [htp2, hx27_2, hw3_2] at ha3w
    have hx4 : x4.val * bVal.toNat =
        x4.l0.toNat * bVal.toNat + 2 ^ 32 * (x4.l1.toNat * bVal.toNat) +
        2 ^ 64 * (x4.l2.toNat * bVal.toNat) + 2 ^ 96 * (x4.l3.toNat * bVal.toNat) := by
      simp only [Fe4.val, Nat.add_mul, Nat.mul_assoc]
    omega
  · rw [htrJ]; simp only [c0StepLeak, wOps, List.append_assoc]

/-- Generic `C0_STEP` spec for both Pass 1 (`pass1 = true`, skips `lw`, effective old word = 0)
and Pass 2 (`pass1 = false`, reads old word from `frame[idx]`). -/
private theorem c0Step_spec {subrBase sp a1Ptr a2Ptr : BitVec 32}
    {x4 : Fe4} {bVal : BitVec 32} {frame : List (BitVec 32)}
    {off bOff spOff idx : Nat} {pass1 : Bool} {w0 w1 w2 w3 : Reg}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feMulC0Subr.size ≤ 2 ^ 32)
    (ha1Al : isAligned .W32 a1Ptr = true) (ha2Al : isAligned .W32 a2Ptr = true)
    (hbOff4 : bOff % 4 = 0) (hspOff4 : spOff % 4 = 0)
    (hidx : idx < frame.length) (haddr : sp + BitVec.ofNat 32 (4 * idx) =
      a1Ptr + BitVec.ofNat 32 spOff)
    (hwPerm : (w0 = .t0 ∧ w1 = .t1 ∧ w2 = .t2 ∧ w3 = .x26) ∨
              (w0 = .t1 ∧ w1 = .t2 ∧ w2 = .x26 ∧ w3 = .t0))
    (hpass : (d.regs.get .a0).slt 0#32 = pass1)
    (hchk : checkC0Step off bOff spOff w0 w1 w2 w3 = true)
    (hsp : d.regs.get .sp = sp) (ha1 : d.regs.get .a1 = a1Ptr) (ha2 : d.regs.get .a2 = a2Ptr)
    (hs0 : d.regs.get .s0 = x4.l0) (hs1 : d.regs.get .s1 = x4.l1)
    (hgp : d.regs.get .gp = x4.l2) (htp : d.regs.get .tp = x4.l3)
    (hbRead : ∃ Fb, d.dmem =⋆ Eq ((UInt32.ofBitVec bVal).At (a2Ptr + BitVec.ofNat 32 bOff)) ⋆ Fb)
    (hmem : d.dmem =⋆ wordsAt sp frame ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feMulC0Subr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase (off + 128) ∧
        st.ms.data.regs.get .sp = sp ∧ st.ms.data.regs.get .a0 = d.regs.get .a0 ∧
        st.ms.data.regs.get .a1 = a1Ptr ∧ st.ms.data.regs.get .a2 = a2Ptr ∧
        st.ms.data.regs.get .s0 = x4.l0 ∧ st.ms.data.regs.get .s1 = x4.l1 ∧
        st.ms.data.regs.get .gp = x4.l2 ∧ st.ms.data.regs.get .tp = x4.l3 ∧
        (∃ wNew : BitVec 32,
          (st.ms.data.dmem =⋆ wordsAt sp (frame.set idx wNew) ⋆ R) ∧
          wNew.toNat + 2 ^ 32 * ((st.ms.data.regs.get w1).toNat +
            2 ^ 32 * (st.ms.data.regs.get w2).toNat + 2 ^ 64 * (st.ms.data.regs.get w3).toNat +
            2 ^ 96 * (st.ms.data.regs.get w0).toNat) =
            (if pass1 then 0 else (frame[idx]'hidx).toNat) +
            ((d.regs.get w0).toNat + 2 ^ 32 * (d.regs.get w1).toNat +
              2 ^ 64 * (d.regs.get w2).toNat + 2 ^ 96 * (d.regs.get w3).toNat) +
            x4.val * bVal.toNat) ∧
        st.leak = tr ++ c0StepLeak subrBase a2Ptr a1Ptr off bOff spOff pass1 w0 w1 w2 w3)
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  have hsz := feMulC0Subr_size
  simp only [checkC0Step, Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hoffEv, hbound⟩, hlwB⟩, hmul0⟩, hblt⟩, hlwM⟩, hadd2⟩, hsw2⟩, hc2⟩,
    hj2⟩, hadd1⟩, hsw1⟩, hc1⟩, hwmacs⟩
  rw [decide_eq_true_eq] at hbound hlwB hmul0 hblt hlwM hadd2 hsw2 hc2 hj2 hadd1 hsw1 hc1 hwmacs
  have hW : ∀ r : Reg, r ≠ .t0 → r ≠ .t1 → r ≠ .t2 → r ≠ .x26 →
      w0 ≠ r ∧ w1 ≠ r ∧ w2 ≠ r ∧ w3 ≠ r := by
    intro r h0 h1 h2 h26
    rcases hwPerm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      exact ⟨by grind, by grind, by grind, by grind⟩
  have hPair : w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 := by
    rcases hwPerm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  have hneW : ∀ r : Reg, r ≠ .t0 → r ≠ .t1 → r ≠ .t2 → r ≠ .x26 →
      r ≠ w0 ∧ r ≠ w1 ∧ r ≠ w2 ∧ r ≠ w3 := fun r h0 h1 h2 h26 =>
    let ⟨a, b, c, d⟩ := hW r h0 h1 h2 h26; ⟨a.symm, b.symm, c.symm, d.symm⟩
  have hbAl : isAligned .W32 (a2Ptr + BitVec.ofNat 32 bOff) = true := by
    rw [show bOff = 4 * (bOff / 4) by omega]; exact isAligned_add_mul4 ha2Al (bOff / 4)
  have hspAl : isAligned .W32 (a1Ptr + BitVec.ofNat 32 spOff) = true := by
    rw [show spOff = 4 * (spOff / 4) by omega]; exact isAligned_add_mul4 ha1Al (spOff / 4)
  have hi64 : ∀ n : Nat, (Int64.ofNat n).toBitVec.setWidth 32 = BitVec.ofNat 32 n := fun n => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    exact Nat.mod_mod_of_dvd n (by decide)
  obtain ⟨Fb, hFb⟩ := hbRead
  obtain ⟨Fm, hFm, hFmSet⟩ := wordsAt_split sp frame idx hidx d.dmem R hmem
  rw [haddr] at hFm hFmSet
  -- 1. lw x27, bOff(a2); mul a3, s0, x27; mulhu ra, s0, x27
  refine reloc_lw_step (off := off) (sz := 4) (rd := .x27) (rs1 := .a2) (imm := Int64.ofNat bOff)
    (v := bVal) (R := Fb) hal hfit (by omega) (decodeAt_of_hws hoffEv hlwB)
    (by rw [ha2, hi64]; exact hFb) (by rw [ha2, hi64]; exact hbAl) ?_
  let ops1 : List (Nat × Operation) := [(4, .MUL .a3 .s0 .x27), (4, .MULHU .ra .s0 .x27)]
  refine reloc_aluBlock_step ops1 hal hfit (decodeAluBlock_of_hws (by omega) hmul0) ?_
  have h12 : off + 4 + blockByteSize ops1 = off + 12 := by simp [ops1, blockByteSize]
  rw [h12]
  obtain ⟨rf1, hrf1⟩ : ∃ r, evalAluOps (d.regs.set .x27 bVal) ops1 = r := ⟨_, rfl⟩
  rw [hrf1]
  have hrf1E : rf1.get .a3 = x4.l0 * bVal ∧ rf1.get .ra = rvMulhu x4.l0 bVal ∧
      rf1.get .x27 = bVal ∧ rf1.get .a1 = a1Ptr ∧ rf1.get .a2 = a2Ptr ∧
      rf1.get .sp = sp ∧ rf1.get .a0 = d.regs.get .a0 ∧
      rf1.get .s0 = x4.l0 ∧ rf1.get .s1 = x4.l1 ∧ rf1.get .gp = x4.l2 ∧ rf1.get .tp = x4.l3 ∧
      rf1.get w0 = d.regs.get w0 ∧ rf1.get w1 = d.regs.get w1 ∧
      rf1.get w2 = d.regs.get w2 ∧ rf1.get w3 = d.regs.get w3 := by
    rw [← hrf1]; dsimp only [ops1, evalAluOps, evalAluOp32]
    have g0 : ∀ r v1 v2, r ≠ .a3 → r ≠ .ra → r ≠ .x27 →
        (((d.regs.set .x27 bVal).set .a3 v1).set .ra v2).get r = d.regs.get r :=
      fun r v1 v2 h1 h2 h3 => by
        rw [RegFile.get_set_of_ne _ h2.symm, RegFile.get_set_of_ne _ h1.symm,
          RegFile.get_set_of_ne _ h3.symm]
    have hx : (d.regs.set .x27 bVal).get .x27 = bVal := RegFile.get_set_same _ (by decide) _
    have hs : (d.regs.set .x27 bVal).get .s0 = x4.l0 := by
      rw [RegFile.get_set_of_ne _ (by decide), hs0]
    have hsA : ∀ v, ((d.regs.set .x27 bVal).set .a3 v).get .s0 = x4.l0 := fun v => by
      rw [RegFile.get_set_of_ne _ (by decide), hs]
    have hxA : ∀ v, ((d.regs.set .x27 bVal).set .a3 v).get .x27 = bVal := fun v => by
      rw [RegFile.get_set_of_ne _ (by decide), hx]
    refine ⟨by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hs, hx],
      by rw [RegFile.get_set_same _ (by decide), hsA, hxA],
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hx],
      (g0 .a1 _ _ (by decide) (by decide) (by decide)).trans ha1,
      (g0 .a2 _ _ (by decide) (by decide) (by decide)).trans ha2,
      (g0 .sp _ _ (by decide) (by decide) (by decide)).trans hsp,
      g0 .a0 _ _ (by decide) (by decide) (by decide),
      (g0 .s0 _ _ (by decide) (by decide) (by decide)).trans hs0,
      (g0 .s1 _ _ (by decide) (by decide) (by decide)).trans hs1,
      (g0 .gp _ _ (by decide) (by decide) (by decide)).trans hgp,
      (g0 .tp _ _ (by decide) (by decide) (by decide)).trans htp,
      g0 w0 _ _ (hW .a3 (by decide) (by decide) (by decide) (by decide)).1
        (hW .ra (by decide) (by decide) (by decide) (by decide)).1
        (hW .x27 (by decide) (by decide) (by decide) (by decide)).1,
      g0 w1 _ _ (hW .a3 (by decide) (by decide) (by decide) (by decide)).2.1
        (hW .ra (by decide) (by decide) (by decide) (by decide)).2.1
        (hW .x27 (by decide) (by decide) (by decide) (by decide)).2.1,
      g0 w2 _ _ (hW .a3 (by decide) (by decide) (by decide) (by decide)).2.2.1
        (hW .ra (by decide) (by decide) (by decide) (by decide)).2.2.1
        (hW .x27 (by decide) (by decide) (by decide) (by decide)).2.2.1,
      g0 w3 _ _ (hW .a3 (by decide) (by decide) (by decide) (by decide)).2.2.2
        (hW .ra (by decide) (by decide) (by decide) (by decide)).2.2.2
        (hW .x27 (by decide) (by decide) (by decide) (by decide)).2.2.2⟩
  -- 2. Join helper: delegate to `c0Step_join`
  let hJoin := c0Step_join (subrBase := subrBase) (sp := sp) (a1Ptr := a1Ptr) (a2Ptr := a2Ptr)
    (x4 := x4) (bVal := bVal) (frame := frame) (off := off) (bOff := bOff) (spOff := spOff)
    (idx := idx) (pass1 := pass1) (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (d := d) (R := R)
    (tr := tr) hal hfit hidx hoffEv hbound hwPerm hwmacs
  -- 3. bltz a0, +32
  refine reloc_blt_step (off := off + 12) (sz := 4) (rs1 := .a0) (rs2 := .x0) (delta := 32)
    hal hfit (by omega) (decodeAt_of_hws (by omega) hblt)
    (fun _ => by rw [show (32 : Int64).toInt = 32 from rfl]; omega)
    (fun _ => by rw [show (32 : Int64).toInt = 32 from rfl]; omega)
    (fun _ => by rw [show (32 : Int64).toInt = 32 from rfl]; omega) ?_
  have hbltE : (rf1.get .a0).slt (rf1.get .x0) = pass1 := by
    rw [hrf1E.2.2.2.2.2.2.1, show rf1.get .x0 = 0#32 from rfl]; exact hpass
  rw [hbltE]
  cases pass1 with
  | true =>
    simp only [↓reduceIte]
    have h44 : (((off + 12 : Nat) : Int) + (32 : Int64).toInt).toNat = off + 44 := by
      have : (32 : Int64).toInt = 32 := rfl; omega
    rw [h44]
    refine reloc_aluBlock_step [(2, .ADD .a3 .a3 w0)] hal hfit
      (decodeAluBlock_of_hws (by omega) hadd1) ?_
    have h46 : off + 44 + blockByteSize [(2, .ADD .a3 .a3 w0)] = off + 46 := by
      simp [blockByteSize]
    rw [h46]
    obtain ⟨rfP1, hrfP1⟩ : ∃ r, evalAluOps rf1 [(2, .ADD .a3 .a3 w0)] = r := ⟨_, rfl⟩
    let wNew := x4.l0 * bVal + d.regs.get w0
    have hrfP1E : rfP1.get .a3 = wNew ∧ ∀ r, r ≠ .a3 → rfP1.get r = rf1.get r := by
      rw [← hrfP1]; dsimp only [evalAluOps, evalAluOp32, wNew]
      exact ⟨by rw [RegFile.get_set_same _ (by decide), hrf1E.1, hrf1E.2.2.2.2.2.2.2.2.2.2.2.1],
        fun r hr => RegFile.get_set_of_ne _ hr.symm _⟩
    rw [hrfP1]
    refine reloc_sw_step (off := off + 46) (sz := 2) (rs1 := .a1) (rs2 := .a3)
      (imm := Int64.ofNat spOff) (old := frame[idx]'hidx) (R := Fm) hal hfit (by omega)
      (decodeAt_of_hws (by omega) hsw1)
      (by rw [(hrfP1E.2 .a1 (by decide)).trans hrf1E.2.2.2.1, hi64]; exact hFm)
      (by rw [(hrfP1E.2 .a1 (by decide)).trans hrf1E.2.2.2.1, hi64]; exact hspAl) fun dm' hdm' => ?_
    have hdmSet : dm' =⋆ wordsAt sp (frame.set idx wNew) ⋆ R := by
      apply hFmSet; rw [(hrfP1E.2 .a1 (by decide)).trans hrf1E.2.2.2.1, hrfP1E.1, hi64] at hdm'
      exact hdm'
    let opsC1 : List (Nat × Operation) := [(4, .SLTU .a4 .a3 w0), (4, .ADD .ra .ra .a4)]
    refine reloc_aluBlock_step opsC1 hal hfit (decodeAluBlock_of_hws (by omega) hc1) ?_
    have h56 : off + 46 + 2 + blockByteSize opsC1 = off + 56 := by simp [opsC1, blockByteSize]
    rw [h56]
    obtain ⟨rfJ, hrfJ⟩ : ∃ r, evalAluOps rfP1 opsC1 = r := ⟨_, rfl⟩
    have hrfJE : rfJ.get .ra = rvMulhu x4.l0 bVal + cond (wNew.ult (d.regs.get w0)) 1#32 0#32 ∧
        ∀ r, r ≠ .a4 → r ≠ .ra → rfJ.get r = rfP1.get r := by
      rw [← hrfJ]; dsimp only [opsC1, evalAluOps, evalAluOp32]
      have ha3W := (hW .a3 (by decide) (by decide) (by decide) (by decide)).1
      refine ⟨by rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide), hrfP1E.1, (hrfP1E.2 .ra (by decide)).trans hrf1E.2.1,
          (hrfP1E.2 w0 ha3W).trans hrf1E.2.2.2.2.2.2.2.2.2.2.2.1],
        fun r h1 h2 => by rw [RegFile.get_set_of_ne _ h2.symm, RegFile.get_set_of_ne _ h1.symm]⟩
    rw [hrfJ]
    have ha3W := hW .a3 (by decide) (by decide) (by decide) (by decide)
    have ha4W := hW .a4 (by decide) (by decide) (by decide) (by decide)
    have hraW := hW .ra (by decide) (by decide) (by decide) (by decide)
    have hhead : wNew.toNat + 2 ^ 32 * (rfJ.get .ra).toNat =
        x4.l0.toNat * bVal.toNat + 0 + (d.regs.get w0).toNat := by
      rw [hrfJE.1]
      have hm := u32_mul_exact x4.l0 bVal; have hhi := u32_mul_hi_le x4.l0 bVal
      obtain ⟨ha, hc⟩ := u32_add_cond_spec (x4.l0 * bVal) (d.regs.get w0)
      have hadd : (rvMulhu x4.l0 bVal + cond (wNew.ult (d.regs.get w0)) 1#32 0#32).toNat =
          (rvMulhu x4.l0 bVal).toNat + (cond (wNew.ult (d.regs.get w0)) 1#32 0#32).toNat := by
        dsimp only [wNew] at *
        rw [BitVec.toNat_add]; omega
      dsimp only [wNew] at hadd ⊢; omega
    refine hJoin rfJ dm' _ wNew
      ((hrfJE.2 .x27 (by decide) (by decide)).trans ((hrfP1E.2 .x27 (by decide)).trans hrf1E.2.2.1))
      ((hrfJE.2 .sp (by decide) (by decide)).trans ((hrfP1E.2 .sp (by decide)).trans
        hrf1E.2.2.2.2.2.1))
      ((hrfJE.2 .a0 (by decide) (by decide)).trans ((hrfP1E.2 .a0 (by decide)).trans
        hrf1E.2.2.2.2.2.2.1))
      ((hrfJE.2 .a1 (by decide) (by decide)).trans ((hrfP1E.2 .a1 (by decide)).trans hrf1E.2.2.2.1))
      ((hrfJE.2 .a2 (by decide) (by decide)).trans ((hrfP1E.2 .a2 (by decide)).trans
        hrf1E.2.2.2.2.1))
      ((hrfJE.2 .s0 (by decide) (by decide)).trans ((hrfP1E.2 .s0 (by decide)).trans
        hrf1E.2.2.2.2.2.2.2.1))
      ((hrfJE.2 .s1 (by decide) (by decide)).trans ((hrfP1E.2 .s1 (by decide)).trans
        hrf1E.2.2.2.2.2.2.2.2.1))
      ((hrfJE.2 .gp (by decide) (by decide)).trans ((hrfP1E.2 .gp (by decide)).trans
        hrf1E.2.2.2.2.2.2.2.2.2.1))
      ((hrfJE.2 .tp (by decide) (by decide)).trans ((hrfP1E.2 .tp (by decide)).trans
        hrf1E.2.2.2.2.2.2.2.2.2.2.1))
      ((hrfJE.2 w0 ha4W.1 hraW.1).trans ((hrfP1E.2 w0 ha3W.1).trans hrf1E.2.2.2.2.2.2.2.2.2.2.2.1))
      ((hrfJE.2 w1 ha4W.2.1 hraW.2.1).trans ((hrfP1E.2 w1 ha3W.2.1).trans
        hrf1E.2.2.2.2.2.2.2.2.2.2.2.2.1))
      ((hrfJE.2 w2 ha4W.2.2.1 hraW.2.2.1).trans ((hrfP1E.2 w2 ha3W.2.2.1).trans
        hrf1E.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
      ((hrfJE.2 w3 ha4W.2.2.2 hraW.2.2.2).trans ((hrfP1E.2 w3 ha3W.2.2.2).trans
        hrf1E.2.2.2.2.2.2.2.2.2.2.2.2.2.2))
      hdmSet hhead ?_
    rw [ha2, (hrfP1E.2 .a1 (by decide)).trans hrf1E.2.2.2.1]
    have h48 : off + 46 + 2 = off + 48 := by omega
    have h52 : off + 48 + 4 = off + 52 := by omega
    simp only [ops1, opsC1, aluBlockLeak, hi64, h48, h52, ↓reduceIte, List.append_assoc,
      List.cons_append, List.nil_append]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h16 : off + 12 + 4 = off + 16 := by omega
    rw [h16]
    refine reloc_lw_step (off := off + 16) (sz := 4) (rd := .a4) (rs1 := .a1) (imm :=
      Int64.ofNat spOff)
      (v := frame[idx]'hidx) (R := Fm) hal hfit (by omega) (decodeAt_of_hws (by omega) hlwM)
      (by rw [hrf1E.2.2.2.1, hi64]; exact hFm) (by rw [hrf1E.2.2.2.1, hi64]; exact hspAl) ?_
    let ops2 : List (Nat × Operation) :=
      [(4, .ADD .a3 .a3 .a4), (4, .SLTU .a5 .a3 .a4), (2, .ADD .a3 .a3 w0)]
    refine reloc_aluBlock_step ops2 hal hfit (decodeAluBlock_of_hws (by omega) hadd2) ?_
    have h30 : off + 16 + 4 + blockByteSize ops2 = off + 30 := by simp [ops2, blockByteSize]
    rw [h30]
    obtain ⟨rf2, hrf2⟩ : ∃ r, evalAluOps (rf1.set .a4 (frame[idx]'hidx)) ops2 = r := ⟨_, rfl⟩
    let mOld := frame[idx]'hidx
    let s1 := x4.l0 * bVal + mOld
    let c1 := cond (s1.ult mOld) 1#32 0#32
    let wNew := s1 + d.regs.get w0
    have hrf2E : rf2.get .a3 = wNew ∧ rf2.get .a5 = c1 ∧
        ∀ r, r ≠ .a3 → r ≠ .a4 → r ≠ .a5 → rf2.get r = rf1.get r := by
      rw [← hrf2]; dsimp only [ops2, evalAluOps, evalAluOp32, mOld, s1, c1, wNew]
      have ha4 : (rf1.set .a4 (frame[idx]'hidx)).get .a4 = frame[idx]'hidx :=
        RegFile.get_set_same _ (by decide) _
      have ha3 : (rf1.set .a4 (frame[idx]'hidx)).get .a3 = x4.l0 * bVal := by
        rw [RegFile.get_set_of_ne _ (by decide), hrf1E.1]
      have ha3_1 : ((rf1.set .a4 (frame[idx]'hidx)).set .a3
          ((rf1.set .a4 (frame[idx]'hidx)).get .a3 +
            (rf1.set .a4 (frame[idx]'hidx)).get .a4)).get .a3 =
          x4.l0 * bVal + frame[idx]'hidx := by
        rw [RegFile.get_set_same _ (by decide), ha3, ha4]
      have hw0_2 : ∀ v2 v3, (((rf1.set .a4 (frame[idx]'hidx)).set .a3 v2).set .a5 v3).get w0 =
          d.regs.get w0 := fun v2 v3 => by
        rw [RegFile.get_set_of_ne _ (hneW .a5 (by decide) (by decide) (by decide) (by decide)).1,
          RegFile.get_set_of_ne _ (hneW .a3 (by decide) (by decide) (by decide) (by decide)).1,
          RegFile.get_set_of_ne _ (hneW .a4 (by decide) (by decide) (by decide) (by decide)).1,
          hrf1E.2.2.2.2.2.2.2.2.2.2.2.1]
      refine ⟨by rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
          ha3_1, hw0_2],
        by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), ha3_1,
          RegFile.get_set_of_ne _ (by decide), ha4],
        fun r h1 h2 h3 => by rw [RegFile.get_set_of_ne _ h1.symm, RegFile.get_set_of_ne _ h3.symm,
          RegFile.get_set_of_ne _ h1.symm, RegFile.get_set_of_ne _ h2.symm]⟩
    rw [hrf2]
    refine reloc_sw_step (off := off + 30) (sz := 2) (rs1 := .a1) (rs2 := .a3)
      (imm := Int64.ofNat spOff) (old := frame[idx]'hidx) (R := Fm) hal hfit (by omega)
      (decodeAt_of_hws (by omega) hsw2)
      (by rw [(hrf2E.2.2 .a1 (by decide) (by decide) (by decide)).trans hrf1E.2.2.2.1,
        hi64]; exact hFm)
      (by rw [(hrf2E.2.2 .a1 (by decide) (by decide) (by decide)).trans hrf1E.2.2.2.1,
        hi64]; exact hspAl)
      fun dm' hdm' => ?_
    have hdmSet : dm' =⋆ wordsAt sp (frame.set idx wNew) ⋆ R := by
      apply hFmSet
      rw [(hrf2E.2.2 .a1 (by decide) (by decide) (by decide)).trans hrf1E.2.2.2.1, hrf2E.1,
        hi64] at hdm'
      exact hdm'
    let opsC2 : List (Nat × Operation) :=
      [(4, .SLTU .a4 .a3 w0), (2, .ADD .ra .ra .a5), (2, .ADD .ra .ra .a4)]
    refine reloc_aluBlock_step opsC2 hal hfit (decodeAluBlock_of_hws (by omega) hc2) ?_
    have h40 : off + 30 + 2 + blockByteSize opsC2 = off + 40 := by simp [opsC2, blockByteSize]
    rw [h40]
    obtain ⟨rfJ, hrfJ⟩ : ∃ r, evalAluOps rf2 opsC2 = r := ⟨_, rfl⟩
    have ha3W := hW .a3 (by decide) (by decide) (by decide) (by decide)
    have ha4W := hW .a4 (by decide) (by decide) (by decide) (by decide)
    have ha5W := hW .a5 (by decide) (by decide) (by decide) (by decide)
    have hraW := hW .ra (by decide) (by decide) (by decide) (by decide)
    have hrfJE : rfJ.get .ra = rvMulhu x4.l0 bVal + c1 + cond (wNew.ult (d.regs.get w0)) 1#32 0#32 ∧
        ∀ r, r ≠ .a4 → r ≠ .ra → rfJ.get r = rf2.get r := by
      rw [← hrfJ]; dsimp only [opsC2, evalAluOps, evalAluOp32]
      refine ⟨by rw [RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide), hrf2E.1, hrf2E.2.1,
          (hrf2E.2.2 .ra (by decide) (by decide) (by decide)).trans hrf1E.2.1,
          (hrf2E.2.2 w0 ha3W.1 ha4W.1 ha5W.1).trans hrf1E.2.2.2.2.2.2.2.2.2.2.2.1],
        fun r h1 h2 => by rw [RegFile.get_set_of_ne _ h2.symm, RegFile.get_set_of_ne _ h2.symm,
          RegFile.get_set_of_ne _ h1.symm]⟩
    rw [hrfJ]
    refine reloc_jal_step (off := off + 40) (sz := 2) (rd := .x0) (delta := 16)
      hal hfit (by omega) (decodeAt_of_hws (by omega) hj2)
      (by rw [show (16 : Int64).toInt = 16 from rfl]; omega)
      (by rw [show (16 : Int64).toInt = 16 from rfl]; omega)
      (by rw [show (16 : Int64).toInt = 16 from rfl]; omega) ?_
    have h56 : (((off + 40 : Nat) : Int) + (16 : Int64).toInt).toNat = off + 56 := by
      have : (16 : Int64).toInt = 16 := rfl; omega
    have hx0_j : ∀ v, rfJ.set .x0 v = rfJ := fun v => by simp [RegFile.set]
    rw [h56, hx0_j]
    have hhead : wNew.toNat + 2 ^ 32 * (rfJ.get .ra).toNat =
        x4.l0.toNat * bVal.toNat + (frame[idx]'hidx).toNat + (d.regs.get w0).toNat := by
      rw [hrfJE.1]; exact p2_head_arith x4.l0 bVal (frame[idx]'hidx) (d.regs.get w0)
    refine hJoin rfJ dm' _ wNew
      ((hrfJE.2 .x27 (by decide) (by decide)).trans ((hrf2E.2.2 .x27 (by decide) (by decide)
        (by decide)).trans hrf1E.2.2.1))
      ((hrfJE.2 .sp (by decide) (by decide)).trans ((hrf2E.2.2 .sp (by decide) (by decide)
        (by decide)).trans hrf1E.2.2.2.2.2.1))
      ((hrfJE.2 .a0 (by decide) (by decide)).trans ((hrf2E.2.2 .a0 (by decide) (by decide)
        (by decide)).trans hrf1E.2.2.2.2.2.2.1))
      ((hrfJE.2 .a1 (by decide) (by decide)).trans ((hrf2E.2.2 .a1 (by decide) (by decide)
        (by decide)).trans hrf1E.2.2.2.1))
      ((hrfJE.2 .a2 (by decide) (by decide)).trans ((hrf2E.2.2 .a2 (by decide) (by decide)
        (by decide)).trans hrf1E.2.2.2.2.1))
      ((hrfJE.2 .s0 (by decide) (by decide)).trans ((hrf2E.2.2 .s0 (by decide) (by decide)
        (by decide)).trans hrf1E.2.2.2.2.2.2.2.1))
      ((hrfJE.2 .s1 (by decide) (by decide)).trans ((hrf2E.2.2 .s1 (by decide) (by decide)
        (by decide)).trans hrf1E.2.2.2.2.2.2.2.2.1))
      ((hrfJE.2 .gp (by decide) (by decide)).trans ((hrf2E.2.2 .gp (by decide) (by decide)
        (by decide)).trans hrf1E.2.2.2.2.2.2.2.2.2.1))
      ((hrfJE.2 .tp (by decide) (by decide)).trans ((hrf2E.2.2 .tp (by decide) (by decide)
        (by decide)).trans hrf1E.2.2.2.2.2.2.2.2.2.2.1))
      ((hrfJE.2 w0 ha4W.1 hraW.1).trans ((hrf2E.2.2 w0 ha3W.1 ha4W.1 ha5W.1).trans
        hrf1E.2.2.2.2.2.2.2.2.2.2.2.1))
      ((hrfJE.2 w1 ha4W.2.1 hraW.2.1).trans ((hrf2E.2.2 w1 ha3W.2.1 ha4W.2.1 ha5W.2.1).trans
        hrf1E.2.2.2.2.2.2.2.2.2.2.2.2.1))
      ((hrfJE.2 w2 ha4W.2.2.1 hraW.2.2.1).trans ((hrf2E.2.2 w2 ha3W.2.2.1 ha4W.2.2.1
        ha5W.2.2.1).trans hrf1E.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
      ((hrfJE.2 w3 ha4W.2.2.2 hraW.2.2.2).trans ((hrf2E.2.2 w3 ha3W.2.2.2 ha4W.2.2.2
        ha5W.2.2.2).trans hrf1E.2.2.2.2.2.2.2.2.2.2.2.2.2.2))
      hdmSet hhead ?_
    rw [ha2, hrf1E.2.2.2.1, (hrf2E.2.2 .a1 (by decide) (by decide) (by decide)).trans hrf1E.2.2.2.1]
    have h20 : off + 16 + 4 = off + 20 := by omega
    have h24 : off + 20 + 4 = off + 24 := by omega
    have h28 : off + 24 + 4 = off + 28 := by omega
    have h32 : off + 30 + 2 = off + 32 := by omega
    have h36 : off + 32 + 4 = off + 36 := by omega
    have h38 : off + 36 + 2 = off + 38 := by omega
    simp only [ops1, ops2, opsC2, aluBlockLeak, hi64, h20, h24, h28, h32, h36, h38,
      Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]

noncomputable def c0Loop2xLeak (base a2Ptr a1Ptr : BitVec 32) (pass1 : Bool) (last : Bool) :
  LeakTrace 32 :=
  c0StepLeak base a2Ptr a1Ptr 0x2c 0 0 pass1 .t0 .t1 .t2 .x26 ++
  c0StepLeak base a2Ptr a1Ptr 0xac 4 4 pass1 .t1 .t2 .x26 .t0 ++
  [LeakEvent.fetch (base + 0x12c#32) 2, .fetch (base + 0x12e#32) 2, .fetch (base + 0x130#32) 2,
   .fetch (base + 0x132#32) 2, .fetch (base + 0x134#32) 2, .fetch (base + 0x136#32) 2,
   .fetch (base + 0x138#32) 2, .fetch (base + 0x13a#32) 2,
   .fetch (base + 0x13c#32) 4, .branch (!pass1)] ++
  (if pass1 then
    [LeakEvent.fetch (base + 0x140#32) 2, .fetch (base + 0x142#32) 4, .branch (!last)]
  else
    [LeakEvent.fetch (base + 0x15e#32) 2, .fetch (base + 0x160#32) 4, .branch (!last)])

noncomputable def c0PassLeak (base x4Ptr a1Base yPtr : BitVec 32) (pass1 : Bool) : LeakTrace 32 :=
  [LeakEvent.fetch (base + 0x10#32) 4, .load x4Ptr .W32,
   .fetch (base + 0x14#32) 4, .load (x4Ptr + 4#32) .W32,
   .fetch (base + 0x18#32) 4, .load (x4Ptr + 8#32) .W32,
   .fetch (base + 0x1c#32) 4, .load (x4Ptr + 12#32) .W32,
   .fetch (base + 0x20#32) 2, .fetch (base + 0x22#32) 2, .fetch (base + 0x24#32) 2,
   .fetch (base + 0x26#32) 2, .fetch (base + 0x28#32) 2, .fetch (base + 0x2a#32) 2] ++
  c0Loop2xLeak base yPtr a1Base pass1 false ++
  c0Loop2xLeak base (yPtr + 8#32) (a1Base + 8#32) pass1 false ++
  c0Loop2xLeak base (yPtr + 16#32) (a1Base + 16#32) pass1 false ++
  c0Loop2xLeak base (yPtr + 24#32) (a1Base + 24#32) pass1 true

/-- One 2-limb iteration of `.Lc0m_2x` (`0x2c -> 0x2c` or exit `0x146`/`0x164`). -/
theorem c0Loop2x_spec {subrBase sp a1Ptr a2Ptr : BitVec 32}
    {x4 : Fe4} {yA yB : BitVec 32} {frame : List (BitVec 32)}
    {idx : Nat} {pass1 : Bool} {cnt : BitVec 32}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feMulC0Subr.size ≤ 2 ^ 32)
    (ha1Al : isAligned .W32 a1Ptr = true) (ha2Al : isAligned .W32 a2Ptr = true)
    (hlen : frame.length = 20) (hidx : idx + 2 ≤ 20)
    (haddr : sp + BitVec.ofNat 32 (4 * idx) = a1Ptr)
    (hcnt : (pass1 = true ∧ (cnt = -4#32 ∨ cnt = -3#32 ∨ cnt = -2#32 ∨ cnt = -1#32)) ∨
            (pass1 = false ∧ (cnt = 4#32 ∨ cnt = 3#32 ∨ cnt = 2#32 ∨ cnt = 1#32)))
    (hsp : d.regs.get .sp = sp) (ha0 : d.regs.get .a0 = cnt)
    (ha1 : d.regs.get .a1 = a1Ptr) (ha2 : d.regs.get .a2 = a2Ptr)
    (hs0 : d.regs.get .s0 = x4.l0) (hs1 : d.regs.get .s1 = x4.l1)
    (hgp : d.regs.get .gp = x4.l2) (htp : d.regs.get .tp = x4.l3)
    (hyDisj : ∀ fr : List (BitVec 32), fr.length = 20 → ∀ dm, (dm =⋆ wordsAt sp fr ⋆ R) →
      (∃ F, dm =⋆ Eq ((UInt32.ofBitVec yA).At a2Ptr) ⋆ F) ∧
      (∃ F, dm =⋆ Eq ((UInt32.ofBitVec yB).At (a2Ptr + 4#32)) ⋆ F))
    (hmem : d.dmem =⋆ wordsAt sp frame ⋆ R) :
    let nextCnt := if pass1 then cnt + 1#32 else cnt - 1#32
    let last := nextCnt == 0#32
    let nextOff := if last then (if pass1 then 0x146 else 0x164) else 0x2c
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feMulC0Subr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase nextOff ∧
        st.ms.data.regs.get .sp = sp ∧ st.ms.data.regs.get .a0 = nextCnt ∧
        st.ms.data.regs.get .a1 = a1Ptr + 8#32 ∧ st.ms.data.regs.get .a2 = a2Ptr + 8#32 ∧
        st.ms.data.regs.get .s0 = x4.l0 ∧ st.ms.data.regs.get .s1 = x4.l1 ∧
        st.ms.data.regs.get .gp = x4.l2 ∧ st.ms.data.regs.get .tp = x4.l3 ∧
        (∃ wA wB : BitVec 32,
          (st.ms.data.dmem =⋆ wordsAt sp ((frame.set idx wA).set (idx + 1) wB) ⋆ R) ∧
          wA.toNat + 2 ^ 32 * wB.toNat +
            2 ^ 64 * ((st.ms.data.regs.get .t0).toNat + 2 ^ 32 * (st.ms.data.regs.get .t1).toNat +
              2 ^ 64 * (st.ms.data.regs.get .t2).toNat +
                2 ^ 96 * (st.ms.data.regs.get .x26).toNat) =
            (if pass1 then 0 else (frame[idx]'(by omega)).toNat + 2 ^ 32 * (frame[idx +
              1]'(by omega)).toNat) +
            ((d.regs.get .t0).toNat + 2 ^ 32 * (d.regs.get .t1).toNat +
              2 ^ 64 * (d.regs.get .t2).toNat + 2 ^ 96 * (d.regs.get .x26).toNat) +
            x4.val * yA.toNat + 2 ^ 32 * (x4.val * yB.toNat)) ∧
        st.leak = tr ++ c0Loop2xLeak subrBase a2Ptr a1Ptr pass1 last)
      ⟨⟨d, pcAt subrBase 0x2c⟩, tr⟩ := by
  have hsz := feMulC0Subr_size
  have hslt : cnt.slt 0#32 = pass1 := by
    rcases hcnt with ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩ <;> decide
  have haddr1 : sp + BitVec.ofNat 32 (4 * (idx + 1)) = a1Ptr + BitVec.ofNat 32 4 := by
    rw [← haddr, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine eventually_trans _ _ _ _
    (c0Step_spec (idx := idx) (bOff := 0) (spOff := 0) (pass1 := pass1)
      hal hfit ha1Al ha2Al (by decide) (by decide) (by omega) (by simpa using haddr)
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (by rw [ha0]; exact hslt) checkC0Step_0
      hsp ha1 ha2 hs0 hs1 hgp htp (by simpa using (hyDisj frame hlen d.dmem hmem).1) hmem) ?_
  rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, hsp1, ha01, ha11, ha21, hs01, hs11, hgp1, htp1, ⟨wA, hdm1, hvA⟩,
    hlk1⟩
  dsimp only at hpc1 hsp1 ha01 ha11 ha21 hs01 hs11 hgp1 htp1 hdm1 hvA hlk1
  subst hpc1 hlk1
  have hlen1 : (frame.set idx wA).length = 20 := by simp [hlen]
  refine eventually_trans _ _ _ _
    (c0Step_spec (idx := idx + 1) (bOff := 4) (spOff := 4) (pass1 := pass1)
      hal hfit ha1Al ha2Al (by decide) (by decide) (by omega) haddr1
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩) (by rw [ha01, ha0]; exact hslt) checkC0Step_1
      hsp1 ha11 ha21 hs01 hs11 hgp1 htp1 (hyDisj _ hlen1 d1.dmem hdm1).2 hdm1) ?_
  rintro ⟨⟨d2, pc2⟩, tr2⟩ ⟨hpc2, hsp2, ha02, ha12, ha22, hs02, hs12, hgp2, htp2, ⟨wB, hdm2, hvB⟩,
    hlk2⟩
  dsimp only at hpc2 hsp2 ha02 ha12 ha22 hs02 hs12 hgp2 htp2 hdm2 hvB hlk2
  subst hpc2 hlk2
  -- Swap (t0, t2) & (t1, x26) + advance a2, a1 by 8
  let swpOps : List (Nat × Operation) :=
    [(2, .ADD .a3 .x0 .t0), (2, .ADD .t0 .x0 .t2), (2, .ADD .t2 .x0 .a3),
     (2, .ADD .a3 .x0 .t1), (2, .ADD .t1 .x0 .x26), (2, .ADD .x26 .x0 .a3),
     (2, .ADDI .a2 .a2 (.int64 8)), (2, .ADDI .a1 .a1 (.int64 8))]
  refine reloc_aluBlock_step swpOps hal hfit (decodeAluBlock_of_hws (by decide) (by decide)) ?_
  have h13c : 0x12c + blockByteSize swpOps = 0x13c := rfl
  rw [h13c]
  obtain ⟨rfS, hrfS⟩ : ∃ r, evalAluOps d2.regs swpOps = r := ⟨_, rfl⟩
  have hrfSE : rfS.get .t0 = d2.regs.get .t2 ∧ rfS.get .t1 = d2.regs.get .x26 ∧
      rfS.get .t2 = d2.regs.get .t0 ∧ rfS.get .x26 = d2.regs.get .t1 ∧
      rfS.get .a2 = a2Ptr + 8#32 ∧ rfS.get .a1 = a1Ptr + 8#32 ∧
      rfS.get .sp = sp ∧ rfS.get .a0 = cnt ∧
      rfS.get .s0 = x4.l0 ∧ rfS.get .s1 = x4.l1 ∧ rfS.get .gp = x4.l2 ∧ rfS.get .tp = x4.l3 := by
    rw [← hrfS]; rcases d2 with ⟨rf, _, _⟩; cases rf
    dsimp only [swpOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set]
      at hsp2 ha02 ha01 ha0 ha12 ha22 hs02 hs12 hgp2 htp2 ⊢
    rw [hsp2, ha02, ha01, ha0, ha12, ha22, hs02, hs12, hgp2, htp2]
    exact ⟨by simp, by simp, by simp, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hrfS]
  have hget1 : (frame.set idx wA)[idx + 1]'(by omega) = frame[idx + 1]'(by omega) :=
    List.getElem_set_ne (by omega) _
  rw [hget1] at hvB
  -- bgez a0, +34
  refine reloc_bge_step (off := 0x13c) (sz := 4) (rs1 := .a0) (rs2 := .x0) (delta := 34)
    hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
    (fun _ => by rw [show (34 : Int64).toInt =
      34 from rfl]; decide) (fun _ => by rw [show (34 : Int64).toInt = 34 from rfl]; omega)
    (fun _ => by rw [show (34 : Int64).toInt = 34 from rfl]; decide) ?_
  have hbge : (!(rfS.get .a0).slt (rfS.get .x0)) = !pass1 := by
    rw [hrfSE.2.2.2.2.2.2.2.1, show rfS.get .x0 = 0#32 from rfl, hslt]
  rw [hbge]
  cases pass1 with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine reloc_aluBlock_step [(2, .ADDI .a0 .a0 (.int64 1))] hal hfit
      (decodeAluBlock_of_hws (by decide) (by decide)) ?_
    have h142 : 0x13c + 4 + blockByteSize [(2, .ADDI .a0 .a0 (.int64 1))] = 0x142 := rfl
    rw [h142]
    obtain ⟨rfN, hrfN⟩ : ∃ r, evalAluOps rfS [(2, .ADDI .a0 .a0 (.int64 1))] = r := ⟨_, rfl⟩
    have hrfNE : rfN.get .a0 = cnt + 1#32 ∧ ∀ r, r ≠ .a0 → rfN.get r = rfS.get r := by
      rw [← hrfN]; dsimp only [evalAluOps, evalAluOp32]
      exact ⟨by rw [RegFile.get_set_same _ (by decide), hrfSE.2.2.2.2.2.2.2.1]; rfl,
        fun r hr => RegFile.get_set_of_ne _ hr.symm _⟩
    rw [hrfN]
    refine reloc_bne_step (off := 0x142) (sz := 4) (rs1 := .a0) (rs2 := .x0) (delta := -278)
      hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
      (fun _ => by rw [show (-278 : Int64).toInt = -278 from rfl]; decide)
      (fun _ => by rw [show (-278 : Int64).toInt = -278 from rfl]; omega)
      (fun _ => by rw [show (-278 : Int64).toInt = -278 from rfl]; decide) ?_
    have hbne : (rfN.get .a0 != rfN.get .x0) = !((cnt + 1#32) == 0#32) := by
      rw [hrfNE.1, show rfN.get .x0 = 0#32 from rfl]; rfl
    have h278pc : (((0x142 : Nat) : Int) + (-278 : Int64).toInt).toNat = 0x2c := by
      rw [show (-278 : Int64).toInt = -278 from rfl]; decide
    rw [hbne, h278pc]
    refine .done _ ⟨by cases (cnt + 1#32 == 0#32) <;> rfl,
      (hrfNE.2 .sp (by decide)).trans hrfSE.2.2.2.2.2.2.1, hrfNE.1,
      (hrfNE.2 .a1 (by decide)).trans hrfSE.2.2.2.2.2.1,
      (hrfNE.2 .a2 (by decide)).trans hrfSE.2.2.2.2.1,
      (hrfNE.2 .s0 (by decide)).trans hrfSE.2.2.2.2.2.2.2.2.1,
      (hrfNE.2 .s1 (by decide)).trans hrfSE.2.2.2.2.2.2.2.2.2.1,
      (hrfNE.2 .gp (by decide)).trans hrfSE.2.2.2.2.2.2.2.2.2.2.1,
      (hrfNE.2 .tp (by decide)).trans hrfSE.2.2.2.2.2.2.2.2.2.2.2,
      ⟨wA, wB, hdm2, by
        dsimp only
        rw [(hrfNE.2 .t0 (by decide)).trans hrfSE.1, (hrfNE.2 .t1 (by decide)).trans hrfSE.2.1,
          (hrfNE.2 .t2 (by decide)).trans hrfSE.2.2.1,
            (hrfNE.2 .x26 (by decide)).trans hrfSE.2.2.2.1]
        simp only [↓reduceIte] at hvA hvB ⊢; omega⟩, ?_⟩
    simp only [c0Loop2xLeak, swpOps, aluBlockLeak, Bool.not_true, ↓reduceIte,
      List.append_assoc, List.cons_append, List.nil_append]
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    have h15e : (((0x13c : Nat) : Int) + (34 : Int64).toInt).toNat = 0x15e := by
      rw [show (34 : Int64).toInt = 34 from rfl]; decide
    rw [h15e]
    refine reloc_aluBlock_step [(2, .ADDI .a0 .a0 (.int64 (-1)))] hal hfit
      (decodeAluBlock_of_hws (by decide) (by decide)) ?_
    have h160 : 0x15e + blockByteSize [(2, .ADDI .a0 .a0 (.int64 (-1)))] = 0x160 := rfl
    rw [h160]
    obtain ⟨rfN, hrfN⟩ : ∃ r, evalAluOps rfS [(2, .ADDI .a0 .a0 (.int64 (-1)))] = r := ⟨_, rfl⟩
    have hrfNE : rfN.get .a0 = cnt - 1#32 ∧ ∀ r, r ≠ .a0 → rfN.get r = rfS.get r := by
      rw [← hrfN]; dsimp only [evalAluOps, evalAluOp32]
      refine ⟨by rw [RegFile.get_set_same _ (by decide), hrfSE.2.2.2.2.2.2.2.1]
                 have hm1 : (-1 : Int64).toBitVec.setWidth 32 = -1#32 := rfl
                 rw [hm1, ← BitVec.sub_eq_add_neg],
        fun r hr => RegFile.get_set_of_ne _ hr.symm _⟩
    rw [hrfN]
    refine reloc_bne_step (off := 0x160) (sz := 4) (rs1 := .a0) (rs2 := .x0) (delta := -308)
      hal hfit (by omega) (decodeAt_of_hws (by decide) (by decide))
      (fun _ => by rw [show (-308 : Int64).toInt = -308 from rfl]; decide)
      (fun _ => by rw [show (-308 : Int64).toInt = -308 from rfl]; omega)
      (fun _ => by rw [show (-308 : Int64).toInt = -308 from rfl]; decide) ?_
    have hbne : (rfN.get .a0 != rfN.get .x0) = !((cnt - 1#32) == 0#32) := by
      rw [hrfNE.1, show rfN.get .x0 = 0#32 from rfl]; rfl
    have h308pc : (((0x160 : Nat) : Int) + (-308 : Int64).toInt).toNat = 0x2c := by
      rw [show (-308 : Int64).toInt = -308 from rfl]; decide
    rw [hbne, h308pc]
    refine .done _ ⟨by cases hc : (cnt - 1#32 == 0#32) <;> simp [hc],
      (hrfNE.2 .sp (by decide)).trans hrfSE.2.2.2.2.2.2.1, hrfNE.1,
      (hrfNE.2 .a1 (by decide)).trans hrfSE.2.2.2.2.2.1,
      (hrfNE.2 .a2 (by decide)).trans hrfSE.2.2.2.2.1,
      (hrfNE.2 .s0 (by decide)).trans hrfSE.2.2.2.2.2.2.2.2.1,
      (hrfNE.2 .s1 (by decide)).trans hrfSE.2.2.2.2.2.2.2.2.2.1,
      (hrfNE.2 .gp (by decide)).trans hrfSE.2.2.2.2.2.2.2.2.2.2.1,
      (hrfNE.2 .tp (by decide)).trans hrfSE.2.2.2.2.2.2.2.2.2.2.2,
      ⟨wA, wB, hdm2, by
        dsimp only
        rw [(hrfNE.2 .t0 (by decide)).trans hrfSE.1, (hrfNE.2 .t1 (by decide)).trans hrfSE.2.1,
          (hrfNE.2 .t2 (by decide)).trans hrfSE.2.2.1,
            (hrfNE.2 .x26 (by decide)).trans hrfSE.2.2.2.1]
        simp only [Bool.false_eq_true, ↓reduceIte] at hvA hvB ⊢; omega⟩, ?_⟩
    simp only [c0Loop2xLeak, swpOps, aluBlockLeak, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      List.append_assoc, List.cons_append, List.nil_append]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio
