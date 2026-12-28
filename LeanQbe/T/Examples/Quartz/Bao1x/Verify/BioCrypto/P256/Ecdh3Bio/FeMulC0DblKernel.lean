/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.FeMulC0Step
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.FeMulCompactPass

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


private def c0ZOps : List (Nat × Operation) :=
  [(2, .ADD .a0 .x0 .t2), (2, .ADDI .t0 .x0 (.int64 0)), (2, .ADDI .t1 .x0 (.int64 0)),
   (2, .ADDI .t2 .x0 (.int64 0)), (2, .ADDI .x26 .x0 (.int64 0)), (2, .ADDI .x0 .x0 (.int64 0))]

private def c0POps : List (Nat × Operation) :=
  [(2, .ADD .a0 .x0 .a1), (2, .ADD .a1 .x0 .sp), (2, .ADDI .t2 .x0 (.int64 (-4))),
   (2, .ADDI .x0 .x0 (.int64 0))]

private def c0SetOps : List (Nat × Operation) :=
  [(2, .ADDI .a0 .a0 (.int64 16)), (4, .ADDI .a2 .a2 (.int64 (-32))),
   (4, .ADDI .a1 .sp (.int64 16)), (2, .ADDI .t2 .x0 (.int64 4))]

private noncomputable def checkC0BodyDecs (hws : List (BitVec 16)) : Bool :=
  decide (decodeHwsAt hws (0x10 / 2) = some (4, ⟨.LW .s0 ⟨.a0, .int64 0⟩⟩)) &&
  decide (decodeHwsAt hws (0x14 / 2) = some (4, ⟨.LW .s1 ⟨.a0, .int64 4⟩⟩)) &&
  decide (decodeHwsAt hws (0x18 / 2) = some (4, ⟨.LW .gp ⟨.a0, .int64 8⟩⟩)) &&
  decide (decodeHwsAt hws (0x1c / 2) = some (4, ⟨.LW .tp ⟨.a0, .int64 12⟩⟩)) &&
  decide (decodeHwsAluBlock hws (0x20 / 2) c0ZOps.length = some c0ZOps) &&
  decide (decodeHwsAluBlock hws (0 / 2) 1 = some [(2, .ADDI .sp .sp (.int64 (-80)))]) &&
  decide (decodeHwsAt hws (2 / 2) = some (2, ⟨.SW .ra ⟨.sp, .int64 64⟩⟩)) &&
  decide (decodeHwsAt hws (4 / 2) = some (2, ⟨.SW .a0 ⟨.sp, .int64 68⟩⟩)) &&
  decide (decodeHwsAt hws (6 / 2) = some (2, ⟨.SW .a1 ⟨.sp, .int64 72⟩⟩)) &&
  decide (decodeHwsAluBlock hws (8 / 2) c0POps.length = some c0POps) &&
  decide (decodeHwsAt hws (0x146 / 2) = some (2, ⟨.SW .t0 ⟨.sp, .int64 32⟩⟩)) &&
  decide (decodeHwsAt hws (0x148 / 2) = some (2, ⟨.SW .t1 ⟨.sp, .int64 36⟩⟩)) &&
  decide (decodeHwsAt hws (0x14a / 2) = some (2, ⟨.SW .t2 ⟨.sp, .int64 40⟩⟩)) &&
  decide (decodeHwsAt hws (0x14c / 2) = some (2, ⟨.SW .x26 ⟨.sp, .int64 44⟩⟩)) &&
  decide (decodeHwsAt hws (0x14e / 2) = some (2, ⟨.LW .a0 ⟨.sp, .int64 72⟩⟩)) &&
  decide (decodeHwsAluBlock hws (0x150 / 2) c0SetOps.length = some c0SetOps) &&
  decide (decodeHwsAt hws (0x15c / 2) = some (2, ⟨.JAL .x0 (.int64 (-332))⟩)) &&
  decide (decodeHwsAt hws (0x164 / 2) = some (2, ⟨.SW .t0 ⟨.sp, .int64 48⟩⟩)) &&
  decide (decodeHwsAt hws (0x166 / 2) = some (2, ⟨.SW .t1 ⟨.sp, .int64 52⟩⟩)) &&
  decide (decodeHwsAt hws (0x168 / 2) = some (2, ⟨.SW .t2 ⟨.sp, .int64 56⟩⟩)) &&
  decide (decodeHwsAluBlock hws (0x16a / 2) 1 = some [(2, .ADD .t2 .x0 .x26)])

private theorem c0Body_decs_b : checkC0BodyDecs feMulC0Hws = true := by decide +kernel

private theorem c0Body_decs :
    decodeAt feMulC0Subr 0x10 = some (4, ⟨.LW .s0 ⟨.a0, .int64 0⟩⟩) ∧
    decodeAt feMulC0Subr 0x14 = some (4, ⟨.LW .s1 ⟨.a0, .int64 4⟩⟩) ∧
    decodeAt feMulC0Subr 0x18 = some (4, ⟨.LW .gp ⟨.a0, .int64 8⟩⟩) ∧
    decodeAt feMulC0Subr 0x1c = some (4, ⟨.LW .tp ⟨.a0, .int64 12⟩⟩) ∧
    decodeAluBlock feMulC0Subr 0x20 c0ZOps.length = some c0ZOps ∧
    decodeAluBlock feMulC0Subr 0 1 = some [(2, .ADDI .sp .sp (.int64 (-80)))] ∧
    decodeAt feMulC0Subr 2 = some (2, ⟨.SW .ra ⟨.sp, .int64 64⟩⟩) ∧
    decodeAt feMulC0Subr 4 = some (2, ⟨.SW .a0 ⟨.sp, .int64 68⟩⟩) ∧
    decodeAt feMulC0Subr 6 = some (2, ⟨.SW .a1 ⟨.sp, .int64 72⟩⟩) ∧
    decodeAluBlock feMulC0Subr 8 c0POps.length = some c0POps ∧
    decodeAt feMulC0Subr 0x146 = some (2, ⟨.SW .t0 ⟨.sp, .int64 32⟩⟩) ∧
    decodeAt feMulC0Subr 0x148 = some (2, ⟨.SW .t1 ⟨.sp, .int64 36⟩⟩) ∧
    decodeAt feMulC0Subr 0x14a = some (2, ⟨.SW .t2 ⟨.sp, .int64 40⟩⟩) ∧
    decodeAt feMulC0Subr 0x14c = some (2, ⟨.SW .x26 ⟨.sp, .int64 44⟩⟩) ∧
    decodeAt feMulC0Subr 0x14e = some (2, ⟨.LW .a0 ⟨.sp, .int64 72⟩⟩) ∧
    decodeAluBlock feMulC0Subr 0x150 c0SetOps.length = some c0SetOps ∧
    decodeAt feMulC0Subr 0x15c = some (2, ⟨.JAL .x0 (.int64 (-332))⟩) ∧
    decodeAt feMulC0Subr 0x164 = some (2, ⟨.SW .t0 ⟨.sp, .int64 48⟩⟩) ∧
    decodeAt feMulC0Subr 0x166 = some (2, ⟨.SW .t1 ⟨.sp, .int64 52⟩⟩) ∧
    decodeAt feMulC0Subr 0x168 = some (2, ⟨.SW .t2 ⟨.sp, .int64 56⟩⟩) ∧
    decodeAluBlock feMulC0Subr 0x16a 1 = some [(2, .ADD .t2 .x0 .x26)] := by
  have h := c0Body_decs_b
  simp only [checkC0BodyDecs, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩
  exact ⟨decodeAt_of_hws rfl h1, decodeAt_of_hws rfl h2, decodeAt_of_hws rfl h3,
    decodeAt_of_hws rfl h4, decodeAluBlock_of_hws rfl h5,
    decodeAluBlock_of_hws (ops := [(2, .ADDI .sp .sp (.int64 (-80)))]) rfl h6,
    decodeAt_of_hws rfl h7, decodeAt_of_hws rfl h8, decodeAt_of_hws rfl h9,
    decodeAluBlock_of_hws rfl h10, decodeAt_of_hws rfl h11, decodeAt_of_hws rfl h12,
    decodeAt_of_hws rfl h13, decodeAt_of_hws rfl h14, decodeAt_of_hws rfl h15,
    decodeAluBlock_of_hws rfl h16, decodeAt_of_hws rfl h17, decodeAt_of_hws rfl h18,
    decodeAt_of_hws rfl h19, decodeAt_of_hws rfl h20,
    decodeAluBlock_of_hws (ops := [(2, .ADD .t2 .x0 .x26)]) rfl h21⟩

private theorem c0Pass_chain_arith
    {w0 w1 w2 w3 w4 w5 w6 w7 c1 c2 c3 c4 o0 o1 o2 o3 o4 o5 o6 o7 p0 p1 p2 p3 p4 p5 p6 p7 : Nat}
    (h1 : w0 + 2 ^ 32 * w1 + 2 ^ 64 * c1 = o0 + 2 ^ 32 * o1 + p0 + 2 ^ 32 * p1)
    (h2 : w2 + 2 ^ 32 * w3 + 2 ^ 64 * c2 = o2 + 2 ^ 32 * o3 + c1 + p2 + 2 ^ 32 * p3)
    (h3 : w4 + 2 ^ 32 * w5 + 2 ^ 64 * c3 = o4 + 2 ^ 32 * o5 + c2 + p4 + 2 ^ 32 * p5)
    (h4 : w6 + 2 ^ 32 * w7 + 2 ^ 64 * c4 = o6 + 2 ^ 32 * o7 + c3 + p6 + 2 ^ 32 * p7) :
    (w0 + 2 ^ 32 * w1 + 2 ^ 64 * w2 + 2 ^ 96 * w3 + 2 ^ 128 * w4 + 2 ^ 160 * w5 +
      2 ^ 192 * w6 + 2 ^ 224 * w7) + 2 ^ 256 * c4 =
    (o0 + 2 ^ 32 * o1 + 2 ^ 64 * o2 + 2 ^ 96 * o3 + 2 ^ 128 * o4 + 2 ^ 160 * o5 +
      2 ^ 192 * o6 + 2 ^ 224 * o7) +
    (p0 + 2 ^ 32 * p1 + 2 ^ 64 * p2 + 2 ^ 96 * p3 + 2 ^ 128 * p4 + 2 ^ 160 * p5 +
      2 ^ 192 * p6 + 2 ^ 224 * p7) := by
  have m1 : 2 ^ 64 * (w2 + 2 ^ 32 * w3 + 2 ^ 64 * c2) =
      2 ^ 64 * (o2 + 2 ^ 32 * o3 + c1 + p2 + 2 ^ 32 * p3) := congrArg (2 ^ 64 * ·) h2
  have m2 : 2 ^ 128 * (w4 + 2 ^ 32 * w5 + 2 ^ 64 * c3) =
      2 ^ 128 * (o4 + 2 ^ 32 * o5 + c2 + p4 + 2 ^ 32 * p5) := congrArg (2 ^ 128 * ·) h3
  have m3 : 2 ^ 192 * (w6 + 2 ^ 32 * w7 + 2 ^ 64 * c4) =
      2 ^ 192 * (o6 + 2 ^ 32 * o7 + c3 + p6 + 2 ^ 32 * p7) := congrArg (2 ^ 192 * ·) h4
  omega

private theorem list_set2_get (xs : List (BitVec 32)) (k : Nat) (a b : BitVec 32)
    (hlen : xs.length = 20) (hk : k + 2 ≤ 20) :
    let ys := (xs.set k a).set (k + 1) b
    ys.length = 20 ∧
    ys[k]'(by simp [ys, hlen]; omega) = a ∧
    ys[k + 1]'(by simp [ys, hlen]; omega) = b ∧
    ∀ i (hi : i < 20), i ≠ k → i ≠ k + 1 →
      ys[i]'(by simp [ys, hlen]; omega) = xs[i]'(by omega) := by
  refine ⟨by simp [hlen], ?_, ?_, fun i hi h1 h2 => ?_⟩
  · rw [List.getElem_set_ne (by omega), List.getElem_set_self]
  · rw [List.getElem_set_self]
  · rw [List.getElem_set_ne h2.symm, List.getElem_set_ne h1.symm]

/-- Full 4×8-limb pass of `.Lc0m_pass` (`0x10 -> 0x146` if `pass1`, else `0x164`). -/
private theorem c0Pass_spec {subrBase sp x4Ptr yPtr : BitVec 32}
    {baseIdx : Nat} {pass1 : Bool} {x4 : Fe4} {y : Fe8} {frame : List (BitVec 32)}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feMulC0Subr.size ≤ 2 ^ 32)
    (hspAl : isAligned .W32 sp = true) (hxAl : isAligned .W32 x4Ptr = true)
    (hyAl : isAligned .W32 yPtr = true) (hlen : frame.length = 20)
    (hbase : (pass1 = true ∧ baseIdx = 0) ∨ (pass1 = false ∧ baseIdx = 4))
    (hsp : d.regs.get .sp = sp) (ha0 : d.regs.get .a0 = x4Ptr)
    (ha1 : d.regs.get .a1 = sp + BitVec.ofNat 32 (4 * baseIdx))
    (ha2 : d.regs.get .a2 = yPtr) (ht2 : d.regs.get .t2 = if pass1 then -4#32 else 4#32)
    (hxRead : Fe4Readable d.dmem x4Ptr x4)
    (hmem : d.dmem =⋆ wordsAt sp frame ⋆ R)
    (hyDisj : ∀ fr : List (BitVec 32), fr.length = 20 →
      ∀ dm, (dm =⋆ wordsAt sp fr ⋆ R) → Fe8Readable dm yPtr y) :
    let a1Base := sp + BitVec.ofNat 32 (4 * baseIdx)
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feMulC0Subr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase (if pass1 then 0x146 else 0x164) ∧
        st.ms.data.regs.get .sp = sp ∧
        st.ms.data.regs.get .a2 = yPtr + 32#32 ∧
        (∃ (frame' : List (BitVec 32)) (hlen' : frame'.length = 20),
          (∀ (i : Nat) (hi : i < baseIdx), frame'[i]'(by omega) = frame[i]'(by omega)) ∧
          (∀ (i : Nat), baseIdx + 8 ≤ i → ∀ (hi2 : i < 20),
            frame'[i]'(by omega) = frame[i]'(by omega)) ∧
          (st.ms.data.dmem =⋆ wordsAt sp frame' ⋆ R) ∧
          evalWords32 ((frame'.drop baseIdx).take 8) +
            2 ^ 256 * ((st.ms.data.regs.get .t0).toNat + 2 ^ 32 * (st.ms.data.regs.get .t1).toNat +
              2 ^ 64 * (st.ms.data.regs.get .t2).toNat +
                2 ^ 96 * (st.ms.data.regs.get .x26).toNat) =
            (if pass1 then 0 else evalWords32 ((frame.drop baseIdx).take 8)) + x4.val * y.val) ∧
        st.leak = tr ++ c0PassLeak subrBase x4Ptr a1Base yPtr pass1)
      ⟨⟨d, pcAt subrBase 0x10⟩, tr⟩ := by
  have hsz := feMulC0Subr_size
  let a1Base := sp + BitVec.ofNat 32 (4 * baseIdx)
  have ha1Al : isAligned .W32 a1Base = true := isAligned_add_mul4 hspAl baseIdx
  have hbaseLe : baseIdx + 8 ≤ 20 := by rcases hbase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  -- Load x4[0..3] + zero (t0, t1, t2, x26) + move a0 := t2
  have hPrep : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feMulC0Subr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 0x2c ∧ st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .sp = sp ∧ st.ms.data.regs.get .a0 = (if pass1 then -4#32 else 4#32) ∧
        st.ms.data.regs.get .a1 = a1Base ∧ st.ms.data.regs.get .a2 = yPtr ∧
        st.ms.data.regs.get .s0 = x4.l0 ∧ st.ms.data.regs.get .s1 = x4.l1 ∧
        st.ms.data.regs.get .gp = x4.l2 ∧ st.ms.data.regs.get .tp = x4.l3 ∧
        st.ms.data.regs.get .t0 = 0#32 ∧ st.ms.data.regs.get .t1 = 0#32 ∧
        st.ms.data.regs.get .t2 = 0#32 ∧ st.ms.data.regs.get .x26 = 0#32 ∧
        st.leak = tr ++
          [LeakEvent.fetch (subrBase + 0x10#32) 4, .load x4Ptr .W32,
           .fetch (subrBase + 0x14#32) 4, .load (x4Ptr + 4#32) .W32,
           .fetch (subrBase + 0x18#32) 4, .load (x4Ptr + 8#32) .W32,
           .fetch (subrBase + 0x1c#32) 4, .load (x4Ptr + 12#32) .W32,
           .fetch (subrBase + 0x20#32) 2, .fetch (subrBase + 0x22#32) 2,
           .fetch (subrBase + 0x24#32) 2, .fetch (subrBase + 0x26#32) 2,
           .fetch (subrBase + 0x28#32) 2, .fetch (subrBase + 0x2a#32) 2])
      ⟨⟨d, pcAt subrBase 0x10⟩, tr⟩ := by
    rcases hxRead with ⟨⟨F0, hF0⟩, ⟨F1, hF1⟩, ⟨F2, hF2⟩, ⟨F3, hF3⟩⟩
    have ha0_1 : (d.regs.set .s0 x4.l0).get .a0 = x4Ptr := by
      rw [RegFile.get_set_of_ne _ (by decide), ha0]
    have ha0_2 : ((d.regs.set .s0 x4.l0).set .s1 x4.l1).get .a0 = x4Ptr := by
      rw [RegFile.get_set_of_ne _ (by decide), ha0_1]
    have ha0_3 : (((d.regs.set .s0 x4.l0).set .s1 x4.l1).set .gp x4.l2).get .a0 = x4Ptr := by
      rw [RegFile.get_set_of_ne _ (by decide), ha0_2]
    have hD := c0Body_decs
    refine reloc_lw_step (off := 0x10) (sz := 4) (rd := .s0) (rs1 := .a0) (imm := 0)
      (v := x4.l0) (R := F0) hal hfit (by omega) hD.1
      (by rw [ha0]; simpa using hF0) (by rw [ha0]; simpa using hxAl) ?_
    refine reloc_lw_step (off := 0x14) (sz := 4) (rd := .s1) (rs1 := .a0) (imm := 4)
      (v := x4.l1) (R := F1) hal hfit (by omega) hD.2.1
      (by rw [ha0_1]; exact hF1) (by rw [ha0_1]; exact isAligned_add_mul4 hxAl 1) ?_
    refine reloc_lw_step (off := 0x18) (sz := 4) (rd := .gp) (rs1 := .a0) (imm := 8)
      (v := x4.l2) (R := F2) hal hfit (by omega) hD.2.2.1
      (by rw [ha0_2]; exact hF2) (by rw [ha0_2]; exact isAligned_add_mul4 hxAl 2) ?_
    refine reloc_lw_step (off := 0x1c) (sz := 4) (rd := .tp) (rs1 := .a0) (imm := 12)
      (v := x4.l3) (R := F3) hal hfit (by omega) hD.2.2.2.1
      (by rw [ha0_3]; exact hF3) (by rw [ha0_3]; exact isAligned_add_mul4 hxAl 3) ?_
    refine reloc_aluBlock_step c0ZOps hal hfit hD.2.2.2.2.1 ?_
    have h2c : 0x1c + 4 + blockByteSize c0ZOps = 0x2c := rfl
    rw [h2c]
    obtain ⟨rfZ, hrfZ⟩ : ∃ r,
        evalAluOps ((((d.regs.set .s0 x4.l0).set .s1 x4.l1).set .gp x4.l2).set .tp x4.l3) c0ZOps =
          r :=
      ⟨_, rfl⟩
    have hrfZE : rfZ.get .sp = sp ∧ rfZ.get .a0 = (if pass1 then -4#32 else 4#32) ∧
        rfZ.get .a1 = a1Base ∧ rfZ.get .a2 = yPtr ∧ rfZ.get .s0 = x4.l0 ∧
        rfZ.get .s1 = x4.l1 ∧ rfZ.get .gp = x4.l2 ∧ rfZ.get .tp = x4.l3 ∧
        rfZ.get .t0 = 0#32 ∧ rfZ.get .t1 = 0#32 ∧ rfZ.get .t2 = 0#32 ∧ rfZ.get .x26 = 0#32 := by
      rw [← hrfZ]; rcases d with ⟨rf, _, _⟩; cases rf
      dsimp only [c0ZOps, evalAluOps, evalAluOp32, RegFile.get, RegFile.set] at hsp ha1 ha2 ht2 ⊢
      rw [hsp, ha1, ha2, ht2]
      exact ⟨rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hrfZ]
    refine .done _ ⟨rfl, rfl, hrfZE.1, hrfZE.2.1, hrfZE.2.2.1, hrfZE.2.2.2.1, hrfZE.2.2.2.2.1,
      hrfZE.2.2.2.2.2.1, hrfZE.2.2.2.2.2.2.1, hrfZE.2.2.2.2.2.2.2.1, hrfZE.2.2.2.2.2.2.2.2.1,
      hrfZE.2.2.2.2.2.2.2.2.2.1, hrfZE.2.2.2.2.2.2.2.2.2.2.1, hrfZE.2.2.2.2.2.2.2.2.2.2.2, ?_⟩
    rw [ha0, ha0_1, ha0_2, ha0_3]
    have hz0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
    simp only [c0ZOps, aluBlockLeak, hz0, BitVec.add_zero, List.append_assoc, List.cons_append,
      List.nil_append]; rfl
  refine eventually_trans _ _ _ _ hPrep ?_
  rintro ⟨⟨d0, pc0⟩, tr0⟩ ⟨hpc0, hdm0, hsp0, ha00, ha10, ha20, hs00, hs10, hgp0, htp0, ht00, ht10,
    ht20, hx260, hlk0⟩
  dsimp only at hpc0 hdm0 hsp0 ha00 ha10 ha20 hs00 hs10 hgp0 htp0 ht00 ht10 ht20 hx260 hlk0
  subst hpc0 hlk0
  have haddK : ∀ k : Nat,
    sp + BitVec.ofNat 32 (4 * (baseIdx + k)) = a1Base + BitVec.ofNat 32 (4 * k) :=
    fun k => by
      dsimp only [a1Base]; rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- 4 iterations of c0Loop2x_spec!
  refine eventually_trans _ _ _ _
    (c0Loop2x_spec (idx := baseIdx) (pass1 := pass1) (cnt := if pass1 then -4#32 else 4#32)
      hal hfit ha1Al hyAl hlen (by omega) rfl (by cases pass1 <;> simp)
      hsp0 ha00 ha10 ha20 hs00 hs10 hgp0 htp0
      (fun fr hl dm h => let hr := hyDisj fr hl dm h; ⟨hr.1, hr.2.1⟩) (hdm0 ▸ hmem)) ?_
  rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, hsp1, ha01, ha11, ha21, hs01, hs11, hgp1, htp1, ⟨w0, w1, hdm1,
    hv1⟩, hlk1⟩
  dsimp only at hpc1 hsp1 ha01 ha11 ha21 hs01 hs11 hgp1 htp1 hdm1 hv1 hlk1
  have hlast1 : ((if pass1 then (if pass1 then -4#32 else 4#32) + 1#32 else
      (if pass1 then -4#32 else 4#32) - 1#32) == 0#32) = false := by
    cases pass1 <;> decide
  have hcnt1 : (if pass1 then (if pass1 then -4#32 else 4#32) + 1#32 else
      (if pass1 then -4#32 else 4#32) - 1#32) =
      (if pass1 then -3#32 else 3#32) := by cases pass1 <;> decide
  rw [hlast1] at hpc1 hlk1; rw [hcnt1] at ha01; simp only [Bool.false_eq_true, ↓reduceIte] at hpc1
  subst hpc1 hlk1
  let f1 := (frame.set baseIdx w0).set (baseIdx + 1) w1
  have hf1Len : f1.length = 20 := by simp [f1, hlen]
  refine eventually_trans _ _ _ _
    (c0Loop2x_spec (idx := baseIdx + 2) (pass1 := pass1) (cnt := if pass1 then -3#32 else 3#32)
      hal hfit (isAligned_add_mul4 ha1Al 2) (isAligned_add_mul4 hyAl 2) hf1Len (by omega)
      (haddK 2) (by cases pass1 <;> simp) hsp1 ha01 ha11 ha21 hs01 hs11 hgp1 htp1
      (fun fr hl dm h => let hr := hyDisj fr hl dm h
        ⟨hr.2.2.1, by simpa [BitVec.add_assoc] using hr.2.2.2.1⟩) hdm1) ?_
  rintro ⟨⟨d2, pc2⟩, tr2⟩ ⟨hpc2, hsp2, ha02, ha12, ha22, hs02, hs12, hgp2, htp2, ⟨w2, w3, hdm2,
    hv2⟩, hlk2⟩
  dsimp only at hpc2 hsp2 ha02 ha12 ha22 hs02 hs12 hgp2 htp2 hdm2 hv2 hlk2
  have hlast2 : ((if pass1 then (if pass1 then -3#32 else 3#32) + 1#32 else
      (if pass1 then -3#32 else 3#32) - 1#32) == 0#32) = false := by
    cases pass1 <;> decide
  have hcnt2 : (if pass1 then (if pass1 then -3#32 else 3#32) + 1#32 else
      (if pass1 then -3#32 else 3#32) - 1#32) =
      (if pass1 then -2#32 else 2#32) := by cases pass1 <;> decide
  rw [hlast2] at hpc2 hlk2; rw [hcnt2] at ha02; simp only [Bool.false_eq_true, ↓reduceIte] at hpc2
  subst hpc2 hlk2
  have ha12' : a1Base + 8#32 + 8#32 = a1Base + 16#32 := by rw [BitVec.add_assoc]; rfl
  have ha22' : yPtr + 8#32 + 8#32 = yPtr + 16#32 := by rw [BitVec.add_assoc]; rfl
  rw [ha12'] at ha12; rw [ha22'] at ha22
  let f2 := (f1.set (baseIdx + 2) w2).set (baseIdx + 2 + 1) w3
  have hf2Len : f2.length = 20 := by simp [f2, hf1Len]
  refine eventually_trans _ _ _ _
    (c0Loop2x_spec (idx := baseIdx + 4) (pass1 := pass1) (cnt := if pass1 then -2#32 else 2#32)
      hal hfit (isAligned_add_mul4 ha1Al 4) (isAligned_add_mul4 hyAl 4) hf2Len (by omega)
      (haddK 4) (by cases pass1 <;> simp) hsp2 ha02 ha12 ha22 hs02 hs12 hgp2 htp2
      (fun fr hl dm h => let hr := hyDisj fr hl dm h
        ⟨hr.2.2.2.2.1, by simpa [BitVec.add_assoc] using hr.2.2.2.2.2.1⟩) hdm2) ?_
  rintro ⟨⟨d3, pc3⟩, tr3⟩ ⟨hpc3, hsp3, ha03, ha13, ha23, hs03, hs13, hgp3, htp3, ⟨w4, w5, hdm3,
    hv3⟩, hlk3⟩
  dsimp only at hpc3 hsp3 ha03 ha13 ha23 hs03 hs13 hgp3 htp3 hdm3 hv3 hlk3
  have hlast3 : ((if pass1 then (if pass1 then -2#32 else 2#32) + 1#32 else
      (if pass1 then -2#32 else 2#32) - 1#32) == 0#32) = false := by
    cases pass1 <;> decide
  have hcnt3 : (if pass1 then (if pass1 then -2#32 else 2#32) + 1#32 else
      (if pass1 then -2#32 else 2#32) - 1#32) =
      (if pass1 then -1#32 else 1#32) := by cases pass1 <;> decide
  rw [hlast3] at hpc3 hlk3; rw [hcnt3] at ha03; simp only [Bool.false_eq_true, ↓reduceIte] at hpc3
  subst hpc3 hlk3
  have ha13' : a1Base + 16#32 + 8#32 = a1Base + 24#32 := by rw [BitVec.add_assoc]; rfl
  have ha23' : yPtr + 16#32 + 8#32 = yPtr + 24#32 := by rw [BitVec.add_assoc]; rfl
  rw [ha13'] at ha13; rw [ha23'] at ha23
  let f3 := (f2.set (baseIdx + 4) w4).set (baseIdx + 4 + 1) w5
  have hf3Len : f3.length = 20 := by simp [f3, hf2Len]
  refine eventually_trans _ _ _ _
    (c0Loop2x_spec (idx := baseIdx + 6) (pass1 := pass1) (cnt := if pass1 then -1#32 else 1#32)
      hal hfit (isAligned_add_mul4 ha1Al 6) (isAligned_add_mul4 hyAl 6) hf3Len (by omega)
      (haddK 6) (by cases pass1 <;> simp) hsp3 ha03 ha13 ha23 hs03 hs13 hgp3 htp3
      (fun fr hl dm h => let hr := hyDisj fr hl dm h
        ⟨hr.2.2.2.2.2.2.1, by simpa [BitVec.add_assoc] using hr.2.2.2.2.2.2.2⟩) hdm3) ?_
  rintro ⟨⟨d4, pc4⟩, tr4⟩ ⟨hpc4, hsp4, _, _, ha24, _, _, _, _, ⟨w6, w7, hdm4, hv4⟩, hlk4⟩
  dsimp only at hpc4 hsp4 ha24 hdm4 hv4 hlk4
  have hlast4 : ((if pass1 then (if pass1 then -1#32 else 1#32) + 1#32 else
      (if pass1 then -1#32 else 1#32) - 1#32) == 0#32) = true := by
    cases pass1 <;> decide
  rw [hlast4] at hpc4 hlk4; simp only [↓reduceIte] at hpc4
  have ha24' : yPtr + 24#32 + 8#32 = yPtr + 32#32 := by rw [BitVec.add_assoc]; rfl
  let fF := (f3.set (baseIdx + 6) w6).set (baseIdx + 6 + 1) w7
  have hfFLen : fF.length = 20 := by simp [fF, hf3Len]
  have hS1 := list_set2_get frame baseIdx w0 w1 hlen (by omega)
  have hS2 := list_set2_get f1 (baseIdx + 2) w2 w3 hf1Len (by omega)
  have hS3 := list_set2_get f2 (baseIdx + 4) w4 w5 hf2Len (by omega)
  have hS4 := list_set2_get f3 (baseIdx + 6) w6 w7 hf3Len (by omega)
  dsimp only at hS1 hS2 hS3 hS4
  have hPresLo : ∀ (i : Nat) (hi : i < baseIdx), fF[i]'(by omega) = frame[i]'(by omega) :=
    fun i hi =>
      (hS4.2.2.2 i (by omega) (by omega) (by omega)).trans
      ((hS3.2.2.2 i (by omega) (by omega) (by omega)).trans
      ((hS2.2.2.2 i (by omega) (by omega) (by omega)).trans
      (hS1.2.2.2 i (by omega) (by omega) (by omega))))
  have hPresHi : ∀ (i : Nat) (hi1 : baseIdx + 8 ≤ i) (hi2 : i < 20),
      fF[i]'(by omega) = frame[i]'(by omega) :=
    fun i hi1 hi2 =>
      (hS4.2.2.2 i hi2 (by omega) (by omega)).trans
      ((hS3.2.2.2 i hi2 (by omega) (by omega)).trans
      ((hS2.2.2.2 i hi2 (by omega) (by omega)).trans
      (hS1.2.2.2 i hi2 (by omega) (by omega))))
  have hSum : evalWords32 ((fF.drop baseIdx).take 8) +
      2 ^ 256 * ((d4.regs.get .t0).toNat + 2 ^ 32 * (d4.regs.get .t1).toNat +
        2 ^ 64 * (d4.regs.get .t2).toNat + 2 ^ 96 * (d4.regs.get .x26).toNat) =
      (if pass1 then 0 else evalWords32 ((frame.drop baseIdx).take 8)) + x4.val * y.val := by
    have hf0 : fF[baseIdx]'(by omega) = w0 :=
      (hS4.2.2.2 baseIdx (by omega) (by omega) (by omega)).trans
      ((hS3.2.2.2 baseIdx (by omega) (by omega) (by omega)).trans
      ((hS2.2.2.2 baseIdx (by omega) (by omega) (by omega)).trans hS1.2.1))
    have hf1 : fF[baseIdx + 1]'(by omega) = w1 :=
      (hS4.2.2.2 (baseIdx + 1) (by omega) (by omega) (by omega)).trans
      ((hS3.2.2.2 (baseIdx + 1) (by omega) (by omega) (by omega)).trans
      ((hS2.2.2.2 (baseIdx + 1) (by omega) (by omega) (by omega)).trans hS1.2.2.1))
    have hf2 : fF[baseIdx + 2]'(by omega) = w2 :=
      (hS4.2.2.2 (baseIdx + 2) (by omega) (by omega) (by omega)).trans
      ((hS3.2.2.2 (baseIdx + 2) (by omega) (by omega) (by omega)).trans hS2.2.1)
    have hf3 : fF[baseIdx + 3]'(by omega) = w3 :=
      (hS4.2.2.2 (baseIdx + 3) (by omega) (by omega) (by omega)).trans
      ((hS3.2.2.2 (baseIdx + 3) (by omega) (by omega) (by omega)).trans hS2.2.2.1)
    have hf4 : fF[baseIdx + 4]'(by omega) = w4 :=
      (hS4.2.2.2 (baseIdx + 4) (by omega) (by omega) (by omega)).trans hS3.2.1
    have hf5 : fF[baseIdx + 5]'(by omega) = w5 :=
      (hS4.2.2.2 (baseIdx + 5) (by omega) (by omega) (by omega)).trans hS3.2.2.1
    have hf6 : fF[baseIdx + 6]'(by omega) = w6 := hS4.2.1
    have hf7 : fF[baseIdx + 7]'(by omega) = w7 := hS4.2.2.1
    have ho2 : f1[baseIdx + 2]'(by omega) = frame[baseIdx + 2]'(by omega) :=
      hS1.2.2.2 (baseIdx + 2) (by omega) (by omega) (by omega)
    have ho3 : f1[baseIdx + 2 + 1]'(by omega) = frame[baseIdx + 3]'(by omega) :=
      hS1.2.2.2 (baseIdx + 3) (by omega) (by omega) (by omega)
    have ho4 : f2[baseIdx + 4]'(by omega) = frame[baseIdx + 4]'(by omega) :=
      (hS2.2.2.2 (baseIdx + 4) (by omega) (by omega) (by omega)).trans
      (hS1.2.2.2 (baseIdx + 4) (by omega) (by omega) (by omega))
    have ho5 : f2[baseIdx + 4 + 1]'(by omega) = frame[baseIdx + 5]'(by omega) :=
      (hS2.2.2.2 (baseIdx + 5) (by omega) (by omega) (by omega)).trans
      (hS1.2.2.2 (baseIdx + 5) (by omega) (by omega) (by omega))
    have ho6 : f3[baseIdx + 6]'(by omega) = frame[baseIdx + 6]'(by omega) :=
      (hS3.2.2.2 (baseIdx + 6) (by omega) (by omega) (by omega)).trans
      ((hS2.2.2.2 (baseIdx + 6) (by omega) (by omega) (by omega)).trans
      (hS1.2.2.2 (baseIdx + 6) (by omega) (by omega) (by omega)))
    have ho7 : f3[baseIdx + 6 + 1]'(by omega) = frame[baseIdx + 7]'(by omega) :=
      (hS3.2.2.2 (baseIdx + 7) (by omega) (by omega) (by omega)).trans
      ((hS2.2.2.2 (baseIdx + 7) (by omega) (by omega) (by omega)).trans
      (hS1.2.2.2 (baseIdx + 7) (by omega) (by omega) (by omega)))
    rw [ho2, ho3] at hv2
    rw [ho4, ho5] at hv3
    rw [ho6, ho7] at hv4
    rw [ht00, ht10, ht20, hx260] at hv1
    have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
    have hyExp : x4.val * y.val =
        x4.val * y.l0.toNat + 2 ^ 32 * (x4.val * y.l1.toNat) + 2 ^ 64 * (x4.val * y.l2.toNat) +
        2 ^ 96 * (x4.val * y.l3.toNat) + 2 ^ 128 * (x4.val * y.l4.toNat) +
        2 ^ 160 * (x4.val * y.l5.toNat) + 2 ^ 192 * (x4.val * y.l6.toNat) +
        2 ^ 224 * (x4.val * y.l7.toNat) := by
      simp only [Fe8.val, Nat.mul_add, Nat.mul_left_comm]
    rw [evalWords32_drop_take8 fF baseIdx hfFLen hbaseLe,
      evalWords32_drop_take8 frame baseIdx hlen hbaseLe,
      hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hyExp]
    cases pass1 with
    | true =>
      simp only [↓reduceIte, h0, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hv1 hv2 hv3 hv4 ⊢
      have hC := c0Pass_chain_arith (o0 := 0) (o1 := 0) (o2 := 0) (o3 := 0)
        (o4 := 0) (o5 := 0) (o6 := 0) (o7 := 0)
        (by simpa [Nat.zero_add] using hv1) (by simpa [Nat.zero_add] using hv2)
        (by simpa [Nat.zero_add] using hv3) (by simpa [Nat.zero_add] using hv4)
      simpa using hC
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, h0, Nat.mul_zero,
        Nat.add_zero] at hv1 hv2 hv3 hv4 ⊢
      exact c0Pass_chain_arith (by omega) (by omega) (by omega) (by omega)
  refine .done _ ⟨hpc4, hsp4, ha24.trans ha24', ⟨fF, hfFLen, hPresLo, hPresHi, hdm4, hSum⟩, ?_⟩
  rw [hlk4]; simp only [c0PassLeak, List.append_assoc]; rfl

noncomputable def feMulC0BodyLeak (base xPtr yPtr sp : BitVec 32) : LeakTrace 32 :=
  [LeakEvent.fetch base 2,
   .fetch (base + 0x02#32) 2, .store (sp + 64#32) .W32,
   .fetch (base + 0x04#32) 2, .store (sp + 68#32) .W32,
   .fetch (base + 0x06#32) 2, .store (sp + 72#32) .W32,
   .fetch (base + 0x08#32) 2, .fetch (base + 0x0a#32) 2,
   .fetch (base + 0x0c#32) 2, .fetch (base + 0x0e#32) 2] ++
  c0PassLeak base xPtr sp yPtr true ++
  [LeakEvent.fetch (base + 0x146#32) 2, .store (sp + 32#32) .W32,
   .fetch (base + 0x148#32) 2, .store (sp + 36#32) .W32,
   .fetch (base + 0x14a#32) 2, .store (sp + 40#32) .W32,
   .fetch (base + 0x14c#32) 2, .store (sp + 44#32) .W32,
   .fetch (base + 0x14e#32) 2, .load (sp + 72#32) .W32,
   .fetch (base + 0x150#32) 2, .fetch (base + 0x152#32) 4,
   .fetch (base + 0x156#32) 4, .fetch (base + 0x15a#32) 2,
   .fetch (base + 0x15c#32) 2, .jump] ++
  c0PassLeak base (xPtr + 16#32) (sp + 16#32) yPtr false ++
  [LeakEvent.fetch (base + 0x164#32) 2, .store (sp + 48#32) .W32,
   .fetch (base + 0x166#32) 2, .store (sp + 52#32) .W32,
   .fetch (base + 0x168#32) 2, .store (sp + 56#32) .W32,
   .fetch (base + 0x16a#32) 2]

/-- Full 364-byte Core-0 `fe_mul` body spec (`+0x00 -> +0x16c`): computes exact 512-bit
`T = x * y` in `0..56(sp)` and `t2 = T[15]`, ready for `j .Lmont_red8_lazy`. -/
theorem feMulC0Body_spec {subrBase sp0 outPtr xPtr yPtr : BitVec 32}
    {x y : Fe8} {scratch : List (BitVec 32)} {d : MachineData 32}
    {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + feMulC0Subr.size ≤ 2 ^ 32)
    (hspAl : isAligned .W32 sp0 = true) (hxAl : isAligned .W32 xPtr = true)
    (hyAl : isAligned .W32 yPtr = true) (hlen : scratch.length = 20)
    (hsp : d.regs.get .sp = sp0) (ha0 : d.regs.get .a0 = outPtr)
    (ha1 : d.regs.get .a1 = xPtr) (ha2 : d.regs.get .a2 = yPtr)
    (hmem : d.dmem =⋆ wordsAt (sp0 - 80#32) scratch ⋆ R)
    (hxDisj : ∀ fr : List (BitVec 32), fr.length = 20 →
      ∀ dm, (dm =⋆ wordsAt (sp0 - 80#32) fr ⋆ R) → Fe8Readable dm xPtr x)
    (hyDisj : ∀ fr : List (BitVec 32), fr.length = 20 →
      ∀ dm, (dm =⋆ wordsAt (sp0 - 80#32) fr ⋆ R) → Fe8Readable dm yPtr y) :
    let sp := sp0 - 80#32
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x feMulC0Subr subrBase)
      (fun st =>
        st.ms.pc = pcAt subrBase 0x16c ∧
        st.ms.data.regs.get .sp = sp ∧
        (∃ (T : Fe16) (frame' : List (BitVec 32)),
          T.val = x.val * y.val ∧
          T.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) ∧
          st.ms.data.regs.get .t2 = T.hi.l7 ∧
          frame'.length = 20 ∧
          (st.ms.data.dmem =⋆ wordsAt sp frame' ⋆ R) ∧
          MontRed8FrameReadable st.ms.data.dmem sp T (d.regs.get .ra) outPtr) ∧
        st.leak = tr ++ feMulC0BodyLeak subrBase xPtr yPtr sp)
      ⟨⟨d, pcAt subrBase 0⟩, tr⟩ := by
  have hsz := feMulC0Subr_size
  let sp := sp0 - 80#32
  have hspEq : sp0 + (-80 : Int64).toBitVec.setWidth 32 = sp := by
    dsimp only [sp]
    have h80 : (-80 : Int64).toBitVec.setWidth 32 = -80#32 := rfl
    rw [h80, ← BitVec.sub_eq_add_neg sp0 80#32]
  have hspAl' : isAligned .W32 sp = true := hspEq ▸ isAligned_sub80 hspAl
  have hD := c0Body_decs
  -- Prologue: addi sp, -80; sw ra/a0/a1; mv a0, a1; mv a1, sp; li t2, -4; nop
  refine reloc_aluBlock_step [(2, .ADDI .sp .sp (.int64 (-80)))] hal hfit hD.2.2.2.2.2.1 ?_
  have h02 : 0 + blockByteSize [(2, .ADDI .sp .sp (.int64 (-80)))] = 2 := rfl
  rw [h02]
  obtain ⟨rf1, hrf1⟩ : ∃ r, evalAluOps d.regs [(2, .ADDI .sp .sp (.int64 (-80)))] = r := ⟨_, rfl⟩
  have hrf1E : rf1.get .sp = sp ∧ rf1.get .ra = d.regs.get .ra ∧
      rf1.get .a0 = outPtr ∧ rf1.get .a1 = xPtr ∧ rf1.get .a2 = yPtr := by
    rw [← hrf1]; dsimp only [evalAluOps, evalAluOp32]
    exact ⟨by rw [RegFile.get_set_same _ (by decide), hsp, hspEq],
      RegFile.get_set_of_ne _ (by decide) _, (RegFile.get_set_of_ne _ (by decide) _).trans ha0,
      (RegFile.get_set_of_ne _ (by decide) _).trans ha1,
      (RegFile.get_set_of_ne _ (by decide) _).trans ha2⟩
  rw [hrf1]
  refine sw_wordsAt_step (off := 2) (sz := 2) (idx := 16) (rs2 := .ra)
    hal hfit (by omega) (by omega) hspAl' hrf1E.1 hD.2.2.2.2.2.2.1 hmem fun dm1 h1 => ?_
  refine sw_wordsAt_step (off := 4) (sz := 2) (idx := 17) (rs2 := .a0)
    hal hfit (by omega) (by simp [hlen]) hspAl' hrf1E.1 hD.2.2.2.2.2.2.2.1 h1 fun dm2 h2 => ?_
  refine sw_wordsAt_step (off := 6) (sz := 2) (idx := 18) (rs2 := .a1)
    hal hfit (by omega) (by simp [hlen]) hspAl' hrf1E.1 hD.2.2.2.2.2.2.2.2.1 h2 fun dm3 h3 => ?_
  refine reloc_aluBlock_step c0POps hal hfit hD.2.2.2.2.2.2.2.2.2.1 ?_
  have h10 : 6 + 2 + blockByteSize c0POps = 0x10 := rfl
  rw [h10]
  obtain ⟨rfP, hrfP⟩ : ∃ r, evalAluOps rf1 c0POps = r := ⟨_, rfl⟩
  have hrfPE : rfP.get .sp = sp ∧ rfP.get .a0 = xPtr ∧ rfP.get .a1 = sp ∧
      rfP.get .a2 = yPtr ∧ rfP.get .t2 = -4#32 := by
    rw [← hrfP]; dsimp only [c0POps, evalAluOps, evalAluOp32]
    have h0r : ∀ rf : RegFile 32, rf.get .x0 = 0#32 := fun _ => rfl
    have hm4 : (-4 : Int64).toBitVec.setWidth 32 = -4#32 := rfl
    refine ⟨by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact hrf1E.1,
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), h0r,
        BitVec.zero_add, hrf1E.2.2.2.1],
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide), h0r, BitVec.zero_add,
        RegFile.get_set_of_ne _ (by decide), hrf1E.1],
      by
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]
        exact hrf1E.2.2.2.2,
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), h0r,
        BitVec.zero_add, hm4]⟩
  rw [hrfP]
  let fr0 := ((scratch.set 16 (rf1.get .ra)).set 17 (rf1.get .a0)).set 18 (rf1.get .a1)
  have hfr0Len : fr0.length = 20 := by simp [fr0, hlen]
  -- Pass 1 (pass1 = true, baseIdx = 0)
  refine eventually_trans _ _ _ _
    (c0Pass_spec (baseIdx := 0) (pass1 := true) hal hfit hspAl' hxAl hyAl hfr0Len
      (Or.inl ⟨rfl, rfl⟩) hrfPE.1 hrfPE.2.1 (by simpa using hrfPE.2.2.1) hrfPE.2.2.2.1 hrfPE.2.2.2.2
      (fe4Readable_lo (hxDisj fr0 hfr0Len dm3 h3)) h3 hyDisj) ?_
  rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, hsp1, ha21, ⟨fr1, hfr1Len, _, hfr1Hi, hdm1, hsum1⟩, hlk1⟩
  dsimp only at hpc1 hsp1 ha21 hfr1Len hfr1Hi hdm1 hsum1 hlk1
  subst hpc1 hlk1
  -- Store t0, t1, t2, x26 to 32..44(sp)
  refine sw_wordsAt_step (off := 0x146) (sz := 2) (idx := 8) (rs2 := .t0)
    hal hfit (by omega) (by omega) hspAl' hsp1 hD.2.2.2.2.2.2.2.2.2.2.1 hdm1 fun dmS0 hS0 => ?_
  refine sw_wordsAt_step (off := 0x148) (sz := 2) (idx := 9) (rs2 := .t1)
    hal hfit (by omega) (by simp [hfr1Len]) hspAl' hsp1 hD.2.2.2.2.2.2.2.2.2.2.2.1 hS0 fun dmS1 hS1
      => ?_
  refine sw_wordsAt_step (off := 0x14a) (sz := 2) (idx := 10) (rs2 := .t2)
    hal hfit (by omega) (by simp [hfr1Len]) hspAl' hsp1 hD.2.2.2.2.2.2.2.2.2.2.2.2.1 hS1 fun dmS2
      hS2 => ?_
  refine sw_wordsAt_step (off := 0x14c) (sz := 2) (idx := 11) (rs2 := .x26)
    hal hfit (by omega) (by simp [hfr1Len]) hspAl' hsp1 hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hS2 fun dmS3
      hS3 => ?_
  let frMid :=
    (((fr1.set 8 (d1.regs.get .t0)).set 9 (d1.regs.get .t1)).set 10 (d1.regs.get .t2)).set 11
      (d1.regs.get .x26)
  have hfrMidLen : frMid.length = 20 := by simp [frMid, hfr1Len]
  have hfrMid18 : frMid[18]'(by omega) = xPtr := by
    simp only [frMid]; repeat (rw [List.getElem_set_ne (by omega)])
    rw [hfr1Hi 18 (by omega) (by omega)]; simp only [fr0]; rw [List.getElem_set_self]
    exact hrf1E.2.2.2.1
  obtain ⟨Fx18, hFx18⟩ := wordsAt_read_cell hS3 (i := 18) (by rw [hfrMidLen]; omega)
  rw [hfrMid18] at hFx18
  refine reloc_lw_step (off := 0x14e) (sz := 2) (rd := .a0) (rs1 := .sp) (imm := 72)
    (v := xPtr) (R := Fx18) hal hfit (by omega) hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by rw [hsp1]; exact hFx18) (by rw [hsp1]; exact isAligned_add_mul4 hspAl' 18) ?_
  refine reloc_aluBlock_step c0SetOps hal hfit hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
  have h15c : 0x14e + 2 + blockByteSize c0SetOps = 0x15c := rfl
  rw [h15c]
  obtain ⟨rfS2, hrfS2⟩ : ∃ r, evalAluOps (d1.regs.set .a0 xPtr) c0SetOps = r := ⟨_, rfl⟩
  have hrfS2E : rfS2.get .sp = sp ∧ rfS2.get .a0 = xPtr + 16#32 ∧
      rfS2.get .a1 = sp + 16#32 ∧ rfS2.get .a2 = yPtr ∧ rfS2.get .t2 = 4#32 := by
    rw [← hrfS2]; dsimp only [c0SetOps, evalAluOps, evalAluOp32]
    have h0r : ∀ rf : RegFile 32, rf.get .x0 = 0#32 := fun _ => rfl
    have hm32 : (-32 : Int64).toBitVec.setWidth 32 = -32#32 := rfl
    have h16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := rfl
    have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
    refine ⟨by repeat (rw [RegFile.get_set_of_ne _ (by decide)]); exact hsp1,
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
        RegFile.get_set_same _ (by decide), h16],
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hsp1, h16],
      by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), ha21, hm32, ← BitVec.sub_eq_add_neg,
        BitVec.add_sub_cancel],
      by rw [RegFile.get_set_same _ (by decide), h0r, BitVec.zero_add, h4]⟩
  rw [hrfS2]
  refine reloc_jal_step (off := 0x15c) (sz := 2) (rd := .x0) (delta := -332)
    hal hfit (by omega) hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by rw [show (-332 : Int64).toInt = -332 from rfl]; decide)
    (by rw [show (-332 : Int64).toInt = -332 from rfl]; omega)
    (by rw [show (-332 : Int64).toInt = -332 from rfl]; decide) ?_
  have hx0_s2 : ∀ v, rfS2.set .x0 v = rfS2 := fun v => by simp [RegFile.set]
  have h10pc : (((0x15c : Nat) : Int) + (-332 : Int64).toInt).toNat = 0x10 := by
    rw [show (-332 : Int64).toInt = -332 from rfl]; decide
  rw [hx0_s2, h10pc]
  -- Pass 2 (pass1 = false, baseIdx = 4)
  refine eventually_trans _ _ _ _
    (c0Pass_spec (baseIdx := 4) (pass1 := false) hal hfit hspAl' (isAligned_add_mul4 hxAl 4) hyAl
      hfrMidLen (Or.inr ⟨rfl, rfl⟩) hrfS2E.1 hrfS2E.2.1 hrfS2E.2.2.1 hrfS2E.2.2.2.1 hrfS2E.2.2.2.2
      (fe4Readable_hi (hxDisj frMid hfrMidLen dmS3 hS3)) hS3 hyDisj) ?_
  rintro ⟨⟨d2, pc2⟩, tr2⟩ ⟨hpc2, hsp2, _, ⟨fr2, hfr2Len, hfr2Lo, hfr2Hi, hdm2, hsum2⟩, hlk2⟩
  dsimp only at hpc2 hsp2 hfr2Len hfr2Lo hfr2Hi hdm2 hsum2 hlk2
  subst hpc2 hlk2
  -- Epilogue: sw t0/t1/t2 to 48..56(sp); mv t2, x26
  refine sw_wordsAt_step (off := 0x164) (sz := 2) (idx := 12) (rs2 := .t0)
    hal hfit (by omega) (by omega) hspAl' hsp2 hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hdm2 fun dmF0
      hF0 => ?_
  refine sw_wordsAt_step (off := 0x166) (sz := 2) (idx := 13) (rs2 := .t1)
    hal hfit (by omega) (by simp [hfr2Len]) hspAl' hsp2 hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hF0
      fun dmF1 hF1 => ?_
  refine sw_wordsAt_step (off := 0x168) (sz := 2) (idx := 14) (rs2 := .t2)
    hal hfit (by omega) (by simp [hfr2Len]) hspAl' hsp2 hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hF1 fun dmF2 hF2 => ?_
  refine reloc_aluBlock_step [(2,
    .ADD .t2 .x0 .x26)] hal hfit hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ?_
  have h16c : 0x168 + 2 + blockByteSize [(2, .ADD .t2 .x0 .x26)] = 0x16c := rfl
  rw [h16c]
  let frF := ((fr2.set 12 (d2.regs.get .t0)).set 13 (d2.regs.get .t1)).set 14 (d2.regs.get .t2)
  have hfrFLen : frF.length = 20 := by simp [frF, hfr2Len]
  let T : Fe16 :=
    ⟨⟨frF[0]'(by omega), frF[1]'(by omega), frF[2]'(by omega), frF[3]'(by omega),
      frF[4]'(by omega), frF[5]'(by omega), frF[6]'(by omega), frF[7]'(by omega)⟩,
     ⟨frF[8]'(by omega), frF[9]'(by omega), frF[10]'(by omega), frF[11]'(by omega),
      frF[12]'(by omega), frF[13]'(by omega), frF[14]'(by omega), d2.regs.get .x26⟩⟩
  have hTval : T.val = x.val * y.val := by
    rw [evalWords32_drop_take8 fr1 0 hfr1Len (by omega)] at hsum1
    rw [evalWords32_drop_take8 fr2 4 hfr2Len (by omega),
      evalWords32_drop_take8 frMid 4 hfrMidLen (by omega)] at hsum2
    have hM :=
      list_set4_8_11 fr1 (d1.regs.get .t0) (d1.regs.get .t1) (d1.regs.get .t2) (d1.regs.get .x26)
        hfr1Len
    have hF := list_set3_12_14 fr2 (d2.regs.get .t0) (d2.regs.get .t1) (d2.regs.get .t2) hfr2Len
    dsimp only at hM hF
    have hm4 : frMid[4]'(by omega) = fr1[4]'(by omega) := hM.2.1 4 (by decide)
    have hm5 : frMid[5]'(by omega) = fr1[5]'(by omega) := hM.2.1 5 (by decide)
    have hm6 : frMid[6]'(by omega) = fr1[6]'(by omega) := hM.2.1 6 (by decide)
    have hm7 : frMid[7]'(by omega) = fr1[7]'(by omega) := hM.2.1 7 (by decide)
    have hm8 : frMid[8]'(by omega) = d1.regs.get .t0 := hM.2.2.1
    have hm9 : frMid[9]'(by omega) = d1.regs.get .t1 := hM.2.2.2.1
    have hm10 : frMid[10]'(by omega) = d1.regs.get .t2 := hM.2.2.2.2.1
    have hm11 : frMid[11]'(by omega) = d1.regs.get .x26 := hM.2.2.2.2.2.1
    rw [hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11] at hsum2
    have hxySplit : x.val * y.val = (fe8Lo4 x).val * y.val + 2 ^ 128 * ((fe8Hi4 x).val * y.val) :=
      by
      rw [fe8_val_split4 x, Nat.add_mul, Nat.mul_assoc]
    rw [hxySplit]
    dsimp only [T, Fe16.val]
    change ((frF[0]'(by omega)).toNat + 2 ^ 32 * (frF[1]'(by omega)).toNat +
      2 ^ 64 * (frF[2]'(by omega)).toNat + 2 ^ 96 * (frF[3]'(by omega)).toNat +
      2 ^ 128 * (frF[4]'(by omega)).toNat + 2 ^ 160 * (frF[5]'(by omega)).toNat +
      2 ^ 192 * (frF[6]'(by omega)).toNat + 2 ^ 224 * (frF[7]'(by omega)).toNat) +
      2 ^ 256 * ((frF[8]'(by omega)).toNat + 2 ^ 32 * (frF[9]'(by omega)).toNat +
      2 ^ 64 * (frF[10]'(by omega)).toNat + 2 ^ 96 * (frF[11]'(by omega)).toNat +
      2 ^ 128 * (frF[12]'(by omega)).toNat + 2 ^ 160 * (frF[13]'(by omega)).toNat +
      2 ^ 192 * (frF[14]'(by omega)).toNat + 2 ^ 224 * (d2.regs.get .x26).toNat) = _
    have hf12 : frF[12]'(by omega) = d2.regs.get .t0 := hF.2.2.1
    have hf13 : frF[13]'(by omega) = d2.regs.get .t1 := hF.2.2.2.1
    have hf14 : frF[14]'(by omega) = d2.regs.get .t2 := hF.2.2.2.2.1
    rw [hF.2.1 0 (by decide), hF.2.1 1 (by decide), hF.2.1 2 (by decide), hF.2.1 3 (by decide),
      hF.2.1 4 (by decide), hF.2.1 5 (by decide), hF.2.1 6 (by decide), hF.2.1 7 (by decide),
      hF.2.1 8 (by decide), hF.2.1 9 (by decide), hF.2.1 10 (by decide), hF.2.1 11 (by decide),
      hf12, hf13, hf14,
      hfr2Lo 0 (by decide), hfr2Lo 1 (by decide), hfr2Lo 2 (by decide), hfr2Lo 3 (by decide),
      hM.2.1 0 (by decide), hM.2.1 1 (by decide), hM.2.1 2 (by decide), hM.2.1 3 (by decide)]
    simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add] at hsum1 hsum2
    exact mul8x8_combine_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsum1 hsum2
  have hfrF16 : frF[16]'(by omega) = d.regs.get .ra := by
    have hF := list_set3_12_14 fr2 (d2.regs.get .t0) (d2.regs.get .t1) (d2.regs.get .t2) hfr2Len
    have hM :=
      list_set4_8_11 fr1 (d1.regs.get .t0) (d1.regs.get .t1) (d1.regs.get .t2) (d1.regs.get .x26)
        hfr1Len
    rw [hF.2.2.2.2.2 16 (by decide) (by decide), hfr2Hi 16 (by decide) (by decide),
      hM.2.2.2.2.2.2 16 (by decide) (by decide), hfr1Hi 16 (by decide) (by decide)]
    simp only [fr0]; rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getElem_set_self]; exact hrf1E.2.1
  have hfrF17 : frF[17]'(by omega) = outPtr := by
    have hF := list_set3_12_14 fr2 (d2.regs.get .t0) (d2.regs.get .t1) (d2.regs.get .t2) hfr2Len
    have hM :=
      list_set4_8_11 fr1 (d1.regs.get .t0) (d1.regs.get .t1) (d1.regs.get .t2) (d1.regs.get .x26)
        hfr1Len
    rw [hF.2.2.2.2.2 17 (by decide) (by decide), hfr2Hi 17 (by decide) (by decide),
      hM.2.2.2.2.2.2 17 (by decide) (by decide), hfr1Hi 17 (by decide) (by decide)]
    simp only [fr0]; rw [List.getElem_set_ne (by omega), List.getElem_set_self]; exact hrf1E.2.2.1
  have hMfr : MontRed8FrameReadable dmF2 sp T (d.regs.get .ra) outPtr := by
    rw [← hfrF16, ← hfrF17]
    exact montRed8FrameReadable_of_wordsAt hfrFLen hF2
  have hTle : T.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) :=
    hTval ▸ Nat.mul_le_mul (by have := x.val_lt; omega) (by have := y.val_lt; omega)
  refine .done _ ⟨rfl, ?_, ⟨T, frF, hTval, hTle, ?_, hfrFLen, hF2, hMfr⟩, ?_⟩
  · dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_of_ne _ (by decide), hsp2]
  · dsimp only [evalAluOps, evalAluOp32]
    rw [RegFile.get_set_same _ (by decide), show d2.regs.get .x0 = 0#32 from rfl, BitVec.zero_add]
  · rw [hsp1]
    dsimp only [sp]
    have h72 : (72 : Int64).toBitVec.setWidth 32 = 72#32 := rfl
    simp only [feMulC0BodyLeak, c0POps, c0SetOps, aluBlockLeak, Nat.mul_zero, BitVec.add_zero,
      h72, List.append_assoc, List.cons_append, List.nil_append]

/-- End-to-end Core-0 `fe_mul` (`c0@0x818`) + `.Lmont_red8_lazy` (`c0@0x29c`) spec. -/
theorem feMulC0_spec {img : ByteArray}
    {baseAddr mulBase redBase foldBase sp0 outPtr xPtr yPtr : BitVec 32}
    {x y old : Fe8} {scratch : List (BitVec 32)} {d : MachineData 32} {R : Mem 32 → Prop}
    {tr : LeakTrace 32} {deltaRed deltaFold : Int64}
    (halImg : baseAddr.toNat % 2 = 0) (hfitImg : baseAddr.toNat + img.size ≤ 2 ^ 32)
    (hsubMul : SubImageAt img feMulC0Subr baseAddr mulBase)
    (hsubRed : SubImageAt img montRed8BodySubr baseAddr redBase)
    (hsubFold : SubImageAt img lazyFoldAddSubr baseAddr foldBase)
    (halMul : mulBase.toNat % 2 = 0) (halRed : redBase.toNat % 2 = 0)
    (halFold : foldBase.toNat % 2 = 0)
    (hjMulOff : mulBase.toNat - baseAddr.toNat + 0x16c < img.size)
    (hjMulDec : decodeAt img (mulBase.toNat - baseAddr.toNat + 0x16c) =
      some (4, ⟨.JAL .x0 (.int64 deltaRed)⟩))
    (hjMulTgt : ((mulBase.toNat - baseAddr.toNat + 0x16c : Nat) : Int) + deltaRed.toInt =
      ((redBase.toNat - baseAddr.toNat : Nat) : Int))
    (hjRedOff : redBase.toNat - baseAddr.toNat + 468 < img.size)
    (hjRedDec : decodeAt img (redBase.toNat - baseAddr.toNat + 468) =
      some (4, ⟨.JAL .x0 (.int64 deltaFold)⟩))
    (hjRedTgt : ((redBase.toNat - baseAddr.toNat + 468 : Nat) : Int) + deltaFold.toInt =
      ((foldBase.toNat - baseAddr.toNat : Nat) : Int))
    (hspAl : isAligned .W32 sp0 = true) (houtAl : isAligned .W32 outPtr = true)
    (hxAl : isAligned .W32 xPtr = true) (hyAl : isAligned .W32 yPtr = true)
    (hlen : scratch.length = 20)
    (hsp : d.regs.get .sp = sp0) (ha0 : d.regs.get .a0 = outPtr)
    (ha1 : d.regs.get .a1 = xPtr) (ha2 : d.regs.get .a2 = yPtr)
    (hmem : d.dmem =⋆ wordsAt (sp0 - 80#32) scratch ⋆ (fe8At outPtr old ⋆ R))
    (hxDisj : ∀ fr : List (BitVec 32), fr.length = 20 →
      ∀ dm, (dm =⋆ wordsAt (sp0 - 80#32) fr ⋆ (fe8At outPtr old ⋆ R)) → Fe8Readable dm xPtr x)
    (hyDisj : ∀ fr : List (BitVec 32), fr.length = 20 →
      ∀ dm, (dm =⋆ wordsAt (sp0 - 80#32) fr ⋆ (fe8At outPtr old ⋆ R)) → Fe8Readable dm yPtr y) :
    let sp := sp0 - 80#32
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        st.ms.data.regs.get .sp = sp0 ∧
        (∃ (out : Fe8) (frame' : List (BitVec 32)),
          out.val < 2 ^ 256 ∧
          out.val % p256 = montMul x.val y.val ∧
          frame'.length = 20 ∧
          st.ms.data.dmem =⋆ wordsAt sp frame' ⋆ (fe8At outPtr out ⋆ R)) ∧
        st.leak = tr ++ feMulC0BodyLeak mulBase xPtr yPtr sp ++
          [LeakEvent.fetch (mulBase + 0x16c#32) 4, .jump] ++
          montRed8BodyLeak redBase sp ++
          [LeakEvent.fetch (redBase + 468#32) 4, .jump] ++
          lazyFoldAddLeak foldBase outPtr (d.regs.get .ra))
      ⟨⟨d, pcAt mulBase 0⟩, tr⟩ := by
  have hfitM : mulBase.toNat + feMulC0Subr.size ≤ 2 ^ 32 := by
    have := hsubMul.1; have := hsubMul.2.2.1; omega
  have hev1 := eventually_byteStepCT_subimage hsubMul
    (feMulC0Body_spec (tr := tr) halMul hfitM hspAl hxAl hyAl hlen hsp ha0 ha1 ha2 hmem
      hxDisj hyDisj)
  refine eventually_trans _ _ _ _ hev1 ?_
  rintro ⟨⟨d1, pc1⟩, tr1⟩ ⟨hpc1, hsp1, ⟨T, frame', hTval, hTle, ht21, hlen', hmem1, hMfr⟩, hlk1⟩
  dsimp only at hpc1 hsp1 hTval hTle ht21 hlen' hmem1 hMfr hlk1
  have hpc1Eq : pc1 = pcAt baseAddr (mulBase.toNat - baseAddr.toNat + 0x16c) := by
    rw [hpc1]; unfold pcAt; congr 2; apply BitVec.eq_of_toNat_eq
    have := hsubMul.2.1; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  subst hpc1Eq hlk1
  have hloJ : 0 ≤ ((mulBase.toNat - baseAddr.toNat + 0x16c : Nat) : Int) + deltaRed.toInt := by
    omega
  have htnJ : (((mulBase.toNat - baseAddr.toNat + 0x16c : Nat) : Int) + deltaRed.toInt).toNat =
      redBase.toNat - baseAddr.toNat := by omega
  refine reloc_jal_step (sz := 4) (rd := .x0) (delta := deltaRed) halImg hfitImg hjMulOff hjMulDec
    hloJ (by have := hsubRed.2.2.1; have := hsubRed.1; omega) (by rw [htnJ]; omega) ?_
  have hx0 : ∀ v, d1.regs.set .x0 v = d1.regs := fun v => by simp [RegFile.set]
  have hpcRed : pcAt baseAddr
      (((mulBase.toNat - baseAddr.toNat + 0x16c : Nat) : Int) + deltaRed.toInt).toNat =
      pcAt redBase 0 := by
    rw [htnJ]; unfold pcAt; congr 2; apply BitVec.eq_of_toNat_eq
    have := hsubRed.2.1; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hx0, hpcRed]
  have hspAl' : isAligned .W32 (sp0 - 80#32) = true := by
    have h80 : sp0 + (-80 : Int64).toBitVec.setWidth 32 = sp0 - 80#32 := by
      apply BitVec.eq_of_toNat_eq
      have h : ((-80 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 80 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_sub, h]; simp; omega
    exact h80 ▸ isAligned_sub80 hspAl
  have hmem1' : d1.dmem =⋆ fe8At outPtr old ⋆ (wordsAt (sp0 - 80#32) frame' ⋆ R) := by ecancel
  refine eventually_trans _ _ _ _
    (montRed8Lazy_spec halImg hfitImg hsubRed hsubFold halRed halFold hjRedOff hjRedDec hjRedTgt
      hspAl' houtAl hsp1 ht21 hTle hMfr hmem1') ?_
  rintro st ⟨hpc2, ha02, hra2, hsp2, ⟨out, houtLt, _, houtMul, hmem2⟩, hlk2⟩
  have hspRest : sp0 - 80#32 + 80#32 = sp0 := BitVec.sub_add_cancel sp0 80#32
  have hpcMulEq : baseAddr + BitVec.ofNat 32 (mulBase.toNat - baseAddr.toNat + 0x16c) =
      mulBase + 0x16c#32 := by
    apply BitVec.eq_of_toNat_eq; have := hsubMul.2.1
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine .done _ ⟨hpc2, ha02, hra2, hsp2.trans hspRest,
    ⟨out, frame', houtLt, houtMul x.val y.val hTval, hlen', by ecancel⟩, ?_⟩
  rw [hlk2, hpcMulEq]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio
