/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0IoMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0Control
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 0 Mixed-IO Subroutine `.L_enc12_poly_a` (`MlKem3Prod.Core0IoEnc12`)

Full `CoreIoExec` + `Core0HostExec` + `CtProfile.bao1x` + FIPS 203 canonical-encode specification
for `.L_enc12_poly_a` (`0x5a8..0x614`):
1. **`Core0HostExec`**: zero-Kraken-TCB Core 0 execution interleaved with hardware-FIFO-depth-safe
   host `FIFO0` drain steps (`hostDrain0`).
2. **`enc12Pair24` & `enc12Pair24_sound`**: each packed word in `POLY_A` is canonicalized via
   Unsigned Plantard `Z_ONE` (`< Q`) and packed into 24 bits `(c1 <<< 12) ||| c0`.
3. **`c0_enc12_iter_exec`**: single-word `CoreIoExec 0` step (`0x5bc..0x614`), emitting 0 words
   when `nb = 0` or pushing 1 packed 32-bit word to `FIFO0` when `nb ∈ {8, 16, 24}`.
4. **`c0_enc12_poly_a_exec`**: full 128-word → 96-word `Core0HostExec` theorem followed by
   `.L_wait_fifo_empty` (`0x04c`) returning to `.L_cmd_loop` (`0x020`), with fixed
   secret-independent PC trace and `NoFifo3Ops`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Hardware-FIFO-Safe `Core0HostExec` Judgment (Zero Kraken TCB) -/

/-- Zero-Kraken-TCB Core 0 execution interleaved with host `FIFO0` drain steps (`hostDrain0`) so
streaming output routines (`> 8` words) strictly respect `bioFifoDepth = 9`. -/
inductive Core0HostExec :
    BioCoreState → BioSharedState → BioCoreState → BioSharedState →
    List BioIoOp → List (BitVec 32) → Prop where
  | refl (c : BioCoreState) (sh : BioSharedState) :
      Core0HostExec c sh c sh [] []
  | core {c₀ c₁ c₂ : BioCoreState} {sh₀ sh₁ sh₂ : BioSharedState}
      {ops₁ ops₂ : List BioIoOp} {pcs₁ pcs₂ : List (BitVec 32)}
      (h1 : ∀ clks : List (BitVec 30), clks.length = pcs₁.length →
        CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ ops₁ pcs₁)
      (h2 : Core0HostExec c₁ sh₁ c₂ sh₂ ops₂ pcs₂) :
      Core0HostExec c₀ sh₀ c₂ sh₂ (ops₁ ++ ops₂) (pcs₁ ++ pcs₂)
  | hostDrain0 {c₀ c₂ : BioCoreState} {sh₀ sh₂ : BioSharedState}
      {w : BitVec 32} {rest : List (BitVec 32)}
      {ops : List BioIoOp} {pcs : List (BitVec 32)}
      (hpop : (sh₀.fifos.get ⟨0, by decide⟩).entries = w :: rest)
      (h2 : Core0HostExec c₀
        { sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ (sh₀.fifos.get ⟨0, by decide⟩).pop.2 }
        c₂ sh₂ ops pcs) :
      Core0HostExec c₀ sh₀ c₂ sh₂ ops pcs

theorem Core0HostExec.of_coreIoExec {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (h : ∀ clks : List (BitVec 30), clks.length = pcs.length →
      CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ ops pcs) :
    Core0HostExec c₀ sh₀ c₁ sh₁ ops pcs := by
  simpa using Core0HostExec.core h (Core0HostExec.refl c₁ sh₁)

theorem Core0HostExec.trans {c₀ c₁ c₂ : BioCoreState} {sh₀ sh₁ sh₂ : BioSharedState}
    {ops₁ ops₂ : List BioIoOp} {pcs₁ pcs₂ : List (BitVec 32)}
    (h1 : Core0HostExec c₀ sh₀ c₁ sh₁ ops₁ pcs₁)
    (h2 : Core0HostExec c₁ sh₁ c₂ sh₂ ops₂ pcs₂) :
    Core0HostExec c₀ sh₀ c₂ sh₂ (ops₁ ++ ops₂) (pcs₁ ++ pcs₂) := by
  induction h1 with
  | refl => simpa using h2
  | core ha _ ih =>
    simpa [List.append_assoc] using Core0HostExec.core ha (ih h2)
  | hostDrain0 hpop _ ih =>
    exact Core0HostExec.hostDrain0 hpop (ih h2)

theorem evalFifoEventBits_eq_of_len {f1 f2 : Vec4 BioFifo} {cfg : FifoEventConfig}
    (h : ∀ fid : FifoId, (f1.get fid).entries.length = (f2.get fid).entries.length) :
    evalFifoEventBits f1 cfg = evalFifoEventBits f2 cfg := by
  have hlv : ∀ fid : FifoId, (f1.get fid).level = (f2.get fid).level := fun fid => by
    unfold BioFifo.level
    rw [h fid]
  unfold evalFifoEventBits
  simp only [hlv]

/-! ## 2. Pure `.L_enc12_poly_a` Spec & Plantard Canonicalization Bridge -/

/-- Canonicalize both 16-bit lanes of word `w` via `Z_ONE` and pack into 24 bits
`(c1 <<< 12) ||| c0`, matching `0x5bc..0x5dc` of `.L_enc12_poly_a`. -/
def enc12Pair24 (w : BitVec 32) : BitVec 32 :=
  let c0 := rvMulhu ((w &&& c0Mask16) * c0ZOne) c0Q
  let c1 := rvMulhu ((w >>> 16) * c0ZOne) c0Q
  (c1 <<< 12) ||| c0

theorem enc12Pair24_sound (w : BitVec 32)
    (hlo : swarLo16 w.toNat ≤ 56592) (hhi : swarHi16 w.toNat ≤ 56592) :
    let c0 := (swarLo16 w.toNat) % mlkemQ
    let c1 := (swarHi16 w.toNat) % mlkemQ
    (enc12Pair24 w).toNat = c0 + c1 * 2 ^ 12 ∧ c0 < mlkemQ ∧ c1 < mlkemQ := by
  dsimp only
  have hc0 : rvMulhu ((w &&& c0Mask16) * c0ZOne) c0Q =
      BitVec.ofNat 32 (swarLo16 w.toNat % mlkemQ) := by
    rw [rvMulhu_plantardU, c0ZOne_eq]
    have hmask : (w &&& c0Mask16).toNat = swarLo16 w.toNat := by
      unfold c0Mask16 swarLo16
      rw [BitVec.toNat_and, show (0x0000ffff#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    rw [hmask]
    exact congrArg (BitVec.ofNat 32) (mlkem_plantardU_reduce _ (by omega))
  have hc1 : rvMulhu ((w >>> 16) * c0ZOne) c0Q =
      BitVec.ofNat 32 (swarHi16 w.toNat % mlkemQ) := by
    rw [rvMulhu_plantardU, c0ZOne_eq]
    have hsh : (w >>> 16).toNat = swarHi16 w.toNat := by
      simp [swarHi16, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [hsh]
    exact congrArg (BitVec.ofNat 32) (mlkem_plantardU_reduce _ (by omega))
  have hlt0 : swarLo16 w.toNat % mlkemQ < mlkemQ := Nat.mod_lt _ (by decide)
  have hlt1 : swarHi16 w.toNat % mlkemQ < mlkemQ := Nat.mod_lt _ (by decide)
  refine ⟨?_, hlt0, hlt1⟩
  unfold enc12Pair24
  rw [hc0, hc1]
  have h0lt : swarLo16 w.toNat % mlkemQ < 4096 := by
    unfold mlkemQ at hlt0 ⊢
    omega
  have h1lt : swarHi16 w.toNat % mlkemQ < 4096 := by
    unfold mlkemQ at hlt1 ⊢
    omega
  have hor : ∀ (a b : Nat), a < 4096 → b < 4096 →
      ((BitVec.ofNat 32 b <<< 12) ||| BitVec.ofNat 32 a).toNat = a + b * 2 ^ 12 := fun a b ha hb =>
        by
    have ha32 : (BitVec.ofNat 32 a).toNat = a := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hb32 : (BitVec.ofNat 32 b).toNat = b := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    generalize BitVec.ofNat 32 a = av at ha32 ⊢
    generalize BitVec.ofNat 32 b = bv at hb32 ⊢
    wnf_omega
  exact hor _ _ h0lt h1lt

/-- Exact bit-stream recurrence of `.L_enc12_poly_a` over `ws` from `(bb, nb)`, returning the list
of 32-bit words pushed to `FIFO0`. -/
def enc12Stream (bb : BitVec 32) (nb : Nat) : List (BitVec 32) → List (BitVec 32)
  | [] => []
  | w :: rest =>
    let p24 := enc12Pair24 w
    let bb1 := bb ||| (p24 <<< nb)
    let nb1 := nb + 24
    if nb1 < 32 then enc12Stream bb1 nb1 rest
    else
      let nb2 := nb1 - 32
      let bb2 := if nb2 = 0 then 0#32 else p24 >>> (24 - nb2)
      bb1 :: enc12Stream bb2 nb2 rest

theorem enc12Stream_length_128 (ws : List (BitVec 32)) (h : ws.length = 128) :
    (enc12Stream 0#32 0 ws).length = 96 := by
  have h4 : ∀ (k : Nat) (l : List (BitVec 32)), l.length = 4 * k →
      (enc12Stream 0#32 0 l).length = 3 * k := by
    intro k
    induction k with
    | zero =>
      intro l hl
      cases l with
      | nil => rfl
      | cons _ _ => simp at hl
    | succ k ih =>
      intro l hl
      match l, hl with
      | w0 :: w1 :: w2 :: w3 :: rest, hl =>
        have hr : rest.length = 4 * k := by
          simp at hl
          omega
        have hstep : (enc12Stream 0#32 0 (w0 :: w1 :: w2 :: w3 :: rest)).length =
            3 + (enc12Stream 0#32 0 rest).length := by
          simp only [enc12Stream, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
            List.length_cons]
          omega
        rw [hstep, ih rest hr]
        omega
      | [], hl => simp at hl
      | [_], hl | [_, _], hl | [_, _, _], hl =>
        simp at hl
        omega
  exact h4 32 ws (by omega)

/-! ## 3. Pure-Slice Certificates & CT Proofs for `.L_enc12_poly_a` -/

theorem c0Enc12Pro_pure : BioImagePureRv32eScratch (c0Subr 0x5a8 0x5bc) 0x5a8#32 :=
  c0Subr_pure_of_hwCheck 0x5a8 0x5bc (by decide) (by decide) (by decide) (by decide)
theorem c0Enc12PreA_pure : BioImagePureRv32eScratch (c0Subr 0x5bc 0x5e0) 0x5bc#32 :=
  c0Subr_pure_of_hwCheck 0x5bc 0x5e0 (by decide) (by decide) (by decide) (by decide)
theorem c0Enc12PreB_pure : BioImagePureRv32eScratch (c0Subr 0x5e4 0x5ec) 0x5e4#32 :=
  c0Subr_pure_of_hwCheck 0x5e4 0x5ec (by decide) (by decide) (by decide) (by decide)
theorem c0Enc12Post_pure : BioImagePureRv32eScratch (c0Subr 0x5ee 0x614) 0x5ee#32 :=
  c0Subr_pure_of_hwCheck 0x5ee 0x614 (by decide) (by decide) (by decide) (by decide)

noncomputable def enc12IterPcs (idx nb : Nat) : List (BitVec 32) :=
  let pre := [ 0x5bc#32, 0x5c0#32, 0x5c4#32, 0x5c8#32, 0x5cc#32, 0x5d0#32, 0x5d4#32
             , 0x5d8#32, 0x5da#32, 0x5dc#32, 0x5e0#32, 0x5e4#32, 0x5e8#32 ]
  let mid :=
    if nb + 24 < 32 then []
    else if nb + 24 - 32 = 0 then [ 0x5ec#32, 0x5ee#32, 0x5f0#32, 0x604#32 ]
    else [ 0x5ec#32, 0x5ee#32, 0x5f0#32, 0x5f4#32, 0x5f8#32, 0x5fc#32, 0x600#32 ]
  let tail := if idx + 1 != 128 then [ 0x608#32, 0x60c#32 ] else [ 0x608#32, 0x60c#32, 0x610#32 ]
  pre ++ mid ++ tail

noncomputable def enc12LoopPcs : Nat → Nat → Nat → List (BitVec 32)
  | 0, _, _ => []
  | n + 1, idx, nb =>
    let nb' := if nb + 24 < 32 then nb + 24 else nb + 24 - 32
    enc12IterPcs idx nb ++ enc12LoopPcs n (idx + 1) nb'

noncomputable def enc12FullPcs : List (BitVec 32) :=
  [ 0x5a8#32, 0x5ac#32, 0x5b0#32, 0x5b4#32, 0x5b6#32, 0x5b8#32 ] ++
    enc12LoopPcs 128 0 0 ++ [ 0x04c#32, 0x050#32, 0x054#32, 0x056#32 ]

private theorem c0_enc12_pro_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (hst : st.length = 16) (hp : polyA.length = 128)
    (hv : vecBuf.length = 128)
    (hx2 : d.regs.get .x2 = c0StackBase) (hx8 : d.regs.get .x8 = c0RodataBase)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x5a8 0x5bc) 0x5a8#32)
      (fun s =>
        s.ms.pc = Int64.ofBitVec ((0x5bc#32 : BitVec 32).zeroExtend 64) ∧
        (∃ st₁ p₁ vb₁,
          st₁.length = 16 ∧ p₁.length = 128 ∧ vb₁.length = 128 ∧
          (s.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes p₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vb₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
          s.ms.data.regs.get .x5 = 0#32 ∧ s.ms.data.regs.get .x6 = 0#32 ∧
          s.ms.data.regs.get .x7 = 32#32 ∧ s.ms.data.regs.get .x10 = c0PolyABase ∧
          s.ms.data.regs.get .x11 = c0PolyABase + 512#32 ∧ s.ms.data.regs.get .x27 = c0ZOne ∧
          (∀ r : Reg, r.toNat ∉ [5, 6, 7, 10, 11, 27] → s.ms.data.regs.get r = d.regs.get r)) ∧
        s.leak = [] ++ [.fetch 0x5a8#32 4, .fetch 0x5ac#32 4, .fetch 0x5b0#32 4,
          .load (c0RodataBase + 8#32) .W32, .fetch 0x5b4#32 2, .fetch 0x5b6#32 2,
          .fetch 0x5b8#32 4])
      ⟨⟨d, Int64.ofNat 0x5a8⟩, []⟩ := by
  rcases d with ⟨dr, dm, dc⟩
  dsimp only at hx2 hx8 hmem
  bct_step ⟨.ADDI .x10 .x2 (.int64 64)⟩
  rw [hx2, show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 64) = c0PolyABase by decide]
  bct_step ⟨.ADDI .x11 .x10 (.int64 512)⟩
  rw [show BitVec.setWidth 32 (Int64.toBitVec 512) = 512#32 by decide]
  bct_step ⟨.LW .x27 ⟨.x8, .int64 8⟩⟩
  rw [hx8, show BitVec.setWidth 32 (Int64.toBitVec 8) = 8#32 by decide]
  rw [words32_load32_sep (ws := c0RodataWords) (base := c0RodataBase) (i := 2)
    (by rw [c0RodataWords_length]; decide) (by rw [c0RodataWords_length]; decide) (by decide)
    (by decide) (by ecancel), c0Rodata_consts.2.2.1]
  bct_step ⟨.ADDI .x5 .x0 (.int64 0)⟩
  bct_step ⟨.ADDI .x6 .x0 (.int64 0)⟩
  bct_step ⟨.ADDI .x7 .x0 (.int64 32)⟩
  rw [show (0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 32) = 32#32 by decide]
  refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x5bc (by decide)).symm,
    ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by dsimp only; rw [RegFile.get_set_same _ (by decide)],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true],
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        dsimp only
        rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.1))]⟩, rfl⟩

private theorem c0_enc12_preA_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (idx nb : Nat)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hidx : idx < 128) (hnb : nb = 0 ∨ nb = 8 ∨ nb = 16 ∨ nb = 24)
    (hx3 : d.regs.get .x3 = c0Q) (hx6 : d.regs.get .x6 = BitVec.ofNat 32 nb)
    (hx9 : d.regs.get .x9 = c0Mask16)
    (hx10 : d.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * idx))
    (hx27 : d.regs.get .x27 = c0ZOne)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    let w := polyA[idx]'(by omega)
    let p24 := enc12Pair24 w
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x5bc 0x5e0) 0x5bc#32)
      (fun s =>
        s.ms.pc = Int64.ofBitVec ((0x5e0#32 : BitVec 32).zeroExtend 64) ∧
        (∃ st₁ p₁ vb₁,
          st₁.length = 16 ∧ p₁.length = 128 ∧ vb₁.length = 128 ∧
          (s.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes p₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vb₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
          s.ms.data.regs.get .x12 = p24 ∧ s.ms.data.regs.get .x13 = p24 <<< nb ∧
          (∀ r : Reg, r.toNat ∉ [12, 13] → s.ms.data.regs.get r = d.regs.get r)) ∧
        s.leak = [] ++ [.fetch 0x5bc#32 4, .load (c0PolyABase + BitVec.ofNat 32 (4 * idx)) .W32,
          .fetch 0x5c0#32 4, .fetch 0x5c4#32 4, .fetch 0x5c8#32 4, .fetch 0x5cc#32 4,
          .fetch 0x5d0#32 4, .fetch 0x5d4#32 4, .fetch 0x5d8#32 2, .fetch 0x5da#32 2,
          .fetch 0x5dc#32 4])
      ⟨⟨d, Int64.ofNat 0x5bc⟩, []⟩ := by
  rcases d with ⟨dr, dm, dc⟩
  dsimp only at hx3 hx6 hx9 hx10 hx27 hmem ⊢
  have hal : isAligned .W32 (c0PolyABase + BitVec.ofNat 32 (4 * idx)) = true := by
    apply isAligned_W32_of_mod4
    rw [BitVec.toNat_add, show c0PolyABase.toNat = 0xc00 by decide, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 * idx < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 0xc00 + 4 * idx < 2 ^ 32)]
    omega
  have hshNb : (BitVec.ofNat 32 nb).toNat % 32 = nb := by
    rcases hnb with rfl | rfl | rfl | rfl <;> decide
  bct_step ⟨.LW .x12 ⟨.x10, .int64 0⟩⟩
  rw [hx10]
  rw [words32_load32_sep (ws := polyA) (base := c0PolyABase) (i := idx)
    (by omega) (by omega) rfl hal (by ecancel)]
  bct_step ⟨.AND .x13 .x12 .x9⟩
  rw [hx9]
  bct_step ⟨.SRLI .x12 .x12 16⟩
  bct_step ⟨.MUL .x13 .x13 .x27⟩
  rw [hx27]
  bct_step ⟨.MUL .x12 .x12 .x27⟩
  rw [hx27]
  bct_step ⟨.MULHU .x13 .x13 .x3⟩
  rw [hx3]
  bct_step ⟨.MULHU .x12 .x12 .x3⟩
  rw [hx3]
  bct_step ⟨.SLLI .x12 .x12 12⟩
  bct_step ⟨.OR .x12 .x12 .x13⟩
  bct_step ⟨.SLL .x13 .x12 .x6⟩
  rw [hx6, hshNb]
  refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x5e0 (by decide)).symm,
    ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
      by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true]; rfl,
      by dsimp only; rw [RegFile.get_set_same _ (by decide)]; rfl,
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        dsimp only
        rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1))]⟩, rfl⟩

private theorem c0_enc12_preB_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (nb : Nat)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hnb : nb = 0 ∨ nb = 8 ∨ nb = 16 ∨ nb = 24)
    (hx6 : d.regs.get .x6 = BitVec.ofNat 32 nb) (hx7 : d.regs.get .x7 = 32#32)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    let outPc : BitVec 32 := if nb + 24 < 32 then 0x608#32 else 0x5ec#32
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x5e4 0x5ec) 0x5e4#32)
      (fun s =>
        s.ms.pc = Int64.ofBitVec (outPc.zeroExtend 64) ∧
        (∃ st₁ p₁ vb₁,
          st₁.length = 16 ∧ p₁.length = 128 ∧ vb₁.length = 128 ∧
          (s.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes p₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vb₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
          s.ms.data.regs.get .x6 = BitVec.ofNat 32 (nb + 24) ∧
          (∀ r : Reg, r.toNat ≠ 6 → s.ms.data.regs.get r = d.regs.get r)) ∧
        s.leak = [] ++ [.fetch 0x5e4#32 4, .fetch 0x5e8#32 4, .branch (decide (nb + 24 < 32))])
      ⟨⟨d, Int64.ofNat 0x5e4⟩, []⟩ := by
  dsimp only
  have hadd24 : BitVec.ofNat 32 nb + BitVec.setWidth 32 (Int64.toBitVec 24) =
      BitVec.ofNat 32 (nb + 24) := by rcases hnb with rfl | rfl | rfl | rfl <;> decide
  have hslt : (BitVec.ofNat 32 (nb + 24)).slt 32#32 = decide (nb + 24 < 32) := by
    rcases hnb with rfl | rfl | rfl | rfl <;> decide
  bct_step ⟨.ADDI .x6 .x6 (.int64 24)⟩
  rw [hx6, hadd24]
  bct_step ⟨.BLT .x6 .x7 (.int64 32)⟩
  rw [hx7, hslt]
  by_cases hlt : nb + 24 < 32
  · simp only [decide_eq_true hlt, ↓reduceIte]
    bct_jmp 0x5e8 0x5ec 32 0x608
    refine .done _ ⟨by
      rw [ite_eq_left hlt]; exact (int64_ofNat_eq_zeroExtend 0x608
        (by decide)).symm,
      ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
        by dsimp only; rw [RegFile.get_set_same _ (by decide)],
        fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr))]⟩,
      rfl⟩
  · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    refine .done _ ⟨by
      rw [ite_eq_right hlt]; exact (int64_ofNat_eq_zeroExtend 0x5ec
        (by decide)).symm,
      ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
        by dsimp only; rw [RegFile.get_set_same _ (by decide)],
        fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr))]⟩,
      rfl⟩

private theorem c0_enc12_nx_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (k₀ : LeakTrace 32) (idx : Nat)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128) (hidx : idx < 128)
    (hx10 : d.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * idx))
    (hx11 : d.regs.get .x11 = c0PolyABase + 512#32)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    let outPc : BitVec 32 := if idx + 1 != 128 then 0x5bc#32 else 0x04c#32
    let tailLk : LeakTrace 32 :=
      if idx + 1 != 128 then [.fetch 0x608#32 4, .fetch 0x60c#32 4, .branch true]
      else [.fetch 0x608#32 4, .fetch 0x60c#32 4, .branch false, .fetch 0x610#32 4, .jump]
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x5ee 0x614) 0x5ee#32)
      (fun s =>
        s.ms.pc = Int64.ofBitVec (outPc.zeroExtend 64) ∧
        (∃ st₁ p₁ vb₁,
          st₁.length = 16 ∧ p₁.length = 128 ∧ vb₁.length = 128 ∧
          (s.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes p₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vb₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
          s.ms.data.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (idx + 1)) ∧
          (∀ r : Reg, r.toNat ≠ 10 → s.ms.data.regs.get r = d.regs.get r)) ∧
        s.leak = k₀ ++ tailLk)
      ⟨⟨d, Int64.ofNat 0x608⟩, k₀⟩ := by
  dsimp only
  have hadd4 : c0PolyABase + BitVec.ofNat 32 (4 * idx) + 4#32 =
      c0PolyABase + BitVec.ofNat 32 (4 * (idx + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  have hbne : (c0PolyABase + BitVec.ofNat 32 (4 * (idx + 1)) != c0PolyABase + 512#32) =
      (idx + 1 != 128) := by
    by_cases h : idx + 1 = 128
    · rw [h]; decide
    · have h1 : (c0PolyABase + BitVec.ofNat 32 (4 * (idx + 1)) != c0PolyABase + 512#32) = true := by
        rw [bne_iff_ne]
        intro heq
        have hnat := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          show c0PolyABase.toNat = 0xc00 by decide,
          show (512#32 : BitVec 32).toNat = 512 by decide] at hnat
        omega
      rw [h1, bne_iff_ne.mpr h]
  bct_step ⟨.ADDI .x10 .x10 (.int64 4)⟩
  rw [hx10, hadd4]
  bct_step ⟨.BNE .x10 .x11 (.int64 (-80))⟩
  rw [hx11, hbne]
  by_cases hc : (idx + 1 != 128) = true
  · simp only [hc, ↓reduceIte]
    bct_jmp 0x60c 0x610 (-80) 0x5bc
    refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x5bc (by decide)).symm,
      ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
        by dsimp only; rw [RegFile.get_set_same _ (by decide)],
        fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr))]⟩,
      by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
  · have hcf : (idx + 1 != 128) = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    bct_step ⟨.JAL .x0 (.int64 (-1476))⟩
    bct_jmp 0x610 0x614 (-1476) 0x04c
    refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x04c (by decide)).symm,
      ⟨st, polyA, vecBuf, hst, hp, hv, hmem, rfl, rfl, rfl,
        by dsimp only; rw [RegFile.get_set_same _ (by decide)],
        fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr))]⟩,
      by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩

private theorem c0_enc12_post_ct (d : MachineData 32) (st polyA vecBuf : List (BitVec 32))
    (R : Mem 32 → Prop) (idx nb : Nat) (p24 : BitVec 32)
    (hst : st.length = 16) (hp : polyA.length = 128) (hv : vecBuf.length = 128)
    (hidx : idx < 128) (hnb : nb = 8 ∨ nb = 16 ∨ nb = 24)
    (hx6 : d.regs.get .x6 = BitVec.ofNat 32 (nb + 24))
    (hx10 : d.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * idx))
    (hx11 : d.regs.get .x11 = c0PolyABase + 512#32)
    (hx12 : d.regs.get .x12 = p24)
    (hmem : d.dmem =⋆
      Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
      Eq ((words32ToBytes st).At c0StackBase) ⋆
      Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
      Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ R) :
    let nb2 := nb + 24 - 32
    let bb2 := if nb2 = 0 then 0#32 else p24 >>> (24 - nb2)
    let outPc : BitVec 32 := if idx + 1 != 128 then 0x5bc#32 else 0x04c#32
    let midLk : LeakTrace 32 :=
      if nb2 = 0 then [.fetch 0x5ee#32 2, .fetch 0x5f0#32 4, .branch true, .fetch 0x604#32 4]
      else [.fetch 0x5ee#32 2, .fetch 0x5f0#32 4, .branch false, .fetch 0x5f4#32 4,
            .fetch 0x5f8#32 4, .fetch 0x5fc#32 4, .fetch 0x600#32 4, .jump]
    let tailLk : LeakTrace 32 :=
      if idx + 1 != 128 then [.fetch 0x608#32 4, .fetch 0x60c#32 4, .branch true]
      else [.fetch 0x608#32 4, .fetch 0x60c#32 4, .branch false, .fetch 0x610#32 4, .jump]
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c0Subr 0x5ee 0x614) 0x5ee#32)
      (fun s =>
        s.ms.pc = Int64.ofBitVec (outPc.zeroExtend 64) ∧
        (∃ st₁ p₁ vb₁,
          st₁.length = 16 ∧ p₁.length = 128 ∧ vb₁.length = 128 ∧
          (s.ms.data.dmem =⋆
            Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
            Eq ((words32ToBytes st₁).At c0StackBase) ⋆
            Eq ((words32ToBytes p₁).At c0PolyABase) ⋆
            Eq ((words32ToBytes vb₁).At c0VecBufBase) ⋆ R) ∧
          st₁ = st ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
          s.ms.data.regs.get .x5 = bb2 ∧
          s.ms.data.regs.get .x6 = BitVec.ofNat 32 nb2 ∧
          s.ms.data.regs.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (idx + 1)) ∧
          (∀ r : Reg, r.toNat ∉ [5, 6, 10, 13] → s.ms.data.regs.get r = d.regs.get r)) ∧
        s.leak = [] ++ (midLk ++ tailLk))
      ⟨⟨d, Int64.ofNat 0x5ee⟩, []⟩ := by
  dsimp only
  have hsub32 : BitVec.ofNat 32 (nb + 24) + BitVec.setWidth 32 (Int64.toBitVec (-32)) =
      BitVec.ofNat 32 (nb + 24 - 32) := by rcases hnb with rfl | rfl | rfl <;> decide
  bct_step ⟨.ADDI .x6 .x6 (.int64 (-32))⟩
  rw [hx6, hsub32]
  bct_step ⟨.BEQ .x6 .x0 (.int64 20)⟩
  rcases hnb with rfl | hnbNz
  · simp only [show (BitVec.ofNat 32 (8 + 24 - 32) == 0#32) = true by decide, ↓reduceIte]
    bct_jmp 0x5f0 0x5f4 20 0x604
    bct_step ⟨.ADDI .x5 .x0 (.int64 0)⟩
    refine eventually_trans _ _ _ _
      (c0_enc12_nx_ct _ st polyA vecBuf R _ idx hst hp hv hidx
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx10])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11])
        hmem) fun s h => .done s ?_
    rcases h with ⟨hpc', ⟨st₁, p₁, vb₁, h1, h2, h3, hdm', h4, h5, h6, hx10', hpr'⟩, hlk'⟩
    refine ⟨hpc', ⟨st₁, p₁, vb₁, h1, h2, h3, hdm', h4, h5, h6,
      by
        rw [hpr' .x5 (by decide)]
        dsimp only
        rw [RegFile.get_set_same _ (by decide)],
      by rw [hpr' .x6 (by decide)]; simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq,
        reduceCtorEq, not_false_eq_true],
      hx10',
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rw [hpr' r hr.2.2.1, RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1))]⟩,
      by rw [hlk']; simp only [List.cons_append, List.nil_append]⟩
  · have hbeqF : (BitVec.ofNat 32 (nb + 24 - 32) == 0#32) = false := by
      rcases hnbNz with rfl | rfl <;> decide
    have hneq0 : ¬ (nb + 24 - 32 = 0) := by rcases hnbNz with rfl | rfl <;> decide
    have hshR : (((0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 24)) -
        BitVec.ofNat 32 (nb + 24 - 32)).toNat % 32 = 24 - (nb + 24 - 32) := by
      rcases hnbNz with rfl | rfl <;> decide
    rw [hbeqF]
    simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    bct_step ⟨.ADDI .x13 .x0 (.int64 24)⟩
    bct_step ⟨.SUB .x13 .x13 .x6⟩
    bct_step ⟨.SRL .x5 .x12 .x13⟩
    rw [hx12, hshR]
    bct_step ⟨.JAL .x0 (.int64 8)⟩
    bct_jmp 0x600 0x604 8 0x608
    refine eventually_trans _ _ _ _
      (c0_enc12_nx_ct _ st polyA vecBuf R _ idx hst hp hv hidx
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx10])
        (by simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hx11])
        hmem) fun s h => .done s ?_
    rcases h with ⟨hpc', ⟨st₁, p₁, vb₁, h1, h2, h3, hdm', h4, h5, h6, hx10', hpr'⟩, hlk'⟩
    refine ⟨hpc', ⟨st₁, p₁, vb₁, h1, h2, h3, hdm', h4, h5, h6,
      by
        simp only [hneq0, ↓reduceIte]
        rw [hpr' .x5 (by decide)]
        dsimp only
        rw [RegFile.get_set_same _ (by decide)],
      by rw [hpr' .x6 (by decide)]; simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq,
        reduceCtorEq, not_false_eq_true],
      hx10',
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rw [hpr' r hr.2.2.1, RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2)),
          RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1))]⟩,
      by rw [hlk']; simp only [hneq0, ↓reduceIte, List.cons_append, List.nil_append]⟩

/-! ## 4. Single-Iteration `CoreIoExec` & Full `.L_enc12_poly_a` Theorem -/

/-- Single word iteration (`0x5bc..0x614`) of `.L_enc12_poly_a` as a pure `CoreIoExec 0` step.
When `nb = 0`, emits zero IO ops (`[]`); when `nb ∈ {8, 16, 24}`, requires `(sh.fifos.get
0).writable`
and pushes 1 packed 32-bit word `bb ||| (enc12Pair24 polyA[idx] <<< nb)` to `FIFO0`. -/
theorem c0_enc12_iter_exec {c : BioCoreState} {sh : BioSharedState}
    {st polyA vecBuf : List (BitVec 32)} {idx nb : Nat} {bb : BitVec 32}
    (hidx : idx < 128) (hnb : nb = 0 ∨ nb = 8 ∨ nb = 16 ∨ nb = 24)
    (hs : Core0SramState c sh st polyA vecBuf) (hreg : Core0RegInv c.regs)
    (hpc : c.pc = 0x5bc#32) (hx5 : c.regs.X5 = bb) (hx6 : c.regs.X6 = BitVec.ofNat 32 nb)
    (hx7 : c.regs.X7 = 32#32)
    (hx10 : c.regs.X10 = c0PolyABase + BitVec.ofNat 32 (4 * idx))
    (hx11 : c.regs.X11 = c0PolyABase + 512#32) (hx27 : c.eventMask = c0ZOne)
    (hw : nb ≠ 0 → (sh.fifos.get ⟨0, by decide⟩).writable = true) :
    let w := polyA[idx]'(by have := hs.2.2.2.2.1; omega)
    let p24 := enc12Pair24 w
    let bb1 := bb ||| (p24 <<< nb)
    let ops := if nb + 24 < 32 then [] else [.fifoPush ⟨0, by decide⟩ bb1]
    let nb' := if nb + 24 < 32 then nb + 24 else nb + 24 - 32
    let bb' := if nb + 24 < 32 then bb1 else if nb' = 0 then 0#32 else p24 >>> (24 - nb')
    let outPc : BitVec 32 := if idx + 1 != 128 then 0x5bc#32 else 0x04c#32
    ∃ (c₂ : BioCoreState) (sh₂ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = (enc12IterPcs idx nb).length →
        CoreIoExec 0 c sh clks c₂ sh₂ ops (enc12IterPcs idx nb)) ∧
      Core0SramState c₂ sh₂ st polyA vecBuf ∧ Core0RegInv c₂.regs ∧ c₂.pc = outPc ∧
      c₂.regs.X5 = bb' ∧ c₂.regs.X6 = BitVec.ofNat 32 nb' ∧ c₂.regs.X7 = 32#32 ∧
      c₂.regs.X10 = c0PolyABase + BitVec.ofNat 32 (4 * (idx + 1)) ∧
      c₂.regs.X11 = c0PolyABase + 512#32 ∧ c₂.eventMask = c0ZOne ∧
      sh₂.fifos =
        (if nb + 24 < 32 then sh.fifos
         else sh.fifos.set ⟨0, by decide⟩ ((sh.fifos.get ⟨0, by decide⟩).push bb1)) ∧
      sh₂.eventBits = sh.eventBits ∧ sh₂.fifoEvents = sh.fifoEvents := by
  dsimp only
  have hstL := hs.2.2.2.1
  have hpL := hs.2.2.2.2.1
  have hvL := hs.2.2.2.2.2.1
  let w := polyA[idx]'(by omega)
  let p24 := enc12Pair24 w
  let bb1 := bb ||| (p24 <<< nb)
  -- Step 1: `0x5bc..0x5e0` (`c0Enc12PreA_pure`, 10 instructions)
  obtain ⟨cA, shA, stA, pA, vbA, rfA, hPreA, hsA, hpcA, hregA, _, hAev,
      ⟨hstA, hpA, hvA, hAx12, hAx13, hApres⟩, hfA, heA, hfeA⟩ :=
    c0_lift_subr (lo := 0x5bc) (hi := 0x5e0) (pc₀ := 0x5bc) (ra := 0x5e0#32)
      (fun rf st₁ p₁ vb₁ => st₁ = st ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
        rf.get .x12 = p24 ∧ rf.get .x13 = p24 <<< nb ∧
        ∀ r : Reg, r.toNat ∉ [12, 13] → rf.get r = c.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide) c0Enc12PreA_pure hs hpc
      (fun d R hregs hmem => by
        rw [← hregs]
        exact c0_enc12_preA_ct d st polyA vecBuf R idx nb hstL hpL hvL hidx hnb
          (by rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]; exact hreg.2.1)
          (by rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]; exact hx6)
          (by rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]; exact hreg.2.2.2.2)
          (by rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]; exact hx10)
          (by rw [hregs, c.toScratchRegFile_get_x27]; exact hx27) hmem)
  rw [hstA, hpA, hvA] at hsA
  have hArc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [12, 13] → cA.regs.get r = c.regs.get r :=
    fun r hr hnm => by rw [hregA r hr, hApres r hnm, c.toScratchRegFile_get_lt16 hr]
  -- Step 2: `0x5e0` (`OR x5, x5, x13`, 1-step `c0_step_pureAlu`)
  obtain ⟨dOr, hdecOr, hszOr, hopOr, hwfOr⟩ := c0_bioDecode_spec hsA.2.2.1 0x5e0 4
    (.OR .x5 .x5 .x13) (Or.inr rfl) (by decide) (by decide) (by decide)
  rw [← hpcA] at hdecOr
  let cO : BioCoreState := { cA with pc := 0x5e4#32, regs := cA.regs.set .x5 bb1 }
  have hOr : ∀ clk, CoreIoExec 0 cA shA [clk] cO shA [] [0x5e0#32] := fun clk => by
    have hv5 : cA.regs.get .x5 = bb := (hArc .x5 (by decide) (by decide)).trans hx5
    have hv13 : cA.regs.get .x13 = p24 <<< nb := (hregA .x13 (by decide)).trans hAx13
    have h := c0_step_pureAlu (rd := .x5) (rs1 := .x5) (rhs := bb1) clk hsA.1 hsA.2.1 hdecOr hwfOr
      (by decide) (by decide) (by decide) (Or.inr (Or.inr ⟨.x13, by decide, hopOr, by
        rw [hv5,
          hv13]⟩))
    rw [hpcA, hszOr,
      show ((0x5e0#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x5e4#32 by decide] at h
    exact h
  have hsO : Core0SramState cO shA st polyA vecBuf :=
    ⟨hsA.1, hsA.2.1, hsA.2.2.1, hstL, hpL, hvL,
      hsA.2.2.2.2.2.2.1, hsA.2.2.2.2.2.2.2.1, hsA.2.2.2.2.2.2.2.2⟩
  -- Step 3: `0x5e4..0x5ec` (`c0Enc12PreB_pure`, 2 instructions)
  let prePc : BitVec 32 := if nb + 24 < 32 then 0x608#32 else 0x5ec#32
  obtain ⟨c1, sh1, st1, p1, vb1, rf1, hPreB, hs1, hpc1, hreg1, _, h1ev,
      ⟨hst1, hp1, hv1, h1x6, h1pres⟩, hf1, he1, hfe1⟩ :=
    c0_lift_subr (lo := 0x5e4) (hi := 0x5ec) (pc₀ := 0x5e4) (ra := prePc)
      (fun rf st₁ p₁ vb₁ => st₁ = st ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
        rf.get .x6 = BitVec.ofNat 32 (nb + 24) ∧
        ∀ r : Reg, r.toNat ≠ 6 → rf.get r = cO.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide) c0Enc12PreB_pure hsO rfl
      (fun d R hregs hmem => by
        rw [← hregs]
        exact c0_enc12_preB_ct d st polyA vecBuf R nb hstL hpL hvL hnb
          (by rw [hregs,
            cO.toScratchRegFile_get_lt16 (by decide)]; exact (hArc .x6 (by decide)
              (by decide)).trans hx6)
          (by rw [hregs,
            cO.toScratchRegFile_get_lt16 (by decide)]; exact (hArc .x7 (by decide)
              (by decide)).trans hx7)
          hmem)
  rw [hst1, hp1, hv1] at hs1
  have h1rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [5, 6, 12, 13] → c1.regs.get r = c.regs.get r :=
    fun r hr hnm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
      rw [hreg1 r hr, h1pres r hnm.2.1, cO.toScratchRegFile_get_lt16 hr]
      have hOc : cO.regs.get r = cA.regs.get r := by
        cases r <;> first | rfl | exact absurd rfl hnm.1 | exact absurd hr (by decide)
      rw [hOc, hArc r hr (by simp [hnm.2.2.1, hnm.2.2.2])]
  have h1x5 : c1.regs.get .x5 = bb1 := by
    rw [hreg1 .x5 (by decide), h1pres .x5 (by decide), cO.toScratchRegFile_get_lt16 (by decide)]
    rfl
  have h1x12 : c1.regs.get .x12 = p24 := by
    rw [hreg1 .x12 (by decide), h1pres .x12 (by decide), cO.toScratchRegFile_get_lt16 (by decide)]
    exact (hregA .x12 (by decide)).trans hAx12
  have h1evEq : c1.eventMask = c0ZOne := by
    rw [h1ev, h1pres .x27 (by decide), cO.toScratchRegFile_get_x27]
    change cA.eventMask = _
    rw [hAev, hApres .x27 (by decide), c.toScratchRegFile_get_x27]
    exact hx27
  have hPre13 : ∀ clks : List (BitVec 30), clks.length = 13 →
      CoreIoExec 0 c sh clks c1 sh1 []
        [0x5bc#32, 0x5c0#32, 0x5c4#32, 0x5c8#32, 0x5cc#32, 0x5d0#32, 0x5d4#32,
         0x5d8#32, 0x5da#32, 0x5dc#32, 0x5e0#32, 0x5e4#32, 0x5e8#32] := by
    intro clks hcl
    have hsp : clks = clks.take 10 ++ (clks.drop 10).take 1 ++ clks.drop 11 := by
      have h1 := List.take_append_drop 10 clks
      have h2 := List.take_append_drop 1 (clks.drop 10)
      rw [List.drop_drop] at h2
      rw [List.append_assoc, h2, h1]
    rw [hsp]
    have hA := hPreA (clks.take 10) (by rw [List.length_take]; simp [fetchPcsOfLeak]; omega)
    match hDrop : (clks.drop 10).take 1 with
    | [kO] =>
      have hB := hOr kO
      have hC := hPreB (clks.drop 11) (by rw [List.length_drop]; simp [fetchPcsOfLeak]; omega)
      simpa [fetchPcsOfLeak] using (hA.trans hB).trans hC
    | [] | _ :: _ :: _ =>
      have hlen : ((clks.drop 10).take 1).length = 1 := by
        rw [List.length_take, List.length_drop]
        omega
      rw [hDrop] at hlen
      simp at hlen
  let outPc : BitVec 32 := if idx + 1 != 128 then 0x5bc#32 else 0x04c#32
  rcases hnb with rfl | hnbPos
  · -- `nb = 0`: no FIFO push, jump directly from `0x608`
    have hpc1' : c1.pc = 0x608#32 := hpc1
    obtain ⟨c2, sh2, st2, p2, vb2, rf2, hNx, hs2, hpc2, hreg2, _, h2ev,
        ⟨hst2, hp2, hv2, h2x10, h2pres⟩, hf2, he2, hfe2⟩ :=
      c0_lift_subr (lo := 0x5ee) (hi := 0x614) (pc₀ := 0x608) (ra := outPc)
        (fun rf st₁ p₁ vb₁ => st₁ = st ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
          rf.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (idx + 1)) ∧
          ∀ r : Reg, r.toNat ≠ 10 → rf.get r = c1.toScratchRegFile.get r)
        (by decide) (by decide) (by decide) (by decide) c0Enc12Post_pure hs1 hpc1'
        (fun d R hregs hmem => by
          rw [← hregs]
          exact c0_enc12_nx_ct d st polyA vecBuf R [] idx hstL hpL hvL hidx
            (by rw [hregs, c1.toScratchRegFile_get_lt16 (by decide),
              h1rc .x10 (by decide) (by decide)]; exact hx10)
            (by rw [hregs, c1.toScratchRegFile_get_lt16 (by decide),
              h1rc .x11 (by decide) (by decide)]; exact hx11)
            hmem)
    rw [hst2, hp2, hv2] at hs2
    have h2rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [5, 6, 10, 12, 13] →
        c2.regs.get r = c.regs.get r := fun r hr hnm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
      rw [hreg2 r hr, h2pres r hnm.2.2.1, c1.toScratchRegFile_get_lt16 hr,
        h1rc r hr (by simp [hnm.1, hnm.2.1, hnm.2.2.2.1, hnm.2.2.2.2])]
    refine ⟨c2, sh2, fun clks hcl => ?_, hs2,
      core0RegInv_of_pres hreg h2rc (by decide) (by decide) (by decide) (by decide) (by decide),
      hpc2,
      by
        simp only [show 0 + 24 < 32 by decide, ↓reduceIte]
        change c2.regs.get .x5 = _
        rw [hreg2 .x5 (by decide), h2pres .x5 (by decide), c1.toScratchRegFile_get_lt16 (by decide),
          h1x5],
      by
        simp only [show 0 + 24 < 32 by decide, ↓reduceIte]
        change c2.regs.get .x6 = _
        rw [hreg2 .x6 (by decide), h2pres .x6 (by decide), c1.toScratchRegFile_get_lt16 (by decide),
          hreg1 .x6 (by decide), h1x6],
      (h2rc .x7 (by decide) (by decide)).trans hx7,
      (hreg2 .x10 (by decide)).trans h2x10,
      (h2rc .x11 (by decide) (by decide)).trans hx11,
      by rw [h2ev, h2pres .x27 (by decide), c1.toScratchRegFile_get_x27, h1evEq],
      by simpa using hf2.trans (hf1.trans hfA), he2.trans (he1.trans heA),
        hfe2.trans (hfe1.trans hfeA)⟩
    have hsp : clks = clks.take 13 ++ clks.drop 13 := (List.take_append_drop 13 clks).symm
    rw [hsp]
    have h1 := hPre13 (clks.take 13) (by
      rw [List.length_take]
      unfold enc12IterPcs at hcl
      cases hc : (idx + 1 != 128) <;> simp [hc] at hcl <;> omega)
    have h2 := hNx (clks.drop 13) (by
      rw [List.length_drop]
      unfold enc12IterPcs at hcl
      cases hc : (idx + 1 != 128) <;> simp [fetchPcsOfLeak, hc] at hcl ⊢ <;> omega)
    have ht := h1.trans h2
    unfold enc12IterPcs
    cases hc : (idx + 1 != 128) <;> simpa [fetchPcsOfLeak, hc] using ht
  · -- `nb ∈ {8, 16, 24}`: push 1 word at `0x5ec`, then post-slice `0x5ee..0x614`
    have hnlt : ¬ (nb + 24 < 32) := by rcases hnbPos with rfl | rfl | rfl <;> omega
    have hne0 : nb ≠ 0 := by rcases hnbPos with rfl | rfl | rfl <;> omega
    have hpc1' : c1.pc = 0x5ec#32 := by simpa [prePc, hnlt] using hpc1
    obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := c0_bioDecode_spec hs1.2.2.1 0x5ec 2
      (.ADD .x16 .x0 .x5) (Or.inl rfl) (by decide) (by decide) (by decide)
    rw [← hpc1'] at hdec0
    let cP : BioCoreState := { c1 with pc := 0x5ee#32 }
    let shP : BioSharedState :=
      { sh1 with fifos := sh1.fifos.set ⟨0, by decide⟩ ((sh1.fifos.get ⟨0, by decide⟩).push bb1) }
    have hPush : ∀ clk,
        CoreIoExec 0 c1 sh1 [clk] cP shP [.fifoPush ⟨0, by decide⟩ bb1] [0x5ec#32] := fun clk => by
      have h := c0_step_fifoPush (fid := ⟨0, by decide⟩) (rs := .x5) (isAdd := true) clk
        hs1.1 hs1.2.1 hdec0 hwf0 (by simpa [fifoReg] using hop0) (by decide)
        (by rw [hf1, hfA]; exact hw hne0)
      have hv5 : getBioScratch c1 .x5 = bb1 := h1x5
      rw [hpc1', hsz0, hv5,
        show ((0x5ec#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x5ee#32 by decide] at h
      exact h
    have hsP : Core0SramState cP shP st polyA vecBuf :=
      ⟨hs1.1, hs1.2.1, hs1.2.2.1, hstL, hpL, hvL,
        hs1.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.2⟩
    let nb2 := nb + 24 - 32
    let bb2 := if nb2 = 0 then 0#32 else p24 >>> (24 - nb2)
    obtain ⟨c2, sh2, st2, p2, vb2, rf2, hPost, hs2, hpc2, hreg2, _, h2ev,
        ⟨hst2, hp2, hv2, h2x5, h2x6, h2x10, h2pres⟩, hf2, he2, hfe2⟩ :=
      c0_lift_subr (lo := 0x5ee) (hi := 0x614) (pc₀ := 0x5ee) (ra := outPc)
        (fun rf st₁ p₁ vb₁ => st₁ = st ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
          rf.get .x5 = bb2 ∧ rf.get .x6 = BitVec.ofNat 32 nb2 ∧
          rf.get .x10 = c0PolyABase + BitVec.ofNat 32 (4 * (idx + 1)) ∧
          ∀ r : Reg, r.toNat ∉ [5, 6, 10, 13] → rf.get r = cP.toScratchRegFile.get r)
        (by decide) (by decide) (by decide) (by decide) c0Enc12Post_pure hsP rfl
        (fun d R hregs hmem => by
          rw [← hregs]
          exact c0_enc12_post_ct d st polyA vecBuf R idx nb p24 hstL hpL hvL hidx hnbPos
            (by rw [hregs,
              cP.toScratchRegFile_get_lt16 (by decide)]; exact (hreg1 .x6 (by decide)).trans h1x6)
            (by rw [hregs,
              cP.toScratchRegFile_get_lt16 (by decide)]; exact (h1rc .x10 (by decide)
                (by decide)).trans hx10)
            (by rw [hregs,
              cP.toScratchRegFile_get_lt16 (by decide)]; exact (h1rc .x11 (by decide)
                (by decide)).trans hx11)
            (by rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]; exact h1x12) hmem)
    rw [hst2, hp2, hv2] at hs2
    have h2rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [5, 6, 10, 12, 13] →
        c2.regs.get r = c.regs.get r := fun r hr hnm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
      rw [hreg2 r hr, h2pres r (by simp [hnm.1, hnm.2.1, hnm.2.2.1, hnm.2.2.2.2]),
        cP.toScratchRegFile_get_lt16 hr]
      exact h1rc r hr (by simp [hnm.1, hnm.2.1, hnm.2.2.2.1, hnm.2.2.2.2])
    refine ⟨c2, sh2, fun clks hcl => ?_, hs2,
      core0RegInv_of_pres hreg h2rc (by decide) (by decide) (by decide) (by decide) (by decide),
      hpc2,
      by simp only [hnlt, ↓reduceIte]; exact (hreg2 .x5 (by decide)).trans h2x5,
      by simp only [hnlt, ↓reduceIte]; exact (hreg2 .x6 (by decide)).trans h2x6,
      (h2rc .x7 (by decide) (by decide)).trans hx7,
      (hreg2 .x10 (by decide)).trans h2x10,
      (h2rc .x11 (by decide) (by decide)).trans hx11,
      by rw [h2ev, h2pres .x27 (by decide), cP.toScratchRegFile_get_x27]; exact h1evEq,
      by simp only [hnlt, ↓reduceIte]; rw [hf2]; dsimp only [shP]; rw [hf1, hfA],
      he2.trans (he1.trans heA), hfe2.trans (hfe1.trans hfeA)⟩
    have hsp : clks = clks.take 13 ++ (clks.drop 13).take 1 ++ clks.drop 14 := by
      have h1 := List.take_append_drop 13 clks
      have h2 := List.take_append_drop 1 (clks.drop 13)
      rw [List.drop_drop] at h2
      rw [List.append_assoc, h2, h1]
    have hcl14 : 14 ≤ clks.length := by
      unfold enc12IterPcs at hcl
      rcases hnbPos with rfl | rfl | rfl <;>
        (cases hc : (idx + 1 != 128) <;> simp [hc] at hcl <;> omega)
    rw [hsp]
    have hA := hPre13 (clks.take 13) (by rw [List.length_take]; omega)
    match hDrop : (clks.drop 13).take 1 with
    | [kP] =>
      have hB := hPush kP
      have hC := hPost (clks.drop 14) (by
        rw [List.length_drop]
        unfold enc12IterPcs at hcl
        rcases hnbPos with rfl | rfl | rfl <;>
          (cases hc : (idx + 1 != 128) <;>
            simp [fetchPcsOfLeak, hc] at hcl ⊢ <;> omega))
      have ht := (hA.trans hB).trans hC
      unfold enc12IterPcs
      rcases hnbPos with rfl | rfl | rfl <;>
        (cases hc : (idx + 1 != 128) <;>
          simpa [fetchPcsOfLeak, fetchPcsOfLeak_append, hc] using ht)
    | [] | _ :: _ :: _ =>
      have hlen : ((clks.drop 13).take 1).length = 1 := by
        rw [List.length_take, List.length_drop]
        omega
      rw [hDrop] at hlen
      simp at hlen

/-- **`.L_enc12_poly_a` (`0x5a8..0x614` + `.L_wait_fifo_empty`) Full `Core0HostExec` Theorem:**
canonicalizes & encodes all 128 words (256 coeffs) of `polyA` into 96 packed 32-bit words pushed
to `FIFO0` (`enc12Stream 0#32 0 polyA`), waits on `FIFO0`-empty (`0x04c`), and returns to
`.L_cmd_loop` (`0x020`) with fixed secret-independent PC trace `enc12FullPcs` and `NoFifo3Ops`. -/
theorem c0_enc12_poly_a_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf : List (BitVec 32)}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x5a8#32)
    (hf0Empty : (sh₀.fifos.get ⟨0, by decide⟩).entries = [])
    (hready : (0x01000000#32 &&& sh₀.aggregatedEvents) ≠ 0#32) :
    let outWs := enc12Stream 0#32 0 polyA
    let ops := outWs.map (BioIoOp.fifoPush ⟨0, by decide⟩) ++
      [.evWait 0x01000000#32 sh₀.aggregatedEvents]
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      Core0HostExec c₀ sh₀ c₁ sh₁ ops enc12FullPcs ∧
      Core0SramState c₁ sh₁ st polyA vecBuf ∧
      Core0RegInv c₁.regs ∧ c₁.pc = 0x020#32 ∧
      (sh₁.fifos.get ⟨0, by decide⟩).entries = [] ∧
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → sh₁.fifos.get fid = sh₀.fifos.get fid) ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  dsimp only
  have hstL := hs₀.2.2.2.1
  have hpL := hs₀.2.2.2.2.1
  have hvL := hs₀.2.2.2.2.2.1
  obtain ⟨cP, shP, stP, pP, vbP, rfP, hPro, hsP, hpcP, hregP, _, hPev,
      ⟨hstP, hpP, hvP, hPx5, hPx6, hPx7, hPx10, hPx11, hPx27, hPpres⟩, hfP, heP, hfeP⟩ :=
    c0_lift_subr (lo := 0x5a8) (hi := 0x5bc) (pc₀ := 0x5a8) (ra := 0x5bc#32)
      (fun rf st₁ p₁ vb₁ => st₁ = st ∧ p₁ = polyA ∧ vb₁ = vecBuf ∧
        rf.get .x5 = 0#32 ∧ rf.get .x6 = 0#32 ∧ rf.get .x7 = 32#32 ∧
        rf.get .x10 = c0PolyABase ∧ rf.get .x11 = c0PolyABase + 512#32 ∧
        rf.get .x27 = c0ZOne ∧
        ∀ r : Reg, r.toNat ∉ [5, 6, 7, 10, 11, 27] → rf.get r = c₀.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide) c0Enc12Pro_pure hs₀ hpc
      (fun d R hregs hmem => by
        rw [← hregs]
        exact c0_enc12_pro_ct d st polyA vecBuf R hstL hpL hvL
          (by rw [hregs, c₀.toScratchRegFile_get_lt16 (by decide)]; exact hreg₀.1)
          (by rw [hregs, c₀.toScratchRegFile_get_lt16 (by decide)]; exact hreg₀.2.2.2.1) hmem)
  rw [hstP, hpP, hvP] at hsP
  have hPrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [5, 6, 7, 10, 11, 27] →
      cP.regs.get r = c₀.regs.get r := fun r hr hnm => by
    rw [hregP r hr, hPpres r hnm, c₀.toScratchRegFile_get_lt16 hr]
  have hLoop : ∀ (n idx nb : Nat) (bb : BitVec 32) (c : BioCoreState) (sh : BioSharedState),
      idx + n = 128 → 1 ≤ n → (nb = 0 ∨ nb = 8 ∨ nb = 16 ∨ nb = 24) →
      Core0SramState c sh st polyA vecBuf → Core0RegInv c.regs →
      c.pc = 0x5bc#32 → c.regs.X5 = bb → c.regs.X6 = BitVec.ofNat 32 nb → c.regs.X7 = 32#32 →
      c.regs.X10 = c0PolyABase + BitVec.ofNat 32 (4 * idx) →
      c.regs.X11 = c0PolyABase + 512#32 → c.eventMask = c0ZOne →
      (sh.fifos.get ⟨0, by decide⟩).entries = [] →
      let out' := enc12Stream bb nb (polyA.drop idx)
      ∃ (cF : BioCoreState) (shF : BioSharedState),
        Core0HostExec c sh cF shF (out'.map (BioIoOp.fifoPush ⟨0, by decide⟩))
          (enc12LoopPcs n idx nb) ∧
        Core0SramState cF shF st polyA vecBuf ∧ Core0RegInv cF.regs ∧ cF.pc = 0x04c#32 ∧
        (shF.fifos.get ⟨0, by decide⟩).entries = [] ∧
        (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → shF.fifos.get fid = sh.fifos.get fid) ∧
        shF.eventBits = sh.eventBits ∧ shF.fifoEvents = sh.fifoEvents := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ h1; omega
    | succ m ih =>
      intro idx nb bb c sh hsum _ hnb hs hreg hpcC hx5C hx6C hx7C hx10C hx11C hx27C hf0C
      dsimp only
      have hdrop : polyA.drop idx = polyA[idx]'(by omega) :: polyA.drop (idx + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hw0 : nb ≠ 0 → (sh.fifos.get ⟨0, by decide⟩).writable = true := fun _ => by
        unfold BioFifo.writable
        rw [hf0C]
        decide
      obtain ⟨c1, sh1, hOne, hs1, hreg1, hpc1, h1x5, h1x6, h1x7, h1x10, h1x11, h1x27,
          hf1, he1, hfe1⟩ :=
        c0_enc12_iter_exec (by omega) hnb hs hreg hpcC hx5C hx6C hx7C hx10C hx11C hx27C hw0
      let w := polyA[idx]'(by omega)
      let p24 := enc12Pair24 w
      let bb1 := bb ||| (p24 <<< nb)
      let nb' := if nb + 24 < 32 then nb + 24 else nb + 24 - 32
      let bb' := if nb + 24 < 32 then bb1 else if nb' = 0 then 0#32 else p24 >>> (24 - nb')
      have hnb' : nb' = 0 ∨ nb' = 8 ∨ nb' = 16 ∨ nb' = 24 := by
        dsimp only [nb']
        rcases hnb with rfl | rfl | rfl | rfl <;> decide
      have hDrain : ∃ shD : BioSharedState,
          Core0HostExec c sh c1 shD
            (if nb + 24 < 32 then [] else [.fifoPush ⟨0, by decide⟩ bb1])
            (enc12IterPcs idx nb) ∧
          Core0SramState c1 shD st polyA vecBuf ∧
          (shD.fifos.get ⟨0, by decide⟩).entries = [] ∧
          (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → shD.fifos.get fid = sh.fifos.get fid) ∧
          shD.eventBits = sh.eventBits ∧ shD.fifoEvents = sh.fifoEvents := by
        by_cases hlt : nb + 24 < 32
        · refine ⟨sh1, Core0HostExec.of_coreIoExec hOne, hs1, ?_, fun fid _ => ?_, he1, hfe1⟩
          · rw [hf1, ite_eq_left hlt]; exact hf0C
          · rw [hf1, ite_eq_left hlt]
        · let shD : BioSharedState :=
            { sh1 with fifos := sh1.fifos.set ⟨0, by decide⟩ (sh1.fifos.get ⟨0, by decide⟩).pop.2 }
          have hf10 : (sh1.fifos.get ⟨0, by decide⟩).entries = [bb1] := by
            rw [hf1, ite_eq_right hlt, Vec4.get_set_same]
            unfold BioFifo.push BioFifo.writable
            rw [hf0C]
            simp [bioFifoDepth]
            rfl
          have hStep := Core0HostExec.of_coreIoExec hOne
          have hDr : Core0HostExec c1 sh1 c1 shD [] [] :=
            Core0HostExec.hostDrain0 hf10 (Core0HostExec.refl c1 shD)
          refine ⟨shD, by simpa using hStep.trans hDr,
            ⟨hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2.1, hs1.2.2.2.2.2.1,
              hs1.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.2⟩,
            ?_, fun fid hne => ?_, he1, hfe1⟩
          · dsimp only [shD]
            rw [Vec4.get_set_same]
            cases hf : sh1.fifos.get ⟨0, by decide⟩ with
            | mk es lr => simp only [hf] at hf10; simp [BioFifo.pop, hf10]
          · dsimp only [shD]
            rw [Vec4.get_set_of_ne _ (Ne.symm hne), hf1, ite_eq_right hlt,
              Vec4.get_set_of_ne _ (Ne.symm hne)]
      obtain ⟨shD, hExec1, hsD, hfD0, hfDOth, heD, hfeD⟩ := hDrain
      cases m with
      | zero =>
        have hEnd : (idx + 1 != 128) = false := by rw [show idx + 1 = 128 by omega]; rfl
        have hpc1' : c1.pc = 0x04c#32 := by simpa [hEnd] using hpc1
        have hdrop1 : polyA.drop (idx + 1) = [] := List.drop_eq_nil_of_le (by omega)
        refine ⟨c1, shD, ?_, hsD, hreg1, hpc1', hfD0, hfDOth, heD, hfeD⟩
        rw [hdrop, hdrop1]
        by_cases hlt : nb + 24 < 32
        · simpa [enc12Stream, enc12LoopPcs, hlt, w, p24, bb1] using hExec1
        · simpa [enc12Stream, enc12LoopPcs, hlt, w, p24, bb1] using hExec1
      | succ m' =>
        have hCont : (idx + 1 != 128) = true := by simp only [bne_iff_ne, ne_eq]; omega
        have hpc1' : c1.pc = 0x5bc#32 := by simpa [hCont] using hpc1
        obtain ⟨cF, shF, hRest, hsF, hregF, hpcF, hfF0, hfFOth, heF, hfeF⟩ :=
          ih (idx + 1) nb' bb' c1 shD (by omega) (by omega) hnb' hsD hreg1 hpc1'
            h1x5 h1x6 h1x7 h1x10 h1x11 h1x27 hfD0
        refine ⟨cF, shF, ?_, hsF, hregF, hpcF, hfF0,
          fun fid hne => (hfFOth fid hne).trans (hfDOth fid hne),
          heF.trans heD, hfeF.trans hfeD⟩
        rw [hdrop]
        unfold enc12LoopPcs
        conv => lhs; unfold enc12Stream
        by_cases hlt : nb + 24 < 32
        · simpa [hlt, nb', bb', w, p24, bb1] using hExec1.trans hRest
        · simpa [hlt, nb', bb', w, p24, bb1] using hExec1.trans hRest
  obtain ⟨cL, shL, hRun, hsL, hregL, hpcL, hfL0, hfLOth, heL, hfeL⟩ :=
    hLoop 128 0 0 0#32 cP shP rfl (by decide) (Or.inl rfl) hsP
      (core0RegInv_of_pres hreg₀ hPrc (by decide) (by decide) (by decide) (by decide) (by decide))
      hpcP ((hregP .x5 (by decide)).trans hPx5) ((hregP .x6 (by decide)).trans hPx6)
      ((hregP .x7 (by decide)).trans hPx7)
      (by change cP.regs.get .x10 = _; rw [hregP .x10 (by decide), hPx10]; simp)
      ((hregP .x11 (by decide)).trans hPx11) (by rw [hPev, hPx27])
      (by rw [hfP]; exact hf0Empty)
  have haggEq : shL.aggregatedEvents = sh₀.aggregatedEvents := by
    unfold BioSharedState.aggregatedEvents
    rw [heL, heP, hfeL, hfeP]
    congr 1
    apply evalFifoEventBits_eq_of_len
    intro fid
    by_cases h0 : fid = ⟨0, by decide⟩
    · subst h0
      rw [hfL0, hf0Empty]
    · rw [hfLOth fid h0, hfP]
  obtain ⟨cF, shF, hWait, hsF, hregF, hpcF, hfF, heF, hfeF⟩ :=
    c0_wait_fifo_empty_exec hsL hregL hpcL (by rw [haggEq]; exact hready)
  refine ⟨cF, shF, ?_, hsF, hregF, hpcF,
    by rw [hfF]; exact hfL0,
    fun fid hne => by rw [hfF]; exact (hfLOth fid hne).trans (by rw [hfP]),
    heF.trans (heL.trans heP), hfeF.trans (hfeL.trans hfeP)⟩
  have hProH := Core0HostExec.of_coreIoExec hPro
  have hWaitH := Core0HostExec.of_coreIoExec (pcs := [0x04c#32, 0x050#32, 0x054#32, 0x056#32]) hWait
  have hAll := (hProH.trans hRun).trans hWaitH
  rw [haggEq] at hAll
  simpa [enc12FullPcs, fetchPcsOfLeak, List.append_assoc, List.drop_zero] using hAll

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
