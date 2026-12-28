/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrFieldBase
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Unified `MemSrc` + Pure Lazy P-256 Field Subtraction (`fe_sub`)

Exact machine-code proof over `BlockStep` (`CtReach` / `byteStepCT` / `CtProfile.bao1x`)
for `fe_sub` (`0x5bc..0x67c` → `.Llazy_fold_sub_reg` `0x1d8..0x234`, 85 steps, 100% pure):
computes `feLazySub (s1.eval st) (s2.eval st) < 2^256` (`≡ s1 - s2 mod p256`), alias-safe,
supporting both stack and `.rodata` sources via `MemSrc`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Unified 8-Word Memory Source (`MemSrc`: Stack or `.rodata`) -/

theorem rodataAddr_bounds (ridx i : Nat) (off : Int64)
    (hoff : off.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * i)) (h : ridx + i < 264) :
    0x0adc ≤ (0x0adc#32 + BitVec.ofNat 32 (4 * ridx) + off.toBitVec.setWidth 32).toNat ∧
    (0x0adc#32 + BitVec.ofNat 32 (4 * ridx) + off.toBitVec.setWidth 32).toNat < 0x0efc ∧
    (0x0adc#32 + BitVec.ofNat 32 (4 * ridx) + off.toBitVec.setWidth 32).toNat % 4 = 0 := by
  rw [hoff]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem rodataAddr_notStack (ridx i : Nat) (off : Int64)
    (hoff : off.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * i)) (h : ridx + i < 264) :
    ¬ (0x0efc ≤ (0x0adc#32 + BitVec.ofNat 32 (4 * ridx) + off.toBitVec.setWidth 32).toNat) := by
  have := (rodataAddr_bounds ridx i off hoff h).2.1
  omega

theorem rodataAddr_idx (ridx i : Nat) (off : Int64)
    (hoff : off.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * i)) (h : ridx + i < 264) :
    ((0x0adc#32 + BitVec.ofNat 32 (4 * ridx) + off.toBitVec.setWidth 32).toNat - 0x0adc) / 4 =
      ridx + i := by
  rw [hoff]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- An 8-word aligned source operand in either the 260 B stack (`0x0efc..0x1000`) or `.rodata`
(`0x0adc..0x0efc`, containing `const_N`, `tbl_2x4_lo`, `tbl_2x4_hi`). -/
inductive MemSrc where
  | stack (off : Nat) (h : off + 8 ≤ 65)
  | rodata (ridx : Nat) (h : ridx + 8 ≤ 264)

noncomputable def MemSrc.baseAddr : MemSrc → BitVec 32
  | .stack off _ => 0x0efc#32 + BitVec.ofNat 32 (4 * off)
  | .rodata ridx _ => 0x0adc#32 + BitVec.ofNat 32 (4 * ridx)

noncomputable def MemSrc.word (st : Fin 65 → BitVec 32) : MemSrc → Fin 8 → BitVec 32
  | .stack off h, i => st ⟨off + i.val, by omega⟩
  | .rodata ridx h, i =>
      xyzzKgRodataWords[ridx + i.val]'(by rw [xyzzKgRodataWords_length]; omega)

noncomputable def MemSrc.words (st : Fin 65 → BitVec 32) (s : MemSrc) : List (BitVec 32) :=
  List.ofFn (s.word st)

noncomputable def MemSrc.eval (st : Fin 65 → BitVec 32) (s : MemSrc) : Nat :=
  evalWords32 (s.words st)

theorem MemSrc.eval_stack (st : Fin 65 → BitVec 32) (off : Nat) (h : off + 8 ≤ 65) :
    (MemSrc.stack off h).eval st = evalStack8 st off h := rfl

theorem MemSrc.eval_eq_8 (st : Fin 65 → BitVec 32) (s : MemSrc) :
    s.eval st = evalWords32
      [ s.word st ⟨0, by decide⟩, s.word st ⟨1, by decide⟩,
        s.word st ⟨2, by decide⟩, s.word st ⟨3, by decide⟩,
        s.word st ⟨4, by decide⟩, s.word st ⟨5, by decide⟩,
        s.word st ⟨6, by decide⟩, s.word st ⟨7, by decide⟩ ] := rfl

theorem MemSrc.eval_lt (st : Fin 65 → BitVec 32) (s : MemSrc) : s.eval st < 2 ^ 256 := by
  unfold MemSrc.eval MemSrc.words
  exact evalWords32_8_lt (by simp)

/-- Alias safety condition for writing an 8-word result at `dst` while reading `s : MemSrc`. -/
noncomputable def MemSrc.noAlias (dst : Nat) : MemSrc → Prop
  | .stack src _ => dst = src ∨ dst + 8 ≤ src ∨ src + 8 ≤ dst
  | .rodata _ _ => True

theorem MemSrc.word_stackSet_of_lt {st : Fin 65 → BitVec 32} {dst : Nat} {s : MemSrc}
    (hal : s.noAlias dst) {j i : Nat} (hj : dst + j < 65) (hi : i < 8) (hji : j < i)
    (v : BitVec 32) :
    s.word (stackSet st ⟨dst + j, hj⟩ v) ⟨i, hi⟩ = s.word st ⟨i, hi⟩ := by
  cases s with
  | rodata _ _ => rfl
  | stack src _ =>
    apply stackSet_ne
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    rcases hal with rfl | h1 | h2 <;> omega

theorem execPureOp_lw_memSrc (regs : RegFile 32) (st : Fin 65 → BitVec 32)
    (pc sz : Nat) (rd base : Reg) (s : MemSrc) (i : Fin 8) (off : Int64)
    (hbase : regs.get base = s.baseAddr)
    (hoff : off.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * i.val)) :
    execPureOp regs st pc sz (.LW rd { base := base, offset := .int64 off }) =
      some (regs.set rd (s.word st i), st,
        [.fetch (BitVec.ofNat 32 pc) sz, .load (s.baseAddr + BitVec.ofNat 32 (4 * i.val)) .W32]) :=
          by
  cases s with
  | stack ptr hptr =>
    have hb := stackAddr_bounds ptr i.val off hoff (by omega)
    have hi := stackAddr_idx ptr i.val off hoff (by omega)
    simp only [execPureOp, MemSrc.baseAddr, MemSrc.word, hbase, hb, and_self, ↓reduceDIte, hi]
    simp only [hoff, List.singleton_append]
  | rodata ridx hridx =>
    have hns := rodataAddr_notStack ridx i.val off hoff (by omega)
    have hb := rodataAddr_bounds ridx i.val off hoff (by omega)
    have hi := rodataAddr_idx ridx i.val off hoff (by omega)
    simp only [execPureOp, MemSrc.baseAddr, MemSrc.word, hbase, hns, false_and, ↓reduceDIte,
      hb, and_self, hi]
    simp only [hoff, List.singleton_append]

theorem execPureOp_sw_stack (regs : RegFile 32) (st : Fin 65 → BitVec 32)
    (pc sz dst : Nat) (src base : Reg) (i : Fin 8) (off : Int64) (hdst : dst + 8 ≤ 65)
    (hbase : regs.get base = 0x0efc#32 + BitVec.ofNat 32 (4 * dst))
    (hoff : off.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * i.val)) :
    execPureOp regs st pc sz (.SW src { base := base, offset := .int64 off }) =
      some (regs, stackSet st ⟨dst + i.val, by omega⟩ (regs.get src),
        [.fetch (BitVec.ofNat 32 pc) sz,
         .store (0x0efc#32 + BitVec.ofNat 32 (4 * dst) + BitVec.ofNat 32 (4 * i.val)) .W32]) := by
  have hb := stackAddr_bounds dst i.val off hoff (by omega)
  have hi := stackAddr_idx dst i.val off hoff (by omega)
  simp only [execPureOp, hbase, hb, and_self, ↓reduceDIte, hi]
  simp only [hoff, List.singleton_append]

theorem execPureBlock_append (regs regs₁ regs₂ : RegFile 32) (st st₁ st₂ : Fin 65 → BitVec 32)
    (pc : Nat) (b₁ b₂ : List (Nat × Instr)) (L₁ L₂ : LeakTrace 32)
    (h₁ : execPureBlock regs st pc b₁ = some (regs₁, st₁, L₁))
    (h₂ : execPureBlock regs₁ st₁ (pc + instrsBytes b₁) b₂ = some (regs₂, st₂, L₂)) :
    execPureBlock regs st pc (b₁ ++ b₂) = some (regs₂, st₂, L₁ ++ L₂) := by
  induction b₁ generalizing regs st pc L₁ with
  | nil =>
    simp only [execPureBlock, Option.some.injEq, Prod.mk.injEq] at h₁
    rcases h₁ with ⟨rfl, rfl, rfl⟩
    simpa [instrsBytes] using h₂
  | cons hd tl ih =>
    rcases hd with ⟨sz, ins⟩
    simp only [List.cons_append, execPureBlock] at h₁ ⊢
    cases ho : execPureOp regs st pc sz ins.op with
    | none =>
      rw [ho] at h₁
      cases h₁
    | some mid =>
      rcases mid with ⟨rm, stm, Lm⟩
      rw [ho] at h₁
      dsimp only at h₁ ⊢
      cases ht : execPureBlock rm stm (pc + sz) tl with
      | none =>
        rw [ht] at h₁
        cases h₁
      | some fin =>
        rcases fin with ⟨rf, stf, Lf⟩
        rw [ht] at h₁
        simp only [Option.some.injEq, Prod.mk.injEq] at h₁
        rcases h₁ with ⟨rfl, rfl, rfl⟩
        have h₂' :
            execPureBlock rf stf (pc + sz + instrsBytes tl) b₂ = some (regs₂, st₂, L₂) := by
          simpa [instrsBytes, Nat.add_assoc] using h₂
        rw [ih rm stm (pc + sz) Lf ht h₂']
        simp [List.append_assoc]

theorem execPureBlock_append_at {regs regs₁ regs₂ : RegFile 32} {st st₁ st₂ : Fin 65 → BitVec 32}
    {pc pc₂ : Nat} {b₁ b₂ : List (Nat × Instr)} {L₁ L₂ : LeakTrace 32}
    (hpc : pc + instrsBytes b₁ = pc₂)
    (h₁ : execPureBlock regs st pc b₁ = some (regs₁, st₁, L₁))
    (h₂ : execPureBlock regs₁ st₁ pc₂ b₂ = some (regs₂, st₂, L₂)) :
    execPureBlock regs st pc (b₁ ++ b₂) = some (regs₂, st₂, L₁ ++ L₂) := by
  subst hpc
  exact execPureBlock_append regs regs₁ regs₂ st st₁ st₂ pc b₁ b₂ L₁ L₂ h₁ h₂

/-! ## 2. `fe_sub` (`0x5bc..0x67c` → `.Llazy_fold_sub_reg` `0x1d8..0x234`, 85 Steps) -/

noncomputable def feSubRSpecs (off : Int64) (dst : Reg) : List (Nat × Instr) :=
  [ (2, ⟨.LW .x13 { base := .x11, offset := .int64 off }⟩)
  , (2, ⟨.LW .x14 { base := .x12, offset := .int64 off }⟩)
  , (4, ⟨.SLTU .x15 .x13 .x5⟩)
  , (4, ⟨.SUB .x13 .x13 .x5⟩)
  , (4, ⟨.SLTU .x5 .x13 .x14⟩)
  , (4, ⟨.SUB dst .x13 .x14⟩)
  , (4, ⟨.ADD .x5 .x5 .x15⟩) ]

noncomputable def feSubBodySpecs : List (Nat × Instr) :=
  [ (2, ⟨.LW .x13 { base := .x11, offset := .int64 0 }⟩)
  , (2, ⟨.LW .x14 { base := .x12, offset := .int64 0 }⟩)
  , (4, ⟨.SLTU .x5 .x13 .x14⟩)
  , (4, ⟨.SUB .x8 .x13 .x14⟩) ] ++
  feSubRSpecs 4 .x9 ++
  feSubRSpecs 8 .x3 ++
  feSubRSpecs 12 .x4 ++
  feSubRSpecs 16 .x26 ++
  feSubRSpecs 20 .x27 ++
  [ (2, ⟨.LW .x13 { base := .x11, offset := .int64 24 }⟩)
  , (2, ⟨.LW .x14 { base := .x12, offset := .int64 24 }⟩)
  , (4, ⟨.SLTU .x6 .x13 .x5⟩)
  , (4, ⟨.SUB .x13 .x13 .x5⟩)
  , (4, ⟨.SLTU .x5 .x13 .x14⟩)
  , (4, ⟨.SUB .x15 .x13 .x14⟩)
  , (4, ⟨.ADD .x5 .x5 .x6⟩)
  , (2, ⟨.LW .x11 { base := .x11, offset := .int64 28 }⟩)
  , (2, ⟨.LW .x12 { base := .x12, offset := .int64 28 }⟩)
  , (4, ⟨.SLTU .x14 .x11 .x5⟩)
  , (4, ⟨.SUB .x11 .x11 .x5⟩)
  , (4, ⟨.SLTU .x5 .x11 .x12⟩)
  , (4, ⟨.SUB .x12 .x11 .x12⟩)
  , (4, ⟨.ADD .x5 .x5 .x14⟩)
  , (4, ⟨.SLTU .x14 .x12 .x5⟩)
  , (2, ⟨.ADD .x11 .x0 .x15⟩)
  , (2, ⟨.ADD .x5 .x5 .x14⟩)
  , (2, ⟨.ADD .x15 .x0 .x5⟩) ]

theorem feSub_body_ok : checkHalfSpecs 0x5bc feSubBodySpecs = true := by decide +kernel
theorem feSub_jmp_ok :
    checkHalfSpecs 0x67a [(2, ⟨.JAL .x0 (.int64 (-1186))⟩)] = true := by decide +kernel

private theorem feSub_body_pcs_pure :
    checkPcsValidPureFast (blockPcs 0x5bc feSubBodySpecs) = true := by decide +kernel
private theorem feSub_jmp_pure : checkPcsValidPureFast [0x67a] = true := by decide +kernel

/-- Single-limb borrow-step helper (`a - br - b` with borrow out). -/
noncomputable def sbbStep (a b br : BitVec 32) : BitVec 32 × BitVec 32 :=
  let s := if BitVec.ult a br then 1#32 else 0#32
  let t := a - br
  let br' := (if BitVec.ult t b then 1#32 else 0#32) + s
  (t - b, br')

private theorem sbbStep_spec {a b br d br' : BitVec 32} (hbr : br.toNat ≤ 1)
    (heq : sbbStep a b br = (d, br')) :
    br'.toNat ≤ 1 ∧ d.toNat + b.toNat + br.toNat = a.toNat + 2 ^ 32 * br'.toNat := by
  have h1 := sbb32_spec a br
  have h2 := sbb32_spec (a - br) b
  unfold sbbStep at heq
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  have hlt1 := h1.1
  have hlt2 := h2.1
  have ha := a.isLt
  have hb := b.isLt
  have hsub := (a - br).isLt
  have hnoBoth : ¬ ((if BitVec.ult (a - br) b then 1#32 else 0#32).toNat = 1 ∧
      (if BitVec.ult a br then 1#32 else 0#32).toNat = 1) := by omega
  have hadd : ((if BitVec.ult (a - br) b then 1#32 else 0#32) +
      (if BitVec.ult a br then 1#32 else 0#32)).toNat =
      (if BitVec.ult (a - br) b then 1#32 else 0#32).toNat +
      (if BitVec.ult a br then 1#32 else 0#32).toNat := by
    simp only [BitVec.toNat_add]
    omega
  rw [hadd]
  omega

/-- Pure 8-limb borrow-chain + `feLazySubK` arithmetic identity for `fe_sub`
(flat free-variable form to prevent nested `let`-expansion). -/
theorem feSub_body_arith {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
    d0 d1 d2 d3 d4 d5 d6 d7 br0 br1 br2 br3 br4 br5 br6 br7 : BitVec 32}
    (hbr0 : br0 = if BitVec.ult a0 b0 then 1#32 else 0#32)
    (hd0 : d0 = a0 - b0)
    (hp1 : sbbStep a1 b1 br0 = (d1, br1))
    (hp2 : sbbStep a2 b2 br1 = (d2, br2))
    (hp3 : sbbStep a3 b3 br2 = (d3, br3))
    (hp4 : sbbStep a4 b4 br3 = (d4, br4))
    (hp5 : sbbStep a5 b5 br4 = (d5, br5))
    (hp6 : sbbStep a6 b6 br5 = (d6, br6))
    (hp7 : sbbStep a7 b7 br6 = (d7, br7)) :
    let k := br7 + (if BitVec.ult d7 br7 then 1#32 else 0#32)
    let X := evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7]
    let Y := evalWords32 [b0, b1, b2, b3, b4, b5, b6, b7]
    k.toNat = feLazySubK X Y ∧ k.toNat ≤ 2 ∧
    evalWords32 [d0, d1, d2, d3, d4, d5, d6, d7] =
      (if X < Y then X + 2 ^ 256 - Y else X - Y) := by
  have h0 : br0.toNat ≤ 1 ∧ d0.toNat + b0.toNat = a0.toNat + 2 ^ 32 * br0.toNat := by
    rw [hbr0, hd0]
    exact sbb32_spec a0 b0
  have h1 := sbbStep_spec h0.1 hp1
  have h2 := sbbStep_spec h1.1 hp2
  have h3 := sbbStep_spec h2.1 hp3
  have h4 := sbbStep_spec h3.1 hp4
  have h5 := sbbStep_spec h4.1 hp5
  have h6 := sbbStep_spec h5.1 hp6
  have h7 := sbbStep_spec h6.1 hp7
  have := d0.isLt
  have := d1.isLt
  have := d2.isLt
  have := d3.isLt
  have := d4.isLt
  have := d5.isLt
  have := d6.isLt
  have := d7.isLt
  have hX := evalWords32_8_lt (ws := [a0, a1, a2, a3, a4, a5, a6, a7]) rfl
  have hY := evalWords32_8_lt (ws := [b0, b1, b2, b3, b4, b5, b6, b7]) rfl
  have hD := evalWords32_8_lt (ws := [d0, d1, d2, d3, d4, d5, d6, d7]) rfl
  have hsum : evalWords32 [d0, d1, d2, d3, d4, d5, d6, d7] +
      evalWords32 [b0, b1, b2, b3, b4, b5, b6, b7] =
      evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7] + 2 ^ 256 * br7.toNat := by
    simp only [evalWords32, LimbGrind.evalRadix, List.map]
    lia
  have hdiv : evalWords32 [d0, d1, d2, d3, d4, d5, d6, d7] / 2 ^ 224 = d7.toNat := by
    simp only [evalWords32, LimbGrind.evalRadix, List.map]
    lia
  dsimp only [feLazySubK]
  have hbr7 := h7.1
  have hXY : br7.toNat =
      if evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7] <
         evalWords32 [b0, b1, b2, b3, b4, b5, b6, b7] then 1 else 0 := by
    by_cases hlt : evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7] <
        evalWords32 [b0, b1, b2, b3, b4, b5, b6, b7]
    · rw [ite_eq_left hlt]
      omega
    · rw [ite_eq_right hlt]
      omega
  have hDeq : evalWords32 [d0, d1, d2, d3, d4, d5, d6, d7] =
      (if evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7] <
          evalWords32 [b0, b1, b2, b3, b4, b5, b6, b7]
       then evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7] + 2 ^ 256 -
         evalWords32 [b0, b1, b2, b3, b4, b5, b6, b7]
       else evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7] -
         evalWords32 [b0, b1, b2, b3, b4, b5, b6, b7]) := by
    by_cases hlt : evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7] <
        evalWords32 [b0, b1, b2, b3, b4, b5, b6, b7]
    · rw [ite_eq_left hlt]
      rw [ite_eq_left hlt] at hXY
      omega
    · rw [ite_eq_right hlt]
      rw [ite_eq_right hlt] at hXY
      omega
  have hz : (if BitVec.ult d7 br7 then 1#32 else 0#32).toNat =
      if d7.toNat < br7.toNat then 1 else 0 := by
    by_cases hlt : d7.toNat < br7.toNat
    · simp [BitVec.ult, hlt]
    · simp [BitVec.ult, hlt]
  refine ⟨?_, ?_, hDeq⟩
  · rw [← hDeq, hdiv, ← hXY, BitVec.toNat_add, hz]
    by_cases hlt : d7.toNat < br7.toNat <;> simp only [hlt, ↓reduceIte] <;> omega
  · rw [BitVec.toNat_add, hz]
    by_cases hlt : d7.toNat < br7.toNat <;> simp only [hlt, ↓reduceIte] <;> omega

/-- Exact secret-independent PC trace of `fe_sub` (85 steps). -/
noncomputable def feSubPcs : List (BitVec 32) :=
  (blockPcs 0x5bc feSubBodySpecs).map (BitVec.ofNat 32) ++ [0x67a#32] ++ lazyFoldSubPcs

theorem feSubPcs_length : feSubPcs.length = 85 := by decide

private theorem execPureBlock_feSubR (regs : RegFile 32) (st : Fin 65 → BitVec 32)
    (pc : Nat) (s1 s2 : MemSrc) (i : Fin 8) (off : Int64) (dst : Reg) (br d br' : BitVec 32)
    (hoff : off.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * i.val))
    (hdst : dst ≠ .x0 ∧ dst ≠ .x5 ∧ dst ≠ .x11 ∧ dst ≠ .x12 ∧ dst ≠ .x13 ∧ dst ≠ .x14 ∧ dst ≠ .x15)
    (ha1 : regs.get .x11 = s1.baseAddr) (ha2 : regs.get .x12 = s2.baseAddr)
    (hbr : regs.get .x5 = br)
    (hstep : sbbStep (s1.word st i) (s2.word st i) br = (d, br')) :
    ∃ r' L',
      execPureBlock regs st pc (feSubRSpecs off dst) = some (r', st, L') ∧
      r'.get dst = d ∧ r'.get .x5 = br' ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ dst →
        r'.get r = regs.get r) := by
  have h1 := execPureOp_lw_memSrc regs st pc 2 .x13 .x11 s1 i off ha1 hoff
  have h2 := execPureOp_lw_memSrc (regs.set .x13 (s1.word st i)) st (pc + 2) 2 .x14 .x12 s2 i off
    (by rw [RegFile.get_set_of_ne _ (by decide), ha2]) hoff
  unfold sbbStep at hstep
  rcases Prod.mk.inj hstep with ⟨rfl, rfl⟩
  simp only [feSubRSpecs, execPureBlock]
  rw [h1]
  dsimp only
  rw [h2]
  dsimp only
  simp only [execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne, hbr,
    hdst.2.1, hdst.2.2.2.2.2.2, ne_eq, reduceCtorEq, not_false_eq_true]
  refine ⟨_, _, rfl, ?_, rfl, fun r h5 h13 h14 h15 hd => ?_⟩
  · rw [RegFile.get_set_of_ne _ (Ne.symm hdst.2.1), RegFile.get_set_same _ hdst.1]
  · rw [RegFile.get_set_of_ne _ (Ne.symm h5), RegFile.get_set_of_ne _ (Ne.symm hd),
      RegFile.get_set_of_ne _ (Ne.symm h5), RegFile.get_set_of_ne _ (Ne.symm h13),
      RegFile.get_set_of_ne _ (Ne.symm h15), RegFile.get_set_of_ne _ (Ne.symm h14),
      RegFile.get_set_of_ne _ (Ne.symm h13)]

/-- Full pure `CtReach` spec for `fe_sub(a0=dst, a1=s1, a2=s2)` (`0x5bc` → `raPc`, 85 steps)
supporting ANY stack or `.rodata` sources `s1, s2 : MemSrc`: writes
`feLazySub (s1.eval st) (s2.eval st) < 2^256` at `dst` (alias-safe!). -/
theorem feSub_mem_ct {regs : RegFile 32} {st : Fin 65 → BitVec 32} {csrs : CsrFile 32}
    {dst raPc : Nat} {s1 s2 : MemSrc}
    (hdst : dst + 8 ≤ 65)
    (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (ha0 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst))
    (ha1 : regs.get .x11 = s1.baseAddr)
    (ha2 : regs.get .x12 = s2.baseAddr)
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc) :
    ∃ regs₁ outWs L,
      outWs.length = 8 ∧
      evalWords32 outWs = feLazySub (s1.eval st) (s2.eval st) ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → regs₁.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = feSubPcs ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, csrs⟩, Int64.ofNat 0x5bc⟩
        ⟨⟨regs₁, mkXyzzKgMem (stackWriteSlice st dst outWs), csrs⟩, Int64.ofNat raPc⟩ L := by
  have hbytes : instrsBytes feSubBodySpecs = 0xbe := by decide
  obtain ⟨a0, ha0w⟩ : ∃ v, s1.word st ⟨0, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨a1, ha1w⟩ : ∃ v, s1.word st ⟨1, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨a2, ha2w⟩ : ∃ v, s1.word st ⟨2, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨a3, ha3w⟩ : ∃ v, s1.word st ⟨3, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨a4, ha4w⟩ : ∃ v, s1.word st ⟨4, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨a5, ha5w⟩ : ∃ v, s1.word st ⟨5, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨a6, ha6w⟩ : ∃ v, s1.word st ⟨6, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨a7, ha7w⟩ : ∃ v, s1.word st ⟨7, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨b0, hb0w⟩ : ∃ v, s2.word st ⟨0, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨b1, hb1w⟩ : ∃ v, s2.word st ⟨1, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨b2, hb2w⟩ : ∃ v, s2.word st ⟨2, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨b3, hb3w⟩ : ∃ v, s2.word st ⟨3, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨b4, hb4w⟩ : ∃ v, s2.word st ⟨4, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨b5, hb5w⟩ : ∃ v, s2.word st ⟨5, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨b6, hb6w⟩ : ∃ v, s2.word st ⟨6, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨b7, hb7w⟩ : ∃ v, s2.word st ⟨7, by decide⟩ = v := ⟨_, rfl⟩
  obtain ⟨br0, hbr0⟩ : ∃ v, (if BitVec.ult a0 b0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨d0, hd0⟩ : ∃ v, a0 - b0 = v := ⟨_, rfl⟩
  obtain ⟨d1, br1, hs1⟩ : ∃ d br, sbbStep a1 b1 br0 = (d, br) := ⟨_, _, rfl⟩
  obtain ⟨d2, br2, hs2⟩ : ∃ d br, sbbStep a2 b2 br1 = (d, br) := ⟨_, _, rfl⟩
  obtain ⟨d3, br3, hs3⟩ : ∃ d br, sbbStep a3 b3 br2 = (d, br) := ⟨_, _, rfl⟩
  obtain ⟨d4, br4, hs4⟩ : ∃ d br, sbbStep a4 b4 br3 = (d, br) := ⟨_, _, rfl⟩
  obtain ⟨d5, br5, hs5⟩ : ∃ d br, sbbStep a5 b5 br4 = (d, br) := ⟨_, _, rfl⟩
  obtain ⟨d6, br6, hs6⟩ : ∃ d br, sbbStep a6 b6 br5 = (d, br) := ⟨_, _, rfl⟩
  obtain ⟨d7, br7, hs7⟩ : ∃ d br, sbbStep a7 b7 br6 = (d, br) := ⟨_, _, rfl⟩
  let k := br7 + (if BitVec.ult d7 br7 then 1#32 else 0#32)
  let bPre : List (Nat × Instr) :=
    [ (2, ⟨.LW .x13 { base := .x11, offset := .int64 0 }⟩)
    , (2, ⟨.LW .x14 { base := .x12, offset := .int64 0 }⟩)
    , (4, ⟨.SLTU .x5 .x13 .x14⟩)
    , (4, ⟨.SUB .x8 .x13 .x14⟩) ]
  let bL6 : List (Nat × Instr) :=
    [ (2, ⟨.LW .x13 { base := .x11, offset := .int64 24 }⟩)
    , (2, ⟨.LW .x14 { base := .x12, offset := .int64 24 }⟩)
    , (4, ⟨.SLTU .x6 .x13 .x5⟩)
    , (4, ⟨.SUB .x13 .x13 .x5⟩)
    , (4, ⟨.SLTU .x5 .x13 .x14⟩)
    , (4, ⟨.SUB .x15 .x13 .x14⟩)
    , (4, ⟨.ADD .x5 .x5 .x6⟩) ]
  let bL7 : List (Nat × Instr) :=
    [ (2, ⟨.LW .x11 { base := .x11, offset := .int64 28 }⟩)
    , (2, ⟨.LW .x12 { base := .x12, offset := .int64 28 }⟩)
    , (4, ⟨.SLTU .x14 .x11 .x5⟩)
    , (4, ⟨.SUB .x11 .x11 .x5⟩)
    , (4, ⟨.SLTU .x5 .x11 .x12⟩)
    , (4, ⟨.SUB .x12 .x11 .x12⟩)
    , (4, ⟨.ADD .x5 .x5 .x14⟩)
    , (4, ⟨.SLTU .x14 .x12 .x5⟩)
    , (2, ⟨.ADD .x11 .x0 .x15⟩)
    , (2, ⟨.ADD .x5 .x5 .x14⟩)
    , (2, ⟨.ADD .x15 .x0 .x5⟩) ]
  have hrun0 : ∃ r0 L0,
      execPureBlock regs st 0x5bc bPre = some (r0, st, L0) ∧
      r0.get .x8 = d0 ∧ r0.get .x5 = br0 ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x8 → r ≠ .x13 → r ≠ .x14 → r0.get r = regs.get r) := by
    have hl1 := execPureOp_lw_memSrc regs st 0x5bc 2 .x13 .x11 s1 ⟨0, by decide⟩ 0 ha1 rfl
    have hl2 := execPureOp_lw_memSrc (regs.set .x13 a0) st (0x5bc + 2) 2 .x14 .x12 s2 ⟨0, by decide⟩
      0 (by rw [RegFile.get_set_of_ne _ (by decide), ha2]) rfl
    rw [ha0w] at hl1
    rw [hb0w] at hl2
    simp only [bPre, execPureBlock]
    rw [hl1]
    dsimp only
    rw [hl2]
    dsimp only
    simp only [execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      ne_eq, reduceCtorEq, not_false_eq_true, hbr0, hd0]
    refine ⟨_, _, rfl, rfl, rfl, fun r h5 h8 h13 h14 => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h8), RegFile.get_set_of_ne _ (Ne.symm h5),
      RegFile.get_set_of_ne _ (Ne.symm h14), RegFile.get_set_of_ne _ (Ne.symm h13)]
  obtain ⟨r0, L0, hx0, h8_0, h5_0, hp0⟩ := hrun0
  obtain ⟨r1, L1, hx1, h9_1, h5_1, hp1⟩ := execPureBlock_feSubR r0 st 0x5c8
    s1 s2 ⟨1, by decide⟩ 4 .x9 br0 d1 br1 rfl (by decide)
    (by rw [hp0 .x11 (by decide) (by decide) (by decide) (by decide), ha1])
    (by rw [hp0 .x12 (by decide) (by decide) (by decide) (by decide), ha2]) h5_0
    (by rw [ha1w, hb1w]; exact hs1)
  obtain ⟨r2, L2, hx2, h3_2, h5_2, hp2⟩ := execPureBlock_feSubR r1 st 0x5e0
    s1 s2 ⟨2, by decide⟩ 8 .x3 br1 d2 br2 rfl (by decide)
    (by rw [hp1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp0 .x11 (by decide) (by decide) (by decide) (by decide), ha1])
    (by rw [hp1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp0 .x12 (by decide) (by decide) (by decide) (by decide), ha2]) h5_1
    (by rw [ha2w, hb2w]; exact hs2)
  obtain ⟨r3, L3, hx3, h4_3, h5_3, hp3⟩ := execPureBlock_feSubR r2 st 0x5f8
    s1 s2 ⟨3, by decide⟩ 12 .x4 br2 d3 br3 rfl (by decide)
    (by rw [hp2 .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp0 .x11 (by decide) (by decide) (by decide) (by decide), ha1])
    (by rw [hp2 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp0 .x12 (by decide) (by decide) (by decide) (by decide), ha2]) h5_2
    (by rw [ha3w, hb3w]; exact hs3)
  obtain ⟨r4, L4, hx4, h26_4, h5_4, hp4⟩ := execPureBlock_feSubR r3 st 0x610
    s1 s2 ⟨4, by decide⟩ 16 .x26 br3 d4 br4 rfl (by decide)
    (by rw [hp3 .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp2 .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp0 .x11 (by decide) (by decide) (by decide) (by decide), ha1])
    (by rw [hp3 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp2 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp0 .x12 (by decide) (by decide) (by decide) (by decide), ha2]) h5_3
    (by rw [ha4w, hb4w]; exact hs4)
  obtain ⟨r5, L5, hx5, h27_5, h5_5, hp5⟩ := execPureBlock_feSubR r4 st 0x628
    s1 s2 ⟨5, by decide⟩ 20 .x27 br4 d5 br5 rfl (by decide)
    (by rw [hp4 .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp3 .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp2 .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp0 .x11 (by decide) (by decide) (by decide) (by decide), ha1])
    (by rw [hp4 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp3 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp2 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
            hp0 .x12 (by decide) (by decide) (by decide) (by decide), ha2]) h5_4
    (by rw [ha5w, hb5w]; exact hs5)
  have ha1_5 : r5.get .x11 = s1.baseAddr := by
    rw [hp5 .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp4 .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp3 .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp2 .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp0 .x11 (by decide) (by decide) (by decide) (by decide), ha1]
  have ha2_5 : r5.get .x12 = s2.baseAddr := by
    rw [hp5 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp4 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp3 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp2 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp0 .x12 (by decide) (by decide) (by decide) (by decide), ha2]
  have hrun6 : ∃ r6 L6,
      execPureBlock r5 st 0x640 bL6 = some (r6, st, L6) ∧
      r6.get .x15 = d6 ∧ r6.get .x5 = br6 ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
        r6.get r = r5.get r) := by
    have hl1 := execPureOp_lw_memSrc r5 st 0x640 2 .x13 .x11 s1 ⟨6, by decide⟩ 24 ha1_5 rfl
    have hl2 := execPureOp_lw_memSrc (r5.set .x13 a6) st 0x642 2 .x14 .x12 s2 ⟨6, by decide⟩
      24 (by rw [RegFile.get_set_of_ne _ (by decide), ha2_5]) rfl
    rw [ha6w] at hl1
    rw [hb6w] at hl2
    have h6eq := Prod.mk.inj (by simpa only [sbbStep] using hs6)
    simp only [bL6, execPureBlock]
    rw [hl1]
    dsimp only
    rw [hl2]
    dsimp only
    simp only [execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne, h5_5,
      ne_eq, reduceCtorEq, not_false_eq_true, h6eq.1, h6eq.2]
    refine ⟨_, _, rfl, rfl, rfl, fun r h5 h6 h13 h14 h15 => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h5), RegFile.get_set_of_ne _ (Ne.symm h15),
      RegFile.get_set_of_ne _ (Ne.symm h5), RegFile.get_set_of_ne _ (Ne.symm h13),
      RegFile.get_set_of_ne _ (Ne.symm h6), RegFile.get_set_of_ne _ (Ne.symm h14),
      RegFile.get_set_of_ne _ (Ne.symm h13)]
  obtain ⟨r6, L6, hx6, h15_6, h5_6, hp6r⟩ := hrun6
  have hrun7 : ∃ rMid L7,
      execPureBlock r6 st 0x658 bL7 = some (rMid, st, L7) ∧
      rMid.get .x11 = d6 ∧ rMid.get .x12 = d7 ∧ rMid.get .x15 = k ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x11 → r ≠ .x12 → r ≠ .x14 → r ≠ .x15 →
        rMid.get r = r6.get r) := by
    have ha1_6 : r6.get .x11 = s1.baseAddr := by
      rw [hp6r .x11 (by decide) (by decide) (by decide) (by decide) (by decide), ha1_5]
    have ha2_6 : r6.get .x12 = s2.baseAddr := by
      rw [hp6r .x12 (by decide) (by decide) (by decide) (by decide) (by decide), ha2_5]
    have hl1 := execPureOp_lw_memSrc r6 st 0x658 2 .x11 .x11 s1 ⟨7, by decide⟩ 28 ha1_6 rfl
    have hl2 := execPureOp_lw_memSrc (r6.set .x11 a7) st 0x65a 2 .x12 .x12
      s2 ⟨7, by decide⟩ 28 (by rw [RegFile.get_set_of_ne _ (by decide), ha2_6]) rfl
    rw [ha7w] at hl1
    rw [hb7w] at hl2
    have h7eq := Prod.mk.inj (by simpa only [sbbStep] using hs7)
    simp only [bL7, execPureBlock]
    rw [hl1]
    dsimp only
    rw [hl2]
    dsimp only
    simp only [execPureOp, k, RegFile.get_set_same, RegFile.get_set_of_ne,
      RegFile.get_x0, BitVec.zero_add, h5_6, h15_6, ne_eq, reduceCtorEq, not_false_eq_true,
      h7eq.1, h7eq.2]
    refine ⟨_, _, rfl, rfl, rfl, rfl, fun r h5 h11 h12 h14 h15 => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h15), RegFile.get_set_of_ne _ (Ne.symm h5),
      RegFile.get_set_of_ne _ (Ne.symm h11), RegFile.get_set_of_ne _ (Ne.symm h14),
      RegFile.get_set_of_ne _ (Ne.symm h5), RegFile.get_set_of_ne _ (Ne.symm h12),
      RegFile.get_set_of_ne _ (Ne.symm h5), RegFile.get_set_of_ne _ (Ne.symm h11),
      RegFile.get_set_of_ne _ (Ne.symm h14), RegFile.get_set_of_ne _ (Ne.symm h12),
      RegFile.get_set_of_ne _ (Ne.symm h11)]
  obtain ⟨rMid, L7, hx7, h11, h12, h15, hp7r⟩ := hrun7
  have h01 := execPureBlock_append_at (by decide) hx0 hx1
  have h02 := execPureBlock_append_at (by decide) h01 hx2
  have h03 := execPureBlock_append_at (by decide) h02 hx3
  have h04 := execPureBlock_append_at (by decide) h03 hx4
  have h05 := execPureBlock_append_at (by decide) h04 hx5
  have h06 := execPureBlock_append_at (by decide) h05 hx6
  have h07 := execPureBlock_append_at (by decide) h06 hx7
  have hspecEq : feSubBodySpecs =
      ((((((bPre ++ feSubRSpecs 4 .x9) ++ feSubRSpecs 8 .x3) ++ feSubRSpecs 12 .x4) ++
        feSubRSpecs 16 .x26) ++ feSubRSpecs 20 .x27) ++ bL6) ++ bL7 := rfl
  have hexMid : execPureBlock regs st 0x5bc feSubBodySpecs =
      some (rMid, st, ((((((L0 ++ L1) ++ L2) ++ L3) ++ L4) ++ L5) ++ L6) ++ L7) := by
    rw [hspecEq]
    exact h07
  have h8 : rMid.get .x8 = d0 := by
    rw [hp7r .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp6r .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp5 .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp4 .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp3 .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp2 .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp1 .x8 (by decide) (by decide) (by decide) (by decide) (by decide), h8_0]
  have h9 : rMid.get .x9 = d1 := by
    rw [hp7r .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp6r .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp5 .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp4 .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp3 .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp2 .x9 (by decide) (by decide) (by decide) (by decide) (by decide), h9_1]
  have h3 : rMid.get .x3 = d2 := by
    rw [hp7r .x3 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp6r .x3 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp5 .x3 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp4 .x3 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp3 .x3 (by decide) (by decide) (by decide) (by decide) (by decide), h3_2]
  have h4 : rMid.get .x4 = d3 := by
    rw [hp7r .x4 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp6r .x4 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp5 .x4 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp4 .x4 (by decide) (by decide) (by decide) (by decide) (by decide), h4_3]
  have h26 : rMid.get .x26 = d4 := by
    rw [hp7r .x26 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp6r .x26 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp5 .x26 (by decide) (by decide) (by decide) (by decide) (by decide), h26_4]
  have h27 : rMid.get .x27 = d5 := by
    rw [hp7r .x27 (by decide) (by decide) (by decide) (by decide) (by decide),
        hp6r .x27 (by decide) (by decide) (by decide) (by decide) (by decide), h27_5]
  have hpresM : ∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → rMid.get r = regs.get r := by
    intro r hr
    rcases hr with rfl | rfl | rfl <;>
      rw [hp7r _ (by decide) (by decide) (by decide) (by decide) (by decide),
          hp6r _ (by decide) (by decide) (by decide) (by decide) (by decide),
          hp5 _ (by decide) (by decide) (by decide) (by decide) (by decide),
          hp4 _ (by decide) (by decide) (by decide) (by decide) (by decide),
          hp3 _ (by decide) (by decide) (by decide) (by decide) (by decide),
          hp2 _ (by decide) (by decide) (by decide) (by decide) (by decide),
          hp1 _ (by decide) (by decide) (by decide) (by decide) (by decide),
          hp0 _ (by decide) (by decide) (by decide) (by decide)]
  let Lmid := ((((((L0 ++ L1) ++ L2) ++ L3) ++ L4) ++ L5) ++ L6) ++ L7
  have hleakMid := execPureBlock_leak_spec (by rw [hbytes]; decide) feSub_body_pcs_pure hexMid
  have hctMid := ctReach_cast
    (ctReach_of_execPureBlock (csrs := csrs) (by decide) (by rw [hbytes]; decide)
      feSub_body_ok hexMid)
    rfl (by rw [show 0x5bc + instrsBytes feSubBodySpecs = 0x67a by rw [hbytes]]) rfl
  have hfdJmp := (fetchDecode_of_halfSpecs_head (by decide) (by decide) feSub_jmp_ok).1
  have hctJmp := ct_step_jal (d := ⟨rMid, mkXyzzKgMem st, csrs⟩) (tgt := 0x1d8)
    (by decide) (by decide) (by decide) hfdJmp (by decide)
  have hset0 : rMid.set .x0 (BitVec.ofNat 32 (0x67a + 2)) = rMid := by
    cases rMid
    rfl
  have hctJmp' : CtReach ⟨⟨rMid, mkXyzzKgMem st, csrs⟩, Int64.ofNat 0x67a⟩
      ⟨⟨rMid, mkXyzzKgMem st, csrs⟩, Int64.ofNat 0x1d8⟩ [.fetch 0x67a#32 2, .jump] :=
    ctReach_cast hctJmp rfl (by simp only [hset0]) rfl
  have harith := feSub_body_arith hbr0.symm hd0.symm hs1 hs2 hs3 hs4 hs5 hs6 hs7
  have hXeq : s1.eval st = evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7] := by
    rw [MemSrc.eval_eq_8, ha0w, ha1w, ha2w, ha3w, ha4w, ha5w, ha6w, ha7w]
  have hYeq : s2.eval st = evalWords32 [b0, b1, b2, b3, b4, b5, b6, b7] := by
    rw [MemSrc.eval_eq_8, hb0w, hb1w, hb2w, hb3w, hb4w, hb5w, hb6w, hb7w]
  obtain ⟨rFin, outWs, Lfold, houtL, houtV, hpresF, hLfold, hlenFold, hctFold⟩ :=
    lazyFoldSub_ct (regs := rMid) (st := st) (csrs := csrs) hdst hraLt hraEv
      (by rw [hpresM .x10 (Or.inr (Or.inr rfl)), ha0])
      (by rw [hpresM .x1 (Or.inr (Or.inl rfl)), hra])
      (by rw [h15]; exact Nat.le_trans harith.2.1 (by decide))
  refine ⟨rFin, outWs, Lmid ++ [.fetch 0x67a#32 2, .jump] ++ Lfold, houtL, ?_,
    fun r hr => (hpresF r hr).trans (hpresM r hr), ?_, ?_,
    (hctMid.trans hctJmp').trans hctFold⟩
  · rw [houtV, h8, h9, h3, h4, h26, h27, h11, h12, h15, hXeq, hYeq]
    have hkEq : k.toNat =
        feLazySubK (evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7])
          (evalWords32 [b0, b1, b2, b3, b4, b5, b6, b7]) := harith.1
    have hDEq := harith.2.2
    rw [hkEq, hDEq]
    unfold feLazySub
    dsimp only
    have hk2 : feLazySubK (evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7])
        (evalWords32 [b0, b1, b2, b3, b4, b5, b6, b7]) ≤ 2 := by
      rw [← hkEq]
      exact harith.2.1
    have hdlt : p256Delta < 2 ^ 256 := by
      have := p256Delta_lt_pow224
      omega
    have hmul : feLazySubK (evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7])
        (evalWords32 [b0, b1, b2, b3, b4, b5, b6, b7]) * p256Delta ≤ 2 * p256Delta :=
      Nat.mul_le_mul_right _ hk2
    omega
  · rw [checkLeakValidPure_append, checkLeakValidPure_append, hleakMid.1, hLfold]
    have hjmpPure : checkLeakValidPure [.fetch 0x67a#32 2, .jump] = true :=
      checkLeakValidPure_of_fetch_mem feSub_jmp_pure (by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> first | decide | trivial)
    simp [hjmpPure]
  · rw [fetchPcsOfLeak_append, fetchPcsOfLeak_append, hleakMid.2.1, hlenFold]
    rfl

/-- Stack-operand specialization of `feSub_mem_ct`. -/
theorem feSub_ct {regs : RegFile 32} {st : Fin 65 → BitVec 32} {csrs : CsrFile 32}
    {dst src1 src2 raPc : Nat}
    (hdst : dst + 8 ≤ 65) (hsrc1 : src1 + 8 ≤ 65) (hsrc2 : src2 + 8 ≤ 65)
    (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (ha0 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst))
    (ha1 : regs.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * src1))
    (ha2 : regs.get .x12 = 0x0efc#32 + BitVec.ofNat 32 (4 * src2))
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc) :
    ∃ regs₁ outWs L,
      outWs.length = 8 ∧
      evalWords32 outWs = feLazySub (evalStack8 st src1 hsrc1) (evalStack8 st src2 hsrc2) ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → regs₁.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = feSubPcs ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, csrs⟩, Int64.ofNat 0x5bc⟩
        ⟨⟨regs₁, mkXyzzKgMem (stackWriteSlice st dst outWs), csrs⟩, Int64.ofNat raPc⟩ L := by
  simpa only [MemSrc.eval_stack] using
    feSub_mem_ct (s1 := .stack src1 hsrc1) (s2 := .stack src2 hsrc2)
      hdst hraLt hraEv ha0 ha1 ha2 hra

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
