/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.ReachableLift
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.SpongeMath
import Kraken.Tactics

/-!
# Relocatable Bit-Interleaving Helpers & Halt-Scrub Proofs (`Pqc.BaoWeb2k1p.KeccakBiExec`)

Verified once parametrically over arbitrary aligned `subrBase` directly on
`Kraken.RISCV.CTByteSem` (`CtProfile.bao1x`) + `Kraken.SeparationMem` + `Kraken.tailrec_loop`,
relocating into both `baoweb_2k1p_768_c0` (`0x03f0`/`0x03c4`) and `baoweb_2k1p_768_c1`
(`0x0364`/`0x0338`) via `ReachableLift.{c0,c1}_subImage_shared{Core,Halt}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-- Canonical stack base `sp = 0x1000 - 976 = 0x0c30` shared by `K0` and `K1`. -/
def kStkBase : BitVec 32 := 0x0c30#32

/-- Predicate asserting `x12, x13, x14, x8` hold the 4 `.Lbi_masks` delta-swap constants. -/
def HasBiMasks (rf : RegFile 32) : Prop :=
  rf.get .a2 = 0x22222222#32 ∧
  rf.get .a3 = 0x0c0c0c0c#32 ∧
  rf.get .a4 = 0x00f000f0#32 ∧
  rf.get .s0 = 0x0000ff00#32

theorem sharedCoreImg_size : sharedCoreImg.size = 1768 := by
  rw [sharedCoreImg, wordsToByteArray_size, sharedCoreWords_len]

theorem sharedAuxImg_size : sharedAuxImg.size = 360 := by
  rw [sharedAuxImg, wordsToByteArray_size, sharedAuxWords_len]

theorem sharedHaltImg_size : sharedHaltImg.size = 40 := by
  rw [sharedHaltImg, wordsToByteArray_size, sharedHaltWords_len]

/-- Fast kernel-reducible sub-slice `ws[16*q + r .. 16*q + r + len)` as a `ByteArray`. -/
def sliceFast (ws : List (BitVec 32)) (q r len : Nat) : ByteArray :=
  wordsToByteArray (((dropWords16 q ws).drop r).take len)

theorem subImageAt_sliceFast (ws : List (BitVec 32)) (baseAddr : BitVec 32) (q r len : Nat)
    (hfit : baseAddr.toNat + 4 * ws.length ≤ 0x1000) (hle : 16 * q + r + len ≤ ws.length) :
    SubImageAt (wordsToByteArray ws) (sliceFast ws q r len)
      baseAddr (baseAddr + BitVec.ofNat 32 (4 * (16 * q + r))) := by
  unfold sliceFast
  rw [dropWords16_eq_drop, List.drop_drop]
  exact subImageAt_sliceWords ws baseAddr (16 * q + r) len hfit hle

/-- Pure ALU-only straight-line block evaluator (preserves arbitrary `dm` identically!). -/
noncomputable def evalAluBlock (subr : ByteArray) (subrBase : BitVec 32) :
    Nat → Nat → RegFile 32 → Option (Nat × RegFile 32 × LeakTrace 32)
  | 0, off, rf => some (off, rf, [])
  | n + 1, off, rf =>
    if off < subr.size then
      match fetchAtOff subr off with
      | none => none
      | some (sz, ins) =>
        match stepFlatOp 0#32 0#32 (subrBase + BitVec.ofNat 32 off) sz ins.op .none rf [] [] with
        | none => none
        | some (rf₁, _, Δ₁) =>
          match evalAluBlock subr subrBase n (off + sz) rf₁ with
          | none => none
          | some (off', rf', Δrest) => some (off', rf', Δ₁ ++ Δrest)
    else none

private theorem stepAluOp_sound {subr : ByteArray} {subrBase : BitVec 32}
    {off sz : Nat} {ins : Instr} {rf rf' : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {tr Δ : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (halSub : subrBase.toNat % 4 = 0) (hfitSub : subrBase.toNat + subr.size ≤ 0x1000)
    (hoff : off < subr.size) (hdec : fetchAtOff subr off = some (sz, ins))
    (hstep : stepFlatOp 0#32 0#32 (subrBase + BitVec.ofNat 32 off) sz ins.op .none rf [] [] =
      some (rf', [], Δ))
    (hcont : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨{ regs := rf', dmem := dm, csrs := csrs },
        pcOf32 (subrBase + BitVec.ofNat 32 off + BitVec.ofNat 32 sz)⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs },
        pcOf32 (subrBase + BitVec.ofNat 32 off)⟩, tr⟩ := by
  refine byteStepCT_reloc_step halSub hfitSub hoff hdec ?_
  unfold execDecodedCT execDecoded Instr.interp
  dsimp only [Config.rv32imc, Config.bits, Xlen.bits]
  rw [pcOf32_setWidth32,
    show Int64.ofBitVec (BitVec.zeroExtend 64
      (subrBase + BitVec.ofNat 32 off + BitVec.ofNat 32 sz)) =
      pcOf32 (subrBase + BitVec.ofNat 32 off + BitVec.ofNat 32 sz) from rfl]
  cases hop : ins.op <;> rw [hop] at hstep
  case ADD | SUB | XOR | OR | AND | SLL | ADDI | XORI | ORI | ANDI | LUI | AUIPC =>
    simp only [stepFlatOp, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, _, rfl⟩
    dsimp only [Operation.interp, Operation.leakEvents, Operation.ctClass, MachineData.setReg]
    simpa [CtProfile.bao1x, Kraken.Effects.All, pcOf32_setWidth32] using hcont
  case SLLI | SRLI =>
    unfold stepFlatOp at hstep
    dsimp only at hstep
    split at hstep
    · rename_i hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, _, rfl⟩
      dsimp only [Operation.interp, Operation.leakEvents, Operation.ctClass,
        MachineData.setReg]
      simpa [Kraken.Effects.All, hlt] using hcont
    · cases hstep
  all_goals simp [stepFlatOp] at hstep

theorem evalAluBlock_sound {subr : ByteArray} {subrBase : BitVec 32} {n off off' : Nat}
    {rf rf' : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32} {tr Δ : LeakTrace 32}
    {post : MachineStateCT 32 → Prop}
    (halSub : subrBase.toNat % 4 = 0) (hfitSub : subrBase.toNat + subr.size ≤ 0x1000)
    (heval : evalAluBlock subr subrBase n off rf = some (off', rf', Δ))
    (hcont : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨{ regs := rf', dmem := dm, csrs := csrs },
        pcOf32 (subrBase + BitVec.ofNat 32 off')⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs },
        pcOf32 (subrBase + BitVec.ofNat 32 off)⟩, tr⟩ := by
  induction n generalizing off rf tr Δ with
  | zero =>
    simp only [evalAluBlock, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    simpa using hcont
  | succ m ih =>
    unfold evalAluBlock at heval
    split at heval
    · rename_i hoff
      cases hf : fetchAtOff subr off with
      | none => rw [hf] at heval; cases heval
      | some p =>
        rcases p with ⟨sz, ins⟩
        rw [hf] at heval; dsimp only at heval
        cases hs :
          stepFlatOp 0#32 0#32 (subrBase + BitVec.ofNat 32 off) sz ins.op .none rf [] [] with
        | none => rw [hs] at heval; cases heval
        | some r1 =>
          rcases r1 with ⟨rf₁, stk₁, Δ₁⟩
          have hnil : stk₁ = [] := by
            have hl := stepFlatOp_stk_length hs; cases stk₁ <;> simp at hl ⊢
          subst hnil
          rw [hs] at heval; dsimp only at heval
          cases hr : evalAluBlock subr subrBase m (off + sz) rf₁ with
          | none => rw [hr] at heval; cases heval
          | some r2 =>
            rcases r2 with ⟨off₂, rf₂, Δ₂⟩
            rw [hr] at heval; dsimp only at heval
            simp only [Option.some.injEq, Prod.mk.injEq] at heval
            rcases heval with ⟨rfl, rfl, rfl⟩
            refine stepAluOp_sound halSub hfitSub hoff hf hs ?_
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            refine ih hr (by simpa [List.append_assoc] using hcont)
    · cases heval

/-! ## 1. `.Lload_bi_masks` (`+0x000..+0x014`, 5 words) -/

def loadBiMasksImg : ByteArray := sliceFast sharedCoreWords 0 0 5

/-- Public secret-independent `LeakTrace 32` of `.Lload_bi_masks` (`+0x000..+0x014`). -/
noncomputable def loadBiMasksLeak (subrBase retPc : BitVec 32) : LeakTrace 32 :=
  [.fetch (subrBase + 0x000#32) 4, .fetch (subrBase + 0x004#32) 4,
   .fetch (subrBase + 0x008#32) 4, .load (subrBase + 0x6e8#32 + 196#32) .W32,
   .fetch (subrBase + 0x00c#32) 2, .load (subrBase + 0x6e8#32 + 200#32) .W32,
   .fetch (subrBase + 0x00e#32) 2, .load (subrBase + 0x6e8#32 + 204#32) .W32,
   .fetch (subrBase + 0x010#32) 2, .load (subrBase + 0x6e8#32 + 208#32) .W32,
   .fetch (subrBase + 0x012#32) 2, .jalr retPc]

theorem loadBiMasks_ct {subrBase : BitVec 32} {rf : RegFile 32} {stk : List (BitVec 32)}
    {dm : Mem 32} {csrs : CsrFile 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    {post : MachineStateCT 32 → Prop}
    (halSub : subrBase.toNat % 4 = 0) (hfitSub : subrBase.toNat + 1768 + 212 ≤ 0x1000)
    (hstkLen : stk.length = 244)
    (hretEven : (rf.get .ra &&& ~~~1#32).toNat % 2 = 0)
    (hmem : dm =⋆ Eq (words32Mem kStkBase stk) ⋆
      Eq (words32Mem (subrBase + 0x6e8#32) sharedRodataWords) ⋆ R)
    (hcont : ∀ dm' rf' Δ,
      (dm' =⋆ Eq (words32Mem kStkBase stk) ⋆
        Eq (words32Mem (subrBase + 0x6e8#32) sharedRodataWords) ⋆ R) →
      HasBiMasks rf' ∧
      (∀ r : Reg, r ≠ .a5 → r ≠ .a2 → r ≠ .a3 → r ≠ .a4 → r ≠ .s0 → rf'.get r = rf.get r) ∧
      Δ = loadBiMasksLeak subrBase (rf.get .ra &&& ~~~1#32) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg subrBase) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := csrs }, pcOf32 (rf.get .ra &&& ~~~1#32)⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg subrBase) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (subrBase + 0x000#32)⟩, tr⟩ := by
  have hsub : SubImageAt sharedCoreImg loadBiMasksImg subrBase subrBase := by
    have h := subImageAt_sliceFast sharedCoreWords subrBase 0 0 5
      (by rw [sharedCoreWords_len]; omega) (by rw [sharedCoreWords_len]; decide)
    simpa [sharedCoreImg, loadBiMasksImg] using h
  have hroAl : (subrBase + 0x6e8#32).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hroFit : (subrBase + 0x6e8#32).toNat + 4 * sharedRodataWords.length ≤ 0x1000 := by
    rw [sharedRodataWords_len]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hstkFit : kStkBase.toNat + 4 * stk.length ≤ 0x1000 := by rw [hstkLen]; decide
  let hhint : Nat → Operation → FlatHint := fun k _ =>
    match k with | 2 => .ro 49 | 3 => .ro 50 | 4 => .ro 51 | 5 => .ro 52 | _ => .none
  have ha0 : subrBase + 0x7ac#32 + 0#32 = subrBase + 0x6e8#32 + 196#32 := by
    rw [BitVec.add_zero, BitVec.add_assoc]; rfl
  have ha1 : subrBase + 0x7ac#32 + 4#32 = subrBase + 0x6e8#32 + 200#32 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have ha2 : subrBase + 0x7ac#32 + 8#32 = subrBase + 0x6e8#32 + 204#32 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have ha3 : subrBase + 0x7ac#32 + 12#32 = subrBase + 0x6e8#32 + 208#32 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  cases rf with
  | mk x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
       x25 x26 x27 x28 x29 x30 x31 =>
    let rf0 : RegFile 32 :=
      ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20,
       x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩
    let rf6 : RegFile 32 :=
      ⟨x1, x2, x3, x4, x5, x6, x7, 0x0000ff00#32, x9, x10, x11, 0x22222222#32, 0x0c0c0c0c#32,
       0x00f000f0#32, subrBase + 0x7ac#32, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26,
       x27, x28, x29, x30, x31⟩
    have hL : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x loadBiMasksImg subrBase)
        (fun st => ∃ dm' Δ, st = ⟨⟨{ regs := rf6, dmem := dm', csrs := csrs },
            pcOf32 (x1 &&& ~~~1#32)⟩, tr ++ Δ⟩ ∧
          (dm' =⋆ Eq (words32Mem kStkBase stk) ⋆
            Eq (words32Mem (subrBase + 0x6e8#32) sharedRodataWords) ⋆ R) ∧
          Δ = loadBiMasksLeak subrBase (x1 &&& ~~~1#32))
        ⟨⟨{ regs := rf0, dmem := dm, csrs := csrs }, pcOf32 (subrBase + 0x000#32)⟩, tr⟩ := by
      have hsz : loadBiMasksImg.size = 20 := by decide
      have hf0 : fetchAtOff loadBiMasksImg 0x000 = some (4, ⟨.AUIPC .a5 (.int64 0)⟩) := by decide
      have hf1 : fetchAtOff loadBiMasksImg 0x004 = some (4, ⟨.ADDI .a5 .a5 (.int64 0x7ac)⟩) := by
        decide
      have hf2 : fetchAtOff loadBiMasksImg 0x008 = some (4, ⟨.LW .a2 ⟨.a5, .int64 0⟩⟩) := by decide
      have hf3 : fetchAtOff loadBiMasksImg 0x00c = some (2, ⟨.LW .a3 ⟨.a5, .int64 4⟩⟩) := by decide
      have hf4 : fetchAtOff loadBiMasksImg 0x00e = some (2, ⟨.LW .a4 ⟨.a5, .int64 8⟩⟩) := by decide
      have hf5 : fetchAtOff loadBiMasksImg 0x010 = some (2, ⟨.LW .s0 ⟨.a5, .int64 12⟩⟩) := by decide
      have hf6 : fetchAtOff loadBiMasksImg 0x012 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
      have hro49 : sharedRodataWords[49]'(by rw [sharedRodataWords_len]; decide) = 0x22222222#32 :=
        by decide
      have hro50 : sharedRodataWords[50]'(by rw [sharedRodataWords_len]; decide) = 0x0c0c0c0c#32 :=
        by decide
      have hro51 : sharedRodataWords[51]'(by rw [sharedRodataWords_len]; decide) = 0x00f000f0#32 :=
        by decide
      have hro52 : sharedRodataWords[52]'(by rw [sharedRodataWords_len]; decide) = 0x0000ff00#32 :=
        by decide
      refine evalAutoBlock_sound (n := 6) (k := 0) (off := 0x000) (hintAt := hhint)
        (rf' := rf6) (stk' := stk) (off' := 0x012)
        (Δ := [.fetch (subrBase + 0x000#32) 4, .fetch (subrBase + 0x004#32) 4,
               .fetch (subrBase + 0x008#32) 4, .load (subrBase + 0x6e8#32 + 196#32) .W32,
               .fetch (subrBase + 0x00c#32) 2, .load (subrBase + 0x6e8#32 + 200#32) .W32,
               .fetch (subrBase + 0x00e#32) 2, .load (subrBase + 0x6e8#32 + 204#32) .W32,
               .fetch (subrBase + 0x010#32) 2, .load (subrBase + 0x6e8#32 + 208#32) .W32])
        halSub (by rw [hsz]; omega) (by decide) hstkFit hroAl hroFit hmem ?_ ?_
      · have h7ac : (0x7ac : Int64).toBitVec.setWidth 32 = 0x7ac#32 := by decide
        have hi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
        have hi4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
        have hi8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
        have hi12 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := by decide
        simp +decide only [evalAutoBlock, ↓reduceIte, hf0, hf1, hf2, hf3, hf4, hf5,
          stepFlatOp, hhint, MemExpr.eval, ConstExpr.interp!,
          ↓reduceDIte, hro49, hro50, hro51, hro52, h7ac, hi0, hi4, hi8, hi12,
          RegFile.get, RegFile.set, BitVec.zero_shiftLeft, BitVec.add_zero,
          ha0, ha1, ha2, ha3, beq_self_eq_true, List.cons_append, List.nil_append, rf0, rf6]
      · intro dm' hdm'
        refine stepReloc_jalr0 halSub (by rw [hsz]; omega) (by rw [hsz]; decide) hf6 hretEven ?_
        rw [RegFile.set_x0 rf6, List.append_assoc]
        exact .done _ ⟨dm', _, rfl, hdm', rfl⟩
    have hBind : ∀ {α : Type} {step : α → (α → Prop) → Prop} {P Q : α → Prop} {s : α},
        Eventually step P s → (∀ x, P x → Eventually step Q x) → Eventually step Q s := by
      intro α step P Q s hev hk
      induction hev with
      | done x hx => exact hk x hx
      | step x mid hst _ ih => exact .step x mid hst ih
    refine hBind (eventually_byteStepCT_subimage hsub hL) ?_
    rintro _ ⟨dm', Δ, rfl, hdm', hpcs⟩
    refine hcont dm' rf6 Δ hdm' ⟨⟨rfl, rfl, rfl, rfl⟩, fun r h5 h2 h3 h4 h8 => ?_, hpcs⟩
    cases r with
    | x8 => exact absurd rfl h8
    | x12 => exact absurd rfl h2
    | x13 => exact absurd rfl h3
    | x14 => exact absurd rfl h4
    | x15 => exact absurd rfl h5
    | _ => rfl

/-- Compositional bind for `Eventually` (used to chain subimage helper proofs). -/
theorem eventually_bind {α : Type} {step : α → (α → Prop) → Prop} {P Q : α → Prop} {s : α}
    (hev : Eventually step P s) (hk : ∀ x, P x → Eventually step Q x) :
    Eventually step Q s := by
  induction hev with
  | done x hx => exact hk x hx
  | step x mid hst _ ih => exact .step x mid hst ih

/-- Build a pure-fetch `LeakTrace 32` from a list of `(byteOffset, width)` pairs. -/
def mkFetchTrace (b : BitVec 32) (ps : List (Nat × Nat)) : LeakTrace 32 :=
  ps.map fun p => .fetch (b + BitVec.ofNat 32 p.1) p.2

/-! ## 2. `.Lbi_swap16`, `.Lbi_shuf_a0`, `from_bi_fast`, & `.Lbi_unshuf_a0` -/

def biSwap16Img : ByteArray := sliceFast sharedCoreWords 0 5 6
def biShufImg : ByteArray := sliceFast sharedCoreWords 0 11 16
def fromBiFastImg : ByteArray := sliceFast sharedCoreWords 1 11 6
def biUnshufImg : ByteArray := sliceFast sharedCoreWords 2 1 16
def toBiXorTpImg : ByteArray := sliceFast sharedCoreWords 3 1 12

/-- Public secret-independent `LeakTrace 32` of `.Lbi_swap16` (`+0x014..+0x02c`). -/
noncomputable def biSwap16Leak (subrBase retPc : BitVec 32) : LeakTrace 32 :=
  let b := subrBase + 0x014#32
  mkFetchTrace b [(0,4), (4,2), (6,2), (8,4), (12,2), (14,2), (16,2), (18,2), (20,2)] ++
    [.fetch (b + 0x16#32) 2, .jalr retPc]

/-- Public secret-independent `LeakTrace 32` of `.Lbi_shuf_a0` (`+0x02c..+0x06c`). -/
noncomputable def biShufLeak (subrBase retPc : BitVec 32) : LeakTrace 32 :=
  let b := subrBase + 0x02c#32
  mkFetchTrace b
    [(0,4),(4,4),(8,2),(10,2),(12,2),(14,2),(16,4),(20,4),(24,2),(26,2),(28,2),(30,2),
     (32,4),(36,4),(40,2),(42,2),(44,2),(46,2),(48,4),(52,2),(54,2),(56,2),(58,2),(60,2)] ++
    [.fetch (b + 0x3e#32) 2, .jalr retPc]

/-- Public secret-independent `LeakTrace 32` of `.Lbi_unshuf_a0` (`+0x084..+0x0c4`). -/
noncomputable def biUnshufLeak (subrBase retPc : BitVec 32) : LeakTrace 32 :=
  let b := subrBase + 0x084#32
  mkFetchTrace b
    [(0,4),(4,4),(8,2),(10,2),(12,2),(14,2),(16,4),(20,4),(24,2),(26,2),(28,2),(30,2),
     (32,4),(36,4),(40,2),(42,2),(44,2),(46,2),(48,4),(52,2),(54,2),(56,2),(58,2),(60,2)] ++
    [.fetch (b + 0x3e#32) 2, .jalr retPc]

/-- Public secret-independent `LeakTrace 32` of `from_bi_fast` (`+0x06c..+0x084`). -/
noncomputable def fromBiFastLeak (subrBase retPc : BitVec 32) : LeakTrace 32 :=
  let b := subrBase + 0x06c#32
  [.fetch (b + 0#32) 4, .jump] ++ biSwap16Leak subrBase (b + 0#32 + 4#32) ++
  [.fetch (b + 4#32) 4, .jump] ++ biShufLeak subrBase (b + 4#32 + 4#32) ++
  mkFetchTrace b [(8, 2), (10, 2)] ++
  [.fetch (b + 12#32) 4, .jump] ++ biShufLeak subrBase (b + 12#32 + 4#32) ++
  mkFetchTrace b [(16, 4), (20, 2)] ++ [.fetch (b + 22#32) 2, .jalr retPc]

/-- Relocatable `CTByteSem` spec for **`.Lbi_swap16`** (`+0x014..+0x02c`, 10 insns). -/
theorem biSwap16_ct {subrBase : BitVec 32} {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (halSub : subrBase.toNat % 4 = 0) (hfitSub : subrBase.toNat + 1768 ≤ 0x1000)
    (hretEven : (rf.get .x26 &&& ~~~1#32).toNat % 2 = 0)
    (hcont : ∀ rf' Δ,
      rf'.get .a0 = (biSwap16 (rf.get .a0) (rf.get .a1)).1 ∧
      rf'.get .a1 = (biSwap16 (rf.get .a0) (rf.get .a1)).2 ∧
      (∀ r : Reg, r ≠ .a0 → r ≠ .a1 → r ≠ .a5 → r ≠ .t0 → rf'.get r = rf.get r) ∧
      Δ = biSwap16Leak subrBase (rf.get .x26 &&& ~~~1#32) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg subrBase) post
        ⟨⟨{ regs := rf', dmem := dm, csrs := csrs }, pcOf32 (rf.get .x26 &&& ~~~1#32)⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg subrBase) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (subrBase + 0x014#32)⟩, tr⟩ := by
  have hsub : SubImageAt sharedCoreImg biSwap16Img subrBase (subrBase + 0x014#32) := by
    have h := subImageAt_sliceFast sharedCoreWords subrBase 0 5 6
      (by rw [sharedCoreWords_len]; omega) (by rw [sharedCoreWords_len]; decide)
    simpa [sharedCoreImg, biSwap16Img] using h
  have hsz : biSwap16Img.size = 24 := by decide
  have hal14 : (subrBase + 0x014#32).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hfit14 : (subrBase + 0x014#32).toNat + biSwap16Img.size ≤ 0x1000 := by
    rw [hsz]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  cases rf with
  | mk x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
       x25 x26 x27 x28 x29 x30 x31 =>
    let rf0 : RegFile 32 :=
      ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20,
       x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩
    have hf0 : fetchAtOff biSwap16Img 0x00 = some (4, ⟨.SLLI .a5 .a0 16⟩) := by decide
    have hf1 : fetchAtOff biSwap16Img 0x04 = some (2, ⟨.SRLI .a5 .a5 16⟩) := by decide
    have hf2 : fetchAtOff biSwap16Img 0x06 = some (2, ⟨.SRLI .a0 .a0 16⟩) := by decide
    have hf3 : fetchAtOff biSwap16Img 0x08 = some (4, ⟨.SLLI .t0 .a1 16⟩) := by decide
    have hf4 : fetchAtOff biSwap16Img 0x0c = some (2, ⟨.ADD .t0 .t0 .a5⟩) := by decide
    have hf5 : fetchAtOff biSwap16Img 0x0e = some (2, ⟨.SRLI .a1 .a1 16⟩) := by decide
    have hf6 : fetchAtOff biSwap16Img 0x10 = some (2, ⟨.SLLI .a1 .a1 16⟩) := by decide
    have hf7 : fetchAtOff biSwap16Img 0x12 = some (2, ⟨.OR .a1 .a1 .a0⟩) := by decide
    have hf8 : fetchAtOff biSwap16Img 0x14 = some (2, ⟨.ADD .a0 .x0 .t0⟩) := by decide
    have hf9 : fetchAtOff biSwap16Img 0x16 = some (2, ⟨.JALR .x0 .x26 (.int64 0)⟩) := by decide
    let t := (x10 <<< 16) >>> 16
    let newA0 := (x11 <<< 16) + t
    let newA1 := ((x11 >>> 16) <<< 16) ||| (x10 >>> 16)
    let rf9 : RegFile 32 :=
      ⟨x1, x2, x3, x4, newA0, x6, x7, x8, x9, newA0, newA1, x12, x13, x14, t, x16, x17, x18, x19,
       x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩
    let b := subrBase + 0x014#32
    let Δ0 := mkFetchTrace b [(0,4), (4,2), (6,2), (8,4), (12,2), (14,2), (16,2), (18,2), (20,2)]
    have hL : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x biSwap16Img b)
        (fun st => ∃ Δ, st = ⟨⟨{ regs := rf9, dmem := dm, csrs := csrs },
            pcOf32 (x26 &&& ~~~1#32)⟩, tr ++ Δ⟩ ∧
          Δ = biSwap16Leak subrBase (x26 &&& ~~~1#32))
        ⟨⟨{ regs := rf0, dmem := dm, csrs := csrs }, pcOf32 (b + BitVec.ofNat 32 0)⟩, tr⟩ := by
      refine evalAluBlock_sound (n := 9) (off := 0) (off' := 0x16) (rf' := rf9) (Δ := Δ0)
        hal14 hfit14 ?_ ?_
      · simp +decide only [evalAluBlock, ↓reduceIte,
          hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, stepFlatOp,
          RegFile.get, RegFile.set, BitVec.zero_add, List.cons_append, List.nil_append,
          rf0, rf9, t, newA0, newA1, Δ0, mkFetchTrace, List.map_cons, List.map_nil]
      · refine stepReloc_jalr0 hal14 hfit14 (by rw [hsz]; decide) hf9 hretEven ?_
        rw [RegFile.set_x0 rf9, List.append_assoc]
        exact .done _ ⟨_, rfl, rfl⟩
    have hpc0 : b + BitVec.ofNat 32 0 = subrBase + 0x014#32 := BitVec.add_zero _
    rw [hpc0] at hL
    refine eventually_bind (eventually_byteStepCT_subimage hsub hL) ?_
    rintro _ ⟨Δ, rfl, hpcs⟩
    refine hcont rf9 Δ ⟨rfl, rfl, fun r ha0 ha1 ha5 ht0 => ?_, hpcs⟩
    cases r <;> first | rfl | exact absurd rfl ha0 | exact absurd rfl ha1 | exact absurd rfl ha5 |
      exact absurd rfl ht0

/-- Relocatable `CTByteSem` spec for **`.Lbi_shuf_a0`** (`+0x02c..+0x06c`, 25 insns). -/
theorem biShuf_ct {subrBase : BitVec 32} {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (halSub : subrBase.toNat % 4 = 0) (hfitSub : subrBase.toNat + 1768 ≤ 0x1000)
    (hmasks : HasBiMasks rf)
    (hretEven : (rf.get .x26 &&& ~~~1#32).toNat % 2 = 0)
    (hcont : ∀ rf' Δ,
      rf'.get .a0 = biShuf32 (rf.get .a0) ∧
      (∀ r : Reg, r ≠ .a0 → r ≠ .a5 → rf'.get r = rf.get r) ∧
      Δ = biShufLeak subrBase (rf.get .x26 &&& ~~~1#32) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg subrBase) post
        ⟨⟨{ regs := rf', dmem := dm, csrs := csrs }, pcOf32 (rf.get .x26 &&& ~~~1#32)⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg subrBase) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (subrBase + 0x02c#32)⟩, tr⟩ := by
  have hsub : SubImageAt sharedCoreImg biShufImg subrBase (subrBase + 0x02c#32) := by
    have h := subImageAt_sliceFast sharedCoreWords subrBase 0 11 16
      (by rw [sharedCoreWords_len]; omega) (by rw [sharedCoreWords_len]; decide)
    simpa [sharedCoreImg, biShufImg] using h
  have hsz : biShufImg.size = 64 := by decide
  have hal2c : (subrBase + 0x02c#32).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hfit2c : (subrBase + 0x02c#32).toNat + biShufImg.size ≤ 0x1000 := by
    rw [hsz]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rcases hmasks with ⟨hm2, hm3, hm4, hm8⟩
  cases rf with
  | mk x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
       x25 x26 x27 x28 x29 x30 x31 =>
    dsimp only [RegFile.get] at hm2 hm3 hm4 hm8
    subst hm2 hm3 hm4 hm8
    let rf0 : RegFile 32 :=
      ⟨x1, x2, x3, x4, x5, x6, x7, 0x0000ff00#32, x9, x10, x11, 0x22222222#32, 0x0c0c0c0c#32,
       0x00f000f0#32, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29,
       x30, x31⟩
    let d1 := deltaSwap x10 0x0000ff00#32 8
    let d2 := deltaSwap d1 0x00f000f0#32 4
    let d3 := deltaSwap d2 0x0c0c0c0c#32 2
    let t4 := ((d3 >>> 1) ^^^ d3) &&& 0x22222222#32
    let d4 := (d3 ^^^ t4) ^^^ (t4 <<< 1)
    let rf24 : RegFile 32 :=
      ⟨x1, x2, x3, x4, x5, x6, x7, 0x0000ff00#32, x9, d4, x11, 0x22222222#32, 0x0c0c0c0c#32,
       0x00f000f0#32, t4 <<< 1, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28,
       x29, x30, x31⟩
    have hf24 : fetchAtOff biShufImg 0x3e = some (2, ⟨.JALR .x0 .x26 (.int64 0)⟩) := by decide
    let b := subrBase + 0x02c#32
    let Δ0 := mkFetchTrace b
      [(0,4),(4,4),(8,2),(10,2),(12,2),(14,2),(16,4),(20,4),(24,2),(26,2),(28,2),(30,2),
       (32,4),(36,4),(40,2),(42,2),(44,2),(46,2),(48,4),(52,2),(54,2),(56,2),(58,2),(60,2)]
    have heval : evalAluBlock biShufImg b 24 0 rf0 = some (0x3e, rf24, Δ0) := by
      have h0 : fetchAtOff biShufImg 0 = some (4, ⟨.SRLI .a5 .a0 8⟩) := by decide
      have h1 : fetchAtOff biShufImg 4 = some (4, ⟨.XOR .a5 .a5 .a0⟩) := by decide
      have h2 : fetchAtOff biShufImg 8 = some (2, ⟨.AND .a5 .a5 .s0⟩) := by decide
      have h3 : fetchAtOff biShufImg 10 = some (2, ⟨.XOR .a0 .a0 .a5⟩) := by decide
      have h4 : fetchAtOff biShufImg 12 = some (2, ⟨.SLLI .a5 .a5 8⟩) := by decide
      have h5 : fetchAtOff biShufImg 14 = some (2, ⟨.XOR .a0 .a0 .a5⟩) := by decide
      have h6 : fetchAtOff biShufImg 16 = some (4, ⟨.SRLI .a5 .a0 4⟩) := by decide
      have h7 : fetchAtOff biShufImg 20 = some (4, ⟨.XOR .a5 .a5 .a0⟩) := by decide
      have h8 : fetchAtOff biShufImg 24 = some (2, ⟨.AND .a5 .a5 .a4⟩) := by decide
      have h9 : fetchAtOff biShufImg 26 = some (2, ⟨.XOR .a0 .a0 .a5⟩) := by decide
      have h10 : fetchAtOff biShufImg 28 = some (2, ⟨.SLLI .a5 .a5 4⟩) := by decide
      have h11 : fetchAtOff biShufImg 30 = some (2, ⟨.XOR .a0 .a0 .a5⟩) := by decide
      have h12 : fetchAtOff biShufImg 32 = some (4, ⟨.SRLI .a5 .a0 2⟩) := by decide
      have h13 : fetchAtOff biShufImg 36 = some (4, ⟨.XOR .a5 .a5 .a0⟩) := by decide
      have h14 : fetchAtOff biShufImg 40 = some (2, ⟨.AND .a5 .a5 .a3⟩) := by decide
      have h15 : fetchAtOff biShufImg 42 = some (2, ⟨.XOR .a0 .a0 .a5⟩) := by decide
      have h16 : fetchAtOff biShufImg 44 = some (2, ⟨.SLLI .a5 .a5 2⟩) := by decide
      have h17 : fetchAtOff biShufImg 46 = some (2, ⟨.XOR .a0 .a0 .a5⟩) := by decide
      have h18 : fetchAtOff biShufImg 48 = some (4, ⟨.SRLI .a5 .a0 1⟩) := by decide
      have h19 : fetchAtOff biShufImg 52 = some (2, ⟨.XOR .a5 .a5 .a0⟩) := by decide
      have h20 : fetchAtOff biShufImg 54 = some (2, ⟨.AND .a5 .a5 .a2⟩) := by decide
      have h21 : fetchAtOff biShufImg 56 = some (2, ⟨.XOR .a0 .a0 .a5⟩) := by decide
      have h22 : fetchAtOff biShufImg 58 = some (2, ⟨.SLLI .a5 .a5 1⟩) := by decide
      have h23 : fetchAtOff biShufImg 60 = some (2, ⟨.XOR .a0 .a0 .a5⟩) := by decide
      simp +decide only [evalAluBlock, ↓reduceIte,
        h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
        h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
        stepFlatOp, RegFile.get, RegFile.set, List.cons_append, List.nil_append,
        rf0, rf24, d1, d2, d3, d4, t4, deltaSwap, Δ0, mkFetchTrace, List.map_cons, List.map_nil]
    have hL : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x biShufImg b)
        (fun st => ∃ Δ, st = ⟨⟨{ regs := rf24, dmem := dm, csrs := csrs },
            pcOf32 (x26 &&& ~~~1#32)⟩, tr ++ Δ⟩ ∧ Δ = biShufLeak subrBase (x26 &&& ~~~1#32))
        ⟨⟨{ regs := rf0, dmem := dm, csrs := csrs }, pcOf32 (b + BitVec.ofNat 32 0)⟩, tr⟩ := by
      refine evalAluBlock_sound hal2c hfit2c heval ?_
      refine stepReloc_jalr0 hal2c hfit2c (by rw [hsz]; decide) hf24 hretEven ?_
      rw [RegFile.set_x0 rf24, List.append_assoc]
      exact .done _ ⟨_, rfl, rfl⟩
    have hpc0 : b + BitVec.ofNat 32 0 = subrBase + 0x02c#32 := BitVec.add_zero _
    rw [hpc0] at hL
    refine eventually_bind (eventually_byteStepCT_subimage hsub hL) ?_
    rintro _ ⟨Δ, rfl, hlen⟩
    refine hcont rf24 Δ ⟨rfl, fun r ha0 ha5 => ?_, hlen⟩
    cases r <;> first | rfl | exact absurd rfl ha0 | exact absurd rfl ha5

/-! ## 3. `from_bi_fast` (`+0x06c..+0x084`) & `to_bi_xor_tp` (`+0x0c4..+0x0f4`) -/

theorem stepSub_jal {img sub : ByteArray} {imgBase subBase : BitVec 32}
    {off sz : Nat} {rd : Reg} {imm : Int64} {d : MachineData 32} {tr : LeakTrace 32}
    {post : MachineStateCT 32 → Prop}
    (hsub : SubImageAt img sub imgBase subBase)
    (hal : subBase.toNat % 4 = 0) (hfit : subBase.toNat + sub.size ≤ 0x1000)
    (hoff : off < sub.size)
    (hdec : fetchAtOff sub off = some (sz, ⟨.JAL rd (.int64 imm)⟩))
    (htgtEven : (subBase + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32).toNat % 2 = 0)
    (hcont : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img imgBase) post
      ⟨⟨{ d with regs := d.regs.set rd (subBase + BitVec.ofNat 32 off + BitVec.ofNat 32 sz) },
        pcOf32 (subBase + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32)⟩,
       tr ++ [.fetch (subBase + BitVec.ofNat 32 off) sz, .jump]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img imgBase) post
      ⟨⟨d, pcOf32 (subBase + BitVec.ofNat 32 off)⟩, tr⟩ := by
  have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sub subBase)
      (· = ⟨⟨{ d with regs := d.regs.set rd (subBase + BitVec.ofNat 32 off + BitVec.ofNat 32 sz) },
        pcOf32 (subBase + BitVec.ofNat 32 off + imm.toBitVec.setWidth 32)⟩,
        tr ++ [.fetch (subBase + BitVec.ofNat 32 off) sz, .jump]⟩)
      ⟨⟨d, pcOf32 (subBase + BitVec.ofNat 32 off)⟩, tr⟩ :=
    stepReloc_jal hal hfit hoff hdec htgtEven (.done _ rfl)
  exact eventually_bind (eventually_byteStepCT_subimage hsub h1) fun _ he => he ▸ hcont

theorem stepSub_jalr0 {img sub : ByteArray} {imgBase subBase : BitVec 32}
    {off sz : Nat} {rd rs1 : Reg} {d : MachineData 32} {tr : LeakTrace 32}
    {post : MachineStateCT 32 → Prop}
    (hsub : SubImageAt img sub imgBase subBase)
    (hal : subBase.toNat % 4 = 0) (hfit : subBase.toNat + sub.size ≤ 0x1000)
    (hoff : off < sub.size)
    (hdec : fetchAtOff sub off = some (sz, ⟨.JALR rd rs1 (.int64 0)⟩))
    (htgtEven : (d.regs.get rs1 &&& ~~~1#32).toNat % 2 = 0)
    (hcont : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img imgBase) post
      ⟨⟨{ d with regs := d.regs.set rd (subBase + BitVec.ofNat 32 off + BitVec.ofNat 32 sz) },
        pcOf32 (d.regs.get rs1 &&& ~~~1#32)⟩,
       tr ++ [.fetch (subBase + BitVec.ofNat 32 off) sz,
         .jalr (d.regs.get rs1 &&& ~~~1#32)]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img imgBase) post
      ⟨⟨d, pcOf32 (subBase + BitVec.ofNat 32 off)⟩, tr⟩ := by
  have h1 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sub subBase)
      (· = ⟨⟨{ d with regs := d.regs.set rd (subBase + BitVec.ofNat 32 off + BitVec.ofNat 32 sz) },
        pcOf32 (d.regs.get rs1 &&& ~~~1#32)⟩,
        tr ++ [.fetch (subBase + BitVec.ofNat 32 off) sz, .jalr (d.regs.get rs1 &&& ~~~1#32)]⟩)
      ⟨⟨d, pcOf32 (subBase + BitVec.ofNat 32 off)⟩, tr⟩ :=
    stepReloc_jalr0 hal hfit hoff hdec htgtEven (.done _ rfl)
  exact eventually_bind (eventually_byteStepCT_subimage hsub h1) fun _ he => he ▸ hcont

theorem even_add_const (a : BitVec 32) (c : Nat)
    (ha : a.toNat % 4 = 0) (_hfit : a.toNat + c < 2 ^ 32) (hc : c % 2 = 0) :
    (a + BitVec.ofNat 32 c).toNat % 2 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem even_and_not1 (a : BitVec 32) (h : a.toNat % 2 = 0) :
    a &&& ~~~1#32 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hj, decide_true, Bool.true_and]
  cases j with
  | zero =>
    have h0 : a.getLsbD 0 = false := by
      simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not]; omega
    rw [h0]; rfl
  | succ k =>
    have h1 : (1#32).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
      exact Nat.testBit_lt_two_pow (by
        have h2 : 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k + 1)
        omega)
    rw [h1]; simp

/-- Relocatable `CTByteSem` spec for **`from_bi_fast`** (`+0x06c..+0x084`, 68 steps total):
decodes bit-interleaved `(a0 = e, a1 = o)` into `(a0' = u64Lo (fromBi e o), a1' =
  u64Hi (fromBi e o))`! -/
theorem fromBiFast_ct {subrBase : BitVec 32} {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (halSub : subrBase.toNat % 4 = 0) (hfitSub : subrBase.toNat + 1768 ≤ 0x1000)
    (hmasks : HasBiMasks rf)
    (hretEven : (rf.get .ra &&& ~~~1#32).toNat % 2 = 0)
    (hcont : ∀ rf' Δ,
      rf'.get .a0 = u64Lo (fromBi (rf.get .a0) (rf.get .a1)) ∧
      rf'.get .a1 = u64Hi (fromBi (rf.get .a0) (rf.get .a1)) ∧
      HasBiMasks rf' ∧
      (∀ r : Reg, r ≠ .a0 → r ≠ .a1 → r ≠ .a5 → r ≠ .t0 → r ≠ .x26 → rf'.get r = rf.get r) ∧
      Δ = fromBiFastLeak subrBase (rf.get .ra &&& ~~~1#32) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg subrBase) post
        ⟨⟨{ regs := rf', dmem := dm, csrs := csrs }, pcOf32 (rf.get .ra &&& ~~~1#32)⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg subrBase) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (subrBase + 0x06c#32)⟩, tr⟩ := by
  have hsub : SubImageAt sharedCoreImg fromBiFastImg subrBase (subrBase + 0x06c#32) := by
    have h := subImageAt_sliceFast sharedCoreWords subrBase 1 11 6
      (by rw [sharedCoreWords_len]; omega) (by rw [sharedCoreWords_len]; decide)
    simpa [sharedCoreImg, fromBiFastImg] using h
  have hsz : fromBiFastImg.size = 24 := by decide
  have hal6c : (subrBase + 0x06c#32).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hfit6c : (subrBase + 0x06c#32).toNat + fromBiFastImg.size ≤ 0x1000 := by
    rw [hsz]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  let b := subrBase + 0x06c#32
  have hb0 : b + 0#32 = subrBase + 0x06c#32 := BitVec.add_zero _
  have hpc14 : b + 0#32 + (-88 : Int64).toBitVec.setWidth 32 = subrBase + 0x014#32 := by
    dsimp only [b]; rw [BitVec.add_zero, BitVec.add_assoc]; rfl
  have hpc2c1 : b + 4#32 + (-68 : Int64).toBitVec.setWidth 32 = subrBase + 0x02c#32 := by
    dsimp only [b]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hpc2c2 : b + 12#32 + (-76 : Int64).toBitVec.setWidth 32 = subrBase + 0x02c#32 := by
    dsimp only [b]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hret1 : (b + 0#32 + 4#32).toNat % 2 = 0 := by
    rw [show b + 0#32 + 4#32 = subrBase + 0x070#32 by
      dsimp only [b]; rw [BitVec.add_zero, BitVec.add_assoc]; rfl]
    exact even_add_const subrBase 0x070 halSub (by omega) (by decide)
  have hret2 : (b + 4#32 + 4#32).toNat % 2 = 0 := by
    rw [show b + 4#32 + 4#32 = subrBase + 0x074#32 by
      dsimp only [b]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
    exact even_add_const subrBase 0x074 halSub (by omega) (by decide)
  have hret3 : (b + 12#32 + 4#32).toNat % 2 = 0 := by
    rw [show b + 12#32 + 4#32 = subrBase + 0x07c#32 by
      dsimp only [b]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
    exact even_add_const subrBase 0x07c halSub (by omega) (by decide)
  -- Step 1: `jal x26, .Lbi_swap16`
  rw [← hb0]
  refine stepSub_jal hsub hal6c hfit6c (by rw [hsz]; decide)
    (show fetchAtOff fromBiFastImg 0 = some (4, ⟨.JAL .x26 (.int64 (-88))⟩) by decide)
    (by rw [hpc14]; exact even_add_const subrBase 0x014 halSub (by omega) (by decide)) ?_
  rw [hpc14]
  refine biSwap16_ct halSub hfitSub (by
    rw [RegFile.get_set_same _ (by decide), even_and_not1 _ hret1]; exact hret1) ?_
  intro rf1 Δ1 ⟨ha0_1, ha1_1, hfr1, hpcs1⟩
  rw [RegFile.get_set_same _ (by decide), even_and_not1 _ hret1]
  have hrf1_a0 : rf1.get .a0 = (biSwap16 (rf.get .a0) (rf.get .a1)).1 := by
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)] at ha0_1
    exact ha0_1
  have hrf1_a1 : rf1.get .a1 = (biSwap16 (rf.get .a0) (rf.get .a1)).2 := by
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)] at ha1_1
    exact ha1_1
  have hrf1_m : HasBiMasks rf1 := ⟨
    (hfr1 .a2 (by decide) (by decide) (by decide) (by decide)).trans (by
      rw [RegFile.get_set_of_ne _ (by decide)]; exact hmasks.1),
    (hfr1 .a3 (by decide) (by decide) (by decide) (by decide)).trans (by
      rw [RegFile.get_set_of_ne _ (by decide)]; exact hmasks.2.1),
    (hfr1 .a4 (by decide) (by decide) (by decide) (by decide)).trans (by
      rw [RegFile.get_set_of_ne _ (by decide)]; exact hmasks.2.2.1),
    (hfr1 .s0 (by decide) (by decide) (by decide) (by decide)).trans (by
      rw [RegFile.get_set_of_ne _ (by decide)]; exact hmasks.2.2.2)⟩
  -- Step 2: `jal x26, .Lbi_shuf_a0`
  rw [show b + 0#32 + 4#32 = b + 4#32 by rw [BitVec.add_zero]]
  refine stepSub_jal hsub hal6c hfit6c (by rw [hsz]; decide)
    (show fetchAtOff fromBiFastImg 4 = some (4, ⟨.JAL .x26 (.int64 (-68))⟩) by decide)
    (by rw [hpc2c1]; exact even_add_const subrBase 0x02c halSub (by omega) (by decide)) ?_
  rw [hpc2c1]
  refine biShuf_ct halSub hfitSub ⟨
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hrf1_m.1,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hrf1_m.2.1,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hrf1_m.2.2.1,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hrf1_m.2.2.2⟩
    (by rw [RegFile.get_set_same _ (by decide), even_and_not1 _ hret2]; exact hret2) ?_
  intro rf2 Δ2 ⟨ha0_2, hfr2, hlen2⟩
  rw [RegFile.get_set_same _ (by decide), even_and_not1 _ hret2]
  have hrf2_a0 : rf2.get .a0 = biShuf32 (biSwap16 (rf.get .a0) (rf.get .a1)).1 := by
    rw [ha0_2, RegFile.get_set_of_ne _ (by decide), hrf1_a0]
  have hrf2_a1 : rf2.get .a1 = (biSwap16 (rf.get .a0) (rf.get .a1)).2 := by
    rw [hfr2 .a1 (by decide) (by decide), RegFile.get_set_of_ne _ (by decide), hrf1_a1]
  -- Step 3: `c.mv x5, x10; c.mv x10, x11` (+0x074, 2 insns)
  rw [show b + 4#32 + 4#32 = b + BitVec.ofNat 32 8 by rw [BitVec.add_assoc]; rfl]
  let rf3 := (rf2.set .t0 (rf2.get .a0)).set .a0 (rf2.get .a1)
  have hf3a : fetchAtOff fromBiFastImg 8 = some (2, ⟨.ADD .t0 .x0 .a0⟩) := by decide
  have hf3b : fetchAtOff fromBiFastImg 10 = some (2, ⟨.ADD .a0 .x0 .a1⟩) := by decide
  have hStep3 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x fromBiFastImg b)
      (· = ⟨⟨{ regs := rf3, dmem := dm, csrs := csrs }, pcOf32 (b + 12#32)⟩,
        tr ++ [.fetch (b + 0#32) 4, .jump] ++ Δ1 ++ [.fetch (b + 4#32) 4, .jump] ++ Δ2 ++
        mkFetchTrace b [(8,2), (10,2)]⟩)
      ⟨⟨{ regs := rf2, dmem := dm, csrs := csrs }, pcOf32 (b + BitVec.ofNat 32 8)⟩,
        tr ++ [.fetch (b + 0#32) 4, .jump] ++ Δ1 ++ [.fetch (b + 4#32) 4, .jump] ++ Δ2⟩ := by
    refine evalAluBlock_sound (n := 2) (off := 8) (off' := 12) (rf' := rf3)
      (Δ := mkFetchTrace b [(8,2), (10,2)]) hal6c hfit6c ?_ (.done _ rfl)
    cases rf2
    simp +decide only [evalAluBlock, ↓reduceIte, hf3a, hf3b, stepFlatOp,
      RegFile.get, RegFile.set, BitVec.zero_add, List.cons_append, List.nil_append,
      rf3, mkFetchTrace, List.map_cons, List.map_nil]
  refine eventually_bind (eventually_byteStepCT_subimage hsub hStep3) fun _ he => ?_
  rw [he]
  -- Step 4: `jal x26, .Lbi_shuf_a0`
  refine stepSub_jal hsub hal6c hfit6c (by rw [hsz]; decide)
    (show fetchAtOff fromBiFastImg 12 = some (4, ⟨.JAL .x26 (.int64 (-76))⟩) by decide)
    (by rw [hpc2c2]; exact even_add_const subrBase 0x02c halSub (by omega) (by decide)) ?_
  rw [hpc2c2]
  have hrf3_m : HasBiMasks rf3 := ⟨
    by
      dsimp only [rf3]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hfr2 .a2 (by decide) (by decide),
      RegFile.get_set_of_ne _ (by decide)]; exact hrf1_m.1,
    by
      dsimp only [rf3]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hfr2 .a3 (by decide) (by decide),
      RegFile.get_set_of_ne _ (by decide)]; exact hrf1_m.2.1,
    by
      dsimp only [rf3]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hfr2 .a4 (by decide) (by decide),
      RegFile.get_set_of_ne _ (by decide)]; exact hrf1_m.2.2.1,
    by
      dsimp only [rf3]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hfr2 .s0 (by decide) (by decide),
      RegFile.get_set_of_ne _ (by decide)]; exact hrf1_m.2.2.2⟩
  refine biShuf_ct halSub hfitSub ⟨
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hrf3_m.1,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hrf3_m.2.1,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hrf3_m.2.2.1,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hrf3_m.2.2.2⟩
    (by rw [RegFile.get_set_same _ (by decide), even_and_not1 _ hret3]; exact hret3) ?_
  intro rf4 Δ4 ⟨ha0_4, hfr4, hlen4⟩
  rw [RegFile.get_set_same _ (by decide), even_and_not1 _ hret3]
  -- Step 5: `addi x11, x10, 0; c.mv x10, x5; c.jr x1` (+0x07c..+0x084)
  rw [show b + 12#32 + 4#32 = b + BitVec.ofNat 32 16 by rw [BitVec.add_assoc]; rfl]
  let rf5 := (rf4.set .a1 (rf4.get .a0)).set .a0 (rf4.get .t0)
  have hf5a : fetchAtOff fromBiFastImg 16 = some (4, ⟨.ADDI .a1 .a0 (.int64 0)⟩) := by decide
  have hf5b : fetchAtOff fromBiFastImg 20 = some (2, ⟨.ADD .a0 .x0 .t0⟩) := by decide
  have hf5c : fetchAtOff fromBiFastImg 22 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
  have hStep5 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x fromBiFastImg b)
      (· = ⟨⟨{ regs := rf5, dmem := dm, csrs := csrs }, pcOf32 (b + 22#32)⟩,
        tr ++ [.fetch (b + 0#32) 4, .jump] ++ Δ1 ++ [.fetch (b + 4#32) 4, .jump] ++ Δ2 ++
        mkFetchTrace b [(8,2), (10,2)] ++ [.fetch (b + 12#32) 4, .jump] ++ Δ4 ++
        mkFetchTrace b [(16,4), (20,2)]⟩)
      ⟨⟨{ regs := rf4, dmem := dm, csrs := csrs }, pcOf32 (b + BitVec.ofNat 32 16)⟩,
        tr ++ [.fetch (b + 0#32) 4, .jump] ++ Δ1 ++ [.fetch (b + 4#32) 4, .jump] ++ Δ2 ++
        mkFetchTrace b [(8,2), (10,2)] ++ [.fetch (b + 12#32) 4, .jump] ++ Δ4⟩ := by
    refine evalAluBlock_sound (n := 2) (off := 16) (off' := 22) (rf' := rf5)
      (Δ := mkFetchTrace b [(16,4), (20,2)]) hal6c hfit6c ?_ (.done _ rfl)
    have hi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    cases rf4
    simp +decide only [evalAluBlock, ↓reduceIte, hf5a, hf5b, stepFlatOp, ConstExpr.interp!, hi0,
      RegFile.get, RegFile.set, BitVec.zero_add, BitVec.add_zero, List.cons_append,
      List.nil_append, rf5, mkFetchTrace, List.map_cons, List.map_nil]
  refine eventually_bind (eventually_byteStepCT_subimage hsub hStep5) fun _ he2 => ?_
  rw [he2]
  have hfrAll : ∀ r : Reg, r ≠ .a0 → r ≠ .a1 → r ≠ .a5 → r ≠ .t0 → r ≠ .x26 →
      rf5.get r = rf.get r := fun r h0 h1 h5 ht hx26 => by
    dsimp only [rf5, rf3]
    rw [RegFile.get_set_of_ne _ h0.symm, RegFile.get_set_of_ne _ h1.symm,
      hfr4 r h0 h5, RegFile.get_set_of_ne _ hx26.symm,
      RegFile.get_set_of_ne _ h0.symm, RegFile.get_set_of_ne _ ht.symm,
      hfr2 r h0 h5, RegFile.get_set_of_ne _ hx26.symm,
      hfr1 r h0 h1 h5 ht, RegFile.get_set_of_ne _ hx26.symm]
  have hra5 : rf5.get .ra = rf.get .ra :=
    hfrAll .ra (by decide) (by decide) (by decide) (by decide) (by decide)
  refine stepSub_jalr0 hsub hal6c hfit6c (by rw [hsz]; decide) hf5c (hra5 ▸ hretEven) ?_
  rw [hra5, RegFile.set_x0 rf5]
  have hPair := biSwap16_shuf_eq_fromBi (rf.get .a0) (rf.get .a1)
  have hA0 : rf5.get .a0 = u64Lo (fromBi (rf.get .a0) (rf.get .a1)) := by
    have h1 : rf5.get .a0 = biShuf32 (biSwap16 (rf.get .a0) (rf.get .a1)).1 := by
      dsimp only [rf5]
      rw [RegFile.get_set_same _ (by decide), hfr4 .t0 (by decide) (by decide),
        RegFile.get_set_of_ne _ (by decide)]
      dsimp only [rf3]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hrf2_a0]
    exact h1.trans (congrArg Prod.fst hPair)
  have hA1 : rf5.get .a1 = u64Hi (fromBi (rf.get .a0) (rf.get .a1)) := by
    have h1 : rf5.get .a1 = biShuf32 (biSwap16 (rf.get .a0) (rf.get .a1)).2 := by
      dsimp only [rf5]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), ha0_4,
        RegFile.get_set_of_ne _ (by decide)]
      dsimp only [rf3]
      rw [RegFile.get_set_same _ (by decide), hrf2_a1]
    exact h1.trans (congrArg Prod.snd hPair)
  have hM5 : HasBiMasks rf5 := ⟨
    (hfrAll .a2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmasks.1,
    (hfrAll .a3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmasks.2.1,
    (hfrAll .a4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmasks.2.2.1,
    (hfrAll .s0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmasks.2.2.2⟩
  simp only [List.append_assoc]
  refine hcont rf5 _ ⟨hA0, hA1, hM5, hfrAll, ?_⟩
  rw [hpcs1, hlen2, hlen4, RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide),
    RegFile.get_set_same _ (by decide), even_and_not1 _ hret1, even_and_not1 _ hret2,
    even_and_not1 _ hret3]
  simp only [fromBiFastLeak, b, List.append_assoc]

/-- Relocatable `CTByteSem` spec for **`.Lbi_unshuf_a0`** (`+0x084..+0x0c4`, 25 insns). -/
theorem biUnshuf_ct {subrBase : BitVec 32} {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (halSub : subrBase.toNat % 4 = 0) (hfitSub : subrBase.toNat + 1768 ≤ 0x1000)
    (hmasks : HasBiMasks rf)
    (hretEven : (rf.get .x26 &&& ~~~1#32).toNat % 2 = 0)
    (hcont : ∀ rf' Δ,
      rf'.get .a0 = biUnshuf32 (rf.get .a0) ∧
      (∀ r : Reg, r ≠ .a0 → r ≠ .a5 → rf'.get r = rf.get r) ∧
      Δ = biUnshufLeak subrBase (rf.get .x26 &&& ~~~1#32) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg subrBase) post
        ⟨⟨{ regs := rf', dmem := dm, csrs := csrs }, pcOf32 (rf.get .x26 &&& ~~~1#32)⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg subrBase) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (subrBase + 0x084#32)⟩, tr⟩ := by
  have hsub : SubImageAt sharedCoreImg biUnshufImg subrBase (subrBase + 0x084#32) := by
    have h := subImageAt_sliceFast sharedCoreWords subrBase 2 1 16
      (by rw [sharedCoreWords_len]; omega) (by rw [sharedCoreWords_len]; decide)
    simpa [sharedCoreImg, biUnshufImg] using h
  have hsz : biUnshufImg.size = 64 := by decide
  have hal84 : (subrBase + 0x084#32).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hfit84 : (subrBase + 0x084#32).toNat + biUnshufImg.size ≤ 0x1000 := by
    rw [hsz]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rcases hmasks with ⟨hm2, hm3, hm4, hm8⟩
  cases rf with
  | mk x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
       x25 x26 x27 x28 x29 x30 x31 =>
    dsimp only [RegFile.get] at hm2 hm3 hm4 hm8
    subst hm2 hm3 hm4 hm8
    let rf0 : RegFile 32 :=
      ⟨x1, x2, x3, x4, x5, x6, x7, 0x0000ff00#32, x9, x10, x11, 0x22222222#32, 0x0c0c0c0c#32,
       0x00f000f0#32, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29,
       x30, x31⟩
    let d1 := deltaSwap x10 0x22222222#32 1
    let d2 := deltaSwap d1 0x0c0c0c0c#32 2
    let d3 := deltaSwap d2 0x00f000f0#32 4
    let t4 := ((d3 >>> 8) ^^^ d3) &&& 0x0000ff00#32
    let d4 := (d3 ^^^ t4) ^^^ (t4 <<< 8)
    let rf24 : RegFile 32 :=
      ⟨x1, x2, x3, x4, x5, x6, x7, 0x0000ff00#32, x9, d4, x11, 0x22222222#32, 0x0c0c0c0c#32,
       0x00f000f0#32, t4 <<< 8, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28,
       x29, x30, x31⟩
    have hf24 : fetchAtOff biUnshufImg 0x3e = some (2, ⟨.JALR .x0 .x26 (.int64 0)⟩) := by decide
    let b := subrBase + 0x084#32
    let Δ0 := mkFetchTrace b
      [(0,4),(4,4),(8,2),(10,2),(12,2),(14,2),(16,4),(20,4),(24,2),(26,2),(28,2),(30,2),
       (32,4),(36,4),(40,2),(42,2),(44,2),(46,2),(48,4),(52,2),(54,2),(56,2),(58,2),(60,2)]
    have heval : evalAluBlock biUnshufImg b 24 0 rf0 = some (0x3e, rf24, Δ0) := by
      have h0 : fetchAtOff biUnshufImg 0 = some (4, ⟨.SRLI .a5 .a0 1⟩) := by decide
      have h1 : fetchAtOff biUnshufImg 4 = some (4, ⟨.XOR .a5 .a5 .a0⟩) := by decide
      have h2 : fetchAtOff biUnshufImg 8 = some (2, ⟨.AND .a5 .a5 .a2⟩) := by decide
      have h3 : fetchAtOff biUnshufImg 10 = some (2, ⟨.XOR .a0 .a0 .a5⟩) := by decide
      have h4 : fetchAtOff biUnshufImg 12 = some (2, ⟨.SLLI .a5 .a5 1⟩) := by decide
      have h5 : fetchAtOff biUnshufImg 14 = some (2, ⟨.XOR .a0 .a0 .a5⟩) := by decide
      have h6 : fetchAtOff biUnshufImg 16 = some (4, ⟨.SRLI .a5 .a0 2⟩) := by decide
      have h7 : fetchAtOff biUnshufImg 20 = some (4, ⟨.XOR .a5 .a5 .a0⟩) := by decide
      have h8 : fetchAtOff biUnshufImg 24 = some (2, ⟨.AND .a5 .a5 .a3⟩) := by decide
      have h9 : fetchAtOff biUnshufImg 26 = some (2, ⟨.XOR .a0 .a0 .a5⟩) := by decide
      have h10 : fetchAtOff biUnshufImg 28 = some (2, ⟨.SLLI .a5 .a5 2⟩) := by decide
      have h11 : fetchAtOff biUnshufImg 30 = some (2, ⟨.XOR .a0 .a0 .a5⟩) := by decide
      have h12 : fetchAtOff biUnshufImg 32 = some (4, ⟨.SRLI .a5 .a0 4⟩) := by decide
      have h13 : fetchAtOff biUnshufImg 36 = some (4, ⟨.XOR .a5 .a5 .a0⟩) := by decide
      have h14 : fetchAtOff biUnshufImg 40 = some (2, ⟨.AND .a5 .a5 .a4⟩) := by decide
      have h15 : fetchAtOff biUnshufImg 42 = some (2, ⟨.XOR .a0 .a0 .a5⟩) := by decide
      have h16 : fetchAtOff biUnshufImg 44 = some (2, ⟨.SLLI .a5 .a5 4⟩) := by decide
      have h17 : fetchAtOff biUnshufImg 46 = some (2, ⟨.XOR .a0 .a0 .a5⟩) := by decide
      have h18 : fetchAtOff biUnshufImg 48 = some (4, ⟨.SRLI .a5 .a0 8⟩) := by decide
      have h19 : fetchAtOff biUnshufImg 52 = some (2, ⟨.XOR .a5 .a5 .a0⟩) := by decide
      have h20 : fetchAtOff biUnshufImg 54 = some (2, ⟨.AND .a5 .a5 .s0⟩) := by decide
      have h21 : fetchAtOff biUnshufImg 56 = some (2, ⟨.XOR .a0 .a0 .a5⟩) := by decide
      have h22 : fetchAtOff biUnshufImg 58 = some (2, ⟨.SLLI .a5 .a5 8⟩) := by decide
      have h23 : fetchAtOff biUnshufImg 60 = some (2, ⟨.XOR .a0 .a0 .a5⟩) := by decide
      simp +decide only [evalAluBlock, ↓reduceIte,
        h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
        h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
        stepFlatOp, RegFile.get, RegFile.set, List.cons_append, List.nil_append,
        rf0, rf24, d1, d2, d3, d4, t4, deltaSwap, Δ0, mkFetchTrace, List.map_cons, List.map_nil]
    have hL : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x biUnshufImg b)
        (fun st => ∃ Δ, st = ⟨⟨{ regs := rf24, dmem := dm, csrs := csrs },
            pcOf32 (x26 &&& ~~~1#32)⟩, tr ++ Δ⟩ ∧ Δ = biUnshufLeak subrBase (x26 &&& ~~~1#32))
        ⟨⟨{ regs := rf0, dmem := dm, csrs := csrs }, pcOf32 (b + BitVec.ofNat 32 0)⟩, tr⟩ := by
      refine evalAluBlock_sound hal84 hfit84 heval ?_
      refine stepReloc_jalr0 hal84 hfit84 (by rw [hsz]; decide) hf24 hretEven ?_
      rw [RegFile.set_x0 rf24, List.append_assoc]
      exact .done _ ⟨_, rfl, rfl⟩
    have hpc0 : b + BitVec.ofNat 32 0 = subrBase + 0x084#32 := BitVec.add_zero _
    rw [hpc0] at hL
    refine eventually_bind (eventually_byteStepCT_subimage hsub hL) ?_
    rintro _ ⟨Δ, rfl, hlen⟩
    refine hcont rf24 Δ ⟨rfl, fun r ha0 ha5 => ?_, hlen⟩
    cases r <;> first | rfl | exact absurd rfl ha0 | exact absurd rfl ha5

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
