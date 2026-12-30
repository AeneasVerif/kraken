/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.SharedC12SubrsA
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256Math
import Kraken.RISCV.Regs

/-!
# Shared Core 1 / Core 2 Verified `comb3c_extract` & Bytecode Certificates (`SharedC12SubrsB`)

Completes `shared_comb3c_extract_ct` (via `CtReach.loop_nat` for both `C1:0x07d0` and `C2:0x0700`)
and exact `.rodata` bytecode certificates (`bc_dbl` → `xyzzDblMont`, `bc_mmadd` → `xyzzMmadd`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

private theorem combExtract_prologue_eval {regs : RegFile 32} {slAddr : BitVec 32}
    {bitPos stride : Nat} (ha0 : regs.get .x10 = slAddr)
    (ha1 : regs.get .x11 = BitVec.ofNat 32 bitPos)
    (ha2 : regs.get .x12 = BitVec.ofNat 32 stride)
    (_hbound : bitPos + 3 * stride < 96) :
    ∃ r0, evalAluList combExtractPrologue regs = some r0 ∧
      r0.get .x10 = slAddr ∧ r0.get .x12 = BitVec.ofNat 32 stride ∧
      r0.get .x9 = 4#32 ∧ r0.get .x11 = BitVec.ofNat 32 (bitPos + 3 * stride) ∧
      r0.get .x8 = 0#32 ∧ r0.get .x5 = regs.get .x5 ∧
      r0.get .x2 = regs.get .x2 ∧ r0.get .x1 = regs.get .x1 := by
  let v12 := BitVec.ofNat 32 stride
  let v2s := v12 + v12
  let v3s := v2s + v12
  let vPos := BitVec.ofNat 32 (bitPos + 3 * stride)
  have hPos : BitVec.ofNat 32 bitPos + v3s = vPos := by
    dsimp only [v3s, v2s, v12, vPos]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨r0a, h1, g1s, g1n⟩ := evalAluOp_step_ex (op := .ADDI .x8 .x0 (.int64 0)) (r := regs)
    (rd := .x8) (v := 0#32) (by decide) (by
      dsimp only [evalAluOp]
      rw [show regs.get .x0 = 0#32 from rfl, BitVec.zero_add]
      rfl)
  obtain ⟨r0b, h2, g2s, g2n⟩ := evalAluOp_step_ex (op := .ADDI .x9 .x0 (.int64 4)) (r := r0a)
    (rd := .x9) (v := 4#32) (by decide) (by
      dsimp only [evalAluOp]
      rw [show r0a.get .x0 = 0#32 from rfl, BitVec.zero_add]
      rfl)
  have hg_b12 : r0b.get .x12 = v12 := by
    rw [g2n .x12 (by decide), g1n .x12 (by decide), ha2]
  obtain ⟨r0c, h3, g3s, g3n⟩ := evalAluOp_step_ex (op := .ADD .x13 .x12 .x12) (r := r0b)
    (rd := .x13) (v := v2s) (by decide) (by
      dsimp only [evalAluOp]
      rw [hg_b12])
  obtain ⟨r0d, h4, g4s, g4n⟩ := evalAluOp_step_ex (op := .ADD .x13 .x13 .x12) (r := r0c)
    (rd := .x13) (v := v3s) (by decide) (by
      dsimp only [evalAluOp]
      rw [g3s, g3n .x12 (by decide), hg_b12])
  obtain ⟨r0, h5, g5s, g5n⟩ := evalAluOp_step_ex (op := .ADD .x11 .x11 .x13) (r := r0d)
    (rd := .x11) (v := vPos) (by decide) (by
      dsimp only [evalAluOp]
      rw [g4s, g4n .x11 (by decide), g3n .x11 (by decide), g2n .x11 (by decide),
        g1n .x11 (by decide), ha1, hPos])
  have hNe : ∀ r : Reg, r ≠ .x11 → r ≠ .x13 → r ≠ .x9 → r ≠ .x8 → r0.get r = regs.get r :=
    fun r h11 h13 h9 h8 => by rw [g5n r h11, g4n r h13, g3n r h13, g2n r h9, g1n r h8]
  refine ⟨r0, ?_,
    (hNe .x10 (by decide) (by decide) (by decide) (by decide)).trans ha0,
    (hNe .x12 (by decide) (by decide) (by decide) (by decide)).trans ha2,
    by rw [g5n .x9 (by decide), g4n .x9 (by decide), g3n .x9 (by decide), g2s],
    g5s,
    by rw [g5n .x8 (by decide), g4n .x8 (by decide), g3n .x8 (by decide), g2n .x8 (by decide), g1s],
    hNe .x5 (by decide) (by decide) (by decide) (by decide),
    hNe .x2 (by decide) (by decide) (by decide) (by decide),
    hNe .x1 (by decide) (by decide) (by decide) (by decide)⟩
  rw [combExtractPrologue, evalAluList_cons_some h1, evalAluList_cons_some h2,
    evalAluList_cons_some h3, evalAluList_cons_some h4, evalAluList_cons_some h5]
  rfl

private theorem combExtract_epilogue_eval {regs : RegFile 32} {s0v : BitVec 32}
    (hx8 : regs.get .x8 = s0v) :
    let maskv := s0v.ushiftRight 3 + 0xffffffff#32
    let idxv := (s0v ^^^ maskv) &&& 7#32
    ∃ rE, evalAluList combExtractEpilogue regs = some rE ∧
      rE.get .x12 = idxv ∧ rE.get .x7 = maskv ∧
      ∀ r : Reg, r ≠ .x7 → r ≠ .x12 → r ≠ .x15 → rE.get r = regs.get r := by
  let maskv := s0v.ushiftRight 3 + 0xffffffff#32
  let idxv := (s0v ^^^ maskv) &&& 7#32
  obtain ⟨rE1, h1, g1s, g1n⟩ := evalAluOp_step_ex (op := .SRLI .x15 .x8 3) (r := regs)
    (rd := .x15) (v := s0v.ushiftRight 3) (by decide)
    (by rw [evalAluOp_srli _ _ 3 (by decide), hx8])
  obtain ⟨rE2, h2, g2s, g2n⟩ := evalAluOp_step_ex (op := .ADDI .x15 .x15 (.int64 (-1))) (r := rE1)
    (rd := .x15) (v := maskv) (by decide) (by
      dsimp only [evalAluOp]
      rw [g1s, int64_neg1_setWidth32])
  obtain ⟨rE3, h3, g3s, g3n⟩ := evalAluOp_step_ex (op := .XOR .x12 .x8 .x15) (r := rE2)
    (rd := .x12) (v := s0v ^^^ maskv) (by decide) (by
      dsimp only [evalAluOp]
      rw [g2n .x8 (by decide), g1n .x8 (by decide), hx8, g2s])
  obtain ⟨rE4, h4, g4s, g4n⟩ := evalAluOp_step_ex (op := .ANDI .x12 .x12 (.int64 7)) (r := rE3)
    (rd := .x12) (v := idxv) (by decide) (by
      dsimp only [evalAluOp]
      rw [g3s, int64_seven_setWidth32])
  obtain ⟨rE, h5, g5s, g5n⟩ := evalAluOp_step_ex (op := .ADD .x7 .x0 .x15) (r := rE4)
    (rd := .x7) (v := maskv) (by decide) (by
      dsimp only [evalAluOp]
      rw [show rE4.get .x0 = 0#32 from rfl, BitVec.zero_add,
        g4n .x15 (by decide), g3n .x15 (by decide), g2s])
  refine ⟨rE, ?_, by rw [g5n .x12 (by decide), g4s], g5s,
    fun r h7 h12 h15 => by rw [g5n r h7, g4n r h12, g3n r h12, g2n r h15, g1n r h15]⟩
  rw [combExtractEpilogue, evalAluList_cons_some h1, evalAluList_cons_some h2,
    evalAluList_cons_some h3, evalAluList_cons_some h4, evalAluList_cons_some h5]
  rfl

/-- **Shared Subroutine 1 (`comb3c_extract`, Proved ONCE via `CtReach` + `Kraken.tailrec_loop`):**
Verifies the exact 56 B machine code of `comb3c_extract` at `baseAddr ∈ {0x07d0, 0x0700}`
(both Core 1 and Core 2!) directly on `byteStepCT Config.rv32imc CtProfile.bao1x`. -/
theorem shared_comb3c_extract_ct {baseAddr : BitVec 32}
    (hb : baseAddr = 0x07d0#32 ∨ baseAddr = 0x0700#32)
    {d : MachineData 32} {sl : List (BitVec 32)} {slAddr : BitVec 32} {R : Mem 32 → Prop}
    {bitPos stride : Nat}
    (hlen : sl.length = 3) (haddrAl : slAddr.toNat % 4 = 0)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes sl).At slAddr) ⋆ R)
    (ha0 : d.regs.get .x10 = slAddr)
    (ha1 : d.regs.get .x11 = BitVec.ofNat 32 bitPos)
    (ha2 : d.regs.get .x12 = BitVec.ofNat 32 stride)
    (hbound : bitPos + 3 * stride < 96) :
    let s0 := combExtractAcc sl stride 4 (bitPos + 3 * stride) 0#32
    let mask := s0.ushiftRight 3 + 0xffffffff#32
    let idx := (s0 ^^^ mask) &&& 7#32
    let retPc := Int64.ofBitVec ((d.regs.get .x1 &&& ~~~1#32).zeroExtend 64)
    ∃ (regs' : RegFile 32) (L : LeakTrace 32),
      CtReach sharedCombExtractImg baseAddr
        ⟨d, Int64.ofNat baseAddr.toNat⟩ ⟨{ d with regs := regs' }, retPc⟩ L ∧
      regs'.get .x12 = idx ∧ regs'.get .x7 = mask ∧
      regs'.get .x5 = d.regs.get .x5 ∧ regs'.get .x2 = d.regs.get .x2 ∧
      regs'.get .x1 = d.regs.get .x1 ∧
      (fetchPcsOfLeak L).length = 55 := by
  have ⟨hPro, _, _, _, _, hEpi, hRet⟩ := combExtract_fetch_ok baseAddr hb
  have hBaseLo : baseAddr.toNat + 56 < 2 ^ 32 := by rcases hb with rfl | rfl <;> decide
  obtain ⟨r0, hProEq, hr0_10, hr0_12, hr0_9, hr0_11, hr0_8, hr0_5, hr0_2, hr0_1⟩ :=
    combExtract_prologue_eval ha0 ha1 ha2 hbound
  have hProStep := CtReach.step_aluList hPro hProEq
  rw [aluListEndPc_ofNat combExtractPrologue baseAddr.toNat
    (by
      simp [combExtractPrologue]
      omega),
    show baseAddr.toNat + (combExtractPrologue.map Prod.fst).sum = baseAddr.toNat + 12 by
      simp [combExtractPrologue]] at hProStep
  let inv' (k : Nat) (ms : MachineState 32) : Prop :=
    k ≤ 4 ∧
    ms.pc = Int64.ofNat (baseAddr.toNat + (if k = 0 then 38 else 12)) ∧
    ms.data.dmem = d.dmem ∧ ms.data.csrs = d.csrs ∧
    ms.data.regs.get .x10 = slAddr ∧ ms.data.regs.get .x12 = BitVec.ofNat 32 stride ∧
    ms.data.regs.get .x9 = BitVec.ofNat 32 k ∧
    (0 < k → ms.data.regs.get .x11 = BitVec.ofNat 32 (bitPos + (k - 1) * stride)) ∧
    ms.data.regs.get .x8 = combExtractAcc sl stride (4 - k) (bitPos + 3 * stride) 0#32 ∧
    ms.data.regs.get .x5 = d.regs.get .x5 ∧ ms.data.regs.get .x2 = d.regs.get .x2 ∧
    ms.data.regs.get .x1 = d.regs.get .x1
  let stepLeak (k : Nat) : LeakTrace 32 :=
    aluListLeak (Int64.ofNat (baseAddr.toNat + 12)) combExtractLoopPre ++
    [LeakEvent.fetch (BitVec.ofNat 32 (baseAddr.toNat + 20)) 2,
     LeakEvent.load (slAddr + BitVec.ofNat 32 (4 * ((bitPos + k * stride) / 32))) .W32] ++
    aluListLeak (Int64.ofNat (baseAddr.toNat + 22)) combExtractLoopPost ++
    [LeakEvent.fetch (BitVec.ofNat 32 (baseAddr.toNat + 36)) 2,
     LeakEvent.branch (decide (k ≠ 0))]
  have hLoop := CtReach.loop_nat inv' stepLeak (inv' 0)
    (ms₀ := ⟨{ d with regs := r0 }, Int64.ofNat (baseAddr.toNat + 12)⟩)
    ⟨Nat.le_refl 4, rfl, rfl, rfl, hr0_10, hr0_12, hr0_9, fun _ => hr0_11,
      hr0_8, hr0_5, hr0_2, hr0_1⟩
    (fun k ms ⟨hk4, hpc, hdmem, hcsrs, hx10, hx12, hx9, hx11, hx8, hx5, hx2, hx1⟩ => by
      rcases ms with ⟨md, mpc⟩
      dsimp only at hpc hdmem hcsrs hx10 hx12 hx9 hx11 hx8 hx5 hx2 hx1
      have hpc12 : mpc = Int64.ofNat (baseAddr.toNat + 12) := by simpa using hpc
      subst hpc12
      have hpos : md.regs.get .x11 = BitVec.ofNat 32 (bitPos + k * stride) := by
        simpa using hx11 (Nat.succ_pos k)
      have hposLt : bitPos + k * stride < 96 := by
        have : k * stride ≤ 3 * stride := Nat.mul_le_mul_right stride (by omega)
        omega
      obtain ⟨r3, hStep, hr10, hr12, hr9, hr11, hr8, hr5, hr2, hr1⟩ :=
        combExtract_loop_step hb (by omega) hlen haddrAl (hdmem ▸ hmem) hposLt hx10 hx12 hx9 hpos
      refine ⟨_, hStep, by omega, rfl, hdmem, hcsrs, hr10, hr12, hr9, hr11, ?_,
        hr5.trans hx5, hr2.trans hx2, hr1.trans hx1⟩
      rw [hr8, hx8, show 4 - k = (4 - (k + 1)) + 1 by omega, combExtractAcc_step,
        show bitPos + 3 * stride - (4 - (k + 1)) * stride = bitPos + k * stride by
          have : (4 - (k + 1)) * stride + k * stride = 3 * stride := by
            rw [← Nat.add_mul, show 4 - (k + 1) + k = 3 by omega]
          omega])
    (fun _ h => h)
  obtain ⟨⟨mdL, mpcL⟩, Lloop, hLoopReach,
    ⟨_, hPc38, hdmemL, hcsrsL, _, _, _, _, hx8L, hx5L, hx2L, hx1L⟩, hLloop⟩ := hLoop
  dsimp only at hPc38 hdmemL hcsrsL hx8L hx5L hx2L hx1L
  subst hPc38
  obtain ⟨rE, hEpiEq, hrE12, hrE7, hrE_ne⟩ := combExtract_epilogue_eval hx8L
  have hrE1 : rE.get .x1 = d.regs.get .x1 :=
    (hrE_ne .x1 (by decide) (by decide) (by decide)).trans hx1L
  have hEpiStep := CtReach.step_aluList hEpi hEpiEq
  rw [aluListEndPc_ofNat combExtractEpilogue (baseAddr.toNat + 38)
    (by
      simp [combExtractEpilogue]
      omega),
    show baseAddr.toNat + 38 + (combExtractEpilogue.map Prod.fst).sum = baseAddr.toNat + 52 by
      simp [combExtractEpilogue]] at hEpiStep
  have hRetStep := CtReach.step_jalr (d := { mdL with regs := rE }) hRet
  have hR0 : ∀ v : BitVec 32, rE.set .x0 v = rE := fun _ => by
    cases rE
    rfl
  have hRetPc : Int64.ofBitVec
      (((rE.get .x1 + (0 : Int64).toBitVec.setWidth 32) &&& ~~~1#32).zeroExtend 64) =
      Int64.ofBitVec ((d.regs.get .x1 &&& ~~~1#32).zeroExtend 64) := by
    rw [hrE1, show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
  have hFull := ((hProStep.trans hLoopReach).trans hEpiStep).trans hRetStep
  rw [hR0, hRetPc, hdmemL, hcsrsL] at hFull
  refine ⟨rE, _, hFull, hrE12, hrE7,
    (hrE_ne .x5 (by decide) (by decide) (by decide)).trans hx5L,
    (hrE_ne .x2 (by decide) (by decide) (by decide)).trans hx2L, hrE1, ?_⟩
  have hAluLen : ∀ (pc : Int64) (ops : List (Nat × Operation)),
      (fetchPcsOfLeak (aluListLeak pc ops)).length = ops.length := by
    intro pc ops
    induction ops generalizing pc with
    | nil => rfl
    | cons hd rest ih =>
      rcases hd with ⟨sz, op⟩
      simp only [aluListLeak, fetchPcsOfLeak, List.length_cons, ih]
  have hStepLen : ∀ k : Nat, (fetchPcsOfLeak (stepLeak k)).length = 11 := fun k => by
    simp only [stepLeak, fetchPcsOfLeak_append, List.length_append, hAluLen]
    rfl
  rw [hLloop, show (List.range 4).reverse = [3, 2, 1, 0] by decide]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    fetchPcsOfLeak_append, List.length_append, hAluLen, hStepLen]
  rfl

/-! ### Exact Bytecode `.rodata` Certificates (`bc_dbl`, `bc_mmadd`) -/

/-- Typed `run_bc` operation tag (`0=mul`, `1=add`, `2=sub`). -/
inductive BcTag where
  | mul | add | sub
  deriving DecidableEq, Repr

/-- Typed 8-slot index for `run_bc` (`S0..S7`). -/
inductive BcSlot where
  | s0 | s1 | s2 | s3 | s4 | s5 | s6 | s7
  deriving DecidableEq, Repr

noncomputable def BcSlot.fromNat : Nat → BcSlot
  | 0 => .s0 | 1 => .s1 | 2 => .s2 | 3 => .s3
  | 4 => .s4 | 5 => .s5 | 6 => .s6 | _ => .s7

/-- Flat 8-slot Montgomery field register bank for `run_bc` (O(1) single-field updates). -/
structure BcSlots where
  s0 : Nat
  s1 : Nat
  s2 : Nat
  s3 : Nat
  s4 : Nat
  s5 : Nat
  s6 : Nat
  s7 : Nat

noncomputable def BcSlots.get (b : BcSlots) : BcSlot → Nat
  | .s0 => b.s0 | .s1 => b.s1 | .s2 => b.s2 | .s3 => b.s3
  | .s4 => b.s4 | .s5 => b.s5 | .s6 => b.s6 | .s7 => b.s7

noncomputable def BcSlots.set (b : BcSlots) (idx : BcSlot) (v : Nat) : BcSlots :=
  match idx with
  | .s0 => { b with s0 := v } | .s1 => { b with s1 := v }
  | .s2 => { b with s2 := v } | .s3 => { b with s3 := v }
  | .s4 => { b with s4 := v } | .s5 => { b with s5 := v }
  | .s6 => { b with s6 := v } | .s7 => { b with s7 := v }

/-- Decode a `run_bc` halfword into `Option (BcTag × BcSlot × BcSlot × BcSlot)`. -/
noncomputable def decodeBcOp (hw : BitVec 16) : Option (BcTag × BcSlot × BcSlot × BcSlot) :=
  if hw == 0xffff#16 then none
  else
    let tag := match (hw.toNat / 4096) % 16 with | 0 => .mul | 1 => .add | _ => .sub
    some (tag, BcSlot.fromNat ((hw.toNat / 256) % 16),
      BcSlot.fromNat ((hw.toNat / 16) % 16), BcSlot.fromNat (hw.toNat % 16))

/-- Execute one decoded `(tag, d, a, b)` op over `BcSlots` (`montMul`, `fpAdd`, `fpSub`). -/
noncomputable def execBcDecodedOp (slots : BcSlots) :
    BcTag × BcSlot × BcSlot × BcSlot → BcSlots
  | (tag, d, a, b) =>
    let va := slots.get a
    let vb := slots.get b
    slots.set d (match tag with | .mul => montMul va vb | .add => fpAdd va vb | .sub => fpSub va vb)

/-- Execute a `run_bc` halfword program over `BcSlots` (`mod p256`). -/
noncomputable def execBcProgMont (slots : BcSlots) : List (BitVec 16) → BcSlots
  | [] => slots
  | hw :: rest =>
    match decodeBcOp hw with
    | none => slots
    | some op => execBcProgMont (execBcDecodedOp slots op) rest

/-- Execute a pre-decoded `Option` bytecode list over `BcSlots` with abstract `(mul, add, sub)`. -/
noncomputable def execBcOptListGen (mul add sub : Nat → Nat → Nat) (slots : BcSlots) :
    List (Option (BcTag × BcSlot × BcSlot × BcSlot)) → BcSlots
  | [] => slots
  | none :: _ => slots
  | some (tag, d, a, b) :: rest =>
    let va := slots.get a
    let vb := slots.get b
    execBcOptListGen mul add sub
      (slots.set d (match tag with | .mul => mul va vb | .add => add va vb | .sub => sub va vb))
      rest

theorem execBcProgMont_eq_optListGen (slots : BcSlots) (hws : List (BitVec 16)) :
    execBcProgMont slots hws = execBcOptListGen montMul fpAdd fpSub slots (hws.map decodeBcOp) := by
  induction hws generalizing slots with
  | nil => rfl
  | cons hw rest ih =>
    simp only [execBcProgMont, List.map_cons]
    cases decodeBcOp hw with
    | none => rfl
    | some op => exact ih (execBcDecodedOp slots op)

/-- Exact 19-halfword `bc_dbl` table shared verbatim by C1 (`0x0a64`) and C2 (`0x09a4`). -/
noncomputable def bcDblHalfwords : List (BitVec 16) :=
  [ 0x1411#16, 0x0544#16, 0x0445#16, 0x0141#16, 0x0343#16, 0x0605#16
  , 0x1702#16, 0x2002#16, 0x0252#16, 0x1400#16, 0x1440#16, 0x0774#16
  , 0x0077#16, 0x2006#16, 0x2006#16, 0x2460#16, 0x0474#16, 0x2141#16, 0xffff#16 ]

/-- Exact 14-halfword `bc_mmadd` table shared verbatim by C1 (`0x0a8a`) and C2 (`0x09ca`). -/
noncomputable def bcMmaddHalfwords : List (BitVec 16) :=
  [ 0x2640#16, 0x2751#16, 0x0266#16, 0x0362#16, 0x0602#16, 0x0077#16
  , 0x2003#16, 0x2006#16, 0x2006#16, 0x2460#16, 0x0474#16, 0x0613#16
  , 0x2146#16, 0xffff#16 ]

/-- Both `bc_dbl` and `bc_mmadd` match `sharedBcRodataWords` bit-for-bit in C1 & C2. -/
theorem sharedBcRodata_exact :
    (wordsToHalfwords sharedBcRodataWords).take 19 = bcDblHalfwords ∧
    ((wordsToHalfwords sharedBcRodataWords).drop 19).take 14 = bcMmaddHalfwords :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem bcDbl_decoded :
    bcDblHalfwords.map decodeBcOp =
      [ some (.add,.s4,.s1,.s1), some (.mul,.s5,.s4,.s4), some (.mul,.s4,.s4,.s5)
      , some (.mul,.s1,.s4,.s1), some (.mul,.s3,.s4,.s3), some (.mul,.s6,.s0,.s5)
      , some (.add,.s7,.s0,.s2), some (.sub,.s0,.s0,.s2), some (.mul,.s2,.s5,.s2)
      , some (.add,.s4,.s0,.s0), some (.add,.s4,.s4,.s0), some (.mul,.s7,.s7,.s4)
      , some (.mul,.s0,.s7,.s7), some (.sub,.s0,.s0,.s6), some (.sub,.s0,.s0,.s6)
      , some (.sub,.s4,.s6,.s0), some (.mul,.s4,.s7,.s4), some (.sub,.s1,.s4,.s1), none ] := by
  decide +kernel

private theorem bcMmadd_decoded :
    bcMmaddHalfwords.map decodeBcOp =
      [ some (.sub,.s6,.s4,.s0), some (.sub,.s7,.s5,.s1), some (.mul,.s2,.s6,.s6)
      , some (.mul,.s3,.s6,.s2), some (.mul,.s6,.s0,.s2), some (.mul,.s0,.s7,.s7)
      , some (.sub,.s0,.s0,.s3), some (.sub,.s0,.s0,.s6), some (.sub,.s0,.s0,.s6)
      , some (.sub,.s4,.s6,.s0), some (.mul,.s4,.s7,.s4), some (.mul,.s6,.s1,.s3)
      , some (.sub,.s1,.s4,.s6), none ] := by decide +kernel

private theorem bcDbl_exec_gen (mul add sub : Nat → Nat → Nat)
    (X Y ZZ ZZZ s4 s5 s6 s7 : Nat) :
    let U := add Y Y
    let V := mul U U
    let W := mul U V
    let WY := mul W Y
    let ZZZ3 := mul W ZZZ
    let S := mul X V
    let XpZ := add X ZZ
    let XmZ := sub X ZZ
    let ZZ3 := mul V ZZ
    let t2 := add XmZ XmZ
    let t3 := add t2 XmZ
    let M := mul XpZ t3
    let M2 := mul M M
    let X3a := sub M2 S
    let X3 := sub X3a S
    let SmX := sub S X3
    let MSmX := mul M SmX
    let Y3 := sub MSmX WY
    execBcOptListGen mul add sub ⟨X, Y, ZZ, ZZZ, s4, s5, s6, s7⟩
      [ some (.add,.s4,.s1,.s1), some (.mul,.s5,.s4,.s4), some (.mul,.s4,.s4,.s5)
      , some (.mul,.s1,.s4,.s1), some (.mul,.s3,.s4,.s3), some (.mul,.s6,.s0,.s5)
      , some (.add,.s7,.s0,.s2), some (.sub,.s0,.s0,.s2), some (.mul,.s2,.s5,.s2)
      , some (.add,.s4,.s0,.s0), some (.add,.s4,.s4,.s0), some (.mul,.s7,.s7,.s4)
      , some (.mul,.s0,.s7,.s7), some (.sub,.s0,.s0,.s6), some (.sub,.s0,.s0,.s6)
      , some (.sub,.s4,.s6,.s0), some (.mul,.s4,.s7,.s4), some (.sub,.s1,.s4,.s1), none ] =
      ⟨X3, Y3, ZZ3, ZZZ3, MSmX, V, S, M⟩ := rfl

private theorem bcMmadd_exec_gen (mul add sub : Nat → Nat → Nat)
    (x1 y1 x2 y2 s2 s3 s6 s7 : Nat) :
    let H := sub x2 x1
    let R := sub y2 y1
    let HH := mul H H
    let HHH := mul H HH
    let V := mul x1 HH
    let R2 := mul R R
    let X3a := sub R2 HHH
    let X3b := sub X3a V
    let X3 := sub X3b V
    let VmX := sub V X3
    let RVmX := mul R VmX
    let y1HHH := mul y1 HHH
    let Y3 := sub RVmX y1HHH
    execBcOptListGen mul add sub ⟨x1, y1, s2, s3, x2, y2, s6, s7⟩
      [ some (.sub,.s6,.s4,.s0), some (.sub,.s7,.s5,.s1), some (.mul,.s2,.s6,.s6)
      , some (.mul,.s3,.s6,.s2), some (.mul,.s6,.s0,.s2), some (.mul,.s0,.s7,.s7)
      , some (.sub,.s0,.s0,.s3), some (.sub,.s0,.s0,.s6), some (.sub,.s0,.s0,.s6)
      , some (.sub,.s4,.s6,.s0), some (.mul,.s4,.s7,.s4), some (.mul,.s6,.s1,.s3)
      , some (.sub,.s1,.s4,.s6), none ] =
      ⟨X3, Y3, HH, HHH, RVmX, y2, y1HHH, R⟩ := rfl

private theorem fpSub_fpSub_eq_fpAdd (a b : Nat) :
    fpSub (fpSub a b) b = fpSub a (fpAdd b b) := by
  have hp : 0 < p256 := by decide
  simp only [fpSub, fpAdd]
  have hlt1 : (a % p256 + (p256 - b % p256)) % p256 < p256 := Nat.mod_lt _ hp
  rw [Nat.mod_eq_of_lt hlt1]
  have h1 : ((a % p256 + (p256 - b % p256)) % p256 + (p256 - b % p256)) % p256 =
      (a % p256 + (p256 - b % p256) + (p256 - b % p256)) % p256 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have hbm : b % p256 < p256 := Nat.mod_lt _ hp
  by_cases h2b : 2 * (b % p256) < p256
  · have hmod : (b + b) % p256 = 2 * (b % p256) := by
      rw [Nat.add_mod, show b % p256 + b % p256 = 2 * (b % p256) by omega, Nat.mod_eq_of_lt h2b]
    rw [hmod, Nat.mod_eq_of_lt h2b, show a % p256 + (p256 - b % p256) + (p256 - b % p256) =
        (a % p256 + (p256 - 2 * (b % p256))) + p256 by omega, Nat.add_mod_right]
  · have hlt2 : 2 * (b % p256) - p256 < p256 := by omega
    have hmod : (b + b) % p256 = 2 * (b % p256) - p256 := by
      rw [Nat.add_mod, show b % p256 + b % p256 = (2 * (b % p256) - p256) + p256 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [hmod, Nat.mod_eq_of_lt hlt2,
      show a % p256 + (p256 - b % p256) + (p256 - b % p256) =
        a % p256 + (p256 - (2 * (b % p256) - p256)) by omega]

private theorem montMul_fpAdd_right (a b c : Nat) :
    montMul a (fpAdd b c) = fpAdd (montMul a b) (montMul a c) := by
  simp only [montMul, fpAdd, FiatCrypto.P256.P256AddSubMath.p256MontMul]
  rw [Nat.mul_mod (a * ((b + c) % p256)), Nat.mul_mod a ((b + c) % p256), Nat.mod_mod,
    ← Nat.mul_mod a (b + c), ← Nat.mul_mod (a * (b + c)),
    Nat.mul_add, Nat.add_mul, Nat.add_mod]

/-- Exact algebraic equivalence: executing the actual `.rodata` `bc_dbl` halfword bytecode on
Montgomery XYZZ slots `(s0..s3) = (X, Y, ZZ, ZZZ)` computes `P256CurveMath.xyzzDblMont`! -/
theorem bcDblHalfwords_eq_xyzzDblMont (P : XyzzPt) (s4 s5 s6 s7 : Nat) :
    let out := execBcProgMont ⟨P.X, P.Y, P.ZZ, P.ZZZ, s4, s5, s6, s7⟩ bcDblHalfwords
    let Q := xyzzDblMont P
    out.s0 = Q.X ∧ out.s1 = Q.Y ∧ out.s2 = Q.ZZ ∧ out.s3 = Q.ZZZ := by
  dsimp only [xyzzDblMont]
  rw [execBcProgMont_eq_optListGen, bcDbl_decoded,
    bcDbl_exec_gen montMul fpAdd fpSub P.X P.Y P.ZZ P.ZZZ s4 s5 s6 s7]
  dsimp only
  have hM : montMul (fpAdd P.X P.ZZ)
      (fpAdd (fpAdd (fpSub P.X P.ZZ) (fpSub P.X P.ZZ)) (fpSub P.X P.ZZ)) =
      fpAdd (fpAdd (montMul (fpAdd P.X P.ZZ) (fpSub P.X P.ZZ))
        (montMul (fpAdd P.X P.ZZ) (fpSub P.X P.ZZ)))
        (montMul (fpAdd P.X P.ZZ) (fpSub P.X P.ZZ)) := by
    rw [montMul_fpAdd_right, montMul_fpAdd_right]
  rw [hM, fpSub_fpSub_eq_fpAdd]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact algebraic equivalence: executing the actual `.rodata` `bc_mmadd` halfword bytecode on
Montgomery affine slots `(s0,s1) = (x1,y1)`, `(s4,s5) = (x2,y2)` computes Montgomery `xyzzMmadd`! -/
theorem bcMmaddHalfwords_eq_xyzzMmadd (x1 y1 x2 y2 s2 s3 s6 s7 : Nat) :
    let out := execBcProgMont ⟨x1, y1, s2, s3, x2, y2, s6, s7⟩ bcMmaddHalfwords
    let h := fpSub x2 x1
    let r := fpSub y2 y1
    let hh := montSqr h
    let hhh := montMul h hh
    let q := montMul x1 hh
    let x3 := fpSub (fpSub (montSqr r) hhh) (fpAdd q q)
    let y3 := fpSub (montMul r (fpSub q x3)) (montMul y1 hhh)
    out.s0 = x3 ∧ out.s1 = y3 ∧ out.s2 = hh ∧ out.s3 = hhh := by
  dsimp only
  rw [execBcProgMont_eq_optListGen, bcMmadd_decoded,
    bcMmadd_exec_gen montMul fpAdd fpSub x1 y1 x2 y2 s2 s3 s6 s7]
  dsimp only
  rw [fpSub_fpSub_eq_fpAdd]
  exact ⟨rfl, rfl, rfl, rfl⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
