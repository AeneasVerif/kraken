/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0Common
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# O(1) Symbolic `byteStepCT` Stepping Helpers for Core 0 (`MlKem3Prod.Core0Step`)

Thin zero-bloat stepping helpers over `KrakenKit.ByteCtStep` and `Core0Common.c0Subr` / `c0HwAt`:
1. `fetchDecode_c0Subr_16` / `fetchDecode_c0Subr_32`: O(1) instruction fetch/decode directly from
   `c0HwAt` without reconstructing the `ByteArray` in the kernel.
2. `byteStepCT_fetch_nat_step`, `even_jalr_done`, `jump_nat_done`, `bct_norm`, `bct_step`:
   collapses `pc` to `Int64.ofNat pcNext`, keeps `RegFile.set` abstract (zero 31-field record
   expansion), and simplifies `RegFile.get_set_*` + `CtProfile.bao1x` in O(1) per instruction.
3. `checkC0SubrPureHw` / `c0Subr_pure_of_hwCheck`: O(1)-per-halfword `BioImagePureRv32eScratch`
   certificate directly over `c0HwAt`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

private theorem pc_toBitVec32_nat (n : Nat) (h : n < 2 ^ 32) :
    (Int64.ofNat n).toBitVec.setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  have h64 : n < 2 ^ 64 := by omega
  have hbv : (Int64.ofNat n).toBitVec = BitVec.ofNat 64 n := rfl
  rw [hbv]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt h]

private theorem pc_advance_nat (n sz : Nat) (h : n + sz < 2 ^ 32) :
    Int64.ofBitVec (((Int64.ofNat n).toBitVec.setWidth 32 + BitVec.ofNat 32 sz).zeroExtend 64) =
      Int64.ofNat (n + sz) := by
  rw [pc_toBitVec32_nat n (by omega)]
  have h32 : BitVec.ofNat 32 n + BitVec.ofNat 32 sz = BitVec.ofNat 32 (n + sz) :=
    (BitVec.ofNat_add n sz).symm
  rw [h32]
  change Int64.ofBitVec ((BitVec.ofNat 32 (n + sz)).zeroExtend 64) =
    Int64.ofBitVec (BitVec.ofNat 64 (n + sz))
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (by omega : n + sz < 2 ^ 64)]

theorem readU16LE_c0Subr (lo hi pcNat : Nat)
    (hlo : lo ≤ pcNat) (hhi : pcNat + 2 ≤ hi) (hev : pcNat % 2 = 0) :
    readU16LE (c0Subr lo hi) (pcNat - lo) = c0HwAt (pcNat / 2) := by
  have hbyte : ∀ off, off < hi - lo → byteAt (c0Subr lo hi) off = c0ByteAt (lo + off) :=
    fun off ho => by
    have hsz : off < (c0Subr lo hi).size := by rw [c0Subr_size]; exact ho
    unfold byteAt; rw [dite_eq_left hsz]
    change ((List.range (hi - lo)).map fun k => c0ByteAt (lo + k)).toArray[off]'(by
      simpa [c0Subr, ByteArray.size] using hsz) = _
    simp
  unfold readU16LE
  rw [hbyte (pcNat - lo + 1) (by omega), hbyte (pcNat - lo) (by omega),
    show lo + (pcNat - lo + 1) = pcNat + 1 by omega,
    show lo + (pcNat - lo) = pcNat by omega]
  unfold c0ByteAt
  simp only [show (pcNat + 1) / 2 = pcNat / 2 by omega,
    show ¬((pcNat + 1) % 2 = 0) by omega, ↓reduceIte]
  generalize c0HwAt (pcNat / 2) = h
  wnf_bv

theorem readU32LE_c0Subr (lo hi pcNat : Nat)
    (hlo : lo ≤ pcNat) (hhi : pcNat + 4 ≤ hi) (hev : pcNat % 2 = 0) :
    readU32LE (c0Subr lo hi) (pcNat - lo) = c0HwAt (pcNat / 2 + 1) ++ c0HwAt (pcNat / 2) := by
  have hbyte : ∀ off, off < hi - lo → byteAt (c0Subr lo hi) off = c0ByteAt (lo + off) :=
    fun off ho => by
    have hsz : off < (c0Subr lo hi).size := by rw [c0Subr_size]; exact ho
    unfold byteAt; rw [dite_eq_left hsz]
    change ((List.range (hi - lo)).map fun k => c0ByteAt (lo + k)).toArray[off]'(by
      simpa [c0Subr, ByteArray.size] using hsz) = _
    simp
  unfold readU32LE
  rw [hbyte (pcNat - lo + 3) (by omega), hbyte (pcNat - lo + 2) (by omega),
    hbyte (pcNat - lo + 1) (by omega), hbyte (pcNat - lo) (by omega),
    show lo + (pcNat - lo + 3) = pcNat + 3 by omega,
    show lo + (pcNat - lo + 2) = pcNat + 2 by omega,
    show lo + (pcNat - lo + 1) = pcNat + 1 by omega,
    show lo + (pcNat - lo) = pcNat by omega]
  unfold c0ByteAt
  simp only [show (pcNat + 3) / 2 = pcNat / 2 + 1 by omega,
    show ¬((pcNat + 3) % 2 = 0) by omega,
    show (pcNat + 2) / 2 = pcNat / 2 + 1 by omega,
    show (pcNat + 2) % 2 = 0 by omega,
    show (pcNat + 1) / 2 = pcNat / 2 by omega,
    show ¬((pcNat + 1) % 2 = 0) by omega, ↓reduceIte]
  generalize c0HwAt (pcNat / 2 + 1) = h1
  generalize c0HwAt (pcNat / 2) = h0
  wnf_bv

/-- O(1) `fetchDecode` for 16-bit RV32C instruction inside `c0Subr lo hi`. -/
theorem fetchDecode_c0Subr_16 (lo hi pcNat : Nat) (ins : Instr)
    (hlo : lo ≤ pcNat) (hhi : pcNat + 2 ≤ hi) (hmax : hi ≤ 2564) (hev : pcNat % 2 = 0)
    (h16 : ((c0HwAt (pcNat / 2)).extractLsb' 0 2 == 3#2) = false)
    (hdec : decode16 .RV32 (c0HwAt (pcNat / 2)) = some ins) :
    fetchDecode Config.rv32imc (c0Subr lo hi) (BitVec.ofNat 32 lo) (Int64.ofNat pcNat) =
      some (2, ins) := by
  have hpcNat : (Int64.ofNat pcNat).toUInt64.toNat = pcNat := by
    change (BitVec.ofNat 64 pcNat).toNat = pcNat; rw [BitVec.toNat_ofNat]; omega
  have hloNat : (BitVec.ofNat 32 lo).toNat = lo := by rw [BitVec.toNat_ofNat]; omega
  have hin : pcInImage (BitVec.ofNat 32 lo) (hi - lo) (Int64.ofNat pcNat) :=
    ⟨by rw [hloNat]; omega, by rw [hloNat, hpcNat]; exact hlo,
     by rw [hloNat, hpcNat]; omega⟩
  unfold fetchDecode
  simp only [c0Subr_size, hin, ↓reduceIte, hpcNat, hloNat, Config.rv32imc, Config.ialign,
    show pcNat % 2 = 0 from hev, show pcNat - lo + 2 ≤ hi - lo by omega,
    readU16LE_c0Subr lo hi pcNat hlo hhi hev, h16, Bool.false_eq_true, hdec]

/-- O(1) `fetchDecode` for 32-bit RV32IM instruction inside `c0Subr lo hi`. -/
theorem fetchDecode_c0Subr_32 (lo hi pcNat : Nat) (ins : Instr)
    (hlo : lo ≤ pcNat) (hhi : pcNat + 4 ≤ hi) (hmax : hi ≤ 2564) (hev : pcNat % 2 = 0)
    (h32 : ((c0HwAt (pcNat / 2)).extractLsb' 0 2 == 3#2) = true)
    (hdec : decode32 .RV32 (c0HwAt (pcNat / 2 + 1) ++ c0HwAt (pcNat / 2)) = some ins) :
    fetchDecode Config.rv32imc (c0Subr lo hi) (BitVec.ofNat 32 lo) (Int64.ofNat pcNat) =
      some (4, ins) := by
  have hpcNat : (Int64.ofNat pcNat).toUInt64.toNat = pcNat := by
    change (BitVec.ofNat 64 pcNat).toNat = pcNat; rw [BitVec.toNat_ofNat]; omega
  have hloNat : (BitVec.ofNat 32 lo).toNat = lo := by rw [BitVec.toNat_ofNat]; omega
  have hin : pcInImage (BitVec.ofNat 32 lo) (hi - lo) (Int64.ofNat pcNat) :=
    ⟨by rw [hloNat]; omega, by rw [hloNat, hpcNat]; exact hlo,
     by rw [hloNat, hpcNat]; omega⟩
  have hnoExt : Config.rv32imc.hasExt32 = false := rfl
  unfold fetchDecode
  simp only [c0Subr_size, hin, ↓reduceIte, hpcNat, hloNat, hnoExt, Config.rv32imc, Config.ialign,
    show pcNat % 2 = 0 from hev, show pcNat - lo + 2 ≤ hi - lo by omega,
    show pcNat - lo + 4 ≤ hi - lo by omega,
    readU16LE_c0Subr lo hi pcNat hlo (by omega) hev, h32,
    readU32LE_c0Subr lo hi pcNat hlo hhi hev, hdec]

/-- O(1) symbolic `byteStepCT` step at concrete `Int64.ofNat pcNat`. -/
theorem byteStepCT_fetch_nat_step {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec 32} {d : MachineData 32} {pcNat sz pcNext : Nat}
    {tr : LeakTrace 32} {ins : Instr} {post : MachineStateCT 32 → Prop}
    (hpcNext : pcNat + sz = pcNext)
    (hpc : pcNext < 2 ^ 32)
    (hfd : fetchDecode Config.rv32imc img baseAddr (Int64.ofNat pcNat) = some (sz, ins))
    (hcont :
      letI : Kraken.Labels := ⟨fun _ => none⟩
      let p : Std.Rco Int64 := ⟨Int64.ofNat pcNat, Int64.ofNat pcNext⟩
      let Δ : LeakTrace 32 := .fetch (BitVec.ofNat 32 pcNat) sz ::
        ins.op.leakEvents Config.rv32imc prof p d
      (ins.op.interp Config.rv32imc p d
        (fun s' => .done ⟨s', Int64.ofNat pcNext⟩)
        (fun tgt s' =>
          if (tgt.toBitVec.setWidth 32).toNat % 2 = 0 then
            .done ⟨s', Int64.ofBitVec ((tgt.toBitVec.setWidth 32).zeroExtend 64)⟩
          else .gp_unaligned (tgt.toBitVec.setWidth 32) 2)).All
        (fun ms' => Eventually (byteStepCT Config.rv32imc prof img baseAddr) post ⟨ms', tr ++ Δ⟩)) :
    Eventually (byteStepCT Config.rv32imc prof img baseAddr) post ⟨⟨d, Int64.ofNat pcNat⟩, tr⟩ := by
  subst hpcNext
  refine byteStepCT_fetch_step hfd ?_
  have h1 := pc_toBitVec32_nat pcNat (by omega)
  have h2 := pc_advance_nat pcNat sz hpc
  rw [h1] at h2
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp]
  simp only [h1, h2]
  exact hcont

theorem int64_zero_setWidth32 : (Int64.toBitVec (0 : Int64)).setWidth 32 = 0#32 := rfl
theorem int64_two_setWidth32 : (Int64.toBitVec (2 : Int64)).setWidth 32 = 2#32 := rfl
theorem int64_four_setWidth32 : (Int64.toBitVec (4 : Int64)).setWidth 32 = 4#32 := rfl
theorem bv32_signExtend_self (x : BitVec 32) : x.signExtend 32 = x := by simp
theorem bv32_setWidth_self (x : BitVec 32) : x.setWidth 32 = x := by simp
theorem bv32_ushiftRight_eq (x : BitVec 32) (n : Nat) : x.ushiftRight n = x >>> n := rfl
theorem even_and_not1 (ra : BitVec 32) (heven : ra.getLsbD 0 = false) :
    ra &&& ~~~1#32 = ra := by wnf_bv

theorem int64_ofBitVec_setWidth32 (ra : BitVec 32) :
    (Int64.ofBitVec (ra.zeroExtend 64)).toBitVec.setWidth 32 = ra := by
  apply BitVec.eq_of_toNat_eq
  have hlt := ra.isLt
  simp only [Int64.toBitVec_ofBitVec, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : ra.toNat < 2 ^ 64), Nat.mod_eq_of_lt hlt]

theorem even_jalr_done {d' : MachineData 32} (ra : BitVec 32) (heven : ra.getLsbD 0 = false) :
    (if ((Int64.ofBitVec (ra.zeroExtend 64)).toBitVec.setWidth 32).toNat % 2 = 0 then
      Effects.done ⟨d',
        Int64.ofBitVec (((Int64.ofBitVec (ra.zeroExtend 64)).toBitVec.setWidth 32).zeroExtend 64)⟩
    else .gp_unaligned ((Int64.ofBitVec (ra.zeroExtend 64)).toBitVec.setWidth 32) 2) =
    Effects.done ⟨d', Int64.ofBitVec (ra.zeroExtend 64)⟩ := by
  rw [int64_ofBitVec_setWidth32]
  have hmod : ra.toNat % 2 = 0 := by
    have := heven
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at this
    omega
  simp only [hmod, ↓reduceIte]

theorem jump_nat_done {d' : MachineData 32} {tgt : Int64} {b : Nat}
    {inst : Decidable ((tgt.toBitVec.setWidth 32).toNat % 2 = 0)}
    (h : tgt = Int64.ofNat b) (hb : b < 2 ^ 32) (hev : b % 2 = 0) :
    @ite _ ((tgt.toBitVec.setWidth 32).toNat % 2 = 0) inst
      (Effects.done ⟨d', Int64.ofBitVec ((tgt.toBitVec.setWidth 32).zeroExtend 64)⟩)
      (.gp_unaligned (tgt.toBitVec.setWidth 32) 2) =
    Effects.done ⟨d', Int64.ofNat b⟩ := by
  have h1 : tgt.toBitVec.setWidth 32 = BitVec.ofNat 32 b := by rw [h]; exact pc_toBitVec32_nat b hb
  have hnat : (BitVec.ofNat 32 b).toNat = b := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hb
  have hcond : (tgt.toBitVec.setWidth 32).toNat % 2 = 0 := by rw [h1, hnat]; exact hev
  have hze : Int64.ofBitVec ((BitVec.ofNat 32 b).zeroExtend 64) = Int64.ofNat b := by
    simpa [BitVec.add_zero] using pc_advance_nat b 0 hb
  rw [ite_eq_left hcond, h1, hze]

/-- Record-free `byteStepCT` head `dsimp` helper. -/
macro "bct_dsimp" : tactic =>
  `(tactic|
    dsimp only [Operation.interp, MachineData.setReg, MemExpr.eval, ConstExpr.interp!,
      Operation.leakEvents, Operation.ctClass, Operation.isTaken, CtProfile.bao1x,
      Config.rv32imc, Config.rv32im, Config.bits, Config.ialign, Xlen.bits, MemWidth.bytes,
      MemWidth.bits, Kraken.Effects.All, List.cons_append, List.nil_append])

/-- Record-free `byteStepCT` head `simp` helper. -/
macro "bct_simp" : tactic =>
  `(tactic|
    try simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0, RegFile.set_x0,
      RegFile.set_set_same, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, Nat.reduceAdd,
      bv32_signExtend_self, bv32_setWidth_self, bv32_ushiftRight_eq, int64_zero_setWidth32,
      int64_two_setWidth32, int64_four_setWidth32, BitVec.add_zero])

/-- Record-free `byteStepCT` head normalizer (keeps `RegFile.get`/`RegFile.set` abstract). -/
macro "bct_norm" : tactic => `(tactic| (bct_dsimp; bct_simp))

/-- O(1) single-step symbolic `byteStepCT` tactic on any `c0Subr lo hi` slice. -/
macro "bct_step " ins:term:max : tactic =>
  `(tactic|
    (first
      | refine byteStepCT_fetch_nat_step (sz := 4) (ins := $ins) rfl (by decide)
          (fetchDecode_c0Subr_32 _ _ _ _ (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)) ?_
      | refine byteStepCT_fetch_nat_step (sz := 2) (ins := $ins) rfl (by decide)
          (fetchDecode_c0Subr_16 _ _ _ _ (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)) ?_
     bct_norm))

/-- O(1) collapse of a concrete taken branch / `JAL` target to `Int64.ofNat b` (never touches
`d'`). -/
macro "bct_jmp " pc:term:max pcNext:term:max off:term:max b:term:max : tactic =>
  `(tactic|
    (simp only [
      show @ConstExpr.evalBranchTarget ⟨fun _ => none⟩ (.int64 $off)
        ⟨Int64.ofNat $pc, Int64.ofNat $pcNext⟩ = Int64.ofNat $b by decide,
      show (BitVec.setWidth 32 (Int64.ofNat $b).toBitVec).toNat % 2 = 0 by decide,
      ↓reduceIte,
      show Int64.ofBitVec (BitVec.zeroExtend 64 (BitVec.setWidth 32 (Int64.ofNat $b).toBitVec)) =
        Int64.ofNat $b by decide,
      Kraken.Effects.All]))

/-- O(1)-per-halfword `BioImagePureRv32eScratch` checker directly over `c0HwAt`. -/
def checkC0SubrPureHw (lo hi : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let pc := lo + 2 * k
    let loHw := c0HwAt (pc / 2)
    let ok :=
      if pc + 2 ≤ hi then
        if loHw.extractLsb' 0 2 == 3#2 then
          if pc + 4 ≤ hi then
            let w32 := c0HwAt (pc / 2 + 1) ++ loHw
            if (decode32 .RV32 w32).isSome then
              match bioDecode loHw w32 with
              | some d => isPureRv32eScratchBioInstr d
              | none => false
            else true
          else true
        else
          if (decode16 .RV32 loHw).isSome then
            match bioDecode loHw (0#16 ++ loHw) with
            | some d => isPureRv32eScratchBioInstr d
            | none => false
          else true
      else true
    ok && checkC0SubrPureHw lo hi k

theorem c0Subr_pure_of_hwCheck (lo hi : Nat)
    (hlo : lo % 2 = 0) (hle : lo ≤ hi) (hhi : hi ≤ 2564)
    (hchk : checkC0SubrPureHw lo hi ((hi - lo + 1) / 2) = true) :
    BioImagePureRv32eScratch (c0Subr lo hi) (BitVec.ofNat 32 lo) := by
  have haux : ∀ n k, k < n → checkC0SubrPureHw lo hi n = true →
      lo + 2 * k + 2 ≤ hi →
      let loHw := c0HwAt ((lo + 2 * k) / 2)
      (if loHw.extractLsb' 0 2 == 3#2 then
        lo + 2 * k + 4 ≤ hi →
          (decode32 .RV32 (c0HwAt ((lo + 2 * k) / 2 + 1) ++ loHw)).isSome = true →
          match bioDecode loHw (c0HwAt ((lo + 2 * k) / 2 + 1) ++ loHw) with
          | some d => isPureRv32eScratchBioInstr d = true | none => False
       else (decode16 .RV32 loHw).isSome = true →
          match bioDecode loHw (0#16 ++ loHw) with
          | some d => isPureRv32eScratchBioInstr d = true | none => False) := by
    intro n
    induction n with
    | zero => intro _ hk; cases hk
    | succ m ih =>
      intro k hk h h2
      unfold checkC0SubrPureHw at h
      simp only [Bool.and_eq_true] at h
      by_cases hkm : k = m
      · subst hkm
        have h1 := h.1
        dsimp only at h1 ⊢
        rw [ite_eq_left h2] at h1
        split
        · rename_i h32
          rw [ite_eq_left h32] at h1
          intro h4 hdec
          rw [ite_eq_left h4, ite_eq_left hdec] at h1
          cases hb : bioDecode _ _ <;> simp [hb] at h1 ⊢
          exact h1
        · rename_i h32
          rw [ite_eq_right h32] at h1
          intro hdec
          rw [ite_eq_left hdec] at h1
          cases hb : bioDecode _ _ <;> simp [hb] at h1 ⊢
          exact h1
      · exact ih k (by omega) h.2 h2
  intro pc hev hin
  dsimp only
  intro h2
  have hloNat : (BitVec.ofNat 32 lo).toNat = lo := by rw [BitVec.toNat_ofNat]; omega
  have hpcNat : (Int64.ofBitVec (pc.zeroExtend 64)).toUInt64.toNat = pc.toNat := by
    change (pc.zeroExtend 64).toNat = pc.toNat
    have := pc.isLt
    simp only [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hpcEven : pc.toNat % 2 = 0 := by
    have := hev; simp only [BitVec.getLsbD, Nat.testBit_zero,
      decide_eq_false_iff_not] at this; omega
  have hpcLo : lo ≤ pc.toNat := by have := hin.2.1; rwa [hloNat, hpcNat] at this
  have hpcHi : pc.toNat + 2 ≤ hi := by
    rw [c0Subr_size, hloNat] at h2; omega
  let k := (pc.toNat - lo) / 2
  have hkPc : lo + 2 * k = pc.toNat := by omega
  have hkLt : k < (hi - lo + 1) / 2 := by omega
  have hspec := haux _ k hkLt hchk (by omega)
  dsimp only at hspec
  rw [hkPc] at hspec
  have h16 := readU16LE_c0Subr lo hi pc.toNat hpcLo hpcHi hpcEven
  rw [hloNat, h16]
  split
  · rename_i h32
    intro h4 hdec
    have h4' : pc.toNat + 4 ≤ hi := by rw [c0Subr_size] at h4; omega
    have h32r := readU32LE_c0Subr lo hi pc.toNat hpcLo h4' hpcEven
    rw [h32r] at hdec ⊢
    rw [ite_eq_left h32] at hspec
    exact hspec h4' hdec
  · rename_i h32
    intro hdec
    rw [ite_eq_right h32] at hspec
    exact hspec hdec

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
